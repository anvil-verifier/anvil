#![allow(unused_imports)]

use anyhow::Result;
use kube::core::{
    admission::{AdmissionRequest, AdmissionResponse, AdmissionReview},
    DynamicObject as KubeDynamicObject, ResourceExt,
};
use kube::CustomResourceExt;
use std::convert::Infallible;
use std::env;
use std::error::Error;
use tracing::*;
use verifiable_controllers::kubernetes_api_objects::exec::{
    dynamic::DynamicObject, resource::ResourceWrapper,
};
use verifiable_controllers::vstatefulset_controller::trusted::exec_types::VStatefulSet;
use warp::*;

pub fn validate_state(vss: &VStatefulSet) -> Result<(), String> {
    if vss.state_validation() {
        Ok(())
    } else {
        Err("Invalid VStatefulSet".to_string())
    }
}

pub async fn validate_handler(
    body: AdmissionReview<KubeDynamicObject>,
) -> Result<impl Reply, Infallible> {
    let req: AdmissionRequest<_> = match body.try_into() {
        Ok(req) => req,
        Err(err) => {
            error!("invalid request: {}", err.to_string());
            return Ok(reply::json(
                &AdmissionResponse::invalid(err.to_string()).into_review(),
            ));
        }
    };

    let mut res = AdmissionResponse::from(&req);
    if let Some(obj) = req.object {
        let name = obj.name_any();
        let local_obj = DynamicObject::from_kube(obj.clone());

        let vsts_result = VStatefulSet::unmarshal(local_obj);
        if let Ok(vsts) = vsts_result {
            res = match validate_state(&vsts) {
                Ok(()) => {
                    info!("accepted: {:?} on resource {}", req.operation, name);
                    res
                }
                Err(err) => {
                    warn!("denied: {:?} on {} ({})", req.operation, name, err);
                    res.deny(err.to_string())
                }
            };
        } else {
            warn!("Failed to unmarshal VStatefulSet");
            res = res.deny("Failed to unmarshal VStatefulSet".to_string());
        }
    };
    Ok(reply::json(&res.into_review()))
}

#[tokio::main]
async fn main() {
    tracing_subscriber::fmt::init();

    let routes = path("validate")
        .and(body::json())
        .and_then(validate_handler)
        .with(trace::request());

    serve(post().and(routes))
        .tls()
        .cert_path("/certs/tls.crt")
        .key_path("/certs/tls.key")
        .run(([0, 0, 0, 0], 8443))
        .await;
}

#[cfg(test)]
#[tokio::test]
async fn max_unavailable_admission_response() {
    use serde_json::json;

    let route = post()
        .and(path("validate"))
        .and(body::json())
        .and_then(validate_handler);
    let rolling = Some("RollingUpdate");
    let cases = [
        (rolling, None, true),
        (rolling, Some(json!(1)), true),
        (rolling, Some(json!(0)), false),
        (rolling, Some(json!(-1)), false),
        (rolling, Some(json!("25%")), false),
        (rolling, Some(json!("1")), false),
        (rolling, Some(json!("invalid")), false),
        (None, None, true),
        (None, Some(json!(1)), true),
        (None, Some(json!(0)), true),
        (None, Some(json!(-1)), true),
        (None, Some(json!("25%")), false),
    ];

    for (i, (strategy_type, max_unavailable, allowed)) in cases.into_iter().enumerate() {
        let mut strategy = json!({"rollingUpdate": {}});
        if let Some(t) = strategy_type {
            strategy["type"] = json!(t);
        }
        if let Some(value) = max_unavailable {
            strategy["rollingUpdate"]["maxUnavailable"] = value;
        }
        let uid = format!("request-{i}");
        let review = json!({
            "apiVersion": "admission.k8s.io/v1",
            "kind": "AdmissionReview",
            "request": {
                "uid": uid,
                "kind": {"group": "anvil.dev", "version": "v1", "kind": "VStatefulSet"},
                "resource": {"group": "anvil.dev", "version": "v1", "resource": "vstatefulsets"},
                "name": "web",
                "namespace": "default",
                "operation": "CREATE",
                "userInfo": {},
                "object": {
                    "apiVersion": "anvil.dev/v1",
                    "kind": "VStatefulSet",
                    "metadata": {"name": "web", "namespace": "default"},
                    "spec": {
                        "serviceName": "web",
                        "selector": {"matchLabels": {"app": "web"}},
                        "template": {
                            "metadata": {"labels": {"app": "web"}},
                            "spec": {"containers": [{"name": "web", "image": "nginx"}]}
                        },
                        "updateStrategy": strategy
                    }
                }
            }
        });
        let reply = warp::test::request()
            .method("POST")
            .path("/validate")
            .json(&review)
            .reply(&route)
            .await;

        assert_eq!(reply.status(), 200, "{strategy}");
        let review: AdmissionReview<KubeDynamicObject> =
            serde_json::from_slice(reply.body()).expect("expected an AdmissionReview");
        assert_eq!(review.types.api_version, "admission.k8s.io/v1");
        assert_eq!(review.types.kind, "AdmissionReview");
        let response = review.response.expect("missing admission response");
        assert_eq!(response.uid, uid);
        assert_eq!(response.allowed, allowed, "{strategy}");
        if !allowed {
            assert_eq!(
                response.result.message, "Invalid VStatefulSet",
                "{strategy}"
            );
        }
    }
}
