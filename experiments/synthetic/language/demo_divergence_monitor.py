"""Paired full-matrix Grassmann SGD with a fresh-batch warning and remedy.

Sixteen starts belong to the analytically invariant divergent ray; sixteen
comparison starts point toward the finite optimum. This is synthetic data,
not a new language-model experiment. The saved original studies are untouched.
"""
from pathlib import Path
import json
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from chart_divergence_monitor import (probe_largest_coordinate,
    confidence_allocation, outward_lower_bound, warning)

OUT = Path(__file__).resolve().parent / "divergence_monitor"
OUT.mkdir(exist_ok=True)
positive = np.array([[2., 0., 2., 0.], [0., 4., 0., 0.],
                     [0., 0., 2., 0.], [0., 0., 0., 1.]])
DATA = np.concatenate([positive, -positive])
C = DATA.T @ DATA / len(DATA)
COUNT, PER_GROUP, STEPS, BATCH = 32, 16, 20000, 8
DIAGNOSTIC_BATCH, FAMILY_ERROR = 512, .01
rng = np.random.default_rng(2026121001)
diagnostic_rng = np.random.default_rng(2026121002)
x = np.zeros((COUNT, 2, 2))
x[:PER_GROUP, 0, 0], x[PER_GROUP:, 0, 0] = -1., 1.
identity2, identity4 = np.eye(2), np.eye(4)
q_remedy = np.zeros((COUNT, 4, 2))
active = np.zeros(COUNT, dtype=bool)
check_counts = np.zeros(COUNT, dtype=int)
alarms = [None] * COUNT
diagnostic_log, histories = [], []
checkpoints = set([0, STEPS] + np.unique(
    np.round(np.geomspace(1, STEPS, 220)).astype(int)).tolist())
max_preservation_error = 0.
max_ray_error = 0.


def orthonormalize(a):
    q, r = np.linalg.qr(a, mode="reduced")
    diagonal = np.diagonal(r, axis1=-2, axis2=-1)
    if np.any(diagonal == 0):
        raise np.linalg.LinAlgError("Rank-deficient retraction candidate")
    return q * np.where(diagonal >= 0, 1., -1.)[..., None, :]


def graph_state(x, covariance):
    a = np.concatenate([np.broadcast_to(identity2, x.shape), x], axis=1)
    invgram = np.linalg.inv(np.swapaxes(a, -1, -2) @ a)
    projector = a @ invgram @ np.swapaxes(a, -1, -2)
    gradient = (-2 * (identity4 - projector) @ covariance @ a @ invgram)[:, 2:]
    return a, projector, gradient


for step in range(STEPS + 1):
    a, p_fixed, _ = graph_state(x, C)
    if step % 10 == 0:
        for stream in np.flatnonzero(~active):
            probe = probe_largest_coordinate(x[stream])
            if probe.pivot_smallest_singular_value > .5:
                continue
            assert (probe.row, probe.column) == (0, 0)
            # Analytic gradients of the eight example losses on the ray.
            z, sign = x[stream, 0, 0], probe.sign
            denominator = (1 + z*z)**2
            values = np.zeros(8)
            values[[0, 4]] = -sign * 8 * (z*z - 1) / denominator
            values[[2, 6]] = sign * 8 * z / denominator
            # This bounds all possible diagnostic draws, not the observed sample.
            bound = 8 * max(abs(z*z - 1), abs(z)) / denominator
            check_counts[stream] += 1
            error = confidence_allocation(FAMILY_ERROR / COUNT, int(check_counts[stream]))
            sampled = values[diagnostic_rng.integers(0, 8, DIAGNOSTIC_BATCH)]
            lower, radius = outward_lower_bound(sampled, bound, error)
            decision = warning(probe, lower)
            item = dict(stream=int(stream), step=step, signed_coordinate=probe.signed_coordinate,
                true_outward_drift=float(values.mean()), confidence_radius=radius,
                allocated_error=error, **decision)
            diagnostic_log.append(item)
            if decision["trigger"]:
                q_remedy[stream] = orthonormalize(a[stream])
                preservation = np.linalg.norm(q_remedy[stream] @ q_remedy[stream].T - p_fixed[stream])
                max_preservation_error = max(max_preservation_error, float(preservation))
                active[stream] = True
                alarms[stream] = item

    if step in checkpoints:
        p_remedy = p_fixed.copy()
        p_remedy[active] = q_remedy[active] @ np.swapaxes(q_remedy[active], -1, -2)
        histories.append(dict(step=step,
            fixed_loss=(np.trace(C) - np.einsum("ij,nji->n", C, p_fixed)).tolist(),
            remedy_loss=(np.trace(C) - np.einsum("ij,nji->n", C, p_remedy)).tolist(),
            fixed_absolute_coordinate=abs(x[:, 0, 0]).tolist(),
            fixed_pivot_sigma=(1 / np.sqrt(1+x[:, 0, 0]**2)).tolist(),
            activated=active.tolist()))
    if step == STEPS:
        break

    # One shared minibatch per stream and update, used by both paired arms.
    indices = rng.integers(0, len(DATA), size=(COUNT, BATCH))
    samples = DATA[indices]
    batch_cov = np.einsum("nbi,nbj->nij", samples, samples) / BATCH
    eta = .1 * (1 + step/1000)**(-.75)
    if active.any():
        q = q_remedy[active]
        p = q @ np.swapaxes(q, -1, -2)
        tangent = -2 * (identity4 - p) @ batch_cov[active] @ q
        q_remedy[active] = orthonormalize(q - eta*tangent)
    gradient = graph_state(x, batch_cov)[2]
    x -= eta * gradient
    max_ray_error = max(max_ray_error, float(np.max(abs(x[:, 0, 1]))),
        float(np.max(abs(x[:, 1, 0]))), float(np.max(abs(x[:, 1, 1]))))

last = histories[-1]
group_summaries = {}
for name, group in [("certified_divergent_starts", range(PER_GROUP)),
                    ("finite_optimum_comparison_starts", range(PER_GROUP, COUNT))]:
    group = list(group)
    flagged = [alarms[i] for i in group if alarms[i] is not None]
    group_summaries[name] = dict(streams=len(group), alarms=len(flagged),
        alarm_step_range=None if not flagged else [min(a["step"] for a in flagged), max(a["step"] for a in flagged)],
        alarm_coordinate_range=None if not flagged else [min(a["signed_coordinate"] for a in flagged), max(a["signed_coordinate"] for a in flagged)],
        fixed_final_loss_median=float(np.median(np.array(last["fixed_loss"])[group])),
        remedy_final_loss_median=float(np.median(np.array(last["remedy_loss"])[group])),
        fixed_final_coordinate_range=[float(np.min(np.array(last["fixed_absolute_coordinate"])[group])),
                                      float(np.max(np.array(last["fixed_absolute_coordinate"])[group]))])

violations = [a for a in diagnostic_log if a["outward_drift_lower_bound"] > a["true_outward_drift"] + 1e-12]
summary = dict(study="Synthetic full Grassmann SGD: divergence warning and compact-frame remedy",
    steps=STEPS, streams=COUNT, batch_size=BATCH, diagnostic_batch_size=DIAGNOSTIC_BATCH,
    family_error_budget=FAMILY_ERROR, training_seed=2026121001, diagnostic_seed=2026121002,
    schedule="0.1*(1+k/1000)^(-0.75)",
    thresholds=dict(pivot_sigma=.5, geometric_gradient_lower_bound=.1),
    groups=group_summaries, diagnostic_checks=len(diagnostic_log),
    realized_confidence_violations=len(violations),
    max_projector_change_at_intervention=max_preservation_error,
    max_invariant_ray_error=max_ray_error,
    interpretation="Confidence concerns outward drift and a geometric-gradient lower bound at checked states. "
      "It is not a probability of eventual divergence. Almost-sure divergence for the negative-start group "
      "follows separately from sample-wise invariance and the proved regional drift condition.",
    histories=histories, alarms=alarms, diagnostic_log=diagnostic_log,
    training_rng_state=rng.bit_generator.state, diagnostic_rng_state=diagnostic_rng.bit_generator.state)
(OUT / "results.json").write_text(json.dumps(summary, indent=2) + "\n")
np.savez(OUT / "data_and_terminal_states.npz", data=DATA, covariance=C,
    fixed_X=x, compact_Q=q_remedy, compact_active=active, diagnostic_check_counts=check_counts)

# Check the invariant family and exact conversion; empirical alarm rates are reported, not assumed.
assert max_ray_error < 1e-12 and max_preservation_error < 1e-12
assert np.all(x[:PER_GROUP, 0, 0] <= -1)

plt.rcParams.update({"font.size":10, "axes.spines.top":False, "axes.spines.right":False})
fig, axes = plt.subplots(1, 2, figsize=(10.6, 3.8), constrained_layout=True)
t = np.array([h["step"] for h in histories]) + 1
for key, label, color in [("fixed_loss", "Continue fixed-chart SGD", "#b64435"),
                          ("remedy_loss", "Warning, then compact-frame SGD", "#16847b")]:
    y = np.array([h[key][:PER_GROUP] for h in histories])
    axes[0].plot(t, np.median(y, axis=1), color=color, label=label)
    axes[0].fill_between(t, *np.percentile(y, [25,75], axis=1), color=color, alpha=.18)
coords = np.array([h["fixed_absolute_coordinate"][:PER_GROUP] for h in histories])
axes[1].plot(t, np.median(coords, axis=1), color="#b64435", label="Fixed-chart coordinate")
axes[1].fill_between(t, *np.percentile(coords,[25,75],axis=1), color="#b64435", alpha=.18)
flagged = [a for a in alarms[:PER_GROUP] if a is not None]
if flagged:
    axes[1].scatter([a["step"]+1 for a in flagged], [a["signed_coordinate"] for a in flagged],
                    s=22, color="#16847b", label="Warning in paired remedy run", zorder=3)
axes[0].axhline(1.25, color="#777777", ls="--", lw=1, label="Fixed-chart limiting loss")
axes[0].axhline((3-np.sqrt(5))/2+.25, color="#999999", ls=":", lw=1)
axes[0].set(ylabel="Mean squared reconstruction error", title="Sixteen paired minibatch streams")
axes[1].set(ylabel="Absolute value of the selected coordinate", title="Warning before large coordinate growth")
for ax in axes:
    ax.set_xscale("log")
    ax.set_xlabel("SGD updates + 1")
    ax.grid(alpha=.18)
    ax.legend(fontsize=8, frameon=False)
fig.savefig(OUT / "warning_and_remedy.png", dpi=160)
fig.savefig(OUT / "warning_and_remedy.pdf")
print(json.dumps({k:v for k,v in summary.items() if k not in (
    "histories", "alarms", "diagnostic_log", "training_rng_state", "diagnostic_rng_state")}, indent=2))
