"""Bounded, finite-data SGD experiment for chart divergence and compact training.

Run: python compact_sgd.py
Outputs: compact_sgd_results.json and paper_figures/compact_sgd.{pdf,png}.
The chart and sphere methods implement exactly the same intrinsic retraction.
The fixed-chart method instead uses the Euclidean metric in z.
"""
from pathlib import Path
import json
import os
import numpy as np

ROOT = Path(__file__).resolve().parent
os.environ.setdefault('MPLCONFIGDIR', str(ROOT/'tmp'/'matplotlib'))
COLORS = {'fixed': '#BD593F', 'sphere': '#187A78', 'atlas': '#405FAD'}


def run(steps=30000, runs=32):
    # Independent streams; each stream is shared by the three paired methods.
    seeds = np.arange(73200, 73200 + runs)
    streams = np.stack([np.random.default_rng(int(s)).integers(0, 4, steps)
                        for s in seeds], axis=1)
    samples = np.array([[1., 2.], [-1., -2.], [1., 3.], [-1., -3.]])
    C = samples.T @ samples / 4
    eigenvalues, eigvec = np.linalg.eigh(C)
    optimal_projector = np.outer(eigvec[:, -1], eigvec[:, -1])
    z = np.full(runs, -.8)
    sphere = np.tile(np.array([1., -.8]) / np.sqrt(1.64), (runs, 1))
    chart = np.full(runs, -.8)
    pivot = np.zeros(runs, dtype=int)
    switches = np.zeros(runs, dtype=int)
    max_discrepancy = 0.
    max_chart = .8
    checkpoints = np.unique(np.r_[0, np.geomspace(1, steps, 240).astype(int)])
    histories = {'steps': [], 'fixed_loss': [], 'sphere_loss': [],
                 'fixed_magnitude': [], 'sphere_distance': []}

    def record(k):
        vf = np.stack([np.ones(runs), z], axis=1)
        vf /= np.linalg.norm(vf, axis=1)[:, None]
        loss_fixed = np.trace(C) - np.einsum('bi,ij,bj->b', vf, C, vf)
        loss_sphere = np.trace(C) - np.einsum('bi,ij,bj->b', sphere, C, sphere)
        projectors = sphere[:, :, None] * sphere[:, None, :]
        distance = np.linalg.norm(projectors - optimal_projector, axis=(1, 2))
        for key, val in [('steps', k), ('fixed_loss', loss_fixed),
                         ('sphere_loss', loss_sphere), ('fixed_magnitude', abs(z)),
                         ('sphere_distance', distance)]:
            histories[key].append(np.asarray(val).tolist())

    record(0)
    for k in range(steps):
        eta = .05 / (1 + k / 100.) ** .75
        x = samples[streams[k]]
        gradient = -2 * (x[:, 0] + z*x[:, 1]) * (x[:, 1] - z*x[:, 0]) / (1 + z*z)**2
        assert np.all(gradient > 0), 'The samplewise divergence invariant failed.'
        z -= eta * gradient
        projection = np.sum(sphere*x, axis=1)
        tangent = -2 * projection[:, None] * (x - projection[:, None]*sphere)
        sphere -= eta*tangent
        sphere /= np.linalg.norm(sphere, axis=1)[:, None]

        # Intrinsic sphere retraction in ratio coordinates; no Euler step in z.
        xp = x[np.arange(runs), pivot]
        xo = x[np.arange(runs), 1-pivot]
        s = xp + chart*xo
        norm2 = 1 + chart*chart
        wp = 1 + 2*eta*(s*xp - s*s/norm2)
        wo = chart + 2*eta*(s*xo - s*s*chart/norm2)
        swap = abs(wo) > abs(wp)
        updated = np.empty(runs)
        updated[swap] = wp[swap]/wo[swap]
        updated[~swap] = wo[~swap]/wp[~swap]
        chart = updated
        pivot = np.where(swap, 1-pivot, pivot)
        switches += swap
        vc = np.ones((runs, 2))
        vc[np.arange(runs), 1-pivot] = chart
        vc /= np.linalg.norm(vc, axis=1)[:, None]
        pc = vc[:, :, None]*vc[:, None, :]
        ps = sphere[:, :, None]*sphere[:, None, :]
        max_discrepancy = max(max_discrepancy, float(np.max(abs(pc-ps))))
        max_chart = max(max_chart, float(np.max(abs(chart))))
        if k+1 in checkpoints:
            record(k+1)
    assert max_discrepancy < 1e-12
    assert max_chart <= 1 + 1e-14
    assert np.max(abs(np.linalg.norm(sphere, axis=1)-1)) < 1e-14
    result = dict(steps=steps, runs=runs, seeds=seeds.tolist(), samples=samples.tolist(),
                  covariance=C.tolist(), optimal_loss=float(eigenvalues[0]),
                  fixed_boundary_loss=1., initial_coordinate=-.8,
                  schedule='eta_k = 0.05 (1 + k/100)^(-3/4), k=0,...,K-1',
                  max_atlas_sphere_projector_error=max_discrepancy,
                  max_active_atlas_coordinate=max_chart, switches=switches.tolist(),
                  history=histories)
    for label, key in [('fixed_final_loss', 'fixed_loss'),
                       ('sphere_final_loss', 'sphere_loss'),
                       ('fixed_final_magnitude', 'fixed_magnitude'),
                       ('sphere_final_projector_distance', 'sphere_distance')]:
        values = np.asarray(histories[key][-1])
        result[label] = dict(median=float(np.median(values)),
                             q25=float(np.quantile(values, .25)),
                             q75=float(np.quantile(values, .75)),
                             values=values.tolist())
    return result


def plot(result):
    import matplotlib
    matplotlib.use('Agg')
    import matplotlib.pyplot as plt
    plt.rcParams.update({'font.size': 9, 'axes.spines.top': False,
                         'axes.spines.right': False, 'pdf.fonttype': 42,
                         'font.family': 'DejaVu Sans'})
    fig, axes = plt.subplots(1, 3, figsize=(10.2, 2.85))
    h = result['history']; k = np.asarray(h['steps'])
    def band(ax, key, color, label, subtract=0):
        v = np.asarray(h[key]) - subtract
        ax.plot(k+1, np.median(v, axis=1), color=color, lw=1.9, label=label)
        ax.fill_between(k+1, np.quantile(v,.25,axis=1), np.quantile(v,.75,axis=1),
                        color=color, alpha=.18, linewidth=0)
    band(axes[0], 'fixed_loss', COLORS['fixed'], 'Fixed Euclidean chart', result['optimal_loss'])
    band(axes[0], 'sphere_loss', COLORS['sphere'], 'Sphere / intrinsic atlas', result['optimal_loss'])
    axes[0].axhline(1-result['optimal_loss'], color=COLORS['fixed'], ls=':', lw=1)
    axes[0].set(xscale='log', yscale='log', ylabel='Excess full-data loss',
                title='(a) Excess expected loss')
    axes[0].legend(frameon=False, fontsize=7.5, loc='lower left')
    band(axes[1], 'fixed_magnitude', COLORS['fixed'], r'Fixed-chart $|z_k|$')
    axes[1].axhline(1, color=COLORS['sphere'], ls='--', lw=1.4, label='Atlas coordinate bound')
    axes[1].set(xscale='log', ylabel='Coordinate magnitude', title='(b) Divergence in a fixed chart')
    axes[1].legend(frameon=False, fontsize=7.5)
    band(axes[2], 'sphere_distance', COLORS['sphere'], 'Distance to principal line')
    axes[2].set(xscale='log', yscale='log', ylabel=r'$\|P_k-P_*\|_F$',
                title='(c) Projector convergence')
    for ax in axes:
        ax.set_xlabel('Update + 1')
        ax.grid(alpha=.14, which='major')
    fig.tight_layout(w_pad=1.8)
    (ROOT/'paper_figures').mkdir(exist_ok=True)
    for ext in ['pdf','png']:
        fig.savefig(ROOT/'paper_figures'/f'compact_sgd.{ext}', dpi=190, bbox_inches='tight')
    plt.close(fig)


if __name__ == '__main__':
    result = run()
    (ROOT/'compact_sgd_results.json').write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps({k:v for k,v in result.items() if k!='history' and not isinstance(v, list)}, indent=2))
    plot(result)
