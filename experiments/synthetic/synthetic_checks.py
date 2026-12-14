"""Reproduce the archived noisy linear and nonlinear synthetic studies.

Original scripts, datasets, and logs are read-only inputs. The only change
to the nonlinear optimizer is the archived sensitivity test's initialization
rule: all chart methods start with the same largest-pivot chart.
"""
from pathlib import Path
import os
import json
import inspect
import importlib.util
import hashlib
import platform
import numpy as np

ROOT = Path(__file__).resolve().parent
os.environ.setdefault('MPLCONFIGDIR', str(ROOT/'tmp'/'matplotlib'))


def load_module(name, relative):
    spec = importlib.util.spec_from_file_location(name, ROOT/relative)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def summarize(a):
    a = np.asarray(a)
    return {'median': float(np.median(a)), 'q25': float(np.quantile(a, .25)),
            'q75': float(np.quantile(a, .75))}


def linear_study():
    module = load_module('archived_projection', 'reproduce.py')
    original = module.evaluate
    last = {}
    def tracked(C, Z, p):
        result = original(C, Z, p)
        last['projector'] = result[3]
        return result
    module.evaluate = tracked
    methods = [('fixed', False, False), ('atlas_flat', False, True),
               ('atlas_intrinsic', True, True)]
    histories = {name: [] for name, _, _ in methods}
    runs = []
    source_match = {}
    for seed in range(64101, 64133):
        rng = np.random.default_rng(seed)
        train, test = module.samples(rng, 1000), module.samples(rng, 1000)
        if seed == 64101:
            for name, array in [('train', train), ('test', test)]:
                archived = np.loadtxt(ROOT/f'projection_{name}.csv', delimiter=',', skiprows=1)
                discrepancy = float(np.max(abs(array-archived)))
                assert discrepancy < 1e-14
                source_match[name+'_max_discrepancy'] = discrepancy
        C, Ct = train.T@train/len(train), test.T@test/len(test)
        eigenvalues, basis = np.linalg.eigh(C)
        optimal = basis[:, -2:]@basis[:, -2:].T
        reference_loss = float(np.sum(eigenvalues[:2]))
        reference_test = float(np.trace(Ct)-np.sum(Ct*optimal))
        row = {'seed': seed, 'pca_train_loss': reference_loss,
               'pca_test_loss': reference_test,
               'pca_initial_pivot_sigma_min': float(np.linalg.svd(basis[:2, -2:], compute_uv=False)[-1]),
               'methods': {}}
        for name, intrinsic, atlas in methods:
            trace, switches = module.fit(C, Ct, np.linalg.inv(module.U0),
                                         module.P0, intrinsic, atlas, steps=300)
            projector = last['projector'].copy()
            histories[name].append(trace)
            row['methods'][name] = {
                'train_loss': float(trace[-1, 0]), 'test_loss': float(trace[-1, 1]),
                'train_gap': float(trace[-1, 0]-reference_loss),
                'max_active_coordinate': float(trace[-1, 2]),
                'projector_distance_to_empirical_optimum': float(np.linalg.norm(projector-optimal)),
                'chart_switches': int(switches)}
        runs.append(row)
    summary = {}
    curves = {}
    for name, _, _ in methods:
        outcomes = [row['methods'][name] for row in runs]
        summary[name] = {field: summarize([r[field] for r in outcomes])
                         for field in ['train_loss', 'test_loss', 'train_gap',
                                       'max_active_coordinate', 'projector_distance_to_empirical_optimum']}
        summary[name]['near_pca_count'] = sum(r['train_gap'] < 1e-6 for r in outcomes)
        summary[name]['runs_with_switches'] = sum(r['chart_switches'] > 0 for r in outcomes)
        A = np.asarray(histories[name])
        gaps = A[:, :, 0]-np.array([r['pca_train_loss'] for r in runs])[:, None]
        coordinates = A[:, :, 2]
        # P_population = diag(0,0,1,1): ||P-P_population||_F^2 = 2 tr(P_top).
        distances = np.sqrt(np.maximum(0, 2*A[:, :, 3]))
        curves[name] = {}
        for field, values in [('training_gap', gaps), ('coordinate_magnitude', coordinates),
                              ('projector_distance_to_population_plane', distances)]:
            curves[name][field] = {'median': np.median(values, axis=0).tolist(),
                                  'q25': np.quantile(values, .25, axis=0).tolist(),
                                  'q75': np.quantile(values, .75, axis=0).tolist()}
    summary['pca'] = {field: summarize([row['pca_'+field] for row in runs])
                      for field in ['train_loss', 'test_loss']}
    # Check against the five-decimal values displayed in the archived manuscript.
    archived = {'fixed': [.06077, .06184], 'atlas_flat': [.01993, .02030],
                'atlas_intrinsic': [.01993, .02030], 'pca': [.01993, .02030]}
    for name, expected in archived.items():
        for field, value in zip(['train_loss', 'test_loss'], expected):
            assert abs(summary[name][field]['median']-value) < .5e-5
    return {'design': '32 independent train/test datasets, 1000 samples each; seeds 64101--64132',
            'iterations': 300, 'step_cap': .75, 'armijo_coefficient': 1e-4,
            'step_shrinkage': .5, 'initial_reciprocal_matrix': module.U0.tolist(),
            'saved_dataset_check': source_match, 'summary': summary,
            'runs': runs, 'curves': curves}


def nonlinear_study():
    module = load_module('archived_two_vertex', 'two_vertex/two_vertex.py')
    source = inspect.getsource(module.fit)
    old = "(best(v,c) if method=='best-fixed'"
    new = "(best(v,c) if method in ('best-fixed','atlas','metric-atlas')"
    assert source.count(old) == 1
    namespace = dict(module.__dict__)
    exec(compile(source.replace(old, new), 'archived_common_initial_chart', 'exec'), namespace)
    common_chart_fit = namespace['fit']
    methods = ['best-fixed', 'atlas', 'metric-atlas', 'sphere']
    runs = []
    for seed in range(712, 736):
        train, target, test, clean_target, _, _ = module.case(seed, 'random')
        rng = np.random.default_rng(seed+1800)
        v = rng.normal(size=2); v /= np.linalg.norm(v)
        c = rng.normal(size=3)
        row = {'seed': seed, 'methods': {}}
        for method in methods:
            fit = common_chart_fit if method in ['atlas', 'metric-atlas'] else module.fit
            vp, cp, switches, drift = fit(train, target, v.copy(), c.copy(), method, 1.5, 160)
            errors = module.pred(test, vp, cp)-clean_target
            row['methods'][method] = {
                'test_rmse_per_coordinate': float(np.sqrt(np.mean(errors**2))),
                'chart_switches': int(switches), 'max_prediction_change_at_switch': float(drift)}
        runs.append(row)
        if (seed-711) % 6 == 0:
            print(f'Nonlinear synthetic cases completed: {seed-711}/24', flush=True)
    summary = {}
    expected = {'best-fixed': .008039765340361904, 'atlas': .0010543811379304696,
                'metric-atlas': .0010544044303196854, 'sphere': .0010544282852302247}
    for method in methods:
        values = [r['methods'][method]['test_rmse_per_coordinate'] for r in runs]
        summary[method] = summarize(values)
        summary[method]['rmse_below_005_count'] = sum(x < .005 for x in values)
        summary[method]['runs_with_switches'] = sum(r['methods'][method]['chart_switches'] > 0 for r in runs)
        summary[method]['max_prediction_change_at_switch'] = max(r['methods'][method]['max_prediction_change_at_switch'] for r in runs)
        assert abs(summary[method]['median']-expected[method]) < 1e-6
    return {'design': '24 randomized teachers and independent starting frames; seeds 712--735',
            'train_samples': 256, 'test_samples': 512, 'output_noise_sd': .02,
            'step_cap': 1.5, 'max_updates': 160, 'max_trial_loss_evaluations': 480,
            'summary': summary, 'runs': runs}


def plot(result):
    import matplotlib
    matplotlib.use('Agg')
    import matplotlib.pyplot as plt
    plt.rcParams.update({'font.size': 9, 'axes.spines.top': False,
                         'axes.spines.right': False, 'pdf.fonttype': 42})
    fig, axes = plt.subplots(1, 2, figsize=(8.2, 2.85))
    k = np.arange(301)
    labels = [('fixed', 'Fixed chart, Euclidean', '#BD593F'),
              ('atlas_flat', 'Chart switching, Euclidean', '#405FAD'),
              ('atlas_intrinsic', 'Chart switching, Grassmann', '#187A78')]
    for method, label, color in labels:
        for ax, field in zip(axes, ['training_gap', 'coordinate_magnitude']):
            values = result['linear']['curves'][method][field]
            ax.plot(k, np.maximum(values['median'], 1e-15), color=color, lw=1.8, label=label)
            ax.fill_between(k, np.maximum(values['q25'], 1e-15), np.maximum(values['q75'], 1e-15),
                            color=color, alpha=.13, linewidth=0)
    axes[0].set(yscale='log', ylabel='Training loss above empirical PCA', title='(a) Optimization on noisy synthetic data')
    axes[1].set(yscale='log', ylabel='Largest active chart entry', title='(b) Coordinate growth and chart switching')
    axes[0].axhline(1e-6, color='#777777', ls=':', lw=1)
    axes[0].legend(frameon=False, fontsize=7.3)
    for ax in axes:
        ax.set_xlabel('Iteration'); ax.grid(alpha=.14)
    fig.tight_layout(w_pad=2)
    for ext in ['pdf', 'png']:
        fig.savefig(ROOT/'paper_figures'/f'synthetic_projection.{ext}', dpi=180, bbox_inches='tight')
    plt.close(fig)


if __name__ == '__main__':
    linear = linear_study()
    print('Linear synthetic study completed and archived summaries reproduced.', flush=True)
    nonlinear = nonlinear_study()
    sources = ['reproduce.py', 'results.txt', 'projection_train.csv', 'projection_test.csv',
               'two_vertex/two_vertex.py', 'two_vertex/sensitivity.py', 'two_vertex/sensitivity.log']
    result = {'versions': {'python': platform.python_version(), 'numpy': np.__version__},
              'source_sha256': {p: hashlib.sha256((ROOT/p).read_bytes()).hexdigest() for p in sources},
              'linear': linear, 'nonlinear': nonlinear}
    (ROOT/'synthetic_results.json').write_text(json.dumps(result, indent=2)+'\n')
    plot(result)
    print(json.dumps({'linear': linear['summary'], 'nonlinear': nonlinear['summary']}, indent=2))
