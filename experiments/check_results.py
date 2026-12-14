"""Compare the typeset tables with the original local result records (no model training)."""
from pathlib import Path
import json,hashlib,csv,re
S=Path(__file__).resolve().parent
out=S/'evidence'
root=out/'records' if (out/'records').is_dir() else S.parent
out.mkdir(exist_ok=True)
sources={}
def read(n):
    data=(root/n).read_bytes()
    sources[n]=hashlib.sha256(data).hexdigest()
    return json.loads(data.decode('utf-8-sig'))
rows=[]
def show(t,group,name,v,precision):
    row=t[group]
    rounded=[f'{k:.{r}f}' if r else str(k) for k,r in zip(v,precision)]
    numbers=re.findall(r'(?<!\d)(-?\d*\.\d+|\d+(?:/\d+)?)',row.split('&',1)[1])
    expected=[k.replace('0.','.',1) if k.startswith('0.') or k.startswith('-0.') else k for k in rounded]
    assert len(numbers)==len(rounded) and all(x in (y,z) for x,y,z in zip(numbers,rounded,expected)),(name,numbers,rounded)
    rows.append([name,*v])
def raw(n):
    return (S/'sections'/(n+'.tex')).read_text(encoding='utf8')
def table(n,k):
    block=raw(n).split(r'\begin{tabular}')[k].split(r'\end{tabular}')[0].split(r'\midrule',1)[1]
    return [row for row in block.splitlines() if '&' in row]
t=table('featured',1)
data=read('output/pdf/boolq_reconstruction_paper_inputs.json')
for j,(n,a,b,c,d,w) in enumerate(data['primary']):
    show(t,j,f'BoolQ dimension {n}',[a,b,c,d,f'{w}/16'],[6,6,6,3,0])
for j,(n,i,a,b,c,d) in enumerate(data['branches']):
    show(t,j+4,f'BoolQ dimension {n} start {i}',[a,b,c,d],[6,6,6,2])
    if i==16:
        assert round(100*(1-b/a),2)==round(100*(1-c/a),2)==14.06
assert data['first_nonnegative_ratio']==dict(fixed=None,atlas_flat=21,atlas_intrinsic=10,sphere=10)
four=read('language/feature_reconstruction/n4/analysis.json')
gains=four['per_seed_relative_reduction_percent']
assert len(gains)==16 and all(abs(x)<.06 for x in gains[:14])
assert [round(x,2) for x in gains[14:]]==[3.07,14.68]
assert round(four['median_paired_relative_reduction_percent'],3)==-.001
ratio=read('language/feature_reconstruction/n4/checkpoint_ratio_replay.json')['b2_over_b1']
for name,end in [('fixed',-.10828),('atlas_flat',.54506),('atlas_intrinsic',.67180),('sphere',.67180)]:
    assert round(ratio[name][0],5)==-.10844 and round(ratio[name][200],5)==end
    assert next((i for i,v in enumerate(ratio[name]) if v>=0),None)==data['first_nonnegative_ratio'][name]
t=table('featured',2)
g=read('language/reconstruction_gr64/summary.json')
s=read('language/reconstruction_gr64/same_rate/summary.json')
bases=['shakespeare','wikitext2']
for i,m in enumerate(['fixed_sgd','fixed_adam','switching_sgd','same_rate','intrinsic_charts','pca']):
    row=[]
    for orient in ('paired','native'):
        for b in bases:
            stats=g[b][orient]
            assert abs(stats['lifted_frames']['test']-stats['intrinsic_charts']['test'])<1e-10
            row.append(s[b][orient]['switching'] if m=='same_rate' else stats['fixed_sgd']['test_PCA'] if m=='pca' else stats[m]['test'])
    show(t,i,'Gr(64,128) '+m,row,[6]*4)
g=read('language/reconstruction_gr64/certificates.json')
assert len(g['paired'])==96 and all(x['critical_lower']>.231901 and x['loss_upper']<.064533 for x in g['paired'])
assert len(g['native'])==24 and max(x['inverse_error_upper'] for x in g['native'])<.01
t=table('experiments',1)
lang=read('language/larger_replication/summary.json')
for i,m in enumerate(['fixed_sgd','fixed_adam','switching_sgd','intrinsic_charts']):
    row=[]
    for b in bases:
        v=next(v for v in lang['rows'] if v['method']==m and v['dataset']==b)
        row+= [v[k] for k in ('mean_test_nll','geometric_mean_test_perplexity','mean_test_accuracy_percent')]
    show(t,i,'Next byte '+m,row,[5,4,3]*2)
cc=lang['theorem']['cases']
assert len(cc)==18 and [sum(x['verified'] for x in cc if x['dataset']==b) for b in bases]==[8,9]
assert all(x['observed_trajectory']['exclusion_from_this_region_verified'] for x in cc if x['verified'])
assert len({(x['dataset'],x['base_seed']) for x in cc if x['verified']})==6
certs=read('language/larger_replication/theorem_checks.json')['cases']
assert len(certs)==18
thresholds=[x['certificate']['cot_delta_interval'][0] for x in certs if x['certificate']['verified']]
assert len(thresholds)==17 and min(thresholds)>2.19e16
for corpus,expected in zip(bases,[[.02435,.06908,.07663],[.02579,.02654,.02329]]):
    stats=next(x for x in lang['rows'] if x['dataset']==corpus and x['method']=='lifted_spheres')
    assert [round(-x['test_nll_difference'],5) for x in stats['base_results']]==expected
assert round(max(x['observed_trajectory']['observed_all_update_maximum_absolute_coordinate'] for x in cc if x['verified']),2)==12.51
assert sum(x['paired_nll_wins'] for x in lang['rows'] if x['method']=='lifted_spheres')==48
assert sum(x['paired_nll_wins'] for x in lang['rows'] if x['method']=='switching_sgd')==47
t=table('experiments',2)
proj=read('additional_projection_learning_results.json')['datasets']
long=read('long_quiver_learning_results.json')['datasets']
scan=read('additional_data_results.json')['datasets']
air=read('air_quality_results.json')['pairs']
scan['air_quality']=dict(eligible_pairs=sum(v['eligible'] for v in air),candidate_pairs=len(air))
for i,b in enumerate(['wine','breast_cancer','diabetes','air_quality']):
    q=scan[b]
    v=proj[b]['final']
    u=long[b]['summary']
    counts=f"{q['eligible_pairs']}/{q['candidate_pairs']}"
    assert u['sphere']['stationary_runs']==u['atlas_flat']['stationary_runs']==u['atlas_intrinsic']['stationary_runs']==16
    assert abs(u['sphere']['test_mse']['median']-u['atlas_intrinsic']['test_mse']['median'])<1e-8
    assert round(u['atlas_flat']['test_mse']['median'],6)==round(u['sphere']['test_mse']['median'],6)
    show(t,i,b,[counts,v['fixed']['training_loss'],v['sphere']['training_loss'],f"{u['fixed']['stationary_runs']}/16",'16/16',u['fixed']['test_mse']['median'],u['sphere']['test_mse']['median']],[0,6,6,0,0,6,6])
checks=read('output/pdf/divergence_diagnostic_paper_inputs.json')
assert checks['diagnostic_checks']==477
v=checks['groups']['certified_divergent_starts']
assert v['alarms']==16 and v['alarm_step_range']==[20,20]
control=checks['groups']['finite_optimum_comparison_starts']
assert control['streams']==v['streams']==16 and control['alarms']==0
assert all(f"{v[k]:.6f}" in raw('warnings') for k in ('fixed_final_loss_median','remedy_final_loss_median'))
assert len(rows)==23
with (out/'table_values.csv').open('w',newline='',encoding='utf8') as f:
    w=csv.writer(f)
    w.writerow(['Table','Row','Value 1','Value 2','Value 3','Value 4','Value 5','Value 6','Value 7'])
    for j,(name,*values) in enumerate(rows):
        w.writerow([1+(j>=9)+(j>=15)+(j>=19),name,*values,*['']*(7-len(values))])
(out/'results_check.json').write_text(json.dumps(dict(verified_table_rows=len(rows),tables=4,verified_pairs=96,verified_neuron_charts=24,verified_prediction_regions=17,recorded_entries_into_verified_regions=0,inputs_sha256=sources),indent=2)+'\n',encoding='utf8')
print('All four result tables match the saved records. Verified 23 rows.')
