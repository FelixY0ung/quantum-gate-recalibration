"""Verify benchmark observations, then rebuild the four-method comparison and scenario scan."""
import argparse
import csv
import json
import os
import sys
from collections import Counter, defaultdict
from pathlib import Path

for key in ('OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS', 'OMP_NUM_THREADS'):
    os.environ[key] = '1'
import numpy as np
from scipy.linalg import block_diag
from allocation import allocate
from records import DATA, benchmark_decisions, canonical_groups

sys.path.insert(0, str(DATA.parent / 'simulation'))
from target_fallback import channel_check, fallback_candidate, nominal_coefficients
from waveform_plant import probe

# Acquisition identifiers mapped to the manuscript display order.
LABELS = {'Proposed': 'Our method', 'ORBIT_style': 'ORBIT adaptation',
          'SVD_style': 'SVD adaptation', 'GSC_style': 'GSC adaptation'}


def audit_resources(method, row, geom, design):
    ledger = row['resources']
    counts = Counter()
    costs = Counter()
    for rec in row['records']:
        index = rec['index']
        shots = 10000 * rec['batches']
        assert min(rec['histogram']) >= 0 and len(rec['histogram']) == 8 and sum(rec['histogram']) == shots
        assert rec['library_id'] == geom['library_id'][index]
        counts[str(index)] += shots
        for key, field in [('supplemental_calls','depth'),('prep_load','prep'),('analysis_load','analysis')]:
            costs[key] += int(geom[field][index]) * shots
    assert counts == ledger['per_setting_shots'] and len(counts) == ledger['settings']
    assert sum(counts.values()) == ledger['supplemental_shots'] == row['shots'] - 16384
    assert costs['supplemental_calls'] == row['calls'] - 61440
    assert all(costs[k] == ledger[k] for k in costs)
    assert sum(counts.values()) <= 720000 and max(counts.values()) <= 240000 and len(counts) <= 8
    assert costs['supplemental_calls'] <= 1440000 and costs['prep_load'] <= 1440000 and costs['analysis_load'] <= 720000
    if method == 'Proposed':
        assert ledger['pulse_queries'] == 1 and len(row['records']) == 2
        assert all(design[int(i)] * 10000 == n for i, n in counts.items())
        assert all(geom['depth'][int(i)] == 4 for i in counts)
        return (1, len(counts), 4, ' and '.join(str(n) for n in sorted(counts.values())), 0, 0)
    fields = row['details']
    settings = len(counts)
    assert settings == 4
    if method == 'GSC_style':
        per_query = (60000, 30000)
        depth = 4
        assert fields['iterations'] == len(per_query)
        replay_gsc(row, geom)
    else:
        per_query = (10000,) * 17
        depth = 2
        assert fields['search_pairs'] == 6 and fields['holdout_candidates'] == 3
        replay_finalists(row, geom)
    queries = len(per_query)
    assert ledger['pulse_queries'] == queries and len(row['records']) == queries * settings
    assert all(geom['depth'][int(i)] == depth for i in counts)
    for j, shots_per in enumerate(per_query):
        block = row['records'][j * settings:(j + 1) * settings]
        assert [rec['index'] for rec in block] == fields['templates']
        assert all(rec['batches'] * 10000 == shots_per for rec in block)
    schedule = '60000 then 30000' if method == 'GSC_style' else '10000'
    return (queries, settings, depth, schedule, fields.get('search_pairs', 0),
            fields.get('holdout_candidates', 0))


def replay_gsc(row, geom):
    """Reconstruct the two ridge updates from the observed parity vectors."""
    indices = row['details']['templates']
    response = geom['response'][indices, :, :6].reshape(-1, 6)
    design = np.vstack((response, np.sqrt(0.1) * np.eye(6)))
    correction = np.zeros(7)
    for j, reference in enumerate(row['details']['updates']):
        records = row['records'][4*j:4*j+4]
        for rec in records:
            np.testing.assert_allclose(rec['correction'], correction, rtol=0, atol=2e-12)
        observed = [geom['parity'] @ np.asarray(r['histogram']) / sum(r['histogram'])
                    for r in records]
        residual = (observed - geom['means'][indices]).ravel()
        update = np.linalg.lstsq(design, np.r_[residual, np.zeros(6)], rcond=None)[0]
        correction[:6] += 0.7 * update
        correction[:6] *= min(1.0, 0.04 / max(np.linalg.norm(correction[:6]), 1e-30))
        np.testing.assert_allclose(correction, reference, rtol=0, atol=2e-12)
    np.testing.assert_allclose(correction, row['correction'], rtol=0, atol=2e-12)


def replay_finalists(row, geom):
    """Apply independent holdout selection to the three queried finalists."""
    indices = row['details']['templates']
    events = []
    for i in indices:
        psi = geom['states'][geom['state'][i]]
        vectors = geom['vectors'][geom['analysis_index'][i]]
        events.append(int(np.argmax(abs(vectors.conj() @ psi)**2)))
    finalists = row['records'][-12:]
    errors = []
    for j in range(0, 12, 4):
        block = finalists[j:j+4]
        errors.append(np.mean([1 - r['histogram'][event] / sum(r['histogram'])
                               for r, event in zip(block, events)]))
    winner = int(np.argmin(errors))
    np.testing.assert_allclose(row['correction'], finalists[4*winner]['correction'], rtol=0, atol=2e-12)
    assert row['deployed'] == bool(winner)


def replay_decision(group, geom):
    """Reconstruct the posterior and candidate decisions using measured counts and archived target bounds."""
    row = group['rows']['Proposed']
    observations = []
    for counts in group['phase_counts']:
        values = 2 * np.asarray(counts).reshape(4, 2, 2) / 512 - 1
        observations.append(probe(values[:, :, 0] + 1j * values[:, :, 1]))
    phase = observations[0] - observations[1]
    np.testing.assert_allclose(phase, group['phase_observation'], rtol=0, atol=1e-12)
    matrices = [geom['A']]
    covariances = [geom['Rphase']]
    values = [phase]
    for rec in row['records']:
        i = rec['index']
        n = sum(rec['histogram'])
        h = geom['response'][i]
        matrices.append(h)
        covariances.append(geom['covariance'][i] / n)
        values.append(geom['parity'] @ np.asarray(rec['histogram']) / n - geom['means'][i]
                      + h @ np.asarray(rec['correction']))
    h = np.vstack(matrices)
    prior = geom['prior']
    gain = np.linalg.solve(h @ prior @ h.T + block_diag(*covariances), h @ prior).T
    mean = gain @ np.concatenate(values)
    covariance = prior - gain @ h @ prior
    first = row['details']
    np.testing.assert_allclose(mean, first['mean'], rtol=0, atol=1e-10)
    np.testing.assert_allclose(covariance, first['covariance'], rtol=0, atol=1e-10)
    candidate = mean.copy()
    candidate[:6] *= min(1., .04 / max(np.linalg.norm(mean[:6]), 1e-30))
    candidate[6] = np.clip(mean[6], -.05, .05)
    np.testing.assert_allclose(candidate, first['candidate'], rtol=0, atol=1e-10)
    weight = nominal_coefficients()[2]
    _, upper, channel_pass = channel_check(mean, covariance, candidate, weight)
    np.testing.assert_allclose(upper, first['quadratic_upper'], rtol=0, atol=1e-12)
    first_pass = channel_pass and first['target_upper'] < 0.
    assert first_pass == row['policies']['dual_guard']['deploy']
    if first_pass:
        selected = 'first'
        assert 'fallback' not in row and row['after'] == row['policies']['dual_guard']['loss']
    else:
        second = row['fallback']
        # Verify the optimizer using its original inputs, checked above against the raw counts.
        candidate = fallback_candidate(np.array(first['mean']), np.array(first['covariance']))
        np.testing.assert_allclose(candidate, second['candidate'], rtol=0, atol=1e-7)
        candidate = np.asarray(second['candidate'])
        change, upper, channel_pass = channel_check(mean, covariance, candidate, weight)
        np.testing.assert_allclose([change, upper], [second['channel_mean'], second['channel_upper']],
                                   rtol=0, atol=1e-12)
        assert channel_pass == second['pass_channel']
        assert (second['target_upper'] is not None) == channel_pass
        second_pass = channel_pass and second['target_upper'] < 0.
        assert second_pass == second['pass_both']
        selected = 'second' if second_pass else 'hold'
    assert selected == row['selected_candidate'] and row['deployed'] == (selected != 'hold')
    if selected == 'hold':
        candidate = np.zeros(7)
        assert row['before'] == row['after']
    np.testing.assert_allclose(candidate, row['correction'], rtol=0, atol=1e-10)
    return selected


def write_csv(path, rows):
    with path.open('w', newline='', encoding='utf8') as stream:
        writer = csv.DictWriter(stream, fieldnames=rows[0].keys())
        writer.writeheader()
        writer.writerows(rows)


def run(out):
    import results
    from channel_candidate import joint_candidate
    decisions = benchmark_decisions()
    outcomes = {(int(r['seed']),r['boundary'],r['method']):r for r in results.read_scores("benchmark_tasks.csv.gz")}
    with np.load(DATA.parent / 'model' / 'geometry.npz') as library:
        geom = {k: library[k] for k in ('library_id', 'depth', 'prep', 'analysis', 'A', 'prior', 'Rphase',
                                      'means', 'response', 'covariance', 'parity', 'states', 'state',
                                      'vectors', 'analysis_index')}
        design = allocate({k: library[k] for k in ('depth', 'prep', 'analysis', 'fisher', 'W', 'F0')})
        np.testing.assert_array_equal(design, library['C_batches'])
        assert sorted(design[design > 0]) == [14, 22]
    # Section III.C, six physical coordinates and one boundary coordinate.
    with np.load(DATA.parent / 'model' / 'public_model.npz') as model:
        gate = model['open_gate_factor']
    joint = np.vstack([geom['A'], *geom['response'][design > 0]])
    for label, response, expected in [('original', geom['A'], (2, 5)), ('joint', joint, (7, 0))]:
        rank = int(np.linalg.matrix_rank(response))
        hidden = int(np.linalg.matrix_rank(np.vstack([response, gate]))) - rank
        assert (rank, hidden) == expected
        print(f'{label} diagnostics: rank {rank}, unresolved gate-response rank {hidden}')
    names = dict(zip(LABELS, ('Original','ORBIT','SVD','GSC')))
    branches, protocols, projected = Counter(), defaultdict(set), defaultdict(list)
    checked = 0
    for group in canonical_groups():
        key = group['seed'], group['scene']
        stage = replay_decision(group, geom)
        provisional = group['rows']['Proposed']
        data = provisional['details']
        current = decisions[key]
        fallback_stage = 'fallback' if stage == 'second' else stage
        expected_stage = outcomes[(*key,'Original')]['stage']
        assert expected_stage == fallback_stage
        incumbent_upper = (data['target_upper'] if stage == 'first' else
                           provisional['fallback']['target_upper'] if stage == 'second' else 0.)
        np.testing.assert_allclose(incumbent_upper,current['provisional_upper'],rtol=0,atol=2e-11)
        mean, cov = np.array(data['mean']),np.array(data['covariance'])
        trial,_ = joint_candidate(mean,cov)
        np.testing.assert_allclose(trial,current['candidate'],rtol=0,atol=2e-8)
        guard = current['guard']
        if guard is None:
            assert not np.any(trial[:6])
            use = False
        else:
            change,upper,passed = channel_check(mean,cov,np.asarray(current['candidate']),nominal_coefficients()[2])
            np.testing.assert_allclose([change,upper],[guard['channel_mean'],guard['channel_upper']],atol=2e-12,rtol=0)
            assert passed == guard['pass_channel']
            assert guard['pass_both'] == (passed and guard['target_upper'] < 0.)
            use = guard['pass_both'] and guard['target_upper'] < incumbent_upper - 1e-12
        chosen = 'joint_candidate' if use else fallback_stage
        assert current['stage'] == outcomes[(*key,'Constrained')]['stage'] == chosen
        np.testing.assert_allclose(current['correction'],current['candidate'] if use else provisional['correction'],
                                   atol=2e-8,rtol=0)
        assert abs(current['gain'] - float(outcomes[(*key,'Constrained')]['gain'])) < 2e-16
        branches[chosen] += 1
        for method in LABELS:
            record = group['rows'][method]
            protocols[method].add(audit_resources(method, record, geom, design))
            ref = outcomes[(*key,names[method])]
            np.testing.assert_allclose([record['before'],record['after'],record['gain']],
                                       [float(ref[k]) for k in ('before','after','gain')],atol=2e-14,rtol=0)
            assert tuple(record['resources'][k] for k in ('settings','supplemental_shots','supplemental_calls')) == (
                results.COST[names[method]])
            checked += len(record['records'])
        raw = provisional['policies']['raw']['loss']
        for name, policy in provisional['policies'].items():
            projected[name].append((provisional['before'],raw,policy['loss'],policy['deploy']))
    assert checked == 58400 and branches['joint_candidate'] == 346 and sum(branches.values())==400
    out.mkdir(parents=True,exist_ok=True)
    screening=[]
    for name, values in projected.items():
        before, raw, after, deployed=np.asarray(values).T
        screening.append(dict(rule=name,deployed=int(deployed.sum()),increases=int((after>before).sum()),
                              harmful_projections_blocked=int(((deployed==0)&(raw>before)).sum()),
                              beneficial_projections_blocked=int(((deployed==0)&(raw<before)).sum())))
    write_csv(out/'screening.csv',screening)
    totals=results.run(out)
    reference_summary = json.loads((DATA/'archived_summary.json').read_bytes())
    validation = json.loads((out/'mechanism.json').read_bytes())
    for key in ('scenarios_led_by_our_method', 'tasks_beating_all_adaptations', 'validation_tasks'):
        assert validation[key] == reference_summary['validation'][key]
    archived = reference_summary['benchmark']
    for row in totals:
        reference = archived[row['method']]
        np.testing.assert_allclose(row['mean_gain_1e6'],reference['gain_times_1e6'],atol=1e-9,rtol=0)
        assert (row['negative'],row['hold']) == (reference['loss_increases'],reference['holds'])
    names['Proposed']='Constrained'
    schedule=[]
    for method in LABELS:
        name=names[method]
        row=next(item for item in totals if item['method']==name)
        assert len(protocols[method])==1
        schedule.append(dict(method=LABELS[method],mean_gain_1e6=row['mean_gain_1e6'],
                             increases=row['negative'],**dict(zip(
                             ('queries','settings','depth','shots_per_setting_per_query','SPSA_pairs','independent_finalists'),
                             next(iter(protocols[method]))))))
    write_csv(out/'table_III.csv',schedule)
    with (DATA/'control_transfer.csv').open(encoding='utf-8-sig',newline='') as f:
        transfer=defaultdict(dict)
        for r in csv.DictReader(f):
            key=int(r['seed']),r['scene']
            values=transfer[float(r['mismatch'])]
            assert key not in values
            values[key]=float(r['loss_before'])-float(r['loss_after'])
    for level in (.03,.10):
        assert transfer[level].keys()==decisions.keys()
    write_csv(out/'projected_transfer.csv',[dict(mismatch=level,mean_gain=np.mean(list(values.values())))
                                            for level,values in sorted(transfer.items())])
    print(f'{checked:,} benchmark histograms; {sum(branches.values())} screened decisions. '
          f'{branches["joint_candidate"]} selected the channel-constrained candidate. '
          'Rebuilt Tables II and III and Fig. 4 from signed task outcomes.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out',type=Path,required=True)
    run(parser.parse_args().out)
