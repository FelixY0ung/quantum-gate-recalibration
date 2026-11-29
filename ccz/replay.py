"""Reconstruct Tables II and III, Fig. 4(a-c), and the fixed-candidate and mismatch results."""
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
from records import DATA, METHODS, canonical_groups

sys.path.insert(0, str(DATA.parent / 'simulation'))
from target_fallback import channel_check, fallback_candidate, nominal_coefficients
from waveform_plant import probe

# Manuscript display order. METHODS retains the bootstrap stream IDs used in the archive.
LABELS = {'Proposed': 'Our method', 'ORBIT_style': 'ORBIT adaptation',
          'SVD_style': 'SVD adaptation', 'GSC_style': 'GSC adaptation'}


def interval(seed_values, rng):
    means = rng.choice(seed_values, (20000, len(seed_values)), replace=True).mean(axis=1)
    return np.quantile(means, [.025, .975]).tolist()


def sign_p(values, rng):
    observed = abs(values.mean())
    count = 0
    for _ in range(100):
        signs = rng.integers(0, 2, (1000, len(values)), dtype=np.int8) * 2 - 1
        count += np.count_nonzero(abs((signs * values).mean(axis=1)) >= observed - 1e-18)
    return float((count + 1) / 100001)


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
    archived = json.loads((DATA / 'archived_summary.json').read_text(encoding='utf8'))
    refs = {r['method']:r for r in archived['summary']}
    reference_pairs = {r['baseline']:r for r in archived['paired']}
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
    rows = defaultdict(list)
    public_tasks = []
    protocols = defaultdict(set)
    policies = defaultdict(list)
    branches = Counter()
    for group in canonical_groups():
        branches[replay_decision(group, geom)] += 1
        for method in LABELS:
            record = group['rows'][method]
            resources = audit_resources(method, record, geom, design)
            protocols[method].add(resources)
            before, after = record['before'], record['after']
            assert before - after == record['gain']
            assert (after > before) == record['any_harm']
            assert (after - before > 1e-5) == record['material_harm']
            rows[method].append((before, after, record['resources']['settings'],
                                 record['shots'], record['calls'], record['deployed']))
            public_tasks.append(dict(seed=group['seed'], scene=group['scene'], method=LABELS[method],
                                         loss_before=before, loss_after=after, gain=before-after,
                                         deployed=record['deployed'], selected_candidate=record.get('selected_candidate', ''),
                                         supplemental_shots=record['resources']['supplemental_shots'],
                                         supplemental_CCZ_calls=record['resources']['supplemental_calls'],
                                         supplemental_settings=record['resources']['settings'],
                                         total_shots=record['shots'], total_CCZ_calls=record['calls']))
            if method == 'Proposed':
                raw = record['policies']['raw']['loss']
                for name in ('raw', 'channel_guard', 'dual_guard'):
                    policy = record['policies'][name]
                    policies[name].append((before, raw, policy['loss'], policy['deploy']))
    tables = []
    assert branches == archived['candidate_selections']
    plot = {'tasks': sum(branches.values()), 'methods': [], 'paired': []}
    losses = {}
    # canonical_groups orders physical seed first, then scene (natural, mixed_boundary).
    for method in LABELS:
        samples = rows[method]
        before, after, settings, shots, calls, deployed = np.array(samples).T
        losses[method] = after
        gain = before - after
        limits = interval(gain.reshape(-1, 2).mean(1), np.random.default_rng(2026113030 + METHODS.index(method)))
        ref = refs[method]
        np.testing.assert_allclose([before.mean(), after.mean(), gain.mean(), *limits],
                                   [ref['mean_before'], ref['mean_loss'], ref['mean_gain'],
                                    *ref['gain_interval']['ci95']], rtol=0, atol=1e-14)
        assert settings.min() == settings.max() and shots.min() == shots.max() and calls.min() == calls.max()
        harms, material = int((gain < 0).sum()), int((gain < -1e-5).sum())
        assert [harms,material,int(deployed.sum()),int(shots[0]),int(calls[0]),int(settings[0])] == [
            ref['any_harm'],ref['material_harm'],ref['deployments'],ref['mean_shots'],ref['mean_calls'],ref['mean_settings']]
        tables.append(dict(method=LABELS[method], tasks=len(gain), mean_gain_times_1e6=1e6*gain.mean(),
                           beneficial=int((gain > 0).sum()), holds=int((deployed == 0).sum()),
                           supplemental_shots=int(shots[0]) - 16384, supplemental_CCZ_calls=int(calls[0]) - 61440,
                           any_increase=harms, increase_gt_1e_minus_5=material, supplemental_settings=int(settings[0]),
                           total_shots=int(shots[0]), total_CCZ_calls=int(calls[0]), deployments=int(deployed.sum()),
                           mean_before=before.mean(), mean_after=after.mean()))
        plot['methods'].append(dict(method=method, mean_gain=gain.mean(), gain_ci95=limits, harms=harms, material=material))
    pairs = []
    # Bootstrap and sign test use successive draws from the stream assigned to each external comparison.
    for baseline, seed in [('ORBIT_style', 2026113101), ('SVD_style', 2026113102), ('GSC_style', 2026113100)]:
        difference = (losses['Proposed'] - losses[baseline]).reshape(-1, 2).mean(1)
        rng = np.random.default_rng(seed)
        lo, hi = interval(difference, rng)
        pairs.append(dict(baseline=baseline, physical_seeds=len(difference), mean=difference.mean(),
                          ci95_low=lo, ci95_high=hi, raw_p=sign_p(difference, rng)))
    last = 0.
    for i, row in enumerate(sorted(pairs, key=lambda r: r['raw_p'])):
        last = max(last, min(1., (len(pairs) - i) * row['raw_p']))
        row['holm_p'] = last
    for row in pairs:
        ref = reference_pairs[row['baseline']]
        np.testing.assert_allclose([row['mean'],row['ci95_low'],row['ci95_high'],row['raw_p'],row['holm_p']],
                                   [ref['mean'],*ref['ci95'],ref['two_sided_sign_p'],ref['holm_p']], rtol=0, atol=1e-14)
        plot['paired'].append(dict(baseline=row['baseline'],mean=row['mean'],
                                       ci95=[row['ci95_low'],row['ci95_high']],holm_p=row['holm_p']))
    policy_rows = []
    for k, samples in policies.items():
        before, raw, loss, deploy = np.array(samples).T
        hold = deploy == 0
        score = dict(policy=k, deployments=int(deploy.sum()), harms=int((loss>before).sum()),
                     prevented_harms=int(np.sum(hold & (raw>before))), foregone_benefits=int(np.sum(hold & (raw<before))))
        ref = next(r for r in archived['same_candidate_main'] if r['policy'] == k)
        assert all(value == ref[key] for key, value in score.items())
        policy_rows.append(score)
    schedule = []
    for m, result in zip(LABELS, tables, strict=True):
        assert len(protocols[m]) == 1
        schedule.append(dict(method=LABELS[m], mean_gain_times_1e6=result['mean_gain_times_1e6'],
                             any_increase=result['any_increase'], tasks=result['tasks'], **dict(zip(
            ('queries','settings','depth','shots_per_setting_per_query','SPSA_pairs','independent_finalists'),
            next(iter(protocols[m]))))))
    out.mkdir(exist_ok=True, parents=True)
    # The same 200 seeds and two boundary scenes under each transfer mismatch.
    transfer = defaultdict(dict)
    with (DATA / 'control_transfer.csv').open(newline='', encoding='utf8') as stream:
        for row in csv.DictReader(stream):
            level = float(row['mismatch'])
            task = int(row['seed']), row['scene']
            if task in transfer[level]:
                raise ValueError(f'Duplicate mismatch task {level}, {task}')
            transfer[level][task] = float(row['loss_before']) - float(row['loss_after'])
    main_tasks = {(row['seed'], row['scene']) for row in public_tasks}
    assert set(transfer) == {0.03, 0.10}
    mismatch_rows = []
    for level, expected_gain in [(0.03, 1.0753e-5), (0.10, 1.0951e-5)]:
        assert set(transfer[level]) == main_tasks
        gain = np.mean(list(transfer[level].values()))
        np.testing.assert_allclose(gain, expected_gain, rtol=0, atol=0.5e-9)
        mismatch_rows.append(dict(mismatch=level, tasks=len(main_tasks), mean_gain=gain))
    write_csv(out/'control_transfer_means.csv', mismatch_rows)
    write_csv(out/'table_II.csv', tables)
    write_csv(out/'table_III.csv', schedule)
    write_csv(out/'paired.csv', pairs)
    write_csv(out/'screening.csv', policy_rows)
    write_csv(out/'task_outcomes.csv', public_tasks)
    (out/'figure_4_data.json').write_text(json.dumps(plot,indent=2)+'\n',encoding='utf8')
    from plot_figure import render
    render(plot,out)
    print('400 tasks, 200 physical seeds, three external comparisons in the Holm family. Verified archived statistics.')
    print(f"Candidate decisions: {branches['first']} first, {branches['second']} second, {branches['hold']} holds.")
    for r in tables:
        print(f"{r['method']:18} {r['mean_gain_times_1e6']:8.3f}  harms {r['any_increase']:3}  "
              f"shots {r['total_shots']:6}  CCZ calls {r['total_CCZ_calls']:7}")


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out', type=Path, required=True, help='Directory for reconstructed tables and figure')
    run(parser.parse_args().out)
