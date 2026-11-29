"""Reconstruct Tables II and III, Fig. 4(aâ€“c), and the fixed-candidate and mismatch results."""
import argparse
import csv
import json
import os
from collections import Counter, defaultdict
from pathlib import Path

for key in ('OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS', 'OMP_NUM_THREADS'):
    os.environ[key] = '1'
import numpy as np
from allocation import allocate
from records import DATA, METHODS, canonical_groups

LABELS = {'Proposed': 'Our method', 'ORBIT_style': 'ORBIT adaptation',
          'GSC_style': 'GSC adaptation', 'SVD_style': 'SVD adaptation'}


def interval(seed_values, salt):
    rng = np.random.default_rng(2026102210 + salt)
    means = rng.choice(seed_values, (20000, len(seed_values)), replace=True).mean(axis=1)
    return np.quantile(means, [.025, .975]).tolist()


def sign_p(values, salt):
    rng = np.random.default_rng(2026102211 + salt)
    observed = abs(values.mean())
    count = 0
    for _ in range(100):
        signs = rng.integers(0, 2, (1000, len(values)), dtype=np.int8) * 2 - 1
        count += np.count_nonzero(abs(signs @ values / len(values)) >= observed - 1e-18)
    return float((count + 1) / 100001)


def audit_resources(method, row, geom):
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
    fields = row['details']
    if method not in ('ORBIT_style', 'SVD_style', 'GSC_style'):
        return
    search = method != 'GSC_style'
    queries, settings, shots_per = (17, 4, 10000) if search else (1, 4, 60000)
    assert ledger['pulse_queries'] == queries and len(counts) == settings
    assert len(row['records']) == queries * settings
    assert all(rec['batches'] * 10000 == shots_per for rec in row['records'])
    depth = 2 if search else 1
    assert all(geom['depth'][int(i)] == depth for i in counts)
    if search:
        assert fields['search_pairs'] == 6 and fields['holdout_candidates'] == 3
        assert all([r['index'] for r in row['records'][i:i+4]] == fields['templates']
                   for i in range(0, queries * settings, settings))
    else:
        assert fields['iterations'] == 1 and 2 * ledger['analysis_load'] > 720000
    return (queries, settings, depth, shots_per, fields.get('search_pairs', 0),
            fields.get('holdout_candidates', 0))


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
        geom = {k: library[k] for k in ('library_id', 'depth', 'prep', 'analysis')}
        design = allocate({k: library[k] for k in ('depth', 'prep', 'analysis', 'fisher', 'W', 'F0')})
        np.testing.assert_array_equal(design, library['C_batches'])
        assert sorted(design[design > 0]) == [14, 22]
    rows = defaultdict(list)
    public_tasks = []
    protocols = defaultdict(set)
    policies = defaultdict(list)
    for group in canonical_groups():
        for method, record in group['rows'].items():
            resources = audit_resources(method, record, geom)
            if resources:
                protocols[method].add(resources)
            before, after = record['before'], record['after']
            assert before - after == record['gain']
            assert (after > before) == record['any_harm']
            assert (after - before > 1e-5) == record['material_harm']
            rows[method].append((before, after, record['resources']['settings'],
                                 record['shots'], record['calls'], record['deployed']))
            public_tasks.append(dict(seed=group['seed'], scene=group['scene'], method=LABELS[method],
                                         loss_before=before, loss_after=after, gain=before-after,
                                         deployed=record['deployed'], supplemental_settings=record['resources']['settings'],
                                         total_shots=record['shots'], total_CCZ_calls=record['calls']))
            if method == 'Proposed':
                raw = record['policies']['raw']['loss']
                for name in ('raw', 'channel_guard', 'dual_guard'):
                    policy = record['policies'][name]
                    policies[name].append((before, raw, policy['loss'], policy['deploy']))
    tables = []
    plot = {'methods': [], 'paired': []}
    losses = {}
    # canonical_groups orders physical seed first, then scene (natural, mixed_boundary).
    for method, samples in rows.items():
        before, after, settings, shots, calls, deployed = np.array(samples).T
        losses[method] = after
        gain = before - after
        limits = interval(gain.reshape(-1, 2).mean(1), 0)
        ref = refs[method]
        np.testing.assert_allclose([before.mean(), after.mean(), gain.mean(), *limits],
                                   [ref['mean_before'], ref['mean_loss'], ref['mean_gain'],
                                    *ref['gain_interval']['ci95']], rtol=0, atol=1e-14)
        assert settings.min() == settings.max() and shots.min() == shots.max() and calls.min() == calls.max()
        harms, material = int((gain < 0).sum()), int((gain < -1e-5).sum())
        assert [harms,material,int(deployed.sum()),int(shots[0]),int(calls[0]),int(settings[0])] == [
            ref['any_harm'],ref['material_harm'],ref['deployments'],ref['mean_shots'],ref['mean_calls'],ref['mean_settings']]
        tables.append(dict(method=LABELS[method], tasks=len(gain), mean_gain_times_1e6=1e6*gain.mean(),
                           any_increase=harms, increase_gt_1e_minus_5=material, supplemental_settings=int(settings[0]),
                           total_shots=int(shots[0]), total_CCZ_calls=int(calls[0]), deployments=int(deployed.sum()),
                           mean_before=before.mean(), mean_after=after.mean()))
        plot['methods'].append(dict(method=method, mean_gain=gain.mean(), gain_ci95=limits, harms=harms, material=material))
    pairs = []
    # Use the streams assigned to these tests in the original four-test family.
    for baseline, i in [('ORBIT_style', 0), ('GSC_style', 1), ('SVD_style', 3)]:
        difference = (losses['Proposed'] - losses[baseline]).reshape(-1, 2).mean(1)
        lo, hi = interval(difference, i + 1)
        pairs.append(dict(baseline=baseline, physical_seeds=len(difference), mean=difference.mean(),
                          ci95_low=lo, ci95_high=hi, raw_p=sign_p(difference,i)))
    last = 0.
    # Only the raw p-value of the unreported test enters the Holm calculation.
    family = pairs + [{'raw_p': archived['unreported_test_raw_p']}]
    for i, row in enumerate(sorted(family, key=lambda r: r['raw_p'])):
        last = max(last, min(1., (len(family) - i) * row['raw_p']))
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
    for m in ('ORBIT_style','SVD_style','GSC_style'):
        assert len(protocols[m]) == 1
        schedule.append(dict(method=LABELS[m], **dict(zip(
            ('queries','settings','depth','shots_per_setting_per_query','SPSA_pairs','independent_finalists'),
            next(iter(protocols[m]))))))
    out.mkdir(exist_ok=True, parents=True)
    tables.sort(key=lambda r:list(LABELS.values()).index(r['method']))
    plot['methods'].sort(key=lambda r:METHODS.index(r['method']))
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
    print('400 tasks, 200 physical seeds, four-comparison Holm family. Verified frozen statistics.')
    for r in tables:
        print(f"{r['method']:18} {r['mean_gain_times_1e6']:8.3f}  harms {r['any_increase']:3}  "
              f"shots {r['total_shots']:6}  CCZ calls {r['total_CCZ_calls']:7}")


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out', type=Path, required=True, help='Directory for reconstructed tables and figure')
    run(parser.parse_args().out)
