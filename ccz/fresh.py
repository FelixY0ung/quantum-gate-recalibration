"""Regenerate a primary CCZ task from the frozen model and pseudo-random seeds."""
import argparse
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT / 'simulation'))
import env  # Set numerical thread counts before importing the scientific stack.
import numpy as np
import common
import restricted
import restricted_search_v2
from full_plant import target_loss
from records import benchmark_decisions, canonical_groups, DATA, METHODS

STREAM = {'Proposed': 0, 'ORBIT_style': 1, 'GSC_style': 2, 'SVD_style': 4}


def regenerate(model, group, decisions):
    _, seed, scene, scale, mismatch = group['job']
    drift = common.generated_drift(model, seed, group['scene'])
    initial = model.unitary(drift, mismatch)
    before = target_loss(initial, model.target_unitary)
    phase, counts = restricted.phase_observation(model, initial, drift, seed, scene)
    np.testing.assert_array_equal(counts, group['phase_counts'])
    np.testing.assert_allclose(model.basis.T @ drift, group['truth_offline_only'], atol=1e-12)
    np.testing.assert_allclose(phase, group['phase_observation'], atol=1e-12)
    for name in METHODS:
        stream = STREAM[name]
        instrument = restricted.Instrument(model, drift, mismatch, seed, scene, 500 + stream,
                                           scale, initial)
        if name == 'Proposed':
            correction, details = restricted.main_method(instrument, model, phase)
        elif name == 'GSC_style':
            correction, details = restricted.gsc(instrument, model)
        else:
            rng = np.random.default_rng(np.random.SeedSequence([seed, scene, stream, 2026102203]))
            correction, _ = restricted_search_v2.search(instrument, model, rng, name == 'SVD_style')
        after = target_loss(model.unitary(drift - correction, mismatch), model.target_unitary)
        reference = group['rows'][name]
        if name == 'Proposed':
            current = decisions[seed, group['scene']]
            assert details['provisional_stage'] == {'second': 'fallback'}.get(
                reference['selected_candidate'], reference['selected_candidate'])
            assert details['selected_candidate'] == current['stage']
            np.testing.assert_allclose(model.basis.T @ details['provisional_correction'],
                                       reference['correction'], rtol=0, atol=2e-8)
            reference = dict(reference, correction=current['correction'],
                             after=reference['before'] - current['gain'])
            if 'fallback' in details:
                check_fallback(details['fallback'], reference['fallback'])
        elif name == 'GSC_style':
            np.testing.assert_array_equal(details['templates'], reference['details']['templates'])
            np.testing.assert_allclose(details['updates'], reference['details']['updates'], rtol=0, atol=1e-10)
        np.testing.assert_allclose([before, after], [reference['before'], reference['after']],
                                   rtol=0, atol=3e-11)
        np.testing.assert_allclose(model.basis.T @ correction, reference['correction'], rtol=0, atol=2e-8)
        np.testing.assert_array_equal([record['histogram'] for record in instrument.records],
                                      [record['histogram'] for record in reference['records']])
        np.testing.assert_allclose([record['correction'] for record in instrument.records],
                                   [record['correction'] for record in reference['records']],
                                   rtol=0, atol=1e-10)
        actual = instrument.ledger.record()
        actual['per_setting_shots'] = {str(i): n for i, n in actual['per_setting_shots'].items()}
        if actual != reference['resources']:
            raise ValueError(f'{seed} {name}: resource ledger differs')
        stage = f" ({details['selected_candidate']})" if name == 'Proposed' else ''
        print(f"{seed} {group['scene']} {name}{stage}: {len(instrument.records)} matching histograms, "
              f"gain {before-after:.12g}", flush=True)


def check_fallback(actual, reference):
    np.testing.assert_allclose(actual['candidate'], reference['candidate'], rtol=0, atol=1e-10)
    for key in ('channel_mean', 'channel_upper'):
        np.testing.assert_allclose(actual[key], reference[key], rtol=0, atol=2e-12)
    assert actual['pass_channel'] == reference['pass_channel']
    assert actual['pass_both'] == reference['pass_both']
    if reference['target_upper'] is None:
        assert actual['target_upper'] is None
    else:
        np.testing.assert_allclose(actual['target_upper'], reference['target_upper'], rtol=0, atol=2e-11)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--seed', type=int, choices=range(64101, 64301), metavar='64101..64300', default=64101)
    parser.add_argument('--scene', choices=['natural', 'mixed_boundary'], default='natural')
    parser.add_argument('--all', action='store_true', help='Regenerate all 400 tasks sequentially')
    args = parser.parse_args()
    model = common.Model()
    reference = json.loads((DATA / 'archived_summary.json').read_text(encoding='utf8'))
    np.testing.assert_allclose(target_loss(model.nominal_channel, model.target_unitary),
                               reference['nominal_ideal_target_loss'], rtol=0, atol=3e-11)
    decisions = benchmark_decisions()
    for group in canonical_groups():
        if args.all or (group['seed'] == args.seed and group['scene'] == args.scene):
            regenerate(model, group, decisions)
        if not args.all and group['seed'] == args.seed and group['scene'] == args.scene:
            return

if __name__ == '__main__':
    main()
