"""Recalculate the supplementary stress tests and post-hoc fixed-candidate replay."""
import csv
import json
from collections import defaultdict
from pathlib import Path
from statistics import mean

HERE = Path(__file__).resolve().parent


def stress_scan():
    groups = defaultdict(list)
    for line in (HERE / "simulation_tasks.jsonl").read_text(encoding="utf-8").splitlines():
        r = json.loads(line)
        key = (r["scan"], r["radius"], r["direction"], r["true_gamma1_T"], r["true_gammaphi_T"])
        assert r["before_loss"] - r["deployed_loss"] == r["gain"]
        assert r["deployed_loss"] == (r["candidate_loss"] if r["deployed"] else r["before_loss"])
        assert r["harm"] == (r["gain"] < 0) and r["material_harm"] == (r["gain"] < -1e-5)
        assert sum(sum(s["histogram"]) for s in r["settings"]) == 360000
        assert r["shots"] == 376384 and r["ccz_calls"] == 1501440
        groups[key].append(r)
    assert len(groups) == 19
    print("scan radius direction gamma1_T gammaphi_T n deploy harm mean_gain")
    for key, rows in sorted(groups.items()):
        assert sorted(r["seed"] for r in rows) == list(range(9812401, 9812413))
        print(*key, len(rows), sum(r["deployed"] for r in rows), sum(r["harm"] for r in rows),
              f"{mean(r['gain'] for r in rows):.9g}")
    assert sum(r["harm"] for rows in groups.values() for r in rows) == 2


def fixed_candidate_replay():
    with (HERE / "fixed_candidate_inputs.csv").open(encoding="utf-8", newline="") as stream:
        rows = list(csv.DictReader(stream))
    keys = {(int(r["seed"]), r["scene"]) for r in rows}
    assert len(keys) == len(rows) == 400 and len({seed for seed, _ in keys}) == 200
    print("tolerance channel_pass deploy harm mean_gain")
    for tolerance in (0.0, 1e-7, 1e-6, 1e-5):
        channel_count = deployments = harms = 0
        gains = []
        for r in rows:
            channel_pass = float(r["proxy_mean"]) < 0 and float(r["proxy_upper"]) <= tolerance
            deploy = channel_pass and float(r["target_upper"]) < 0
            after = float(r["candidate_loss"] if deploy else r["before"])
            gain = float(r["before"]) - after
            channel_count += channel_pass
            deployments += deploy
            harms += gain < 0
            gains.append(gain)
            if tolerance == 1e-6:
                assert deploy == (r["frozen_deploy"] == "True")
                assert abs(after - float(r["frozen_after"])) < 1e-13
        print(tolerance, channel_count, deployments, harms, f"{mean(gains):.9g}")
        assert deployments == {0.0: 260, 1e-7: 261, 1e-6: 263, 1e-5: 263}[tolerance]
        assert harms == 1


if __name__ == "__main__":
    stress_scan()
    fixed_candidate_replay()
