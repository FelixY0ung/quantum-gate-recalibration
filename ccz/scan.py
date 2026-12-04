"""Regenerate a validation task from its physical seed, acquisition streams and plant."""

import argparse
import csv
import gzip
import hashlib
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT / "simulation"))
import env
import numpy as np
import common
import restricted
import restricted_search_v2
import scenario_plant as physics
from full_plant import target_loss
from records import DATA

PROTOCOL = env.read(DATA / "scenario_protocol.json")


class PlantQueries:
    def __init__(self, model, ambient, factors):
        self.model = model
        self.theta = ambient.copy()
        self.factors = factors
        self.cache = {}
        self.sparse_cache = {}

    def evaluated(self, correction):
        v = self.theta - correction
        key = v[:252].tobytes()
        if key not in self.cache:
            self.cache[key] = physics.full(self.model.plant, v, self.factors)
        return self.cache[key]

    def outputs(self, c, states, depth, indices, sparse):
        v = self.theta - c
        key = v[:252].tobytes()
        if key in self.cache or not sparse:
            return physics.dense_states(self.evaluated(c), states, depth)
        k = (key, tuple(indices), depth)
        if k not in self.sparse_cache:
            self.sparse_cache[k] = physics.sparse_states(
                self.model.plant, v, self.factors, states, depth
            )
        return self.sparse_cache[k]


class Instrument:
    def __init__(self, plant, seed, scene_key, stream):
        self.plant = plant
        self.ledger = restricted.Ledger(1.0)
        self.records = []
        level = plant.factors[-1]
        self.rng = np.random.default_rng(
            np.random.SeedSequence(
                [seed, scene_key, stream, int(1e4 * level), 2026102201]
            )
        )

    def joint(self, correction, indices, batches=1, sparse=False):
        gg = restricted.geometry()
        ix = np.asarray(indices, int)
        bs = np.broadcast_to(np.asarray(batches, int), ix.shape)
        self.ledger.add(ix, bs)
        depths = gg["depth"][ix]
        assert np.all(depths == depths[0])
        states = gg["states"][gg["state"][ix]]
        out = self.plant.outputs(correction, states, int(depths[0]), ix, sparse)
        coeff = self.plant.model.basis.T @ correction
        observed = []
        for j, (idx, n) in enumerate(zip(ix, bs)):
            vec = gg["vectors"][gg["analysis_index"][idx]]
            prob = np.einsum("oi,ij,oj->o", vec.conj(), out[j], vec).real
            assert prob.min() > -1e-10 and abs(prob.sum() - 1) < 1e-8
            prob = np.maximum(prob, 0)
            prob /= prob.sum()
            hist = self.rng.multinomial(n * restricted.CHUNK, prob)
            self.records.append(
                dict(
                    index=int(idx),
                    batches=int(n),
                    correction=coeff,
                    probabilities=prob,
                    histogram=hist,
                )
            )
            observed.append(gg["parity"] @ hist / (n * restricted.CHUNK))
        return np.array(observed)


def read_rows(name):
    with gzip.open(DATA / name, "rt", encoding="utf-8-sig", newline="") as source:
        return list(csv.DictReader(source))


def regenerate(model, cell, seed, boundary, scores, expected_digest):
    name = PROTOCOL["boundaries"][boundary]
    ambient = common.generated_drift(model, seed, name)
    coefficients = model.basis.T @ ambient
    if cell["direction"] == "random":
        direction = coefficients[:6] / np.linalg.norm(coefficients[:6])
    else:
        sign = 1 if cell["direction"] == "blind_plus" else -1
        direction = sign * np.array(PROTOCOL["blind_direction"])
    coefficients[:6] = cell["radius"] * direction
    ambient = model.basis @ coefficients
    plant = PlantQueries(model, ambient, PROTOCOL["models"][cell["model"]])
    initial = plant.evaluated(np.zeros(model.dimension))
    before = target_loss(initial, model.target_unitary)
    scene = cell["id"] * 2 + boundary
    phase, phase_counts = restricted.phase_observation(
        model, initial, ambient, seed, scene
    )
    observed = [phase_counts]

    def score(method, stage, correction):
        ref = scores[method]
        after = (
            before
            if stage == "hold"
            else target_loss(plant.evaluated(correction), model.target_unitary)
        )
        if stage != ref["stage"]:
            raise ValueError(f"{method}: regenerated {stage}, expected {ref['stage']}")
        np.testing.assert_allclose(
            [before, after, before - after],
            [float(ref[k]) for k in ("before", "after", "gain")],
            atol=3e-11,
            rtol=0,
        )

    for method, stream in [
        ("Constrained", 500),
        ("ORBIT", 501),
        ("SVD", 504),
        ("GSC", 502),
    ]:
        ins = Instrument(plant, seed, scene, stream)
        if method == "Constrained":
            correction, details = restricted.main_method(ins, model, phase)
            stage = details["selected_candidate"]
            score(
                "Original",
                details["provisional_stage"],
                details["provisional_correction"],
            )
        elif method == "GSC":
            correction, _ = restricted.gsc(ins, model)
            stage = "updated" if np.linalg.norm(correction) > 1e-12 else "hold"
        else:
            rng = np.random.default_rng(
                np.random.SeedSequence([seed, scene, stream - 500, 2026102203])
            )
            correction, details = restricted_search_v2.search(
                ins, model, rng, svd=method == "SVD"
            )
            stage = "updated" if details["action"] == "deploy" else "hold"
        score(method, stage, correction)
        ledger = ins.ledger.record()
        for k in ("settings", "supplemental_shots", "supplemental_calls"):
            assert ledger[k] == int(scores[method][k])
        observed.append(
            [
                [int(r["index"]), int(r["batches"]), r["histogram"].tolist()]
                for r in ins.records
            ]
        )
    digest = hashlib.sha256(
        json.dumps(observed, separators=(",", ":")).encode()
    ).hexdigest()
    assert digest == expected_digest, (cell["id"], seed, name, digest)
    print(
        f"Cell {cell['id']}, seed {seed}, {name}: four protocols, provisional ablation and all counts reproduced.",
        flush=True,
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cell", type=int, choices=range(1, 33), default=1)
    parser.add_argument(
        "--seed", type=int, choices=range(7624101, 7624141), default=7624101
    )
    parser.add_argument("--scene", choices=PROTOCOL["boundaries"], default="natural")
    parser.add_argument(
        "--all", action="store_true", help="Regenerate all 2,560 scenario tasks"
    )
    args = parser.parse_args()
    scores = {}
    for row in read_rows("scan_tasks.csv.gz"):
        key = int(row["cell"]), int(row["seed"]), row["boundary"]
        scores.setdefault(key, {})[row["method"]] = row
    digests = {
        (int(r["cell"]), int(r["seed"]), r["boundary"]): r["observations_sha256"]
        for r in read_rows("scan_observations.csv.gz")
    }
    cells = {c["id"]: c for c in PROTOCOL["conditions"]}
    model = common.Model()
    for key in scores if args.all else [(args.cell, args.seed, args.scene)]:
        cid, seed, scene = key
        regenerate(
            model,
            cells[cid],
            seed,
            PROTOCOL["boundaries"].index(scene),
            scores[key],
            digests[key],
        )


if __name__ == "__main__":
    main()
