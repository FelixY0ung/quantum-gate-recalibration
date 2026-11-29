"""Reproduce the 10,000-shot batch allocation from the finite CCZ library."""
import numpy as np

BATCH_SHOTS = 10_000
# Limits in batches of shots, CCZ calls, non-Z preparations and non-Z analyses.
BUDGET = np.array([72, 144, 144, 72])
MAX_SETTINGS = 8
MAX_BATCHES_PER_SETTING = 24


def allocate(geometry):
    depth = geometry['depth']
    costs = np.vstack([np.ones(len(depth)), depth, geometry['prep'], geometry['analysis']])
    fisher = geometry['fisher']
    weight = geometry['W']
    counts = np.zeros(len(depth), dtype=int)

    def precision(allocation):
        return geometry['F0'] + BATCH_SHOTS * np.einsum('n,nij->ij', allocation, fisher)

    def variance(allocation):
        return float(np.trace(weight @ np.linalg.inv(precision(allocation))))

    for _ in range(BUDGET[0]):
        remaining = BUDGET - costs @ counts
        feasible = (counts < MAX_BATCHES_PER_SETTING) & np.all(costs <= remaining[:, None], axis=0)
        if np.count_nonzero(counts) == MAX_SETTINGS:
            feasible &= counts > 0
        indices = np.flatnonzero(feasible)
        if not len(indices):
            break
        current = precision(counts)
        future_covariance = np.linalg.inv(current[None] + BATCH_SHOTS * fisher[indices])
        reduction = np.trace(weight @ np.linalg.inv(current)) - np.einsum('ij,nji->n', weight, future_covariance)
        charge = (costs[:, indices] / BUDGET[:, None]).sum(axis=0) + (counts[indices] == 0) / MAX_SETTINGS
        counts[indices[np.argmax(reduction / charge)]] += 1

    for _ in range(4):
        active = np.flatnonzero(counts)
        best_value, best = variance(counts), None
        for source in active:
            for target in active:
                if source == target or counts[target] >= MAX_BATCHES_PER_SETTING:
                    continue
                trial = counts.copy()
                trial[source] -= 1
                trial[target] += 1
                if np.any(costs @ trial > BUDGET):
                    continue
                value = variance(trial)
                if value < best_value - 1e-15:
                    best_value, best = value, trial
        if best is None:
            break
        counts = best
    return counts
