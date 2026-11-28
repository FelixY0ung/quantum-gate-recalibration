"""Public-geometry measurement design for diagnostic/kernel gate repair."""
from __future__ import annotations

import numpy as np


def split_physical_family(model, family: np.ndarray):
    """Separate the hardware-reachable family by the diagnostic Jacobian A."""
    _, singular, vt = np.linalg.svd(model.a @ family, full_matrices=True)
    rank = int(np.sum(singular > 1e-9))
    visible = family @ vt[:rank].T
    null = family @ vt[rank:].T
    assert np.linalg.norm(model.a @ null) < 1e-10
    return visible, null


def greedy_d_opt(response: np.ndarray, count: int, shots: int,
                 excluded: set[int] | None = None) -> list[int]:
    """Choose rows maximizing sequential log-det Fisher gain in a subspace."""
    covariance = 0.02**2 * np.eye(response.shape[1])
    noise = 1 / shots
    forbidden = set() if excluded is None else set(excluded)
    selected = []
    for _ in range(count):
        projected = response @ covariance
        gain = np.einsum("ij,ij->i", projected, response) / noise
        if forbidden:
            gain[np.fromiter(forbidden, dtype=int)] = -np.inf
        index = int(np.argmax(gain))
        if not np.isfinite(gain[index]):
            raise RuntimeError("candidate library exhausted")
        selected.append(index)
        forbidden.add(index)
        h = response[index]
        ch = covariance @ h
        covariance -= np.outer(ch, ch) / (h @ ch + noise)
        covariance = .5 * (covariance + covariance.T)
    return selected


def select(model, family: np.ndarray, shots: int,
           visible_count: int = 4, null_count: int = 8) -> np.ndarray:
    visible, null = split_physical_family(model, family)
    # The gate-relevant diagnostic-null response receives two thirds of the
    # settings. The visible sector is measured separately, so its weak phase
    # diagnostic is not mistaken for a high-precision gate observation.
    visible_rows = model.full_rows @ visible
    null_rows = model.full_rows @ null
    indices = greedy_d_opt(null_rows, null_count, shots)
    indices += greedy_d_opt(visible_rows, visible_count, shots, set(indices))
    selected = np.asarray(indices, int)
    assert len(set(selected)) == visible_count + null_count
    assert np.linalg.matrix_rank(model.full_rows[selected] @ family, tol=1e-9) == family.shape[1]
    return selected
