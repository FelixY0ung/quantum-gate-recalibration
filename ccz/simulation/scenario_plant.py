"""Nonlinear 3960-piece propagation with separate amplitude damping and pure dephasing."""

import numpy as np
from numba import njit
from fast_channel import real_rotation, rotate


@njit(cache=False)
def real_noise(C, t, g1, gphi, pairs, lookup):
    pop = np.exp(-g1 * t)
    coh = np.exp(-(0.5 * g1 + gphi) * t)
    for mask in (4, 2, 1):
        for a in range(8):
            if not a & mask:
                for k in range(C.shape[1]):
                    C[a, k] += (1 - pop) * C[a + mask, k]
                    C[a + mask, k] *= pop
        for j in range(len(pairs)):
            a, b = pairs[j]
            if not a & mask and not b & mask:
                hi = lookup[a + mask, b + mask]
                for k in range(C.shape[1]):
                    C[8 + j, k] += (1 - pop) * C[8 + hi, k]
                    C[8 + hi, k] *= pop
                    C[36 + j, k] += (1 - pop) * C[36 + hi, k]
                    C[36 + hi, k] *= pop
            elif bool(a & mask) != bool(b & mask):
                for k in range(C.shape[1]):
                    C[8 + j, k] *= coh
                    C[36 + j, k] *= coh
    return C


@njit(cache=False)
def full_two(U, times, first, g1, gphi, pairs):
    C = np.eye(64)
    lookup = np.zeros((8, 8), np.int64)
    for k in range(len(pairs)):
        a, b = pairs[k]
        lookup[a, b] = k
    for i in range(len(times)):
        for s in range(len(first)):
            if first[s]:
                C = real_noise(C, times[i] * first[s], g1, gphi, pairs, lookup)
            C = real_rotation(U[i, s], pairs) @ C
    return C


@njit(cache=False)
def state_noise(C, t, g1, gphi):
    pop = np.exp(-g1 * t)
    coh = np.exp(-(0.5 * g1 + gphi) * t)
    for mask in (4, 2, 1):
        for a in range(8):
            for b in range(8):
                idx = a + 8 * b
                if not a & mask and not b & mask:
                    hi = (a + mask) + 8 * (b + mask)
                    for k in range(C.shape[1]):
                        C[idx, k] += (1 - pop) * C[hi, k]
                        C[hi, k] *= pop
                elif bool(a & mask) != bool(b & mask):
                    for k in range(C.shape[1]):
                        C[idx, k] *= coh
    return C


@njit(cache=False)
def state_path(U, times, first, g1, gphi, initial, depth):
    C = initial.copy()
    for _ in range(depth):
        for i in range(len(times)):
            for s in range(len(first)):
                if first[s]:
                    C = state_noise(C, times[i] * first[s], g1, gphi)
                C = rotate(C, U[i, s])
    return C


def stages(plant, ambient, transfer):
    h, dt = plant.arrays(ambient, transfer)
    eig, V = np.linalg.eigh(h)
    phase = np.exp(
        -1j * eig[:, None, :] * dt[:, None, None] * plant.coefficients[None, :, None]
    )
    U = np.einsum("mij,msj,mkj->msik", V, phase, V.conj(), optimize=True)
    return np.ascontiguousarray(U), dt


def full(plant, ambient, factors):
    g1, gphi, level = factors
    U, dt = stages(plant, ambient, level)
    Q = full_two(U, dt, plant.before, g1 * plant.rate0, gphi * plant.rate0, plant.pairs)
    W = plant.real_basis
    return W @ Q @ W.conj().T


def sparse_states(plant, ambient, factors, states, depth):
    g1, gphi, level = factors
    U, dt = stages(plant, ambient, level)
    rho = (
        np.einsum("si,sj->sij", states, states.conj())
        .transpose(0, 2, 1)
        .reshape(len(states), 64)
        .T
    )
    out = state_path(
        U,
        dt,
        plant.before,
        g1 * plant.rate0,
        gphi * plant.rate0,
        np.ascontiguousarray(rho),
        depth,
    )
    return out.T.reshape(-1, 8, 8).transpose(0, 2, 1)


def dense_states(ch, states, depth):
    rho = (
        np.einsum("si,sj->sij", states, states.conj())
        .transpose(0, 2, 1)
        .reshape(len(states), 64)
        .T
    )
    out = np.linalg.matrix_power(ch, depth) @ rho
    return out.T.reshape(-1, 8, 8).transpose(0, 2, 1)
