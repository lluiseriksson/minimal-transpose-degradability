#!/usr/bin/env python3
"""
Supplementary numerical benchmark for Remark 5.2 (not used in any theorem proof).

Reproduces:
1. 3 x 3 positive controls (Choi witness and Tiles UPB witness) where penalty-homotopy
   optimization detects strictly negative feasible dual two-extendibility gaps.
2. 2 x 4 and 4 x 2 Horodecki edge-witness homotopy sweeps and perturbations.
3. 10 extreme non-commuting boundary M(W) >= 0 witnesses on 4 x 2 checked for
   explicit decomposability W = P + Q^{T_E}.
"""
import functools
import numpy as np
print = functools.partial(print, flush=True)
from scipy.linalg import eigh
from scipy.optimize import minimize

def proj_psd(M):
    M = 0.5 * (M + M.conj().T)
    w, v = eigh(M)
    return (v * np.maximum(w, 0.0)) @ v.conj().T

def pt_E(M, dA, dE):
    return M.reshape(dA, dE, dA, dE).transpose(0, 3, 2, 1).reshape(dA*dE, dA*dE)

def L_E(W, dA, dE):
    Wt = W.reshape(dA, dE, dA, dE)
    I = np.eye(dE, dtype=complex)
    T1 = np.einsum('aibj,kl->aikbjl', Wt, I)
    T2 = np.einsum('akbl,ij->aikbjl', Wt, I)
    M = (T1 + T2).reshape(dA*dE*dE, dA*dE*dE)
    return 0.5*(M + M.conj().T)

def L_E_adj(X, dA, dE):
    Xt = X.reshape(dA, dE, dE, dA, dE, dE)
    M = (np.einsum('aikbjk->aibj', Xt) + np.einsum('aikbil->akbl', Xt)).reshape(dA*dE, dA*dE)
    return 0.5*(M + M.conj().T)

def proj_simplex(v):
    u = np.sort(v)[::-1]
    cssv = np.cumsum(u) - 1.0
    ind = np.arange(1, len(v) + 1)
    cond = u - cssv / ind > 0
    rho = ind[cond][-1]
    theta = cssv[cond][-1] / float(rho)
    return np.maximum(v - theta, 0.0)

def proj_state(M):
    M = 0.5 * (M + M.conj().T)
    w, v = eigh(M)
    return (v * proj_simplex(w)) @ v.conj().T

def min_ppt_state(W, dA, dE, iters=300, gamma=2.0):
    n = dA * dE
    rho = np.eye(n, dtype=complex) / n
    sig = rho.copy()
    u = np.zeros((n, n), dtype=complex)
    for _ in range(iters):
        rho = proj_state(pt_E(sig - u, dA, dE) - W / gamma)
        r_pt = pt_E(rho, dA, dE)
        sig = proj_psd(r_pt + u)
        u = u + r_pt - sig
    lam_pt = np.linalg.eigvalsh(pt_E(rho, dA, dE))[0]
    if lam_pt < 0:
        eps = (-lam_pt) / (1.0/n - lam_pt) + 1e-12
        rho = (1 - eps) * rho + eps * np.eye(n) / n
    return rho

def pack_herm(W):
    n = W.shape[0]
    out = []
    for i in range(n):
        out.append(np.real(W[i, i]))
        for j in range(i+1, n):
            out.append(np.real(W[i, j]) * np.sqrt(2))
            out.append(np.imag(W[i, j]) * np.sqrt(2))
    return np.array(out)

def unpack_herm(x, n):
    W = np.zeros((n, n), dtype=complex)
    k = 0
    for i in range(n):
        W[i, i] = x[k]; k += 1
        for j in range(i+1, n):
            v = (x[k] + 1j*x[k+1]) / np.sqrt(2)
            W[i, j] = v; W[j, i] = np.conj(v)
            k += 2
    return W

def homotopy_search(W0, dA, dE, label, lam_schedule=(2.0, 20.0, 200.0, 2000.0)):
    n = dA * dE
    W = W0 / np.linalg.norm(W0)
    print(f"\n=== Homotopy [{label}] ({dA}x{dE}) ===")
    for lam in lam_schedule:
        # Alternate: fix rho = min_ppt_state(W), then optimize W for min <W, rho> + lam * ||neg(L_E(W))||_F^2 s.t. ||W||_F=1
        # Wait: even better, compute min_{rho in PPT} <W, rho> inside a few outer steps!
        for outer in range(4):
            rho = min_ppt_state(W, dA, dE, iters=120, gamma=2.0)
            def obj_grad(x):
                Wm = unpack_herm(x, n)
                nrm = np.linalg.norm(Wm)
                Wn = Wm / nrm
                LW = L_E(Wn, dA, dE)
                w, v = eigh(LW)
                neg = np.minimum(w, 0.0)
                val = np.real(np.trace(Wn @ rho)) + lam * np.sum(neg * neg)
                # Gradient w.r.t. Wn: rho + 2*lam * L_E_adj(LW_neg)
                LW_neg = (v * neg) @ v.conj().T
                g_Wn = rho + 2.0 * lam * L_E_adj(LW_neg, dA, dE)
                # Chain rule for Wn = Wm / ||Wm||
                g_Wm = (g_Wn - np.real(np.trace(g_Wn @ Wn)) * Wn) / nrm
                return val, pack_herm(g_Wm)
            res = minimize(obj_grad, pack_herm(W), method='L-BFGS-B', jac=True, options={'maxiter': 45})
            W = unpack_herm(res.x, n)
            W /= np.linalg.norm(W)
        # Shift W to be strictly feasible L_E(W) >= 0 and test <W_feas, rho_opt>!
        l_min = np.linalg.eigvalsh(L_E(W, dA, dE))[0]
        W_feas = W - min(l_min, 0.0) / 2.0 * np.eye(n)
        rho_opt = min_ppt_state(W_feas, dA, dE, iters=200, gamma=2.0)
        gap = np.real(np.trace(W_feas @ rho_opt))
        print(f"  lam={lam:7.1f}: raw <W,rho>={np.real(np.trace(W@rho)):+.5e}, min_LE={l_min:+.5e}, FEASIBLE <W_feas,rho>={gap:+.5e}")
        if gap < -1e-5:
            print(f"  *** CERTIFIED NON-2-EXTENDIBLE PPT STATE FOUND ON {dA}x{dE}!! gap={gap:.6e} ***")
            return W_feas, rho_opt, gap
    return W_feas, rho_opt, gap

# 1. CONTROL: 3x3 starting from Choi witness!
psi3 = np.zeros(9, dtype=complex)
for i in range(3): psi3[i*3+i] = 1.0/np.sqrt(3)
W_choi = np.zeros((9, 9), dtype=complex)
for i in range(3): W_choi[i*3+i, i*3+i] = 2.0
for (i,j) in [(0,2),(1,0),(2,1)]: W_choi[i*3+j, i*3+j] = 1.0
W_choi -= 3.0 * np.outer(psi3, psi3.conj())
homotopy_search(W_choi, 3, 3, "3x3 Choi control")

# 2. 2x4 starting from Horodecki 2x4 indecomposable witness W_indec!
def ket(a, b):
    v = np.zeros(8, dtype=complex); v[a*4 + b] = 1.0; return v
def proj(v): return np.outer(v, v.conj())
rho_H = sum(proj(ket(0,i)+ket(1,i+1)) for i in range(3)) + proj(ket(1,0)) + 0.5*proj(ket(0,0)+np.sqrt(3)*ket(0,3))
rho_H /= np.trace(rho_H)
_, v1 = eigh(rho_H); P1 = v1[:, :3] @ v1[:, :3].conj().T
_, v2 = eigh(pt_E(rho_H, 2, 4)); P2 = v2[:, :3] @ v2[:, :3].conj().T
W_24 = P1 + pt_E(P2, 2, 4) - 0.044 * np.eye(8)

homotopy_search(W_24, 2, 4, "2x4 Horodecki W_indec")
# Also 2x4 with random complex perturbations!
rng = np.random.default_rng(99)
for k in range(1):
    H = rng.normal(size=(8,8)) + 1j*rng.normal(size=(8,8)); H = 0.5*(H+H.conj().T)
    homotopy_search(W_24 + 0.3*H/np.linalg.norm(H), 2, 4, f"2x4 perturbed {k}")

# 3. 4x2 starting from swapped W_24!
W_42 = W_24.reshape(2,4,2,4).transpose(1,0,3,2).reshape(8,8)
homotopy_search(W_42, 4, 2, "4x2 Horodecki W_indec")
for k in range(1):
    H = rng.normal(size=(8,8)) + 1j*rng.normal(size=(8,8)); H = 0.5*(H+H.conj().T)
    homotopy_search(W_42 + 0.3*H/np.linalg.norm(H), 4, 2, f"4x2 perturbed {k}")


# 4. Positive control: 3x3 Tiles UPB witness
e0, e1, e2 = np.eye(3)
tiles_upb = [
    np.kron(e0, (e0 - e1) / np.sqrt(2)),
    np.kron((e0 - e1) / np.sqrt(2), e2),
    np.kron(e2, (e1 - e2) / np.sqrt(2)),
    np.kron((e1 - e2) / np.sqrt(2), e0),
    np.kron((e0 + e1 + e2) / np.sqrt(3), (e0 + e1 + e2) / np.sqrt(3)),
]
W_tiles = sum(np.outer(v, v) for v in tiles_upb).astype(complex) - 0.05 * np.eye(9)
homotopy_search(W_tiles, 3, 3, "3x3 Tiles UPB control")

# 5. 10 extreme non-commuting boundary M(W) >= 0 witnesses on 4x2 checked for W = P + Q^{T_E}
import scipy.linalg as la
rng2 = np.random.default_rng(42)
worst_decomp = 0.0
for _ in range(10):
    X = rng2.normal(size=(4, 4)) + 1j * rng2.normal(size=(4, 4))
    T = X @ X.conj().T + 0.2 * np.eye(4)
    B0 = rng2.normal(size=(4, 4)) + 1j * rng2.normal(size=(4, 4))
    S_op = B0.conj().T @ la.inv(T) @ B0 + B0 @ B0.conj().T
    L = la.cholesky(T + np.eye(4), lower=True)
    lam = float(np.max(la.eigvalsh(la.inv(L) @ S_op @ la.inv(L).conj().T)))
    B = B0 / np.sqrt(lam)
    W = np.block([[T, B], [B.conj().T, np.eye(4)]])
    def pt_blk(M):
        return np.block([[M[:4, :4], M[4:, :4]], [M[:4, 4:], M[4:, 4:]]])
    x0 = rng2.normal(size=4 * 8 * 4) * 0.3
    def lg(xv):
        m = 32
        U = (xv[:m] + 1j * xv[m:2*m]).reshape(8, 4)
        V = (xv[2*m:3*m] + 1j * xv[3*m:4*m]).reshape(8, 4)
        R = U @ U.conj().T + pt_blk(V @ V.conj().T) - W
        f = float(np.real(np.sum(R.conj() * R)))
        gU = 4.0 * R @ U
        gV = 4.0 * pt_blk(R) @ V
        return f, np.concatenate([np.real(gU).ravel(), np.imag(gU).ravel(), np.real(gV).ravel(), np.imag(gV).ravel()])
    res = minimize(lg, x0, jac=True, method="L-BFGS-B", options={"maxiter": 300, "ftol": 1e-16, "gtol": 1e-11})
    worst_decomp = max(worst_decomp, float(np.sqrt(max(res.fun, 0.0))))
print(f"\n=== 10 non-commuting boundary M(W)>=0 on 4x2: worst ||P + Q^{{T_E}} - W||_F = {worst_decomp:.3e} ===")
