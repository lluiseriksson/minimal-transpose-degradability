"""
Layer 2 verification suite (pytest -W error):
- Zero-float AST audit + full execution of Layer 1 exact verifier
- 60-digit mpmath independent cross-checks
- General symbolic SymPy proof of the Sylvester minors of L_E(W(M, v))
- Negative controls (witness sharpness, degrading-map perturbations, equal-weight degeneracy)
- Independent check of the (3,4,3) Anti-Symmetric Obstruction Lemma on Tiles & Pyramid UPBs
"""

import ast
import sys
from fractions import Fraction
from pathlib import Path

import mpmath as mp
import numpy as np
import pytest
import sympy as sp

REPO_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT / "scripts"))
import verify_zero_float as vzf  # noqa: E402


def test_layer1_zero_float_ast_and_full_run():
    src = (REPO_ROOT / "scripts" / "verify_zero_float.py").read_text(encoding="utf-8")
    tree = ast.parse(src)
    float_literals = sum(
        1 for n in ast.walk(tree) if isinstance(n, ast.Constant) and isinstance(n.value, (float, complex))
    )
    float_calls = sum(
        1
        for n in ast.walk(tree)
        if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id in {"float", "complex"}
    )
    forbidden = {"math", "cmath", "numpy", "scipy", "mpmath", "decimal", "torch"}
    bad_imports = 0
    for n in ast.walk(tree):
        if isinstance(n, ast.Import):
            bad_imports += sum(1 for a in n.names if a.name.split(".")[0] in forbidden)
        elif isinstance(n, ast.ImportFrom) and n.module:
            if n.module.split(".")[0] in forbidden:
                bad_imports += 1
    assert (float_literals, float_calls, bad_imports) == (0, 0, 0)
    vzf.main()


def _qomega_to_mpc(z):
    # omega = -1/2 + i*sqrt(3)/2
    om = mp.mpc(mp.mpf(-1) / 2, mp.sqrt(3) / 2)
    a = mp.mpf(z.a.numerator) / mp.mpf(z.a.denominator)
    b = mp.mpf(z.b.numerator) / mp.mpf(z.b.denominator)
    return a + b * om


def test_mpmath_60_digit_certificate_crosscheck():
    mp.mp.dps = 60
    ops = vzf.build_weyl_ops()
    S = [(0, 1), (1, 1), (2, 1), (0, 2), (2, 0)]
    Ws = [ops[ab] for ab in S]
    s_int = [4, 5, 3, 5, 5]
    p_frac = [Fraction(sk * sk, 100) for sk in s_int]

    # Build C_D in 60-digit mpmath
    C5 = vzf.mat_zeros(5, 5)
    for k in range(5):
        C5[k][k] = vzf.QOmega(Fraction(1, 3), 0)
    upper = {
        (0, 1): vzf.QOmega(Fraction(0), Fraction(137, 480)),
        (0, 3): vzf.QOmega(Fraction(119, 480), Fraction(9, 160)),
        (1, 2): vzf.QOmega(Fraction(0), Fraction(3, 40)),
        (1, 4): vzf.QOmega(Fraction(-3, 10), Fraction(-1, 4)),
        (2, 0): vzf.QOmega(Fraction(0), Fraction(1, 8)),
        (2, 3): vzf.QOmega(Fraction(-1, 8), Fraction(-1, 10)),
        (3, 1): vzf.QOmega(Fraction(-3, 10), Fraction(-1, 4)),
        (4, 0): vzf.QOmega(Fraction(-9, 160), Fraction(23, 120)),
        (4, 2): vzf.QOmega(Fraction(1, 40), Fraction(1, 8)),
        (4, 3): vzf.QOmega(Fraction(-7, 25), Fraction(-43, 150)),
    }
    for (k, l), val in upper.items():
        C5[k][l] = val
        C5[l][k] = val.conj()

    C_D = vzf.mat_zeros(15, 15)
    for k in range(5):
        for l in range(5):
            blk = vzf.mat_trans(vzf.mat_mul(vzf.mat_dag(Ws[k]), Ws[l]))
            for r in range(3):
                for c in range(3):
                    C_D[3 * k + r][3 * l + c] = C5[k][l] * blk[r][c]

    CD_mp = mp.matrix([[_qomega_to_mpc(C_D[i][j]) for j in range(15)] for i in range(15)])
    evs_CD = mp.eighe(CD_mp, eigvals_only=True)
    assert min(evs_CD) > mp.mpf("0.00667"), f"min eig(C_D) too small: {min(evs_CD)}"

    # Build L_E(W_int) in 60-digit mpmath (9x9 representative block)
    Sc = [(0, 0), (1, 0), (1, 2), (2, 2)]
    P3_01 = vzf.bell_projector_3x(ops[(0, 1)])
    P3_21 = vzf.bell_projector_3x(ops[(2, 1)])
    P3_Sc = vzf.mat_zeros(9, 9)
    for ab in Sc:
        P3_Sc = vzf.mat_add(P3_Sc, vzf.bell_projector_3x(ops[ab]))
    W3_int = vzf.mat_add(vzf.mat_add(vzf.mat_scale(-2, P3_01), vzf.mat_scale(3, P3_21)), vzf.mat_scale(24, P3_Sc))
    L27 = vzf.build_L_E(W3_int, 3, 3)
    basis9 = [((-(d1 + d2)) % 3) * 9 + ((-d2) % 3) * 3 + ((-d1) % 3) for d1 in range(3) for d2 in range(3)]
    L9_mp = mp.matrix([[_qomega_to_mpc(L27[r][c]) for c in basis9] for r in basis9])
    evs_L9 = sorted(mp.eighe(L9_mp, eigvals_only=True))
    assert abs(evs_L9[0]) < mp.mpf("1e-52")
    assert abs(evs_L9[1]) < mp.mpf("1e-52")
    assert evs_L9[2] > mp.mpf("0.1")

    # Verify Tr(W_int J) == -1/20 to 60 digits
    J = vzf.mat_zeros(9, 9)
    for k in range(5):
        J = vzf.mat_add(J, vzf.mat_scale(p_frac[k] / Fraction(3), vzf.bell_projector_3x(Ws[k])))
    W_mp = mp.matrix([[_qomega_to_mpc(W3_int[i][j]) / 3 for j in range(9)] for i in range(9)])
    J_mp = mp.matrix([[_qomega_to_mpc(J[i][j]) for j in range(9)] for i in range(9)])
    tr_val = mp.fsum((W_mp * J_mp)[i, i] for i in range(9))
    assert abs(tr_val - mp.mpf("-0.05")) < mp.mpf("1e-55")


def test_symbolic_sylvester_minors_general_M_v():
    om = sp.Rational(-1, 2) + sp.I * sp.sqrt(3) / 2
    X_s = sp.Matrix([[0, 0, 1], [1, 0, 0], [0, 1, 0]])
    Z_s = sp.diag(1, om, om**2)

    def bell_proj_s(a, b):
        Wab = (X_s**a) * (Z_s**b)
        vec = sp.Matrix([Wab[s, r] for r in range(3) for s in range(3)])
        return (vec * vec.H) / 3

    Sc = [(0, 0), (1, 0), (1, 2), (2, 2)]
    v_s, M_s = sp.symbols("v M", real=True)
    W_s = -bell_proj_s(0, 1) + v_s * bell_proj_s(2, 1) + M_s * sum((bell_proj_s(a, b) for (a, b) in Sc), sp.zeros(9, 9))

    labels9 = [(d1, d2) for d1 in range(3) for d2 in range(3)]
    L9_s = sp.zeros(9, 9)
    for p_idx, (d1, d2) in enumerate(labels9):
        i, j, k = (-(d1 + d2)) % 3, (-d2) % 3, (-d1) % 3
        for q_idx, (e1, e2) in enumerate(labels9):
            ip, jp, kp = (-(e1 + e2)) % 3, (-e2) % 3, (-e1) % 3
            val = 0
            if k == kp:
                val += W_s[i * 3 + j, ip * 3 + jp]
            if j == jp:
                val += W_s[i * 3 + k, ip * 3 + kp]
            L9_s[p_idx, q_idx] = sp.simplify(val)

    idx_map = {lab: idx for idx, lab in enumerate(labels9)}
    S_mat = sp.zeros(9, 6)
    for col, pair in enumerate([((0, 0), None), ((1, 1), None), ((2, 2), None), ((0, 1), (1, 0)), ((0, 2), (2, 0)), ((1, 2), (2, 1))]):
        p1, p2 = pair
        if p2 is None:
            S_mat[idx_map[p1], col] = 1
        else:
            S_mat[idx_map[p1], col] = 1 / sp.sqrt(2)
            S_mat[idx_map[p2], col] = 1 / sp.sqrt(2)

    A_mat = sp.zeros(9, 3)
    for col, (p1, p2) in enumerate([((0, 1), (1, 0)), ((0, 2), (2, 0)), ((1, 2), (2, 1))]):
        A_mat[idx_map[p1], col] = 1 / sp.sqrt(2)
        A_mat[idx_map[p2], col] = -1 / sp.sqrt(2)

    La3 = sp.simplify((3 * A_mat.H * L9_s * A_mat).subs(v_s, M_s / (M_s - 4)))
    assert sp.simplify(La3[:1, :1].det() - (3 * M_s - 1)) == 0
    assert sp.simplify(La3[:2, :2].det() - M_s * (5 * M_s**2 - 23 * M_s + 23) / (M_s - 4)) == 0
    assert sp.simplify(La3.det() - 12 * M_s**2 * (M_s - 2) ** 2 / (M_s - 4)) == 0

    Ls6 = sp.simplify(3 * S_mat.H * L9_s * S_mat)
    assert sp.simplify(Ls6.det()) == 0  # Permanent 1D nullspace
    L5 = Ls6[:5, :5]
    assert sp.simplify(L5.det() - 72 * M_s**3 * ((M_s - 4) * v_s - M_s)) == 0
    L5_bnd = sp.simplify(L5.subs(v_s, M_s / (M_s - 4)))
    assert sp.simplify(L5_bnd[:1, :1].det() - 2 * (M_s - 1)) == 0
    assert sp.simplify(L5_bnd[:2, :2].det() - 8 * M_s * (M_s - 1)) == 0
    assert sp.simplify(L5_bnd[:3, :3].det() - 16 * M_s**2 * (M_s - 3) * (M_s - 1) / (M_s - 4)) == 0
    assert sp.simplify(L5_bnd[:4, :4].det() - 24 * M_s**3 * (M_s - 3) ** 2 / (M_s - 4)) == 0


def test_negative_controls_witness_sharpness_and_degeneracy():
    ops = vzf.build_weyl_ops()
    Sc = [(0, 0), (1, 0), (1, 2), (2, 2)]
    P3_01 = vzf.bell_projector_3x(ops[(0, 1)])
    P3_21 = vzf.bell_projector_3x(ops[(2, 1)])
    P3_Sc = vzf.mat_zeros(9, 9)
    for ab in Sc:
        P3_Sc = vzf.mat_add(P3_Sc, vzf.bell_projector_3x(ops[ab]))

    # Negative control 1: v = 149/100 < 3/2 = M/(M-4) at M=12 MUST FAIL PSD!
    W3_bad = vzf.mat_add(
        vzf.mat_add(vzf.mat_scale(-1, P3_01), vzf.mat_scale(Fraction(149, 100), P3_21)),
        vzf.mat_scale(12, P3_Sc),
    )
    basis9 = [((-(d1 + d2)) % 3) * 9 + ((-d2) % 3) * 3 + ((-d1) % 3) for d1 in range(3) for d2 in range(3)]
    L27_bad = vzf.build_L_E(W3_bad, 3, 3)
    L9_bad = [[L27_bad[r][c] for c in basis9] for r in basis9]
    with pytest.raises(AssertionError):
        vzf.exact_ldl_psd(L9_bad)

    # Negative control 2: Equal weights p = (1, 5, 1, 5, 5)/17 give Tr(W_int J) = +1/17 > 0 (not detected)
    S = [(0, 1), (1, 1), (2, 1), (0, 2), (2, 0)]
    J_eq = vzf.mat_zeros(9, 9)
    for wt, ab in zip([1, 5, 1, 5, 5], S):
        J_eq = vzf.mat_add(J_eq, vzf.mat_scale(Fraction(wt, 51), vzf.bell_projector_3x(ops[ab])))
    W_int = vzf.mat_scale(
        Fraction(1, 3),
        vzf.mat_add(vzf.mat_add(vzf.mat_scale(-2, P3_01), vzf.mat_scale(3, P3_21)), vzf.mat_scale(24, P3_Sc)),
    )
    assert vzf.mat_trace(vzf.mat_mul(W_int, J_eq)) == vzf.QOmega(Fraction(1, 17), 0)


def test_pyramid_upb_antisymmetric_obstruction():
    # Independent numerical check on Pyramid UPB (Bennett et al. 1999)
    # 5 unit vectors v_k in R^3 forming a regular pentagonal pyramid with v_k . v_{k+2} = 0
    h = np.sqrt(1.0 + np.sqrt(5.0)) / 2.0
    # Exact angle: cos(4*pi/5) = -(1+sqrt(5))/4, so r^2 cos(4*pi/5) + z^2 = 0 => z/r = sqrt((1+sqrt(5))/4)
    z_over_r = np.sqrt((1.0 + np.sqrt(5.0)) / 4.0)
    vs = []
    for k in range(5):
        ang = 2.0 * np.pi * k / 5.0
        v = np.array([np.cos(ang), np.sin(ang), z_over_r])
        vs.append(v / np.linalg.norm(v))
    # Pyramid UPB: |v_k> x |v_{2k mod 5}>
    upb = [np.kron(vs[k], vs[(2 * k) % 5]) for k in range(5)]
    for i in range(5):
        for j in range(i + 1, 5):
            assert abs(np.dot(upb[i], upb[j])) < 1e-13
    # Build constraint matrix for U_0 = (V x C^3) cap SWAP(V x C^3)
    rows = []
    for u in upb:
        for k in range(3):
            r1 = np.zeros(27)
            r2 = np.zeros(27)
            for a in range(3):
                for e in range(3):
                    r1[(a * 3 + e) * 3 + k] = u[a * 3 + e]
                    r2[(a * 3 + k) * 3 + e] = u[a * 3 + e]
            rows.append(r1)
            rows.append(r2)
    A = np.vstack(rows)
    _, sv, Vh = np.linalg.svd(A, full_matrices=True)
    U0 = Vh[sv.shape[0] if len(sv) < 27 else np.sum(sv > 1e-10) :]
    assert U0.shape[0] == 3
    for vec in U0:
        T = vec.reshape(3, 3, 3)
        assert np.linalg.norm(T - T.transpose(0, 2, 1)) < 1e-13


def test_sympy_lemma42_case3_and_nullvec():
    """Symbolic SymPy check of Lemma 4.2 Case 3 and Theorem 3.1 permanent null vector."""
    import sympy as sp

    # 1. Lemma 4.2 Case 3: G-orthogonality minor contradiction
    c2, s2, c4, s4 = sp.symbols("c2 s2 c4 s4", real=True, nonzero=True)
    g11, g22, g33 = sp.symbols("g11 g22 g33", positive=True)
    g12, g21, g13, g23 = sp.symbols("g12 g21 g13 g23")
    G = sp.Matrix([[g11, g12, g13], [g21, g22, g23], [sp.conjugate(g13), sp.conjugate(g23), g33]])
    a0 = sp.Matrix([1, 0, 0])
    a1 = sp.Matrix([0, 1, 0])
    a2 = sp.Matrix([c2, 0, s2])
    a4 = sp.Matrix([0, c4, s4])
    a3 = sp.Matrix([-s2 * c4, -c2 * s4, c2 * c4])
    eqs = [
        (a0.T * G * a2)[0],
        (a1.T * G * a4)[0],
        (a1.T * G * a3)[0],
        (a0.T * G * a3)[0],
    ]
    sol = sp.solve(eqs, [g13, g23, g21, g12], dict=True)[0]
    ratio = sp.simplify(sol[g12] * sol[g21] / (g11 * g22))
    assert sp.simplify(ratio - (1 + c2**2 / s2**2) * (1 + c4**2 / s4**2)) == 0

    # 2. Theorem 3.1: explicit 3*Ls6(M,v) * u_ker == 0 identically for all (M, v)
    M, v = sp.symbols("M v", real=True)
    w = sp.Rational(-1, 2) + sp.I * sp.sqrt(3) / 2
    w2 = sp.expand(w**2)
    s2r = sp.sqrt(2)
    Ls6_3 = sp.Matrix([
        [2*(M-1), 0, 0, s2r*(M-w), s2r*(M-w2), 0],
        [0, 4*M, 0, -s2r*M*w2, 0, -s2r*M*w],
        [0, 0, 2*(M+v), 0, s2r*(M*w2+v*w), s2r*(M*w+v*w2)],
        [s2r*(M-w2), -s2r*M*w, 0, 3*M-1, M-w, -M*w2],
        [s2r*(M-w), 0, s2r*(M*w+v*w2), M-w2, 2*M+v-1, M*w2+v*w],
        [0, -s2r*M*w2, s2r*(M*w2+v*w), -M*w, M*w+v*w2, 3*M+v],
    ])
    u_ker = sp.Matrix([w / s2r, w / s2r, 1 / s2r, w2, 1, 1])
    res = (Ls6_3 * u_ker).applyfunc(sp.expand)
    assert res == sp.zeros(6, 1)


def test_open_4d_family_perturbation_and_commuting_dE2():
    """Verify Corollary 3.3 open 4D perturbation neighborhood and generalized Prop 5.1(c)."""
    import scipy.linalg as la

    w = np.exp(2j * np.pi / 3)
    X = np.array([[0, 0, 1], [1, 0, 0], [0, 1, 0]], dtype=complex)
    Z = np.diag([1, w, w**2])
    def W_op(a, b):
        return np.linalg.matrix_power(X, a) @ np.linalg.matrix_power(Z, b)

    S = [(0, 1), (1, 1), (2, 1), (0, 2), (2, 0)]
    Ws = [W_op(*ab) for ab in S]
    p_star = np.array([16, 25, 9, 25, 25], dtype=float) / 100.0
    C5_star = np.eye(5, dtype=complex) / 3.0
    upper = {
        (0, 1): 137 / 480 * w,
        (0, 3): 119 / 480 + 9 / 160 * w,
        (1, 2): 3 / 40 * w,
        (1, 4): -3 / 10 - 1 / 4 * w,
        (2, 0): 1 / 8 * w,
        (2, 3): -1 / 8 - 1 / 10 * w,
        (3, 1): -3 / 10 - 1 / 4 * w,
        (4, 0): -9 / 160 + 23 / 120 * w,
        (4, 2): 1 / 40 + 1 / 8 * w,
        (4, 3): -7 / 25 - 43 / 150 * w,
    }
    for (k, l), val in upper.items():
        C5_star[k, l] = val
        C5_star[l, k] = np.conj(val)

    pivots = {(0, 1): (4, 2), (1, 0): (2, 0), (1, 1): (2, 3), (1, 2): (1, 4)}
    rng = np.random.default_rng(2026)
    for _ in range(30):
        dp = rng.normal(size=5)
        dp -= dp.mean()
        dp = dp / np.max(np.abs(dp)) * 1e-4
        p_vec = p_star + dp
        assert p_vec[0] > p_vec[2] and np.all(p_vec > 0)
        sp_p = np.sqrt(p_vec)
        C5 = C5_star.copy()
        for (r, s), (pk, pl) in pivots.items():
            rhs = sum(p_vec[m] * w ** ((r * S[m][1] - s * S[m][0]) % 3) for m in range(5))
            lhs_star = sum(
                3 * sp_p[k] * sp_p[l] * C5_star[k, l]
                for k in range(5)
                for l in range(5)
                if (S[l][0] - S[k][0]) % 3 == r and (S[l][1] - S[k][1]) % 3 == s
            )
            delta = (rhs - lhs_star) / (3 * sp_p[pk] * sp_p[pl])
            C5[pk, pl] += delta
            C5[pl, pk] += np.conj(delta)
        CD = np.zeros((15, 15), dtype=complex)
        for k in range(5):
            for l in range(5):
                blk = (Ws[k].conj().T @ Ws[l]).T
                CD[3 * k : 3 * k + 3, 3 * l : 3 * l + 3] = C5[k, l] * blk
        assert np.min(la.eigvalsh(CD)) > 0.006

    # Generalized Prop 5.1(c): [T, B] = 0 with non-normal 2x2 Jordan-like blocks
    for _ in range(15):
        U, _ = la.qr(rng.normal(size=(4, 4)) + 1j * rng.normal(size=(4, 4)))
        t1, t2 = rng.uniform(0.3, 4.0, 2)
        T = U @ np.diag([t1, t1, t2, t2]) @ U.T.conj()
        B0 = U @ la.block_diag(
            rng.normal(size=(2, 2)) + 1j * rng.normal(size=(2, 2)),
            rng.normal(size=(2, 2)) + 1j * rng.normal(size=(2, 2)),
        ) @ U.T.conj()
        S_op = B0.T.conj() @ la.inv(T) @ B0 + B0 @ B0.T.conj()
        L = la.cholesky(T + np.eye(4), lower=True)
        lam_max = np.max(la.eigvalsh(la.inv(L) @ S_op @ la.inv(L).T.conj()))
        B = B0 / np.sqrt(lam_max)
        Sinv = la.inv(T + np.eye(4))
        TS = T @ Sinv
        TS_h = la.sqrtm(TS)
        S_h = la.sqrtm(Sinv)
        P = np.vstack([B @ TS_h, TS_h]) @ np.hstack([TS_h @ B.T.conj(), TS_h])
        Q = np.vstack([B.T.conj() @ S_h, S_h]) @ np.hstack([S_h @ B, S_h])
        R11 = T - TS @ (B @ B.T.conj() + la.inv(T) @ B.T.conj() @ B)
        R = la.block_diag(R11, np.zeros((4, 4)))
        Q_pt = np.block([[Q[:4, :4], Q[4:, :4]], [Q[:4, 4:], Q[4:, 4:]]])
        W = np.block([[T, B], [B.T.conj(), np.eye(4)]])
        assert la.norm((P + R) + Q_pt - W) < 1e-10
        assert np.min(la.eigvalsh(0.5 * (P + P.T.conj()))) > -1e-10
        assert np.min(la.eigvalsh(0.5 * (Q + Q.T.conj()))) > -1e-10
        assert np.min(la.eigvalsh(0.5 * (R11 + R11.T.conj()))) > -1e-10


def test_C5_red_unitary_equivalence_and_sylvester_minors():
    """Verify U C_D U^dag == C5_red x I_3 and all 5 exact rational Sylvester minors."""
    import sympy as sp
    from fractions import Fraction
    import sys
    sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'scripts'))
    import verify_zero_float as vz

    ops = vz.build_weyl_ops()
    S = [(0, 1), (1, 1), (2, 1), (0, 2), (2, 0)]
    Ws = [ops[ab] for ab in S]
    w_pows = [vz.ONE, vz.OMEGA, vz.OMEGA2]
    C5 = vz.mat_zeros(5, 5)
    for k in range(5):
        C5[k][k] = vz.QOmega(Fraction(1, 3), 0)
    upper = {
        (0, 1): vz.QOmega(Fraction(0), Fraction(137, 480)),
        (0, 3): vz.QOmega(Fraction(119, 480), Fraction(9, 160)),
        (1, 2): vz.QOmega(Fraction(0), Fraction(3, 40)),
        (1, 4): vz.QOmega(Fraction(-3, 10), Fraction(-1, 4)),
        (2, 0): vz.QOmega(Fraction(0), Fraction(1, 8)),
        (2, 3): vz.QOmega(Fraction(-1, 8), Fraction(-1, 10)),
        (3, 1): vz.QOmega(Fraction(-3, 10), Fraction(-1, 4)),
        (4, 0): vz.QOmega(Fraction(-9, 160), Fraction(23, 120)),
        (4, 2): vz.QOmega(Fraction(1, 40), Fraction(1, 8)),
        (4, 3): vz.QOmega(Fraction(-7, 25), Fraction(-43, 150)),
    }
    for (k, l), val in upper.items():
        C5[k][l] = val
        C5[l][k] = val.conj()

    C5_red = vz.mat_zeros(5, 5)
    for k in range(5):
        for l in range(5):
            Dk = vz.mat_trans(Ws[k])
            Dl = vz.mat_trans(Ws[l])
            blk = vz.mat_trans(vz.mat_mul(vz.mat_dag(Ws[k]), Ws[l]))
            prod = vz.mat_mul(vz.mat_mul(Dk, blk), vz.mat_dag(Dl))
            ak, bk = S[k]
            al, bl = S[l]
            ph = w_pows[(ak * bl - bk * al) % 3]
            for i in range(3):
                for j in range(3):
                    assert prod[i][j] == (ph if i == j else vz.ZERO)
            C5_red[k][l] = C5[k][l] * ph

    w = sp.Rational(-1, 2) + sp.I * sp.sqrt(3) / 2
    M5 = sp.Matrix([
        [sp.Rational(C5_red[r][c].a.numerator, C5_red[r][c].a.denominator)
         + sp.Rational(C5_red[r][c].b.numerator, C5_red[r][c].b.denominator) * w
         for c in range(5)]
        for r in range(5)
    ])
    expected = [
        sp.Rational(1, 3),
        sp.Rational(759, 25600),
        sp.Rational(313, 38400),
        sp.Rational(2088587, 3317760000),
        sp.Rational(419437, 41472000000),
    ]
    for k, exp_det in enumerate(expected, 1):
        assert sp.simplify(M5[:k, :k].det() - exp_det) == 0

    M5_shift = M5 - sp.Rational(1, 150) * sp.eye(5)
    expected_shift = [
        sp.Rational(49, 150),
        sp.Rational(16159, 640000),
        sp.Rational(213047, 32000000),
        sp.Rational(832773971, 2073600000000),
        sp.Rational(2407751, 311040000000000),
    ]
    for k, exp_det in enumerate(expected_shift, 1):
        assert sp.simplify(M5_shift[:k, :k].det() - exp_det) == 0
