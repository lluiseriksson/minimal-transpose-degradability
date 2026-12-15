# Minimal Dimensions for Strict Transpose Degradability

Companion verification repository for the manuscript:

> **Minimal Dimensions for Strict Transpose Degradability: A Qutrit Weyl-Heisenberg Channel at (3,5,3) and Impossibility at (3,4,3)**
> Lluis Eriksson (Independent Researcher, Östersund, Sweden)

## Main Results

1. **Existence and Quantified Open 4D Family at `(3,5,3)` (Theorems 3.1-3.2, Corollary 3.3):**
   Constructs a support-minimal five-Kraus qutrit Weyl-Heisenberg channel `Phi_p : L(C^3) -> L(C^5)` supported on `S = {(0,1), (1,1), (2,1), (0,2), (2,0)} subset Z_3^2` with rational square weights `p* = (16, 25, 9, 25, 25)/100`, strictly improving the prior `(4,6,4)` record in all three dimensions simultaneously.
   - Transpose degradability is certified by an explicit covariant CPTP map `D : L(C^5) -> L(C^3)` whose Choi matrix `C_D in M_15(Q[omega])` reduces unitarily to `C_5^red tensor I_3` with strictly positive exact rational Sylvester minors for both `C_5^red` and `C_5^red - (1/150) I_5`.
   - Non-degradability is proved analytically for every probability vector on `S` with `p_{0,1} > p_{2,1}` via the closed-form two-parameter Bell-diagonal two-extendibility witness `W(M,v) = -P_{0,1} + v P_{2,1} + M P_{S^c}` (`M > 4`, `v >= M/(M-4)`).
   - Explicit pivot perturbation extends `(3,5,3)` strict transpose degradability to the quantified open four-dimensional neighborhood `{p in Delta_4^o : ||p - p*||_inf < 7e-5}`.

2. **Unconditional Impossibility at `(3,4,3)` and Componentwise Minimality (Lemmas 4.1-4.2, Theorem 4.3, Corollary 4.4):**
   Proves that no support-minimal strictly transpose-degradable isometry `V : C^3 -> C^4 tensor C^3` exists, combining the Chen-Dokovic / Skowronek classification of rank-four `3 x 3` PPT entangled states, real local-unitary canonical form for `3 x 3` UPBs, and a new Hodge-star Anti-Symmetric Obstruction Lemma. Consequently, `(3,5,3)` is an exact componentwise-minimal dimension triple and the unique minimal triple in `{d_A >= 3, d_E >= 3}`.

3. **Qubit-Environment Sector Reduction (`d_E = 2`, Proposition 5.1, Corollary 5.2):**
   Reduces the dual two-extendibility cone for `d_E = 2` to a `3d x 3d` block-tridiagonal (and `2d x 2d` Schur-complement) matrix inequality, proves decomposability whenever `[C^{-1/2} A C^{-1/2}, C^{-1/2} B C^{-1/2}] = 0` (including every proportional ray `A = t C`, `t > 0`, for arbitrary non-normal `B`), and deduces unconditional impossibility for all equatorially covariant qubit-environment channels.

## Verification Layers

| Layer | Command | Scope |
|---|---|---|
| **Layer 1: Zero-Float Python (`Q[omega]`)** | `python3 scripts/verify_zero_float.py` | `AST=(0,0,0)` audit; exact `Q[omega]` CPTP, support minimality, `D o Phi = T o Phi^c` on all 9 matrix units, 15/15 positive `LDL^dagger` pivots of `C_D`, 21+6 pivots of `L_E(W_int)`, Tiles UPB check, balanced `d_E=2` check. |
| **Layer 2: High-Precision & Symbolic `pytest`** | `pytest -v -W error` | 8 tests: AST audit, 60-digit `mpmath`, symbolic `SymPy` Sylvester minors for `3 L_{a3}`, `L_5`, `C_5^red`, and `C_5^red - (1/150) I_5`, Lemma 4.2 Case 3, negative controls, open 4D perturbation, commuting `d_E=2`, Pyramid UPB. |
| **Layer 3: Pure-`Init` Lean 4.36.0** | `cd lean && lake build && lake env lean AuditAxioms.lean` | 27 audited theorems (`-DwarningAsError=true`, zero `sorry`, zero `native_decide`, standard axioms only). |
| **Supplementary Numerics** | `python3 scripts/qubit_plane_homotopy.py` | Reproduces Remark 5.2 (`3 x 3` Choi & Tiles UPB positive controls vs `2 x 4` / `4 x 2` Horodecki & 10 boundary `M(W) >= 0` witnesses; unused in any theorem). |

## License

- Code and Lean 4 formalization: MIT License (`LICENSE`).
- Manuscript (`paper/main.tex`, `paper/main.pdf`): CC-BY-4.0.
