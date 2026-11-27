# Lean 4.36.0 Pure-Kernel Obstruction Suite (`Hadamard51`, Order `n = 51`)

Zero-Mathlib, pure-kernel formal proofs of exact arithmetic, rigidity, and `p`-adic Gram-matrix obstructions for the `n = 51` Hadamard Maximal Determinant problem.

## Scope & Limitations First

- These theorems do **not** establish a new constructive `n = 51` sign-matrix determinant record and do **not** prove global optimality across all `2^(51^2)` matrices.
- Every theorem is scoped to its exact algebraic class:
  - `PrimeTowers.lean` proves exact prime-tower integer squeezes relative to the public EinsteinArena `#1` threshold `D1_kgrey = 19479739192299155866376989705` (`|det A| = D1_kgrey * 2^50`, `log10|det A| = 43.34108292115729`), non-squareness of all 8 ideal Ehlich / `CW12` block-clique Gram determinants, exact integer floors of the Ehlich `s = 6` and Barba upper bounds, and the Hoffman-Singleton PSD+1 cap.
  - `HadamardMinorTrap.lean` proves universal 1-flip rigidity for ALL `n x n` principal minors (`n >= 3`) of ALL `(n+1) x (n+1)` Hadamard matrices (specializing at `n = 51` to exact counts `1275` neutral, `1326` decreasing by factor `12/13`, and `0` improving 1-flips on every `51 x 51` minor of every `H_52`).
  - `PadicColumnObstruction.lean` (`hit1_impossible .. hit5_impossible`) rules out all `5 / 5` square-determinant, Hasse-Minkowski-passing non-Ehlich perturbed-clique Gram matrices above `D1_kgrey` identified in our block-clique catalog (not arbitrary non-block-diagonal Grams).

## Minimal TCB Architecture

- [`Hadamard51/Statements.lean`](./Hadamard51/Statements.lean): Minimal human-auditable Trusted Computing Base (`224` lines, **zero** internal imports, depends only on Lean 4.36.0 `Init`).
- [`Challenge.lean`](./Challenge.lean): Explicit signature check verifying every headline theorem against the minimal TCB definitions in `Hadamard51.Statements`.
- [`AuditAxioms.lean`](./AuditAxioms.lean): Machine-checkable `#print axioms` audit across all `28` headline theorems (`0 sorryAx`, `0 native_decide`, `0 Lean.ofReduceBool`, `0 Lean.trustCompiler`; every theorem uses only a subset of `[propext, Classical.choice, Quot.sound]`, and `3` theorems use `0` axioms).
- [`comparator.json`](./comparator.json): Machine-readable audit manifest (`enable_nanoda: true`, explicit allowed/forbidden axiom lists, all `28` target theorem names).

## Theorem Index (`28` Kernel-Checked Theorems)

| Module | Headline Theorems | Mathematical Content |
| :--- | :--- | :--- |
| `Hadamard51/PrimeTowers.lean` | `tower_c2_empty`, `tower_c1_ehlich_classification`, `ehlich_s6_ub_cert`, `barba_ub_cert`, `ehlich_E4..E7_not_square`, `cw12_target1..4_not_square`, `hosi_psd_lt_incumbent` (`13`) | Zero multiples of `2^48 * 3^29` in `(D1_kgrey, D_barba]`; exact 9-integer classification `246 <= m <= 254` for `2^48 * 3^24` in `(D1_kgrey, D_ehlich]`; exact Ehlich/Barba floor certificates; non-squareness of all 8 ideal Ehlich/CW12 Gram determinants; Hoffman-Singleton PSD+1 cap strictly below `D1_kgrey`. |
| `Hadamard51/LinearAlgebra.lean` | `comm_of_right_inv`, `column_adj_eq_det`, `skew_quadForm_zero` (`3`) | Zero-Mathlib universal integer matrix algebra: scaled right inverse implies left inverse (`A * C = D * I => C * A = D * I`), exact column quadratic-form identity (`A^T * Adj * A = D * I`), and vanishing of skew-symmetric quadratic forms (`v^T S v = 0`). |
| `Hadamard51/HadamardMinorTrap.lean` | `hadamard_cols_orthogonal`, `minor_scaled_inv_right`, `minor_scaled_inv_left`, `minor_one_flip_factor_values`, `minor_no_improving_one_flip`, `minor_exact_flip_sum`, `h52_minor_exact_counts` (`7`) | Exact scaled inverse `N = M^T - h * v * u^T` of any principal `n x n` minor of an `(n+1) x (n+1)` Hadamard matrix; proves every 1-flip is either neutral or decreasing for all `n >= 3`, and proves exact counts (`1275` neutral, `1326` decreasing, `0` improving) for every `51 x 51` minor of every `H_52`. |
| `Hadamard51/PadicColumnObstruction.lean` | `hit1_impossible`, `hit2_impossible`, `hit3_impossible`, `hit4_impossible`, `hit5_impossible` (`5`) | Universal scaled Sherman-Morrison adjugate (`G = 4B - J`) plus block-isolated prime kernel collapse (`p = 1693` for `hit1, hit2`; `p = 13` for `hit3, hit4, hit5`), proving non-existence of any `51 x 51` `{+1, -1}` matrix realizing `G_hit1 .. G_hit5` without dense `51 x 51` multiplication in kernel. |

## Cold Verification Commands (`Lean 4.36.0`)

```bash
lake build Hadamard51
lake env lean Challenge.lean
lake env lean AuditAxioms.lean
lake env leanchecker Hadamard51
lake env leanchecker Challenge
```
