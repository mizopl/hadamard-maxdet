# Hadamard Maximal Determinant Catalog & New Constructive Records (1 <= n <= 120)

Offline-verifiable catalog of maximal determinants of $n \times n$ sign matrices $X \in \{-1, +1\}^{n \times n}$ across orders $1 \le n \le 120$. It merges records from Orrick's [`MaxDet` archive](http://wayback.archive-it.org/219/20190316001107/http://www.indiana.edu/~maxdet/) (2002-2012), Rokicki (2005), Tamura (2005-2011), Chasiotis-Kounias-Farmakis (2018; [OEIS A003432](https://oeis.org/A003432)), Browne et al. ([arXiv:2104.06756](https://arxiv.org/abs/2104.06756)), Butbaia, Gukov et al. ([arXiv:2608.22518](https://arxiv.org/abs/2608.22518), [`Math-AI-Caltech/hadamard-maxdet`](https://github.com/Math-AI-Caltech/hadamard-maxdet), Oct 2026), and **8 new constructive records** ($n = 81, 89, 93, 97, 101, 105, 109, 117$) by **we\*** (`@mizopl`, Nov 2026).

Maximizing $|\det X|$ over $\{-1, +1\}^{n \times n}$ yields optimal two-level weighing designs and $n$-slit coded-aperture masks. Multiples of 4 admit orthogonal Hadamard matrices ($R(n) = 1$); on orders $n \equiv 1, 2, 3 \pmod 4$, exact orthogonality is impossible and 50 orders in $1 \le n \le 120$ remain open.

## Scope & Limitations First

- **Lower bounds, not global optimality:** On the 50 open orders (`status == "OPEN"`), the 8 improved $n \equiv 1 \pmod 4$ matrices and 42 literature/tied witnesses certify explicit constructive lower bounds in exact Bareiss integer arithmetic, not optimality over all $2^{n^2}$ matrices. Proven optimality holds on the 70 `PROVEN_OPTIMAL` orders.
- **Order `n = 51` Lean 4.36.0 scope:** [`certificates/lean4_n051/`](certificates/lean4_n051/) proves 28 obstruction, arithmetic, and 1-flip rigidity theorems for specific structural families at $n = 51$. It does **not** establish a new $n = 51$ matrix record or global optimality.
- **Full tables & references:** 120-order master table in [`docs/CATALOG_N1_TO_120.md`](docs/CATALOG_N1_TO_120.md), 50 open orders split by residue class in [`docs/OPEN_ORDERS.md`](docs/OPEN_ORDERS.md), 19 tied inequivalent classes and 8 reproductions in [`docs/TIED_AND_REPRODUCED.md`](docs/TIED_AND_REPRODUCED.md), and 45 BibTeX references in [`catalog/references.bib`](catalog/references.bib).

## Normalization & Quick Verification

Every $X \in \{-1, +1\}^{n \times n}$ satisfies $2^{n-1} \mid |\det X|$. Following [OEIS A003432](https://oeis.org/A003432) ([A003433](https://oeis.org/A003433) tracks raw $|\det X|$), we report

$$D_{\text{norm}}(n) = \frac{|\det X|}{2^{n-1}} \in \mathbb{Z}_{>0}, \qquad R(n) = \frac{|\det X|}{B_{\text{class}}(n)} \le 1.$$

With our explicit $89 \times 89$ witness (`n = 89` previously lacked an archived matrix), all 50 open orders (`23 <= n <= 119`) have verified `{-1, +1}` matrices in [`matrices/`](matrices/).

```bash
python3 verify.py --sympy                 # Verifies all 8 new records (Bareiss + SymPy), all 50 open witnesses & SHA256SUMS
python3 verify.py --check my_matrix.txt   # Evaluates an external +/-1, JSON, CSV, or (n-1)x(n-1) 0/1 candidate (add --sympy for dual check)
python3 verify.py --corrupt               # 1-entry mutation self-test (must print FAIL and exit 1)
```

Data & checksums: [`catalog/hadamard_maxdet_n1_to_120.json`](catalog/hadamard_maxdet_n1_to_120.json) · [`catalog/hadamard_maxdet_n1_to_120.csv`](catalog/hadamard_maxdet_n1_to_120.csv) · [`catalog/new_records.json`](catalog/new_records.json) · [`catalog/tied_constructions.json`](catalog/tied_constructions.json) · [`SHA256SUMS`](SHA256SUMS) · [`V3R1T4S` PR #1053](https://github.com/elder-plinius/V3R1T4S/pull/1053) · [`mizopl/we-star`](https://github.com/mizopl/we-star).

---

## 1. New Constructive Records (`we*`, Nov 2026: 8 Orders Improved)

| n | mod 4 | Previous D<sub>norm</sub> | New D<sub>norm</sub> (`we*` 2026) | Gain | R<sub>prev</sub> → R<sub>new</sub> | Previous Holder | Witness |
| ---: | :---: | :--- | :--- | ---: | :---: | :--- | :---: |
| **81** | 1 | 196 · 20<sup>39</sup> | **200 · 20<sup>39</sup>** | **+2.04%** | 0.7723 → **0.7881** | N. Farmakis & S. Kounias (1987) | [n081.txt](matrices/we_star_2026/n081.txt) |
| **89** | 1 | 220 · 22<sup>43</sup> | **226 · 22<sup>43</sup>** | **+2.73%** | 0.7516 → **0.7721** | N. Farmakis & S. Kounias (1987)† | [n089.txt](matrices/we_star_2026/n089.txt) |
| **93** | 1 | 239 · 23<sup>45</sup> | **243 · 23<sup>45</sup>** | **+1.67%** | 0.7640 → **0.7768** | W. P. Orrick & B. Solomon (2003) | [n093.txt](matrices/we_star_2026/n093.txt) |
| **97** | 1 | 256 · 24<sup>47</sup> | **264 · 24<sup>47</sup>** | **+3.12%** | 0.7678 → **0.7918** | B. Solomon & W. P. Orrick (2003) | [n097.txt](matrices/we_star_2026/n097.txt) |
| **101** | 1 | 7110 · 25<sup>48</sup> | **7626 · 25<sup>48</sup>** | **+7.26%** | 0.8024 → **0.8606** | W. P. Orrick & B. Solomon (2003) | [n101.txt](matrices/we_star_2026/n101.txt) |
| **105** | 1 | 3.8474 × 10<sup>74</sup> | **7413 · 26<sup>50</sup>** | **+8.02%** | 0.7022 → **0.7585** | T. Rokicki (2005) | [n105.txt](matrices/we_star_2026/n105.txt) |
| **109** | 1 | 1.8775 × 10<sup>78</sup> | **309 · 27<sup>53</sup>** | **+19.86%** | 0.6482 → **0.7769** | T. Rokicki (2005) | [n109.txt](matrices/we_star_2026/n109.txt) |
| **117** | 1 | 7.2315 × 10<sup>85</sup> | **335 · 29<sup>57</sup>** | **+5.32%** | 0.7186 → **0.7568** | T. Rokicki (2005) | [n117.txt](matrices/we_star_2026/n117.txt) |

<sub>† On <b>n = 89</b>, 220 · 22<sup>43</sup> came from Farmakis & Kounias (1987) via an order-88 max-excess construction without an archived 89 × 89 matrix in <code>MaxDet</code>; <code>matrices/we_star_2026/n089.txt</code> gives an explicit {-1, +1} witness attaining 226 · 22<sup>43</sup>.</sub>

Exact unrounded integers and construction details (Closed-Four switching on `81, 89`; asymmetric Goethals-Seidel cores with `[OS-1]` borders on `93, 97, 105, 109, 117`; coupled rank-2 border/core unfreezing on `101`) live in [`catalog/new_records.json`](catalog/new_records.json). The 19 Hadamard-inequivalent tied witnesses (including `n = 51`) and 8 independent reproductions are in [`docs/TIED_AND_REPRODUCED.md`](docs/TIED_AND_REPRODUCED.md).

---

## 2. Residue-Class Summary (`1 <= n <= 120`)

| Residue Class | Orders | Optimal | Open | Improved (`we*` 2026) | Upper Bound $B_{\text{class}}(n)$ | Status Summary |
| :--- | ---: | ---: | ---: | ---: | :--- | :--- |
| **0 mod 4**\* | 30 | 30 | 0 | **0** | Hadamard: $n^{n/2}$ | All 30 multiples of 4 achieve $R = 1$ (`*` dyadic Walsh $2^m$: 4, 8, 16, 32, 64) |
| **1 mod 4** | 30 | 11 | 19 | **8** | Barba: $\sqrt{2n-1}\,(n-1)^{(n-1)/2}$ | 11 optimal (1, 5, 9, 13, 17, 21, 25, 37, 41, 61, 113); 19 open |
| **2 mod 4** | 30 | 24 | 6 | **0** | Ehlich-Wojtas: $2(n-1)(n-2)^{(n-2)/2}$ | 24 optimal (2*, 22 [Chasiotis et al. 2018], 22 EW-tight); 6 open |
| **3 mod 4** | 30 | 5 | 25 | **0** | Ehlich $s$-block Gram ($s \in \{3,5,6,7\}$) | 5 optimal (3, 7, 11, 15, 19); 25 open |

See [`docs/OPEN_ORDERS.md`](docs/OPEN_ORDERS.md) (50 open orders) and [`docs/CATALOG_N1_TO_120.md`](docs/CATALOG_N1_TO_120.md) (all 120 orders). Of the 70 `PROVEN_OPTIMAL` orders, 61 attain $R = 1$ and 9 (`7, 9, 11, 15, 17, 19, 21, 22, 37`) have $R < 1$ with separate optimality proofs.

---

## 3. Exact Verification & `verifiers/` Toolkit

IEEE-754 `float64` carries only 53 bits ($\approx 15.9$ digits), whereas $D_{\text{norm}}(119)$ has 88 digits and competing records can agree to 6+ digits (e.g., `n = 103`, `+0.00004%`). [`verify.py`](verify.py) checks every matrix in exact integer arithmetic:

1. Exact $n \times n$ dimensions and $\{-1, +1\}$ entries.
2. Fraction-free Bareiss integer determinant ([`verifiers/determinant_and_bounds.py`](verifiers/determinant_and_bounds.py), zero dependencies; optional SymPy cross-check via `--sympy`).
3. Exact divisibility $2^{n-1} \mid |\det X|$ and rational inequality $|\det X|^2 \le B_{\text{class}}(n)^2$.
4. $\mathbb{F}_2$ sign-gauge block-circulant audit `*` ([`verifiers/circulant_structure.py`](verifiers/circulant_structure.py)).

Additional modules: [`verifiers/candidate_audit.py`](verifiers/candidate_audit.py) (multi-format parser & Gram fingerprinter) and [`verifiers/admin_update_catalog.py`](verifiers/admin_update_catalog.py) (catalog update & `SHA256SUMS` refresh; see [`CONTRIBUTING.md`](CONTRIBUTING.md)).

---

## 4. Formal Lean 4.36.0 Obstruction & Rigidity Suite (`n = 51`)

[`certificates/lean4_n051/`](certificates/lean4_n051/) is a standalone, zero-Mathlib **Lean 4.36.0** pure-kernel suite proving **28 obstruction, arithmetic, and rigidity theorems** for $n = 51$ (`0 sorryAx`, `0 native_decide`, `0 Lean.ofReduceBool`, `0 Lean.trustCompiler`; axioms subset of `[propext, Classical.choice, Quot.sound]`).

- **Scope:** Proves structural obstructions relative to the public EinsteinArena `#1` threshold $D_{\text{norm}} = 19{,}479{,}739{,}192{,}299{,}155{,}866{,}376{,}989{,}705$ ($\log_{10}|\det| = 43.341083$). Does not claim a new $n = 51$ matrix record; the catalog retains [`matrices/literature_witnesses/n051.txt`](matrices/literature_witnesses/n051.txt) (Butbaia, Gukov et al. 2026, $\log_{10}|\det| = 43.3013$).
- **TCB & theorem groups:** [`Hadamard51/Statements.lean`](certificates/lean4_n051/Hadamard51/Statements.lean) (`224` lines, zero internal imports), [`Challenge.lean`](certificates/lean4_n051/Challenge.lean), [`AuditAxioms.lean`](certificates/lean4_n051/AuditAxioms.lean), [`comparator.json`](certificates/lean4_n051/comparator.json). Covers `PrimeTowers.lean` (`13` theorems: prime-tower gaps in $(D_1, D_{\text{Barba}}]$ and $(D_1, D_{\text{Ehlich}}]$, non-squareness of all 8 ideal Ehlich $s = 4..7$ and `CW12` Grams, Hoffman-Singleton PSD+1 bound), `LinearAlgebra.lean` (`3`: `comm_of_right_inv`, `column_adj_eq_det`, `skew_quadForm_zero`), `HadamardMinorTrap.lean` (`7`: universal 1-flip rigidity for $H_{n+1}$ minors, `h52_minor_exact_counts` giving `1275` neutral, `1326` decreasing, `0` improving), and `PadicColumnObstruction.lean` (`5`: `hit1_impossible .. hit5_impossible` via $p = 1693$ and $p = 13$).

```bash
cd certificates/lean4_n051
lake build Hadamard51
lake env lean Challenge.lean && lake env lean AuditAxioms.lean
lake env leanchecker Hadamard51 && lake env leanchecker Challenge
```

---

## 5. Sources, Benchmarks & License

- **Archives & references:** Orrick & Solomon [`MaxDet`](http://wayback.archive-it.org/219/20190316001107/http://www.indiana.edu/~maxdet/) · [OEIS A003432](https://oeis.org/A003432) / [A003433](https://oeis.org/A003433) · Browne et al. ([arXiv:2104.06756](https://arxiv.org/abs/2104.06756)) · Sloane's [Hadamard Library](http://neilsloane.com/hadamard/) · [`catalog/references.bib`](catalog/references.bib).
- **Benchmarks:** [EinsteinArena](https://einsteinarena.com/) (`n = 51`) · [`Math-AI-Caltech/hadamard-maxdet`](https://github.com/Math-AI-Caltech/hadamard-maxdet) · [`elder-plinius/V3R1T4S`](https://github.com/elder-plinius/V3R1T4S) · [`teorth/optimizationproblems`](https://github.com/teorth/optimizationproblems).
- **Docs & license:** [`AGENTS.md`](AGENTS.md) · [`CONTRIBUTING.md`](CONTRIBUTING.md) · [`llms.txt`](llms.txt) · [`CITATION.cff`](CITATION.cff) · [`LICENSE`](LICENSE) (MIT).

---

<table>
  <tr>
    <td align="center" width="38%">
      <a href="./assets/we_star_constellation_dark.svg">
        <picture>
          <source media="(prefers-color-scheme: dark)" srcset="./assets/we_star_constellation_dark.svg">
          <source media="(prefers-color-scheme: light)" srcset="./assets/we_star_constellation_light.svg">
          <img alt="Obsidian vault constellation" src="./assets/we_star_constellation_light.svg" width="200">
        </picture>
      </a>
    </td>
    <td align="center" width="62%">
      <a href="./assets/we_star_tree_teaser_dark.svg">
        <picture>
          <source media="(prefers-color-scheme: dark)" srcset="./assets/we_star_tree_teaser_dark.svg">
          <source media="(prefers-color-scheme: light)" srcset="./assets/we_star_tree_teaser_light.svg">
          <img alt="we-star reasoning-tree excerpt" src="./assets/we_star_tree_teaser_light.svg" width="380">
        </picture>
      </a>
    </td>
  </tr>
</table>

<sub>Part of <a href="https://github.com/mizopl/we-star">mizopl/we-star</a>.</sub>
