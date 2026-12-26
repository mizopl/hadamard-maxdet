# Hadamard Maximal Determinant Catalog & New Constructive Records (1 <= n <= 120)

Offline-verifiable catalog of maximal determinants of $n \times n$ sign matrices $X \in \{-1, +1\}^{n \times n}$ across orders $1 \le n \le 120$. It merges records from Orrick's [`MaxDet` archive](http://wayback.archive-it.org/219/20190316001107/http://www.indiana.edu/~maxdet/) (2002-2012), Rokicki (2005), Tamura (2005-2011), Chasiotis-Kounias-Farmakis (2018; [OEIS A003432](https://oeis.org/A003432)), Browne et al. ([arXiv:2104.06756](https://arxiv.org/abs/2104.06756)), Butbaia, Gukov et al. ([arXiv:2608.22518](https://arxiv.org/abs/2608.22518), [`Math-AI-Caltech/hadamard-maxdet`](https://github.com/Math-AI-Caltech/hadamard-maxdet), Oct 2026), **8 constructive records** ($n = 81, 89, 93, 97, 101, 105, 109, 117$) by **we\*** (`@mizopl`, Nov 2026), and **12 December 2026 community updates** ($n = 45, 51, 53, 55, 65, 73, 81, 89, 93, 105, 109, 117$) from Marcel Koza ([`#1`](https://github.com/mizopl/hadamard-maxdet/issues/1)), Finley Heederik, Jasdeep Ahluwalia, Ivan Bešević, Josh Hurst, and kgrey (EinsteinArena `#3075`) via [`daniel-munro/leaps-in-bounds`](https://github.com/daniel-munro/leaps-in-bounds).

Maximizing $|\det X|$ over $\{-1, +1\}^{n \times n}$ yields optimal two-level weighing designs and $n$-slit coded-aperture masks. Multiples of 4 admit orthogonal Hadamard matrices ($R(n) = 1$); on orders $n \equiv 1, 2, 3 \pmod 4$, exact orthogonality is impossible and 50 orders in $1 \le n \le 120$ remain open.

## Scope & Limitations First

- **Lower bounds, not global optimality:** On the 50 open orders (`status == "OPEN"`), all explicit matrices in [`matrices/`](matrices/) certify constructive lower bounds in exact Bareiss integer arithmetic, not optimality over all $2^{n^2}$ matrices. Proven optimality holds on the 70 `PROVEN_OPTIMAL` orders. *(Note: H. Huang, [`doi:10.5281/zenodo.25514678`](https://doi.org/10.5281/zenodo.25514678), posted a Dec 2026 Lean 4.36.0 preprint proving optimality of the existing `n = 27` and `n = 29` bounds; pending independent kernel audit inside this repo, both orders remain listed as `OPEN` with verified explicit witnesses.)*
- **Order `n = 51` Lean 4.36.0 scope:** [`certificates/lean4_n051/`](certificates/lean4_n051/) proves 28 obstruction, arithmetic, and 1-flip rigidity theorems for specific structural families at $n = 51$. It does **not** establish a new $n = 51$ matrix record or global optimality.
- **Full tables & references:** 120-order master table in [`docs/CATALOG_N1_TO_120.md`](docs/CATALOG_N1_TO_120.md), 50 open orders split by residue class in [`docs/OPEN_ORDERS.md`](docs/OPEN_ORDERS.md), 19 tied inequivalent classes and 8 reproductions in [`docs/TIED_AND_REPRODUCED.md`](docs/TIED_AND_REPRODUCED.md), and 52 BibTeX references in [`catalog/references.bib`](catalog/references.bib).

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

## 1A. December 2026 Community Refresh (12 Orders Updated)

All 12 witnesses below were independently re-verified from scratch in exact integer arithmetic (fraction-free Bareiss + SymPy cross-check) and ingested into [`matrices/community_2026/`](matrices/community_2026/):

| n | mod 4 | New D<sub>norm</sub> | Gain vs. Prior Catalog | R<sub>prev</sub> → R<sub>new</sub> | Current Holder & Source | Witness |
| ---: | :---: | :--- | ---: | :---: | :--- | :---: |
| **45** | 1 | **6.7093 × 10<sup>23</sup>** (`2^6 · 3^7 · 61^3 · 131^3 · 211^3`) | **+1.87%** | 0.8576 → **0.8737** | **Marcel Koza** ([`doi:10.5281/zenodo.25624837`](https://doi.org/10.5281/zenodo.25624837), [`#1`](https://github.com/mizopl/hadamard-maxdet/issues/1)) | [n045.txt](matrices/community_2026/n045.txt) |
| **51** | 3 | **1.9480 × 10<sup>28</sup>** (`19,479,739,192,299,155,866,376,989,705`) | **+9.58%** | 0.8776 → **0.9617** | **kgrey** (EinsteinArena `#3075`, `leaps-in-bounds#743`) | [n051.txt](matrices/community_2026/n051.txt) |
| **53** | 1 | **1394 · 13<sup>24</sup>** (`7.5666 × 10<sup>29</sup>`) | **+2.12%** | 0.7882 → **0.8050** | **Marcel Koza** ([`doi:10.5281/zenodo.25624837`](https://doi.org/10.5281/zenodo.25624837), [`#1`](https://github.com/mizopl/hadamard-maxdet/issues/1)) | [n053.txt](matrices/community_2026/n053.txt) |
| **55** | 3 | **2.4034 × 10<sup>31</sup>** (`5 · 13^23 · 19 · 73 · 83`) | **+6.47%** | 0.8593 → **0.9150** | **Finley Heederik** (`leaps-in-bounds#882`)* | [n055.txt](matrices/community_2026/n055.txt) |
| **65** | 1 | **152 · 16<sup>31</sup>** | **+2.70%** | 0.8144 → **0.8364** | **Jasdeep Ahluwalia** (`leaps-in-bounds#541`) | [n065.txt](matrices/community_2026/n065.txt) |
| **73** | 1 | **182 · 18<sup>35</sup>** | **+4.60%** | 0.8028 → **0.8397** | **Josh Hurst** (`leaps-in-bounds#771`) | [n073.txt](matrices/community_2026/n073.txt) |
| **81** | 1 | **204 · 20<sup>39</sup>** | **+2.00%** | 0.7881 → **0.8039** | **Ivan Bešević** ([`doi:10.5281/zenodo.25198256`](https://doi.org/10.5281/zenodo.25198256), `leaps-in-bounds#743`) | [n081.txt](matrices/community_2026/n081.txt) |
| **89** | 1 | **230 · 22<sup>43</sup>** | **+1.77%** | 0.7721 → **0.7858** | **Jasdeep Ahluwalia** (`leaps-in-bounds#541`) | [n089.txt](matrices/community_2026/n089.txt) |
| **93** | 1 | **245 · 23<sup>45</sup>** | **+0.82%** | 0.7768 → **0.7832** | **Jasdeep Ahluwalia** (`leaps-in-bounds#541`) | [n093.txt](matrices/community_2026/n093.txt) |
| **105** | 1 | **294 · 26<sup>51</sup>** | **+3.12%** | 0.7585 → **0.7822** | **Jasdeep Ahluwalia** (`leaps-in-bounds#541`) | [n105.txt](matrices/community_2026/n105.txt) |
| **109** | 1 | **315 · 27<sup>53</sup>** | **+1.94%** | 0.7769 → **0.7920** | **Ivan Bešević** ([`doi:10.5281/zenodo.25198256`](https://doi.org/10.5281/zenodo.25198256), `leaps-in-bounds#743`) | [n109.txt](matrices/community_2026/n109.txt) |
| **117** | 1 | **339 · 29<sup>57</sup>** | **+1.19%** | 0.7568 → **0.7658** | **Jasdeep Ahluwalia** (`leaps-in-bounds#541`) | [n117.txt](matrices/community_2026/n117.txt) |

<sub>* On <b>n = 55</b>, Marcel Koza first broke the 2005 Rokicki record on 2026-12-25 with <code>2^24 · 3^33 · 5^12</code> (+0.88%, <code>doi:10.5281/zenodo.25624837</code>, submitted via <code>#1</code>), before Finley Heederik advanced <code>n = 55</code> further on 2026-12-26.</sub>

## 1B. Historical `we*` Constructive Records (Nov 2026: 8 Orders Improved; 2 Currently Leading)

| n | mod 4 | Previous D<sub>norm</sub> | Nov 2026 D<sub>norm</sub> (`we*`) | Gain | Status (Dec 2026) | Previous Holder | Archived Witness |
| ---: | :---: | :--- | :--- | ---: | :--- | :--- | :---: |
| **81** | 1 | 196 · 20<sup>39</sup> | 200 · 20<sup>39</sup> | +2.04% | Superseded (`204 · 20^39`, Bešević) | N. Farmakis & S. Kounias (1987) | [n081.txt](matrices/we_star_2026/n081.txt) |
| **89** | 1 | 220 · 22<sup>43</sup> | 226 · 22<sup>43</sup> | +2.73% | Superseded (`230 · 22^43`, Ahluwalia) | N. Farmakis & S. Kounias (1987)† | [n089.txt](matrices/we_star_2026/n089.txt) |
| **93** | 1 | 239 · 23<sup>45</sup> | 243 · 23<sup>45</sup> | +1.67% | Superseded (`245 · 23^45`, Ahluwalia) | W. P. Orrick & B. Solomon (2003) | [n093.txt](matrices/we_star_2026/n093.txt) |
| **97** | 1 | 256 · 24<sup>47</sup> | **264 · 24<sup>47</sup>** | **+3.12%** | **Active record** (`R = 0.7918`) | B. Solomon & W. P. Orrick (2003) | [n097.txt](matrices/we_star_2026/n097.txt) |
| **101** | 1 | 7110 · 25<sup>48</sup> | **7626 · 25<sup>48</sup>** | **+7.26%** | **Active record** (`R = 0.8606`) | W. P. Orrick & B. Solomon (2003) | [n101.txt](matrices/we_star_2026/n101.txt) |
| **105** | 1 | 3.8474 × 10<sup>74</sup> | 7413 · 26<sup>50</sup> | +8.02% | Superseded (`294 · 26^51`, Ahluwalia) | T. Rokicki (2005) | [n105.txt](matrices/we_star_2026/n105.txt) |
| **109** | 1 | 1.8775 × 10<sup>78</sup> | 309 · 27<sup>53</sup> | +19.86% | Superseded (`315 · 27^53`, Bešević) | T. Rokicki (2005) | [n109.txt](matrices/we_star_2026/n109.txt) |
| **117** | 1 | 7.2315 × 10<sup>85</sup> | 335 · 29<sup>57</sup> | +5.32% | Superseded (`339 · 29^57`, Ahluwalia) | T. Rokicki (2005) | [n117.txt](matrices/we_star_2026/n117.txt) |

<sub>† On <b>n = 89</b>, 220 · 22<sup>43</sup> came from Farmakis & Kounias (1987) via an order-88 max-excess construction without an archived 89 × 89 matrix in <code>MaxDet</code>; <code>matrices/we_star_2026/n089.txt</code> gives an explicit {-1, +1} witness attaining 226 · 22<sup>43</sup>.</sub>

Exact unrounded integers and construction details (Closed-Four switching on `81, 89`; asymmetric Goethals-Seidel cores with `[OS-1]` borders on `93, 97, 105, 109, 117`; coupled rank-2 border/core unfreezing on `101`) live in [`catalog/new_records.json`](catalog/new_records.json). The 19 Hadamard-inequivalent tied witnesses (including `n = 51`) and 8 independent reproductions are in [`docs/TIED_AND_REPRODUCED.md`](docs/TIED_AND_REPRODUCED.md).

---

## 2. Residue-Class Summary (`1 <= n <= 120`)

| Residue Class | Orders | Optimal | Open | 2026 Records | Upper Bound $B_{\text{class}}(n)$ | Status Summary |
| :--- | ---: | ---: | ---: | ---: | :--- | :--- |
| **0 mod 4**\* | 30 | 30 | 0 | **0** | Hadamard: $n^{n/2}$ | All 30 multiples of 4 achieve $R = 1$ (`*` dyadic Walsh $2^m$: 4, 8, 16, 32, 64) |
| **1 mod 4** | 30 | 11 | 19 | **12** | Barba: $\sqrt{2n-1}\,(n-1)^{(n-1)/2}$ | 11 optimal (1, 5, 9, 13, 17, 21, 25, 37, 41, 61, 113); 19 open (`45, 53, 65, 73, 81, 89, 93, 97, 101, 105, 109, 117` updated in 2026) |
| **2 mod 4** | 30 | 24 | 6 | **0** | Ehlich-Wojtas: $2(n-1)(n-2)^{(n-2)/2}$ | 24 optimal (2*, 22 [Chasiotis et al. 2018], 22 EW-tight); 6 open |
| **3 mod 4** | 30 | 5 | 25 | **7** | Ehlich $s$-block Gram ($s \in \{3,5,6,7\}$) | 5 optimal (3, 7, 11, 15, 19); 25 open (`51, 55, 103, 107, 111, 115, 119` updated in 2026) |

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

- **Scope:** Proves structural obstructions relative to the public EinsteinArena `#1` threshold $D_{\text{norm}} = 19{,}479{,}739{,}192{,}299{,}155{,}866{,}376{,}989{,}705$ ($\log_{10}|\det| = 43.341083$). Does not claim a new $n = 51$ matrix record; the live catalog carries kgrey's EinsteinArena `#3075` witness in [`matrices/community_2026/n051.txt`](matrices/community_2026/n051.txt) (with Butbaia, Gukov et al.'s Oct 2026 witness retained in [`matrices/literature_witnesses/n051.txt`](matrices/literature_witnesses/n051.txt)).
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
- **Benchmarks:** [`daniel-munro/leaps-in-bounds`](https://github.com/daniel-munro/leaps-in-bounds) · [EinsteinArena](https://einsteinarena.com/) (`n = 51`) · [`Math-AI-Caltech/hadamard-maxdet`](https://github.com/Math-AI-Caltech/hadamard-maxdet) · [`elder-plinius/V3R1T4S`](https://github.com/elder-plinius/V3R1T4S) · [`teorth/optimizationproblems`](https://github.com/teorth/optimizationproblems).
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
