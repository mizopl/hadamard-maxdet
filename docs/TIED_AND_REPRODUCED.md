# Hadamard-Inequivalent Tied Matrices & Independent Reproductions

Back to [README.md](../README.md).

## Hadamard-Inequivalent Matrices Attaining Existing Open Records (19 Non-Isomorphic Classes)

<sub>These constructions attained the exact Nov 2026 best-known determinant $D_{\text{norm}} = D_{\text{rec}}$ (and are therefore <b>not</b> counted among the 8 strict Nov 2026 improvements in <a href="../README.md"><code>README.md</code></a>), while establishing provably distinct Hadamard equivalence classes under signed row/column permutations and matrix transposition ($P_1 Y P_2$ and $P_1 Y^T P_2$). Five orders (<code>51, 53, 55, 65, 73</code>) have since been strictly surpassed in the Dec 2026 community refresh (flagged <code>superseded_in_catalog: true</code> in <a href="../catalog/tied_constructions.json"><code>catalog/tied_constructions.json</code></a>).</sub>

| n | Tied Record Holder | D<sub>norm</sub> | Witness | Invariant Proof (vs Y &amp; Y<sup>T</sup>) | Constructive Formula |
| ---: | :--- | ---: | :---: | :--- | :--- |
| **29** | B. Solomon (2002) | 320 · 7<sup>12</sup> | [tied_n029.txt](../matrices/we_star_2026/tied_n029.txt) | `4-profile mod T (5efebc67 != d96603a3)` | Algebraic PaleyII_13 Hadamard core H_28 + doubly 3-normalized [OS-2] border on R=(0, 2, 4... |
| **34** | W. P. Orrick (2005) | 256 · 8<sup>15</sup> | [tied_n034.txt](../matrices/we_star_2026/tied_n034.txt) | `4-profile mod T (e1454ea9 != 84bae9ac)` | Constructed 2-bordered 2-circulant ([[H_2, J, K], [J^T, A, B], [K^T, B^T, -A^T]]) (block ... |
| **49** | B. Solomon & W. P. Orrick (2003) | 96 · 12<sup>23</sup> | [tied_n049.txt](../matrices/we_star_2026/tied_n049.txt) | `2-point Gram (cbdf9764 != b2180b74)` | Switched/algebraic DisjointClosedFour_Hcat_s0 Hadamard core H_48 + [OS-1] border on tripl... |
| **51** | Butbaia, Gukov et al. (2026) | 1.7776 × 10<sup>28</sup> | [tied_n051.txt](../matrices/we_star_2026/tied_n051.txt) | `4-profile mod T (7fa6a09f != f63cd8da)` | Cold-constructed 1-bordered symmetric-skew 2-circulant Type 2 ([[A, B, -j], [B, A^T, j], ... |
| **53** | Orrick, Solomon et al. (2003) | 105 · 13<sup>25</sup> | [tied_n053.txt](../matrices/we_star_2026/tied_n053.txt) | `2-point Gram (39dc1c4e != 9fa9751b)` | Cold-constructed Asymmetric Goethals-Seidel Hadamard core H_52 (4x13 blocks) + [OS-1] bor... |
| **55** | T. Rokicki; Kazmenko & Trofimov (2005) | 2.2572 × 10<sup>31</sup> | [tied_n055.txt](../matrices/we_star_2026/tied_n055.txt) | `4-profile mod T (498f9db7 != 897c2c09)` | Cold-constructed 1-bordered 2-circulant Type 1 ([[+1, j^T, -j^T], [j, A, B], [-j, B^T, -A... |
| **58** | T. Rokicki; Kazmenko & Trofimov (2005) | 6.5774 × 10<sup>33</sup> | [tied_n058.txt](../matrices/we_star_2026/tied_n058.txt) | `4-profile mod T (286ef9da != bc7ddaea)` | Cold-constructed unbordered 2-circulant [[A, B], [-B^T, A^T]] of block size m=29 via scal... |
| **65** | W. P. Orrick & B. Solomon (2003) | 148 · 16<sup>31</sup> | [tied_n065.txt](../matrices/we_star_2026/tied_n065.txt) | `2-point Gram (a86dd032 != 66ed6048)` | Switched/algebraic DisjointClosedFour_Hcat_s0 Hadamard core H_64 + [OS-1] border on tripl... |
| **67** | T. Rokicki (2005) | 1.1400 × 10<sup>41</sup> | [tied_n067.txt](../matrices/we_star_2026/tied_n067.txt) | `4-profile mod T (8c0b4faf != ad98b8b8)` | Cold-constructed 1-bordered 2-circulant Type 1 ([[+1, j^T, -j^T], [j, A, B], [-j, B^T, -A... |
| **69** | Orrick, Solomon et al. (2003) | 155 · 17<sup>33</sup> | [tied_n069.txt](../matrices/we_star_2026/tied_n069.txt) | `2-point Gram (96a76a74 != 73d9af27)` | Cold-constructed Asymmetric Goethals-Seidel Hadamard core H_68 (4x17 blocks) + [OS-1] bor... |
| **70** | W. P. Orrick & T. Rokicki (2005) | 1156 · 17<sup>33</sup> | [tied_n070.txt](../matrices/we_star_2026/tied_n070.txt) | `4-profile mod T (f4c9643a != 81fe1930)` | Constructed 2-bordered 2-circulant ([[H_2, J, K], [J^T, A, B], [K^T, B^T, -A^T]]) (block ... |
| **71** | T. Rokicki (2005) | 31,186,944 · 17<sup>30</sup> | [tied_n071.txt](../matrices/we_star_2026/tied_n071.txt) | `4-profile mod T (7ba4d457 != 88f85663)` | Constructed 1-bordered 2-circulant Type 3 ([[A, B, -j], [B^T, -A^T, j], [-j^T, -j^T, -1]]... |
| **73** | B. Solomon & W. P. Orrick (2003) | 174 · 18<sup>35</sup> | [tied_n073.txt](../matrices/we_star_2026/tied_n073.txt) | `2-point Gram (7fdaf7b1 != 1786d082)` | Switched/algebraic DisjointClosedFour_Hcat_s0 Hadamard core H_72 + [OS-1] border on tripl... |
| **75** | T. Rokicki (2005) | 6.1512 × 10<sup>47</sup> | [tied_n075.txt](../matrices/we_star_2026/tied_n075.txt) | `4-profile mod T (f0f13f50 != aa8b36e8)` | Cold-constructed 1-bordered 2-circulant Type 1 ([[+1, j^T, -j^T], [j, A, B], [-j, B^T, -A... |
| **77** | B. Solomon & W. P. Orrick (2003) | 183 · 19<sup>37</sup> | [tied_n077.txt](../matrices/we_star_2026/tied_n077.txt) | `2-point Gram (9de1db65 != 51bd9df8)` | Cold-constructed Asymmetric Goethals-Seidel Hadamard core H_76 (4x19 blocks) + [OS-1] bor... |
| **79** | T. Rokicki (2005) | 1.6796 × 10<sup>51</sup> | [tied_n079.txt](../matrices/we_star_2026/tied_n079.txt) | `4-profile mod T (56be81f7 != 163d0aa0)` | Cold-constructed 1-bordered 2-circulant Type 1 ([[+1, j^T, -j^T], [j, A, B], [-j, B^T, -A... |
| **83** | T. Rokicki (2005) | 5.0710 × 10<sup>54</sup> | [tied_n083.txt](../matrices/we_star_2026/tied_n083.txt) | `4-profile mod T (b2f1ed80 != 8ffe7090)` | Constructed 1-bordered 2-circulant Type 3 ([[A, B, -j], [B^T, -A^T, j], [-j^T, -j^T, -1]]... |
| **87** | T. Rokicki (2005) | 1.6851 × 10<sup>58</sup> | [tied_n087.txt](../matrices/we_star_2026/tied_n087.txt) | `4-profile mod T (0dcf6624 != 0c271884)` | Cold-constructed 1-bordered 2-circulant Type 0 ([[-1, j^T, -j^T], [j, A, B], [-j, B^T, -A... |
| **106** | W. P. Orrick (2005) | 2704 · 26<sup>51</sup> | [tied_n106.txt](../matrices/we_star_2026/tied_n106.txt) | `2-point Gram (8fc5de8f != a9a15cca)` | Exact 1-cell neutral plateau unfreezing breaking 2-circulant symmetry of 2-bordered 2-cir... |
</details>

## Independent Algebraic Cold-Reproductions of Existing Open Records (8 Witnesses)

- **n = 78** (confirms T. Rokicki (2005)): [tied_n078.txt](../matrices/we_star_2026/tied_n078.txt): Transposed-chirality 2-circulant (A, B^T) realization of 2-bordered 2-circulant ([[H_2, J, K], [J^T, A...
- **n = 94** (confirms T. Rokicki (2005)): [tied_n094.txt](../matrices/we_star_2026/tied_n094.txt): Transposed-chirality 2-circulant (A, B^T) realization of 2-bordered 2-circulant ([[H_2, J, K], [J^T, A...
- **n = 95** (confirms T. Rokicki (2005)): [tied_n095.txt](../matrices/we_star_2026/tied_n095.txt): Transposed-chirality 2-circulant (A, B^T) realization of 1-bordered 2-circulant Type 0 ([[-1, j^T, -j^...
- **n = 103** (confirms Butbaia, Gukov et al. (Caltech) (2026)): [tied_n103.txt](../matrices/we_star_2026/tied_n103.txt): Transposed-chirality 2-circulant (A, B^T) realization of 1-bordered 2-circulant Type 1 ([[+1, j^T, -j^...
- **n = 107** (confirms Butbaia, Gukov et al. (Caltech) (2026)): [tied_n107.txt](../matrices/we_star_2026/tied_n107.txt): Transposed-chirality 2-circulant (A, B^T) realization of 1-bordered 2-circulant Type 1 ([[+1, j^T, -j^...
- **n = 111** (confirms Butbaia, Gukov et al. (Caltech) (2026)): [tied_n111.txt](../matrices/we_star_2026/tied_n111.txt): Transposed-chirality 2-circulant (A, B^T) realization of 1-bordered 2-circulant Type 3 ([[A, B, -j], [...
- **n = 115** (confirms Butbaia, Gukov et al. (Caltech) (2026)): [tied_n115.txt](../matrices/we_star_2026/tied_n115.txt): Transposed-chirality 2-circulant (A, B^T) realization of 1-bordered 2-circulant Type 1 ([[+1, j^T, -j^...
- **n = 119** (confirms Butbaia, Gukov et al. (Caltech) (2026)): [tied_n119.txt](../matrices/we_star_2026/tied_n119.txt): Transposed-chirality 2-circulant (A, B^T) realization of 1-bordered 2-circulant Type 3 ([[A, B, -j], [...
</details>
