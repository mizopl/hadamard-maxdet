# Best Known Lower Bounds on All 50 Open Orders (23 <= n <= 119)

Back to [README.md](../README.md). Full 120-order table: [CATALOG_N1_TO_120.md](CATALOG_N1_TO_120.md). Machine-readable data: [`catalog/hadamard_maxdet_n1_to_120.csv`](../catalog/hadamard_maxdet_n1_to_120.csv) and [`catalog/hadamard_maxdet_n1_to_120.json`](../catalog/hadamard_maxdet_n1_to_120.json).

Grouped by residue class $n \bmod 4$ so that $R(n) = |\det X| / B_{\text{class}}(n)$ is compared against a single upper-bound formula within each table (all 50 rows verified from linked `{-1, +1}` matrices by [`verify.py`](../verify.py); witnesses marked **`*`** have a verified block-circulant core).

> **Note on `n = 27` and `n = 29`:** H. Huang (`doi:10.5281/zenodo.25514678`, Dec 2026) posted a Lean 4.36.0 preprint proving optimality of the current `n = 27` and `n = 29` witnesses. Pending independent kernel audit inside this repository, both orders remain listed below with their verified explicit witnesses.

### 3.1 Orders n ≡ 1 (mod 4): Barba Regime (19 Open Orders)

*Upper bound: $B_1(n) = \sqrt{2n - 1}\, (n - 1)^{(n - 1)/2}$. Factored entries take the form $c \cdot k^e$ with $k = (n - 1)/4$.*

| n | D<sub>norm</sub> | Factored Form | R = \|det\|/B | Record Holder | Year | Witness |
| ---: | ---: | :--- | ---: | :--- | :---: | :---: |
| **29** | 4.4292 × 10<sup>12</sup> | 320 · 7<sup>12</sup> | 0.8650 | B. Solomon | 2002 | [n029.txt](../matrices/literature_witnesses/n029.txt) |
| **33** | 1.9395 × 10<sup>15</sup> | 441 · 8<sup>14</sup> | 0.8547 | B. Solomon | 2002 | [n033.txt](../matrices/literature_witnesses/n033.txt) |
| **45** | **6.7093 × 10<sup>23</sup>** | - | **0.8737** | **Marcel Koza** (+1.87%) | **2026** | [n045.txt](../matrices/community_2026/n045.txt) |
| **49** | 6.3597 × 10<sup>26</sup> | 96 · 12<sup>23</sup> | 0.8123 | B. Solomon & W. P. Orrick | 2003 | [n049.txt](../matrices/literature_witnesses/n049.txt) |
| **53** | **7.5666 × 10<sup>29</sup>** | **1394 · 13<sup>24</sup>** | **0.8050** | **Marcel Koza** (+2.12%) | **2026** | [n053.txt](../matrices/community_2026/n053.txt) |
| **57** | 1.1730 × 10<sup>33</sup> | 133 · 14<sup>27</sup> | 0.8937 | J.-C. Meyrignac & B. Felgenhauer | 2005 | [n057.txt](../matrices/literature_witnesses/n057.txt) |
| **65** | **3.2327 × 10<sup>39</sup>** | **152 · 16<sup>31</sup>** | **0.8364** | **Jasdeep Ahluwalia** (+2.70%) | **2026** | [n065.txt](../matrices/community_2026/n065.txt) |
| **69** | 6.2394 × 10<sup>42</sup> | 155 · 17<sup>33</sup> | 0.7790 | Orrick, Solomon, Dowdeswell & Smith | 2003 | [n069.txt](../matrices/literature_witnesses/n069.txt) |
| **73** | **1.5653 × 10<sup>46</sup>** | **182 · 18<sup>35</sup>** | **0.8397** | **Josh Hurst** (+4.60%) | **2026** | [n073.txt](../matrices/community_2026/n073.txt) |
| **77** | 3.7699 × 10<sup>49</sup> | 183 · 19<sup>37</sup> | 0.7787 | B. Solomon & W. P. Orrick | 2003 | [n077.txt](../matrices/literature_witnesses/n077.txt) |
| **81** | **1.1215 × 10<sup>53</sup>** | **204 · 20<sup>39</sup>** | **0.8039** | **Ivan Besevic** (+2.00%) | **2026** | [n081.txt](../matrices/community_2026/n081.txt) |
| **85** | 3.4902 × 10<sup>56</sup> | 4509 · 21<sup>40</sup> | 0.7865 | B. Solomon & W. P. Orrick | 2003 | [n085.txt](../matrices/literature_witnesses/n085.txt) |
| **89** | **1.2187 × 10<sup>60</sup>** | **230 · 22<sup>43</sup>** | **0.7858** | **Jasdeep Ahluwalia** (+1.77%) | **2026** | [n089.txt](../matrices/community_2026/n089.txt) |
| **93** | **4.6443 × 10<sup>63</sup>** | **245 · 23<sup>45</sup>** | **0.7832** | **Jasdeep Ahluwalia** (+0.82%) | **2026** | [n093.txt](../matrices/community_2026/n093.txt) |
| **97** | **1.9567 × 10<sup>67</sup>** | **264 · 24<sup>47</sup>** | **0.7918** | **we* (@mizopl)** (+3.12%) | **2026** | [n097.txt](../matrices/we_star_2026/n097.txt) |
| **101** | **9.6254 × 10<sup>70</sup>** | **7626 · 25<sup>48</sup>** | **0.8606** | **we* (@mizopl)** (+7.26%) | **2026** | [n101.txt](../matrices/we_star_2026/n101.txt) |
| **105** | **4.2854 × 10<sup>74</sup>** | **294 · 26<sup>51</sup>** | **0.7822** | **Jasdeep Ahluwalia** (+3.12%) | **2026** | [n105.txt](../matrices/community_2026/n105.txt) |
| **109** | **2.2940 × 10<sup>78</sup>** | **315 · 27<sup>53</sup>** | **0.7920** | **Ivan Besevic** (+1.94%) | **2026** | [n109.txt](../matrices/community_2026/n109.txt) |
| **117** | **7.7070 × 10<sup>85</sup>** | **339 · 29<sup>57</sup>** | **0.7658** | **Jasdeep Ahluwalia** (+1.19%) | **2026** | [n117.txt](../matrices/community_2026/n117.txt) |

### 3.2 Orders n ≡ 2 (mod 4): Ehlich-Wojtas Regime (6 Open Orders)

*Upper bound: $B_2(n) = 2(n - 1)(n - 2)^{(n - 2)/2}$. All other 24 orders $n \equiv 2 \pmod 4$ up to $118$ are proven optimal.*

| n | D<sub>norm</sub> | Factored Form | R = \|det\|/B | Record Holder | Year | Witness |
| ---: | ---: | :--- | ---: | :--- | :---: | :---: |
| **34** | 9.0072 × 10<sup>15</sup> | 256 · 8<sup>15</sup> | 0.9697 | W. P. Orrick | 2005 | [n034.txt](../matrices/literature_witnesses/n034.txt)* |
| **58** | 6.5774 × 10<sup>33</sup> | - | 0.9345 | T. Rokicki; Kazmenko & Trofimov | 2005 | [n058.txt](../matrices/literature_witnesses/n058.txt)* |
| **70** | 4.6534 × 10<sup>43</sup> | 1156 · 17<sup>33</sup> | 0.9855 | W. P. Orrick & T. Rokicki | 2005 | [n070.txt](../matrices/literature_witnesses/n070.txt)* |
| **78** | 2.9042 × 10<sup>50</sup> | - | 0.9636 | T. Rokicki | 2005 | [n078.txt](../matrices/literature_witnesses/n078.txt)* |
| **94** | 3.9312 × 10<sup>64</sup> | - | 0.9695 | T. Rokicki | 2005 | [n094.txt](../matrices/literature_witnesses/n094.txt)* |
| **106** | 3.9414 × 10<sup>75</sup> | 2704 · 26<sup>51</sup> | 0.9905 | W. P. Orrick | 2005 | [n106.txt](../matrices/literature_witnesses/n106.txt)* |

### 3.3 Orders n ≡ 3 (mod 4): Ehlich Block-Gram Regime (25 Open Orders)

*Upper bound: Ehlich $s$-block Gram bound ($s = 6$ for $23 \le n \le 59$, $s = 7$ for $63 \le n \le 119$).*

| n | D<sub>norm</sub> | Factored Form | R = \|det\|/B | Record Holder | Year | Witness |
| ---: | ---: | :--- | ---: | :--- | :---: | :---: |
| **23** | 6.6267 × 10<sup>8</sup> | 662,671,875 | 0.9320 | Dowdeswell, Neubauer, Solomon & Tumer | 2004 | [n023.txt](../matrices/literature_witnesses/n023.txt) |
| **27** | 1.9809 × 10<sup>11</sup> | 546 · 6<sup>11</sup> | 0.9673 | H. Tamura | 2005 | [n027.txt](../matrices/literature_witnesses/n027.txt) |
| **31** | 7.5961 × 10<sup>13</sup> | 784 · 7<sup>13</sup> | 0.9561 | H. Tamura | 2005 | [n031.txt](../matrices/literature_witnesses/n031.txt) |
| **35** | 3.7436 × 10<sup>16</sup> | 1064 · 8<sup>15</sup> | 0.9379 | H. Tamura | 2011 | [n035.txt](../matrices/literature_witnesses/n035.txt) |
| **39** | 2.4015 × 10<sup>19</sup> | 1440 · 9<sup>17</sup> | 0.9527 | H. Tamura | 2011 | [n039.txt](../matrices/literature_witnesses/n039.txt) |
| **43** | 1.8900 × 10<sup>22</sup> | 1890 · 10<sup>19</sup> | 0.9663 | H. Tamura | 2011 | [n043.txt](../matrices/literature_witnesses/n043.txt) |
| **47** | 1.6888 × 10<sup>25</sup> | 3,037,500 · 11<sup>18</sup> | 0.9239 | Orrick, Solomon, Dowdeswell & Smith | 2003 | [n047.txt](../matrices/literature_witnesses/n047.txt) |
| **51** | **1.9480 × 10<sup>28</sup>** | - | **0.9617** | **kgrey (EinsteinArena #3075)** (+9.58%) | **2026** | [n051.txt](../matrices/community_2026/n051.txt) |
| **55** | **2.4034 × 10<sup>31</sup>** | **575,605 · 13<sup>23</sup>** | **0.9150** | **Finley Heederik** (+6.47%) | **2026** | [n055.txt](../matrices/community_2026/n055.txt) |
| **59** | 3.8031 × 10<sup>34</sup> | 4312 · 14<sup>27</sup> | 0.9653 | H. Tamura | 2005 | [n059.txt](../matrices/literature_witnesses/n059.txt) |
| **63** | 6.5387 × 10<sup>37</sup> | 5115 · 15<sup>29</sup> | 0.9662 | H. Tamura | 2011 | [n063.txt](../matrices/literature_witnesses/n063.txt) |
| **67** | 1.1400 × 10<sup>41</sup> | - | 0.8635 | T. Rokicki | 2005 | [n067.txt](../matrices/literature_witnesses/n067.txt)* |
| **71** | 2.5553 × 10<sup>44</sup> | 31,186,944 · 17<sup>30</sup> | 0.8804 | T. Rokicki | 2005 | [n071.txt](../matrices/literature_witnesses/n071.txt) |
| **75** | 6.1512 × 10<sup>47</sup> | - | 0.8613 | T. Rokicki | 2005 | [n075.txt](../matrices/literature_witnesses/n075.txt)* |
| **79** | 1.6796 × 10<sup>51</sup> | - | 0.8591 | T. Rokicki | 2005 | [n079.txt](../matrices/literature_witnesses/n079.txt) |
| **83** | 5.0710 × 10<sup>54</sup> | - | 0.8561 | T. Rokicki | 2005 | [n083.txt](../matrices/literature_witnesses/n083.txt)* |
| **87** | 1.6851 × 10<sup>58</sup> | - | 0.8527 | T. Rokicki | 2005 | [n087.txt](../matrices/literature_witnesses/n087.txt)* |
| **91** | 6.1448 × 10<sup>61</sup> | - | 0.8501 | T. Rokicki | 2005 | [n091.txt](../matrices/literature_witnesses/n091.txt) |
| **95** | 2.4387 × 10<sup>65</sup> | - | 0.8447 | T. Rokicki | 2005 | [n095.txt](../matrices/literature_witnesses/n095.txt)* |
| **99** | 1.0657 × 10<sup>69</sup> | - | 0.8496 | T. Rokicki | 2005 | [n099.txt](../matrices/literature_witnesses/n099.txt) |
| **103** | **4.9829 × 10<sup>72</sup>** | - | **0.8433** | **Butbaia, Gukov et al. (Caltech)** (+0.00004%) | **2026** | [n103.txt](../matrices/literature_witnesses/n103.txt)* |
| **107** | **2.5405 × 10<sup>76</sup>** | - | **0.8445** | **Butbaia, Gukov et al. (Caltech)** (+0.44%) | **2026** | [n107.txt](../matrices/literature_witnesses/n107.txt)* |
| **111** | **1.3978 × 10<sup>80</sup>** | - | **0.8469** | **Butbaia, Gukov et al. (Caltech)** (+1.26%) | **2026** | [n111.txt](../matrices/literature_witnesses/n111.txt)* |
| **115** | **8.2608 × 10<sup>83</sup>** | - | **0.8488** | **Butbaia, Gukov et al. (Caltech)** (+1.83%) | **2026** | [n115.txt](../matrices/literature_witnesses/n115.txt)* |
| **119** | **5.2308 × 10<sup>87</sup>** | - | **0.8503** | **Butbaia, Gukov et al. (Caltech)** (+2.12%) | **2026** | [n119.txt](../matrices/literature_witnesses/n119.txt)* |
