# Complete 120-Order Hadamard Maximal Determinant Table (1 <= n <= 120)

Back to [README.md](../README.md). Open orders grouped by residue class: [OPEN_ORDERS.md](OPEN_ORDERS.md). Bibliographic keys (`Syl1867` through `WE2026`) resolve in [`catalog/references.bib`](../catalog/references.bib).

<sub><code>*</code> on <code>n</code> marks dyadic Sylvester / Walsh–Hadamard orders (<i>n</i> = 2<sup><i>m</i></sup>, fast <i>O</i>(<i>n</i> log <i>n</i>) butterfly); <code>*</code> on <code>Witness</code> marks open-order matrices with a verified block-circulant core.</sub>

| n | mod 4 | Status | D<sub>norm</sub> | Factored Form | R = \|det\|/B | Attribution | Year | Ref | Witness |
| ---: | :---: | :---: | ---: | :--- | ---: | :--- | :---: | :---: | :---: |
| 1* | 1 | OPT | 1 | 1 | 1.0000 | Sylvester | 1867 | Syl1867 | - |
| 2* | 2 | OPT | 1 | 1 | 1.0000 | Sylvester | 1867 | Syl1867 | - |
| 3 | 3 | OPT | 1 | 1 | 1.0000 | Sylvester; Williamson | 1867 | Syl1867 | - |
| 4* | 0 | OPT | 2 | 2 | 1.0000 | Sylvester (Hadamard) | 1867 | Syl1867 | - |
| 5 | 1 | OPT | 3 | 3 | 1.0000 | Mood (Barba bound) | 1946 | Moo1946 | - |
| 6 | 2 | OPT | 5 | 5 | 1.0000 | Ehlich (EW bound) | 1964 | Ehl1964a | - |
| 7 | 3 | OPT | 9 | 9 | 0.9820 | Williamson | 1946 | Wil1946 | - |
| 8* | 0 | OPT | 32 | 32 | 1.0000 | Sylvester (Hadamard) | 1867 | Syl1867 | - |
| 9 | 1 | OPT | 56 | 56 | 0.8489 | Ehlich | 1964 | Ehl1964a | - |
| 10 | 2 | OPT | 144 | 144 | 1.0000 | Ehlich (EW bound) | 1964 | Ehl1964a | - |
| 11 | 3 | OPT | 320 | 320 | 0.9449 | Ehlich | 1964 | Ehl1964b | - |
| 12 | 0 | OPT | 1,458 | 1,458 | 1.0000 | Hadamard | 1893 | Had1893 | - |
| 13 | 1 | OPT | 3,645 | 3,645 | 1.0000 | Raghavarao (Barba bound) | 1959 | Rag1959 | - |
| 14 | 2 | OPT | 9,477 | 9,477 | 1.0000 | Ehlich (EW bound) | 1964 | Ehl1964a | - |
| 15 | 3 | OPT | 25,515 | 25,515 | 0.9707 | Ehlich & Zeller; opt. Orrick | 2005 | Orr2005b | - |
| 16* | 0 | OPT | 131,072 | 131,072 | 1.0000 | Sylvester (Hadamard) | 1867 | Syl1867 | - |
| 17 | 1 | OPT | 327,680 | 327,680 | 0.8704 | Moyssiadis & Kounias | 1982 | MK1982 | - |
| 18 | 2 | OPT | 1.1141 × 10<sup>6</sup> | 1,114,112 | 1.0000 | Ehlich (EW bound) | 1964 | Ehl1964a | - |
| 19 | 3 | OPT | 3.4120 × 10<sup>6</sup> | 3,411,968 | 0.9750 | Cohn (1989); opt. Brent et al. | 2011 | BOOZ2011 | - |
| 20 | 0 | OPT | 1.9531 × 10<sup>7</sup> | 19,531,250 | 1.0000 | Hadamard | 1893 | Had1893 | - |
| 21 | 1 | OPT | 5.6641 × 10<sup>7</sup> | 56,640,625 | 0.9058 | Chadjipantelis, Kounias et al. | 1987 | CKM1987 | - |
| 22 | 2 | OPT | 1.9531 × 10<sup>8</sup> | 195,312,500 | 0.9524 | Chasiotis, Kounias & Farmakis | 2018 | CKF2018 | - |
| 23 | 3 | OPEN | 6.6267 × 10<sup>8</sup> | 662,671,875 | 0.9320 | Dowdeswell, Neubauer et al. | 2004 | DNST2004 | [txt](../matrices/literature_witnesses/n023.txt) |
| 24 | 0 | OPT | 4.3536 × 10<sup>9</sup> | 12 · 6<sup>11</sup> | 1.0000 | Paley / Williamson (Hadamard) | 1933 | Pal1933 | - |
| 25 | 1 | OPT | 1.5237 × 10<sup>10</sup> | 42 · 6<sup>11</sup> | 1.0000 | Brouwer (Barba bound) | 1983 | Bro1983 | - |
| 26 | 2 | OPT | 5.4420 × 10<sup>10</sup> | 150 · 6<sup>11</sup> | 1.0000 | Ehlich (EW bound) | 1964 | Ehl1964a | - |
| 27 | 3 | OPEN | 1.9809 × 10<sup>11</sup> | 546 · 6<sup>11</sup> | 0.9673 | H. Tamura | 2005 | Tam2005 | [txt](../matrices/literature_witnesses/n027.txt) |
| 28 | 0 | OPT | 1.3564 × 10<sup>12</sup> | 14 · 7<sup>13</sup> | 1.0000 | Paley / Williamson (Hadamard) | 1933 | Pal1933 | - |
| 29 | 1 | OPEN | 4.4292 × 10<sup>12</sup> | 320 · 7<sup>12</sup> | 0.8650 | B. Solomon | 2002 | Sol2002 | [txt](../matrices/literature_witnesses/n029.txt) |
| 30 | 2 | OPT | 1.9668 × 10<sup>13</sup> | 203 · 7<sup>13</sup> | 1.0000 | Ehlich (EW bound) | 1964 | Ehl1964a | - |
| 31 | 3 | OPEN | 7.5961 × 10<sup>13</sup> | 784 · 7<sup>13</sup> | 0.9561 | H. Tamura | 2005 | Tam2005 | [txt](../matrices/literature_witnesses/n031.txt) |
| 32* | 0 | OPT | 5.6295 × 10<sup>14</sup> | 16 · 8<sup>15</sup> | 1.0000 | Sylvester (Hadamard) | 1867 | Syl1867 | - |
| 33 | 1 | OPEN | 1.9395 × 10<sup>15</sup> | 441 · 8<sup>14</sup> | 0.8547 | B. Solomon | 2002 | Sol2002 | [txt](../matrices/literature_witnesses/n033.txt) |
| 34 | 2 | OPEN | 9.0072 × 10<sup>15</sup> | 256 · 8<sup>15</sup> | 0.9697 | W. P. Orrick | 2005 | Orr2005 | [txt](../matrices/literature_witnesses/n034.txt)* |
| 35 | 3 | OPEN | 3.7436 × 10<sup>16</sup> | 1064 · 8<sup>15</sup> | 0.9379 | H. Tamura | 2011 | Tam2011 | [txt](../matrices/literature_witnesses/n035.txt) |
| 36 | 0 | OPT | 3.0019 × 10<sup>17</sup> | 18 · 9<sup>17</sup> | 1.0000 | Paley / Williamson (Hadamard) | 1933 | Pal1933 | - |
| 37 | 1 | OPT | 1.2008 × 10<sup>18</sup> | 72 · 9<sup>17</sup> | 0.9363 | Brent, Orrick et al. | 2011 | BOOZ2011 | - |
| 38 | 2 | OPT | 5.5535 × 10<sup>18</sup> | 333 · 9<sup>17</sup> | 1.0000 | Ehlich (EW bound) | 1964 | Ehl1964a | - |
| 39 | 3 | OPEN | 2.4015 × 10<sup>19</sup> | 1440 · 9<sup>17</sup> | 0.9527 | H. Tamura | 2011 | Tam2011 | [txt](../matrices/literature_witnesses/n039.txt) |
| 40 | 0 | OPT | 2.0000 × 10<sup>20</sup> | 20 · 10<sup>19</sup> | 1.0000 | Paley / Williamson (Hadamard) | 1933 | Pal1933 | - |
| 41 | 1 | OPT | 9.0000 × 10<sup>20</sup> | 90 · 10<sup>19</sup> | 1.0000 | Bridges, Hall & Hayden; van Trung | 1981 | BHH1981 | - |
| 42 | 2 | OPT | 4.1000 × 10<sup>21</sup> | 410 · 10<sup>19</sup> | 1.0000 | Yang (EW bound) | 1968 | Yan1968 | - |
| 43 | 3 | OPEN | 1.8900 × 10<sup>22</sup> | 1890 · 10<sup>19</sup> | 0.9663 | H. Tamura | 2011 | Tam2011 | [txt](../matrices/literature_witnesses/n043.txt) |
| 44 | 0 | OPT | 1.6281 × 10<sup>23</sup> | 22 · 11<sup>21</sup> | 1.0000 | Paley / Williamson (Hadamard) | 1933 | Pal1933 | - |
| 45 | 1 | OPEN | 6.5862 × 10<sup>23</sup> | 89 · 11<sup>21</sup> | 0.8576 | Brent, Orrick et al. | 2009 | BOOZ2011 | [txt](../matrices/literature_witnesses/n045.txt) |
| 46 | 2 | OPT | 3.6631 × 10<sup>24</sup> | 495 · 11<sup>21</sup> | 1.0000 | Yang (EW bound) | 1968 | Yan1968 | - |
| 47 | 3 | OPEN | 1.6888 × 10<sup>25</sup> | 3,037,500 · 11<sup>18</sup> | 0.9239 | Orrick, Solomon et al. | 2003 | OSDS2003 | [txt](../matrices/literature_witnesses/n047.txt) |
| 48 | 0 | OPT | 1.5899 × 10<sup>26</sup> | 24 · 12<sup>23</sup> | 1.0000 | Paley / Williamson (Hadamard) | 1933 | Pal1933 | - |
| 49 | 1 | OPEN | 6.3597 × 10<sup>26</sup> | 96 · 12<sup>23</sup> | 0.8123 | B. Solomon & W. P. Orrick | 2003 | OS2007 | [txt](../matrices/literature_witnesses/n049.txt) |
| 50 | 2 | OPT | 3.8953 × 10<sup>27</sup> | 588 · 12<sup>23</sup> | 1.0000 | Yang (EW bound) | 1968 | Yan1968 | - |
| 51 | 3 | OPEN | 1.7776 × 10<sup>28</sup> | - | 0.8776 | Butbaia, Gukov et al. | 2026 | BG2026 | [txt](../matrices/literature_witnesses/n051.txt)* |
| 52 | 0 | OPT | 1.8347 × 10<sup>29</sup> | 26 · 13<sup>25</sup> | 1.0000 | Paley / Williamson (Hadamard) | 1933 | Pal1933 | - |
| 53 | 1 | OPEN | 7.4092 × 10<sup>29</sup> | 105 · 13<sup>25</sup> | 0.7882 | Orrick, Solomon et al. | 2003 | OSDS2003 | [txt](../matrices/literature_witnesses/n053.txt) |
| 54 | 2 | OPT | 4.8619 × 10<sup>30</sup> | 689 · 13<sup>25</sup> | 1.0000 | Yang (EW bound) | 1968 | Yan1968 | - |
| 55 | 3 | OPEN | 2.2572 × 10<sup>31</sup> | - | 0.8593 | T. Rokicki; Kazmenko & Trofimov | 2005 | Rok2005 | [txt](../matrices/literature_witnesses/n055.txt) |
| 56 | 0 | OPT | 2.4695 × 10<sup>32</sup> | 28 · 14<sup>27</sup> | 1.0000 | Paley / Williamson (Hadamard) | 1933 | Pal1933 | - |
| 57 | 1 | OPEN | 1.1730 × 10<sup>33</sup> | 133 · 14<sup>27</sup> | 0.8937 | J.-C. Meyrignac & B. Felgenhauer | 2005 | Mey2005 | [txt](../matrices/literature_witnesses/n057.txt) |
| 58 | 2 | OPEN | 6.5774 × 10<sup>33</sup> | - | 0.9345 | T. Rokicki; Kazmenko & Trofimov | 2005 | Rok2005 | [txt](../matrices/literature_witnesses/n058.txt)* |
| 59 | 3 | OPEN | 3.8031 × 10<sup>34</sup> | 4312 · 14<sup>27</sup> | 0.9653 | H. Tamura | 2005 | Tam2005 | [txt](../matrices/literature_witnesses/n059.txt) |
| 60 | 0 | OPT | 3.8350 × 10<sup>35</sup> | 30 · 15<sup>29</sup> | 1.0000 | Paley / Williamson (Hadamard) | 1933 | Pal1933 | - |
| 61 | 1 | OPT | 2.1093 × 10<sup>36</sup> | 165 · 15<sup>29</sup> | 1.0000 | Brouwer (Barba bound) | 1983 | Bro1983 | - |
| 62 | 2 | OPT | 1.1697 × 10<sup>37</sup> | 915 · 15<sup>29</sup> | 1.0000 | Yang (EW bound) | 1968 | Yan1968 | - |
| 63 | 3 | OPEN | 6.5387 × 10<sup>37</sup> | 5115 · 15<sup>29</sup> | 0.9662 | H. Tamura | 2011 | Tam2011 | [txt](../matrices/literature_witnesses/n063.txt) |
| 64* | 0 | OPT | 6.8056 × 10<sup>38</sup> | 32 · 16<sup>31</sup> | 1.0000 | Sylvester (Hadamard) | 1867 | Syl1867 | - |
| 65 | 1 | OPEN | 3.1476 × 10<sup>39</sup> | 148 · 16<sup>31</sup> | 0.8144 | W. P. Orrick & B. Solomon | 2003 | OS2007 | [txt](../matrices/literature_witnesses/n065.txt) |
| 66 | 2 | OPT | 2.2118 × 10<sup>40</sup> | 1040 · 16<sup>31</sup> | 1.0000 | Yang (EW bound) | 1968 | Yan1968 | - |
| 67 | 3 | OPEN | 1.1400 × 10<sup>41</sup> | - | 0.8635 | T. Rokicki | 2005 | Rok2005 | [txt](../matrices/literature_witnesses/n067.txt)* |
| 68 | 0 | OPT | 1.3687 × 10<sup>42</sup> | 34 · 17<sup>33</sup> | 1.0000 | Paley / Williamson (Hadamard) | 1933 | Pal1933 | - |
| 69 | 1 | OPEN | 6.2394 × 10<sup>42</sup> | 155 · 17<sup>33</sup> | 0.7790 | Orrick, Solomon et al. | 2003 | OSDS2003 | [txt](../matrices/literature_witnesses/n069.txt) |
| 70 | 2 | OPEN | 4.6534 × 10<sup>43</sup> | 1156 · 17<sup>33</sup> | 0.9855 | W. P. Orrick & T. Rokicki | 2005 | Orr2005 | [txt](../matrices/literature_witnesses/n070.txt)* |
| 71 | 3 | OPEN | 2.5553 × 10<sup>44</sup> | 31,186,944 · 17<sup>30</sup> | 0.8804 | T. Rokicki | 2005 | Rok2005 | [txt](../matrices/literature_witnesses/n071.txt) |
| 72 | 0 | OPT | 3.0963 × 10<sup>45</sup> | 36 · 18<sup>35</sup> | 1.0000 | Paley / Williamson (Hadamard) | 1933 | Pal1933 | - |
| 73 | 1 | OPEN | 1.4965 × 10<sup>46</sup> | 174 · 18<sup>35</sup> | 0.8028 | B. Solomon & W. P. Orrick | 2003 | OS2007 | [txt](../matrices/literature_witnesses/n073.txt) |
| 74 | 2 | OPT | 1.1301 × 10<sup>47</sup> | 1314 · 18<sup>35</sup> | 1.0000 | Cohn; Koukouvinos, Kounias & Seberry | 1989 | Coh1989 | - |
| 75 | 3 | OPEN | 6.1512 × 10<sup>47</sup> | - | 0.8613 | T. Rokicki | 2005 | Rok2005 | [txt](../matrices/literature_witnesses/n075.txt)* |
| 76 | 0 | OPT | 7.8283 × 10<sup>48</sup> | 38 · 19<sup>37</sup> | 1.0000 | Paley / Williamson (Hadamard) | 1933 | Pal1933 | - |
| 77 | 1 | OPEN | 3.7699 × 10<sup>49</sup> | 183 · 19<sup>37</sup> | 0.7787 | B. Solomon & W. P. Orrick | 2003 | OS2007 | [txt](../matrices/literature_witnesses/n077.txt) |
| 78 | 2 | OPEN | 2.9042 × 10<sup>50</sup> | - | 0.9636 | T. Rokicki | 2005 | Rok2005 | [txt](../matrices/literature_witnesses/n078.txt)* |
| 79 | 3 | OPEN | 1.6796 × 10<sup>51</sup> | - | 0.8591 | T. Rokicki | 2005 | Rok2005 | [txt](../matrices/literature_witnesses/n079.txt) |
| 80 | 0 | OPT | 2.1990 × 10<sup>52</sup> | 40 · 20<sup>39</sup> | 1.0000 | Paley / Williamson (Hadamard) | 1933 | Pal1933 | - |
| 81 | 1 | OPEN | 1.0995 × 10<sup>53</sup> | 200 · 20<sup>39</sup> | 0.7881 | **we\* (@mizopl)** | 2026 | WE2026 | [txt](../matrices/we_star_2026/n081.txt) |
| 82 | 2 | OPT | 8.9060 × 10<sup>53</sup> | 1620 · 20<sup>39</sup> | 1.0000 | Cohn; Koukouvinos, Kounias & Seberry | 1989 | Coh1989 | - |
| 83 | 3 | OPEN | 5.0710 × 10<sup>54</sup> | - | 0.8561 | T. Rokicki | 2005 | Rok2005 | [txt](../matrices/literature_witnesses/n083.txt)* |
| 84 | 0 | OPT | 6.8272 × 10<sup>55</sup> | 42 · 21<sup>41</sup> | 1.0000 | Paley / Williamson (Hadamard) | 1933 | Pal1933 | - |
| 85 | 1 | OPEN | 3.4902 × 10<sup>56</sup> | 4509 · 21<sup>40</sup> | 0.7865 | B. Solomon & W. P. Orrick | 2003 | OS2007 | [txt](../matrices/literature_witnesses/n085.txt) |
| 86 | 2 | OPT | 2.9015 × 10<sup>57</sup> | 1785 · 21<sup>41</sup> | 1.0000 | Chadjipantelis & Kounias (EW bound) | 1985 | CK1985 | - |
| 87 | 3 | OPEN | 1.6851 × 10<sup>58</sup> | - | 0.8527 | T. Rokicki | 2005 | Rok2005 | [txt](../matrices/literature_witnesses/n087.txt)* |
| 88 | 0 | OPT | 2.3315 × 10<sup>59</sup> | 44 · 22<sup>43</sup> | 1.0000 | Paley / Williamson (Hadamard) | 1933 | Pal1933 | - |
| 89 | 1 | OPEN | 1.1975 × 10<sup>60</sup> | 226 · 22<sup>43</sup> | 0.7721 | **we\* (@mizopl)** | 2026 | WE2026 | [txt](../matrices/we_star_2026/n089.txt) |
| 90 | 2 | OPT | 1.0375 × 10<sup>61</sup> | 1958 · 22<sup>43</sup> | 1.0000 | Cohn; Koukouvinos, Kounias & Seberry | 1989 | Coh1989 | - |
| 91 | 3 | OPEN | 6.1448 × 10<sup>61</sup> | - | 0.8501 | T. Rokicki | 2005 | Rok2005 | [txt](../matrices/literature_witnesses/n091.txt) |
| 92 | 0 | OPT | 8.7199 × 10<sup>62</sup> | 46 · 23<sup>45</sup> | 1.0000 | Baumert, Golomb & Hall | 1962 | BGH1962 | - |
| 93 | 1 | OPEN | 4.6064 × 10<sup>63</sup> | 243 · 23<sup>45</sup> | 0.7768 | **we\* (@mizopl)** | 2026 | WE2026 | [txt](../matrices/we_star_2026/n093.txt) |
| 94 | 2 | OPEN | 3.9312 × 10<sup>64</sup> | - | 0.9695 | T. Rokicki | 2005 | Rok2005 | [txt](../matrices/literature_witnesses/n094.txt)* |
| 95 | 3 | OPEN | 2.4387 × 10<sup>65</sup> | - | 0.8447 | T. Rokicki | 2005 | Rok2005 | [txt](../matrices/literature_witnesses/n095.txt)* |
| 96 | 0 | OPT | 3.5577 × 10<sup>66</sup> | 48 · 24<sup>47</sup> | 1.0000 | Paley / Williamson (Hadamard) | 1933 | Pal1933 | - |
| 97 | 1 | OPEN | 1.9567 × 10<sup>67</sup> | 264 · 24<sup>47</sup> | 0.7918 | **we\* (@mizopl)** | 2026 | WE2026 | [txt](../matrices/we_star_2026/n097.txt) |
| 98 | 2 | OPT | 1.7255 × 10<sup>68</sup> | 2328 · 24<sup>47</sup> | 1.0000 | Djokovic (EW bound) | 1997 | Djo1997 | - |
| 99 | 3 | OPEN | 1.0657 × 10<sup>69</sup> | - | 0.8496 | T. Rokicki | 2005 | Rok2005 | [txt](../matrices/literature_witnesses/n099.txt) |
| 100 | 0 | OPT | 1.5777 × 10<sup>70</sup> | 50 · 25<sup>49</sup> | 1.0000 | Paley / Williamson (Hadamard) | 1933 | Pal1933 | - |
| 101 | 1 | OPEN | 9.6254 × 10<sup>70</sup> | 7626 · 25<sup>48</sup> | 0.8606 | **we\* (@mizopl)** | 2026 | WE2026 | [txt](../matrices/we_star_2026/n101.txt) |
| 102 | 2 | OPT | 7.9675 × 10<sup>71</sup> | 2525 · 25<sup>49</sup> | 1.0000 | Cohn (EW bound) | 1992 | Coh1992 | - |
| 103 | 3 | OPEN | 4.9829 × 10<sup>72</sup> | - | 0.8433 | Butbaia, Gukov et al. | 2026 | BG2026 | [txt](../matrices/literature_witnesses/n103.txt)* |
| 104 | 0 | OPT | 7.5796 × 10<sup>73</sup> | 52 · 26<sup>51</sup> | 1.0000 | Paley / Williamson (Hadamard) | 1933 | Pal1933 | - |
| 105 | 1 | OPEN | 4.1559 × 10<sup>74</sup> | 7413 · 26<sup>50</sup> | 0.7585 | **we\* (@mizopl)** | 2026 | WE2026 | [txt](../matrices/we_star_2026/n105.txt) |
| 106 | 2 | OPEN | 3.9414 × 10<sup>75</sup> | 2704 · 26<sup>51</sup> | 0.9905 | W. P. Orrick | 2005 | Orr2005 | [txt](../matrices/literature_witnesses/n106.txt)* |
| 107 | 3 | OPEN | 2.5405 × 10<sup>76</sup> | - | 0.8445 | Butbaia, Gukov et al. | 2026 | BG2026 | [txt](../matrices/literature_witnesses/n107.txt)* |
| 108 | 0 | OPT | 3.9325 × 10<sup>77</sup> | 54 · 27<sup>53</sup> | 1.0000 | Paley / Williamson (Hadamard) | 1933 | Pal1933 | - |
| 109 | 1 | OPEN | 2.2503 × 10<sup>78</sup> | 309 · 27<sup>53</sup> | 0.7769 | **we\* (@mizopl)** | 2026 | WE2026 | [txt](../matrices/we_star_2026/n109.txt) |
| 110 | 2 | OPT | 2.1432 × 10<sup>79</sup> | 2943 · 27<sup>53</sup> | 1.0000 | Fletcher & Seberry (EW bound) | 2001 | FS2001 | - |
| 111 | 3 | OPEN | 1.3978 × 10<sup>80</sup> | - | 0.8469 | Butbaia, Gukov et al. | 2026 | BG2026 | [txt](../matrices/literature_witnesses/n111.txt)* |
| 112 | 0 | OPT | 2.1973 × 10<sup>81</sup> | 56 · 28<sup>55</sup> | 1.0000 | Paley / Williamson (Hadamard) | 1933 | Pal1933 | - |
| 113 | 1 | OPT | 1.6479 × 10<sup>82</sup> | 420 · 28<sup>55</sup> | 1.0000 | Brouwer (Barba bound) | 1983 | Bro1983 | - |
| 114 | 2 | OPT | 1.2414 × 10<sup>83</sup> | 3164 · 28<sup>55</sup> | 1.0000 | Koukouvinos, Kounias & Seberry | 1991 | KKS1991 | - |
| 115 | 3 | OPEN | 8.2608 × 10<sup>83</sup> | - | 0.8488 | Butbaia, Gukov et al. | 2026 | BG2026 | [txt](../matrices/literature_witnesses/n115.txt)* |
| 116 | 0 | OPT | 1.3186 × 10<sup>85</sup> | 58 · 29<sup>57</sup> | 1.0000 | Baumert | 1966 | Bau1966 | - |
| 117 | 1 | OPEN | 7.6161 × 10<sup>85</sup> | 335 · 29<sup>57</sup> | 0.7568 | **we\* (@mizopl)** | 2026 | WE2026 | [txt](../matrices/we_star_2026/n117.txt) |
| 118 | 2 | OPT | 7.7138 × 10<sup>86</sup> | 3393 · 29<sup>57</sup> | 1.0000 | Fletcher, Koukouvinos & Seberry | 2004 | FKS2004 | - |
| 119 | 3 | OPEN | 5.2308 × 10<sup>87</sup> | - | 0.8503 | Butbaia, Gukov et al. | 2026 | BG2026 | [txt](../matrices/literature_witnesses/n119.txt)* |
| 120 | 0 | OPT | 8.4782 × 10<sup>88</sup> | 60 · 30<sup>59</sup> | 1.0000 | Paley / Williamson (Hadamard) | 1933 | Pal1933 | - |
