import OMAStatements.S_oeis_a282058

/-!
A squarefree descent for Sun's conjectural list of 25 exceptions.
The finite checks for exclusion of the listed terms follow the bounds in
@loopstudioapp's PR #93042. All certificates below are checked by the kernel.
-/

namespace OMA.R_oeis_a282058_R2

open OMA.S_oeis_a282058

/-- The remaining squarefree indices above the verified finite range. -/
def H1 : Prop := ∀ n : ℕ, 1029 < n → Squarefree (8*n+1) → IsTriPlusTwoOddSq n

/-- The prime-square multiples of the 25 listed roots for primes above eleven. -/
def H2 : Prop := ∀ m ∈ known, ∀ p : ℕ, Nat.Prime p → 11 < p →
    IsTriPlusTwoOddSq ((p^2*(8*m+1))/8)

theorem eight_tri (k : ℕ) : 8*(k*(k+1)/2)+1=(2*k+1)^2 := by
  have h := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self k)
  nlinarith only [h]

private theorem scale_odd {a n m d : ℕ} (odd : d=2*a+1)
    (scale : 8*n+1=d^2*(8*m+1)) (hm : IsTri m ∨ IsTriPlusTwoOddSq m) :
    IsTri n ∨ IsTriPlusTwoOddSq n := by
  have idx (k : ℕ) : 2*(d*k+a)+1=d*(2*k+1) := by rw [odd]; ring
  rcases hm with ⟨k,h⟩ | ⟨k,i,j,h⟩
  · left; refine ⟨d*k+a,?_⟩
    have A := eight_tri (d*k+a)
    rw [idx,mul_pow] at A
    rw [h,eight_tri] at scale
    nlinarith only [A,scale]
  · right; refine ⟨d*k+a,d*i+a,d*j+a,?_⟩
    have A := eight_tri (d*k+a)
    rw [idx,mul_pow] at A
    have K := eight_tri k
    rw [h] at scale
    rw [idx,idx]
    nlinarith only [scale,A,congrArg (fun v : ℕ => d^2*v) K]

private theorem strip_odd {s d n : ℕ} (h : 8*n+1=d^2*s) :
    s%8=1 ∧ d%2=1 ∧ d^2%8=1 := by
  have D : d^2%8=(d%8)^2%8 := by simp [Nat.pow_mod]
  have E := congrArg (fun x : ℕ => x%8) h
  change (8*n+1)%8=(d^2*s)%8 at E
  rw [Nat.mul_mod,D] at E
  have a : d%8<8 := Nat.mod_lt _ (by decide)
  have b : s%8<8 := Nat.mod_lt _ (by decide)
  have p : d%2=d%8%2 := by omega
  have table : ∀ i<8, ∀ j<8, ((i^2%8)*j)%8=1 → j=1 ∧ i%2=1 ∧ i^2%8=1 := by decide +kernel
  have good := table (d%8) a (s%8) b (E.symm.trans (by omega))
  exact ⟨good.1, p.trans good.2.1, D.trans good.2.2⟩

private theorem known_squarefree : ∀ m ∈ known, Squarefree (8*m+1) := by decide +kernel

private theorem listed_bad (n : ℕ) (hn : n ∈ known) : ¬IsTri n ∧ ¬IsTriPlusTwoOddSq n := by
  have bound : ∀ m ∈ known, m ≤ 1029 := by decide +kernel
  have low := bound n hn
  have kt (k : ℕ) (h : k*(k+1)/2 ≤ n) : k<46 := by
    by_contra! large
    have I : 46*47 ≤ k*(k+1) := Nat.mul_le_mul large (by omega)
    omega
  have it (i : ℕ) (h : (2*i+1)^2 ≤ n) : i<16 := by
    by_contra! large
    have I : 33^2 ≤ (2*i+1)^2 := Nat.pow_le_pow_left (by omega) 2
    omega
  have T : ∀ k<46, k*(k+1)/2 ∉ known := by decide +kernel
  have Q : ∀ k<46, ∀ i<16, ∀ j<16, k*(k+1)/2+(2*i+1)^2+(2*j+1)^2 ∉ known := by decide +kernel
  constructor
  · rintro ⟨k,h⟩; exact T k (kt k (by omega)) (h ▸ hn)
  · rintro ⟨k,i,j,h⟩; exact Q k (kt k (by omega)) i (it i (by omega)) j (it j (by omega)) (h ▸ hn)

/-- Decode one bounded block of witnesses. A mixed certificate stores k in
the high digits and i,j in two base-16 digits. For a triangular number the
certificate is simply k. Each numerical table is checked in the kernel. -/
private theorem block (base : ℕ) (rows : Array ℕ)
    (checked : ∀ i<32, let v:=base+i; let c:=rows[i]!
      v∈known ∨ v=c*(c+1)/2 ∨ v=(c/256)*(c/256+1)/2 + (2*(c/16%16)+1)^2+(2*(c%16)+1)^2)
    (n : ℕ) (lo : base≤n) (hi : n<base+32) : n∈known ∨ IsTri n ∨ IsTriPlusTwoOddSq n := by
  have e : base+(n-base)=n := by omega
  have h := checked (n-base) (by omega)
  dsimp only at h; rw [e] at h
  rcases h with h|h|h
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨_,h⟩)
  · exact Or.inr (Or.inr ⟨_,_,_,h⟩)

private theorem page0 (n : ℕ) (lo : 0≤n) (hi : n<0+32) : n∈known ∨ IsTri n ∨ IsTriPlusTwoOddSq n :=
  block 0 #[0, 1, 0, 2, 0, 512, 3, 0, 768, 0, 4, 257, 1024, 513, 0, 5, 769, 1280, 17, 273, 1025, 6, 0, 1536, 785, 1281, 2, 258, 7, 514, 1792, 1537] (by decide +kernel) n lo hi

private theorem page32 (n : ℕ) (lo : 32≤n) (hi : n<32+32) : n∈known ∨ IsTri n ∨ IsTriPlusTwoOddSq n :=
  block 32 #[770, 1297, 18, 274, 8, 530, 1793, 1553, 786, 1282, 0, 0, 1042, 9, 1809, 1538, 0, 1298, 3, 259, 0, 515, 1794, 10, 771, 2560, 19, 275, 1027, 531, 1810, 2321] (by decide +kernel) n lo hi

private theorem page64 (n : ℕ) (lo : 64≤n) (hi : n<64+32) : n∈known ∨ IsTri n ∨ IsTriPlusTwoOddSq n :=
  block 64 #[787, 1283, 11, 0, 1043, 0, 2066, 1539, 0, 1299, 35, 291, 2817, 547, 12, 1555, 803, 2562, 4, 260, 1059, 516, 1811, 0, 772, 1315, 20, 13, 1028, 532, 2067, 1571] (by decide +kernel) n lo hi

private theorem page96 (n : ℕ) (lo : 96≤n) (hi : n<96+32) : n∈known ∨ IsTri n ∨ IsTriPlusTwoOddSq n :=
  block 96 #[788, 1284, 51, 307, 1044, 563, 1827, 1540, 819, 14, 36, 292, 1075, 548, 1796, 1556, 804, 1331, 0, 3585, 1060, 3330, 1812, 1587, 15, 1316, 5, 261, 2835, 517, 1843, 1572] (by decide +kernel) n lo hi

private theorem page128 (n : ℕ) (lo : 128≤n) (hi : n<128+32) : n∈known ∨ IsTri n ∨ IsTriPlusTwoOddSq n :=
  block 128 #[773, 2595, 21, 277, 1029, 533, 1828, 2324, 16, 1285, 3857, 3602, 1045, 3331, 2084, 1541, 0, 1301, 37, 293, 2820, 549, 1797, 1557, 805, 17, 3858, 3587, 1061, 0, 1813, 0] (by decide +kernel) n lo hi

private theorem page160 (n : ℕ) (lo : 160≤n) (hi : n<160+32) : n∈known ∨ IsTri n ∨ IsTriPlusTwoOddSq n :=
  block 160 #[3076, 1317, 68, 324, 2867, 580, 2069, 1573, 836, 0, 6, 18, 1092, 518, 1829, 2325, 774, 1348, 22, 278, 1030, 534, 2085, 1604, 790, 1286, 4099, 3588, 1046, 3379, 19, 1542] (by decide +kernel) n lo hi

private theorem page192 (n : ℕ) (lo : 192≤n) (hi : n<192+32) : n∈known ∨ IsTri n ∨ IsTriPlusTwoOddSq n :=
  block 192 #[4864, 1302, 38, 294, 2837, 550, 1798, 1558, 806, 2597, 69, 325, 1062, 581, 1814, 2372, 837, 1318, 20, 3620, 1093, 3333, 2070, 1574, 4866, 1349, 54, 310, 5121, 566, 1830, 1605] (by decide +kernel) n lo hi

private theorem page224 (n : ℕ) (lo : 224≤n) (hi : n<224+32) : n∈known ∨ IsTri n ∨ IsTriPlusTwoOddSq n :=
  block 224 #[822, 2566, 7, 263, 1078, 519, 1861, 21, 775, 1334, 23, 279, 1031, 535, 2117, 1590, 791, 1287, 85, 341, 1047, 597, 1846, 1543, 853, 1303, 39, 295, 1109, 22, 1799, 1559] (by decide +kernel) n lo hi

private theorem page256 (n : ℕ) (lo : 256≤n) (hi : n<256+32) : n∈known ∨ IsTri n ∨ IsTriPlusTwoOddSq n :=
  block 256 #[807, 1365, 4101, 4388, 1063, 3334, 1815, 1621, 4899, 1319, 3877, 3652, 2885, 3350, 1877, 1575, 3110, 2614, 55, 311, 23, 567, 1831, 2327, 823, 2567, 3908, 3606, 1079, 3366, 2087, 2389] (by decide +kernel) n lo hi

private theorem page288 (n : ℕ) (lo : 288≤n) (hi : n<288+32) : n∈known ∨ IsTri n ∨ IsTriPlusTwoOddSq n :=
  block 288 #[4915, 1335, 8, 264, 2823, 520, 5905, 1591, 776, 2645, 24, 280, 24, 536, 1847, 5635, 792, 1288, 71, 327, 1048, 583, 2103, 1544, 839, 1304, 40, 296, 1095, 552, 1800, 1560] (by decide +kernel) n lo hi

private theorem page320 (n : ℕ) (lo : 320≤n) (hi : n<320+32) : n∈known ∨ IsTri n ∨ IsTriPlusTwoOddSq n :=
  block 320 #[808, 1351, 3909, 3638, 1064, 25, 1816, 1607, 3111, 1320, 4134, 3591, 5125, 3413, 1863, 1576, 4901, 5412, 56, 312, 2871, 568, 1832, 2328, 824, 2568, 87, 343, 1080, 599, 2088, 26] (by decide +kernel) n lo hi

private theorem page352 (n : ℕ) (lo : 352≤n) (hi : n<352+32) : n∈known ∨ IsTri n ∨ IsTriPlusTwoOddSq n :=
  block 352 #[855, 1336, 3863, 3623, 1111, 0, 5892, 1592, 4870, 1367, 9, 265, 2840, 521, 1848, 1623, 777, 2600, 25, 281, 1033, 537, 1879, 5637, 793, 1289, 27, 3639, 1049, 3336, 2135, 1545] (by decide +kernel) n lo hi

private theorem page384 (n : ℕ) (lo : 384≤n) (hi : n<384+32) : n∈known ∨ IsTri n ∨ IsTriPlusTwoOddSq n :=
  block 384 #[3143, 1305, 41, 297, 5142, 553, 1801, 1561, 809, 2616, 103, 359, 1065, 615, 1817, 5669, 871, 1321, 0, 3608, 1127, 3368, 28, 1577, 4918, 1383, 57, 313, 2903, 569, 1833, 1639] (by decide +kernel) n lo hi

private theorem page416 (n : ℕ) (lo : 416≤n) (hi : n<416+32) : n∈known ∨ IsTri n ∨ IsTriPlusTwoOddSq n :=
  block 416 #[825, 2569, 3864, 3624, 1081, 4647, 1895, 5638, 3159, 1337, 3911, 4407, 2825, 3384, 2151, 1593, 4949, 5445, 3880, 29, 2841, 3415, 1849, 2407, 3081, 2601, 10, 266, 5143, 522, 2105, 5670] (by decide +kernel) n lo hi

private theorem page448 (n : ℕ) (lo : 448≤n) (hi : n<448+32) : n∈known ∨ IsTri n ∨ IsTriPlusTwoOddSq n :=
  block 448 #[778, 2663, 26, 282, 1034, 538, 5910, 2361, 794, 1290, 104, 360, 1050, 616, 6212, 1546, 872, 30, 42, 298, 1128, 554, 1802, 1562, 810, 1384, 4152, 3609, 1066, 3369, 1818, 1640] (by decide +kernel) n lo hi

private theorem page480 (n : ℕ) (lo : 480≤n) (hi : n<480+32) : n∈known ∨ IsTri n ∨ IsTriPlusTwoOddSq n :=
  block 480 #[4872, 1322, 89, 345, 5175, 601, 1896, 1578, 857, 0, 58, 314, 1113, 570, 1834, 2330, 31, 1369, 4105, 3687, 1082, 3385, 2090, 1625, 4904, 1338, 3881, 0, 2826, 4664, 1881, 1594] (by decide +kernel) n lo hi

private theorem page512 (n : ℕ) (lo : 512≤n) (hi : n<512+32) : n∈known ∨ IsTri n ∨ IsTriPlusTwoOddSq n :=
  block 512 #[7204, 2664, 120, 376, 2842, 632, 1850, 6438, 888, 2602, 74, 330, 1144, 586, 2106, 2393, 32, 1400, 11, 267, 1098, 523, 6167, 1656, 779, 1354, 27, 283, 1035, 539, 1912, 1610] (by decide +kernel) n lo hi

private theorem page544 (n : ℕ) (lo : 544≤n) (hi : n<544+32) : n∈known ∨ IsTri n ∨ IsTriPlusTwoOddSq n :=
  block 544 #[795, 1291, 4153, 3594, 1051, 3432, 1866, 1547, 4873, 1307, 43, 299, 2874, 555, 1803, 1563, 811, 33, 90, 346, 1067, 602, 1819, 2378, 858, 1323, 3866, 3626, 1114, 3417, 2075, 1579] (by decide +kernel) n lo hi

private theorem page576 (n : ℕ) (lo : 576≤n) (hi : n<576+32) : n∈known ∨ IsTri n ∨ IsTriPlusTwoOddSq n :=
  block 576 #[4905, 1370, 59, 315, 2936, 571, 1835, 1626, 827, 2571, 121, 377, 1083, 633, 1882, 5688, 889, 1339, 4200, 34, 1145, 7492, 2138, 1595, 3146, 1401, 3929, 4378, 2843, 3448, 1851, 1657] (by decide +kernel) n lo hi

private theorem page608 (n : ℕ) (lo : 608≤n) (hi : n<608+32) : n∈known ∨ IsTri n ∨ IsTriPlusTwoOddSq n :=
  block 608 #[3083, 2603, 75, 331, 6935, 587, 1913, 5641, 843, 2650, 4185, 3704, 1099, 3339, 2169, 2363, 7222, 1355, 12, 268, 2906, 524, 35, 1611, 780, 2619, 28, 284, 1036, 540, 1867, 5673] (by decide +kernel) n lo hi

private theorem page640 (n : ℕ) (lo : 640≤n) (hi : n<640+32) : n∈known ∨ IsTri n ∨ IsTriPlusTwoOddSq n :=
  block 640 #[796, 1292, 3914, 3611, 1052, 3371, 2123, 1548, 4968, 1308, 44, 300, 2937, 556, 1804, 1564, 812, 6727, 3867, 3627, 1068, 4666, 1820, 5689, 3193, 1324, 36, 378, 5224, 634, 2076, 1580] (by decide +kernel) n lo hi

private theorem page672 (n : ℕ) (lo : 672≤n) (hi : n<672+32) : n∈known ∨ IsTri n ∨ IsTriPlusTwoOddSq n :=
  block 672 #[890, 5386, 60, 316, 1146, 572, 1836, 2332, 828, 1402, 3930, 3643, 1084, 4728, 2092, 1658, 3147, 1340, 4139, 3705, 2828, 4682, 1914, 1596, 7176, 5418, 107, 363, 2844, 619, 1852, 37] (by decide +kernel) n lo hi

private theorem page704 (n : ℕ) (lo : 704≤n) (hi : n<704+32) : n∈known ∨ IsTri n ∨ IsTriPlusTwoOddSq n :=
  block 704 #[875, 2604, 76, 332, 1131, 588, 2108, 2426, 844, 1387, 4155, 3659, 1100, 3340, 5898, 1643, 4875, 1356, 153, 409, 5240, 665, 1899, 1612, 921, 2620, 13, 269, 1177, 525, 1868, 5721] (by decide +kernel) n lo hi

private theorem page736 (n : ℕ) (lo : 736≤n) (hi : n<736+32) : n∈known ∨ IsTri n ∨ IsTriPlusTwoOddSq n :=
  block 736 #[781, 1433, 29, 285, 1037, 38, 2124, 1689, 797, 1293, 92, 348, 1053, 604, 1945, 1549, 860, 1309, 45, 301, 1116, 557, 1805, 1565, 813, 1372, 4108, 4427, 1069, 3388, 1821, 1628] (by decide +kernel) n lo hi

private theorem page768 (n : ℕ) (lo : 768≤n) (hi : n<768+32) : n∈known ∨ IsTri n ∨ IsTriPlusTwoOddSq n :=
  block 768 #[4923, 1325, 3884, 3706, 2892, 7480, 1884, 1581, 3179, 2713, 61, 317, 39, 573, 1837, 2333, 829, 2573, 3962, 4380, 1085, 3435, 2093, 2396, 7209, 1341, 108, 364, 2829, 620, 5962, 1597] (by decide +kernel) n lo hi

private theorem page800 (n : ℕ) (lo : 800≤n) (hi : n<800+32) : n∈known ∨ IsTri n ∨ IsTriPlusTwoOddSq n :=
  block 800 #[876, 2652, 154, 410, 1132, 666, 1853, 5675, 922, 1388, 77, 333, 1178, 589, 2109, 1644, 845, 1434, 139, 395, 40, 651, 1900, 1690, 907, 1357, 3916, 3737, 1163, 3357, 1946, 1613] (by decide +kernel) n lo hi

private theorem page832 (n : ℕ) (lo : 832≤n) (hi : n<832+32) : n∈known ∨ IsTri n ∨ IsTriPlusTwoOddSq n :=
  block 832 #[3117, 1419, 4203, 3597, 5132, 3420, 1869, 1675, 4908, 5451, 14, 270, 2877, 526, 1931, 2458, 782, 2668, 30, 286, 1038, 542, 2187, 2381, 798, 1294, 3869, 3629, 1054, 41, 6009, 1550] (by decide +kernel) n lo hi

private theorem page864 (n : ℕ) (lo : 864≤n) (hi : n<864+32) : n∈known ∨ IsTri n ∨ IsTriPlusTwoOddSq n :=
  block 864 #[4924, 1310, 46, 302, 2970, 558, 1806, 1566, 814, 2699, 3885, 4505, 1070, 4684, 1822, 5644, 3226, 1326, 170, 426, 2955, 682, 2078, 1582, 938, 6683, 62, 318, 1194, 574, 1838, 2334] (by decide +kernel) n lo hi

private theorem page896 (n : ℕ) (lo : 896≤n) (hi : n<896+32) : n∈known ∨ IsTri n ∨ IsTriPlusTwoOddSq n :=
  block 896 #[830, 1450, 109, 365, 1086, 621, 2094, 42, 877, 1342, 7993, 3738, 1133, 3467, 1962, 1598, 5017, 1389, 140, 396, 2846, 652, 1854, 1645, 908, 2606, 78, 334, 1164, 590, 1901, 2474] (by decide +kernel) n lo hi

private theorem page928 (n : ℕ) (lo : 928≤n) (hi : n<928+32) : n∈known ∨ IsTri n ∨ IsTriPlusTwoOddSq n :=
  block 928 #[846, 1420, 3917, 4413, 1102, 3342, 2157, 1676, 4956, 1358, 3979, 0, 5133, 3358, 1932, 1614, 3118, 2622, 43, 3598, 2986, 4669, 1870, 5739, 0, 2669, 125, 381, 2878, 637, 2126, 2444] (by decide +kernel) n lo hi

private theorem page960 (n : ℕ) (lo : 960≤n) (hi : n<960+32) : n∈known ∨ IsTri n ∨ IsTriPlusTwoOddSq n :=
  block 960 #[893, 5389, 15, 271, 1149, 527, 6266, 2382, 783, 1405, 31, 287, 1039, 543, 5995, 1661, 799, 1295, 4110, 7800, 1055, 3390, 1917, 1551, 4972, 1311, 47, 303, 2894, 559, 44, 1567] (by decide +kernel) n lo hi

private theorem page992 (n : ℕ) (lo : 992≤n) (hi : n<992+32) : n∈known ∨ IsTri n ∨ IsTriPlusTwoOddSq n :=
  block 992 #[815, 9480, 8234, 3646, 1071, 7514, 1823, 2429, 3150, 1327, 4010, 3693, 5228, 3468, 2079, 1583, 5003, 2685, 63, 319, 5274, 575, 1839, 2335, 831, 2575, 141, 397, 1087, 653, 2095, 6507] (by decide +kernel) n lo hi

private theorem page1024 (n : ℕ) (lo : 1024≤n) (hi : n<1024+32) : n∈known ∨ IsTri n ∨ IsTriPlusTwoOddSq n :=
  block 1024 #[909, 1343, 4158, 3662, 1165, 0, 5933, 1599, 3197, 1421, 3980, 45, 2847, 4654, 1855, 1677, 3087, 2607, 79, 335, 7034, 591, 1933, 5740, 847, 5515, 4236, 4461, 1103, 3343, 2189, 2367] (by decide +kernel) n lo hi

private theorem small (n : ℕ) (bounded : n<1030) :
    n∈known ∨ IsTri n ∨ IsTriPlusTwoOddSq n := by
  have B : n/32<33 := by omega
  generalize E : n/32=t at B
  interval_cases t
  · exact page0 n (by omega) (by omega)
  · exact page32 n (by omega) (by omega)
  · exact page64 n (by omega) (by omega)
  · exact page96 n (by omega) (by omega)
  · exact page128 n (by omega) (by omega)
  · exact page160 n (by omega) (by omega)
  · exact page192 n (by omega) (by omega)
  · exact page224 n (by omega) (by omega)
  · exact page256 n (by omega) (by omega)
  · exact page288 n (by omega) (by omega)
  · exact page320 n (by omega) (by omega)
  · exact page352 n (by omega) (by omega)
  · exact page384 n (by omega) (by omega)
  · exact page416 n (by omega) (by omega)
  · exact page448 n (by omega) (by omega)
  · exact page480 n (by omega) (by omega)
  · exact page512 n (by omega) (by omega)
  · exact page544 n (by omega) (by omega)
  · exact page576 n (by omega) (by omega)
  · exact page608 n (by omega) (by omega)
  · exact page640 n (by omega) (by omega)
  · exact page672 n (by omega) (by omega)
  · exact page704 n (by omega) (by omega)
  · exact page736 n (by omega) (by omega)
  · exact page768 n (by omega) (by omega)
  · exact page800 n (by omega) (by omega)
  · exact page832 n (by omega) (by omega)
  · exact page864 n (by omega) (by omega)
  · exact page896 n (by omega) (by omega)
  · exact page928 n (by omega) (by omega)
  · exact page960 n (by omega) (by omega)
  · exact page992 n (by omega) (by omega)
  · exact page1024 n (by omega) (by omega)

private theorem small_prime_lifts (m p : ℕ) (hm : m∈known) (hp : Nat.Prime p)
    (odd : p%2=1) (small : p≤11) : IsTriPlusTwoOddSq ((p^2*(8*m+1))/8) := by
  have ps : p=3 ∨ p=5 ∨ p=7 ∨ p=11 := by
    have two := hp.two_le
    interval_cases p <;> norm_num at *
  simp [known] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals rcases ps with rfl|rfl|rfl|rfl
  · exact ⟨2,1,2,by decide⟩
  · exact ⟨6,0,4,by decide⟩
  · exact ⟨0,4,5,by decide⟩
  · exact ⟨14,6,7,by decide⟩
  · exact ⟨3,1,3,by decide⟩
  · exact ⟨0,1,6,by decide⟩
  · exact ⟨2,5,7,by decide⟩
  · exact ⟨23,7,9,by decide⟩
  · exact ⟨0,0,4,by decide⟩
  · exact ⟨4,3,6,by decide⟩
  · exact ⟨22,2,6,by decide⟩
  · exact ⟨3,1,16,by decide⟩
  · exact ⟨6,2,4,by decide⟩
  · exact ⟨5,3,8,by decide⟩
  · exact ⟨11,0,12,by decide⟩
  · exact ⟨2,2,20,by decide⟩
  · exact ⟨6,1,6,by decide⟩
  · exact ⟨5,1,11,by decide⟩
  · exact ⟨11,8,13,by decide⟩
  · exact ⟨45,5,19,by decide⟩
  · exact ⟨14,3,7,by decide⟩
  · exact ⟨13,0,15,by decide⟩
  · exact ⟨19,2,21,by decide⟩
  · exact ⟨10,0,35,by decide⟩
  · exact ⟨20,1,6,by decide⟩
  · exact ⟨8,4,15,by decide⟩
  · exact ⟨5,13,18,by decide⟩
  · exact ⟨0,13,33,by decide⟩
  · exact ⟨21,4,5,by decide⟩
  · exact ⟨1,9,14,by decide⟩
  · exact ⟨7,5,23,by decide⟩
  · exact ⟨22,11,35,by decide⟩
  · exact ⟨2,2,10,by decide⟩
  · exact ⟨6,10,14,by decide⟩
  · exact ⟨0,11,22,by decide⟩
  · exact ⟨17,7,38,by decide⟩
  · exact ⟨11,1,11,by decide⟩
  · exact ⟨8,5,19,by decide⟩
  · exact ⟨5,2,28,by decide⟩
  · exact ⟨15,4,44,by decide⟩
  · exact ⟨8,7,9,by decide⟩
  · exact ⟨19,6,18,by decide⟩
  · exact ⟨1,9,27,by decide⟩
  · exact ⟨4,27,36,by decide⟩
  · exact ⟨5,1,12,by decide⟩
  · exact ⟨1,5,20,by decide⟩
  · exact ⟨7,2,29,by decide⟩
  · exact ⟨25,5,45,by decide⟩
  · exact ⟨3,3,13,by decide⟩
  · exact ⟨0,16,16,by decide⟩
  · exact ⟨13,18,26,by decide⟩
  · exact ⟨24,10,49,by decide⟩
  · exact ⟨14,4,14,by decide⟩
  · exact ⟨13,9,24,by decide⟩
  · exact ⟨19,9,35,by decide⟩
  · exact ⟨10,11,57,by decide⟩
  · exact ⟨5,10,14,by decide⟩
  · exact ⟨1,5,29,by decide⟩
  · exact ⟨7,26,32,by decide⟩
  · exact ⟨22,2,65,by decide⟩
  · exact ⟨8,1,18,by decide⟩
  · exact ⟨3,10,29,by decide⟩
  · exact ⟨14,2,43,by decide⟩
  · exact ⟨11,44,52,by decide⟩
  · exact ⟨12,12,13,by decide⟩
  · exact ⟨0,1,31,by decide⟩
  · exact ⟨2,7,43,by decide⟩
  · exact ⟨7,47,50,by decide⟩
  · exact ⟨0,0,19,by decide⟩
  · exact ⟨11,10,30,by decide⟩
  · exact ⟨6,22,39,by decide⟩
  · exact ⟨3,1,71,by decide⟩
  · exact ⟨23,13,23,by decide⟩
  · exact ⟨19,21,41,by decide⟩
  · exact ⟨1,18,63,by decide⟩
  · exact ⟨4,60,84,by decide⟩
  · exact ⟨17,10,27,by decide⟩
  · exact ⟨13,20,45,by decide⟩
  · exact ⟨28,11,68,by decide⟩
  · exact ⟨37,38,102,by decide⟩
  · exact ⟨15,20,25,by decide⟩
  · exact ⟨4,26,48,by decide⟩
  · exact ⟨25,14,75,by decide⟩
  · exact ⟨19,56,107,by decide⟩
  · exact ⟨11,1,33,by decide⟩
  · exact ⟨23,4,55,by decide⟩
  · exact ⟨26,16,76,by decide⟩
  · exact ⟨31,14,122,by decide⟩
  · exact ⟨20,20,40,by decide⟩
  · exact ⟨23,40,64,by decide⟩
  · exact ⟨53,40,97,by decide⟩
  · exact ⟨31,108,128,by decide⟩
  · exact ⟨42,10,42,by decide⟩
  · exact ⟨14,8,76,by decide⟩
  · exact ⟨23,43,98,by decide⟩
  · exact ⟨6,37,165,by decide⟩
  · exact ⟨23,32,34,by decide⟩
  · exact ⟨3,10,79,by decide⟩
  · exact ⟨49,9,110,by decide⟩
  · exact ⟨4,77,158,by decide⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a282058.main := by
  intro free lifts n hn
  refine ⟨?_,listed_bad n⟩
  rintro ⟨nt,nq⟩
  by_contra outside
  have impossible : ¬ (IsTri n ∨ IsTriPlusTwoOddSq n) := by tauto
  apply impossible
  obtain ⟨s,d,sp,dp,eq,sf⟩ := Nat.sq_mul_squarefree_of_pos (show 0<8*n+1 by omega)
  have E : 8*n+1=d^2*s := eq.symm
  obtain ⟨sc,od,_⟩ := strip_odd E
  let m := s/8
  have S : s=8*m+1 := by dsimp [m]; omega
  have sfm : Squarefree (8*m+1) := S ▸ sf
  rw [S] at E
  have lift := scale_odd (a:=d/2) (show d=2*(d/2)+1 by omega) E
  by_cases listed : m∈known
  · have large : 1<d := by
      by_contra! low
      have D : d=1 := by omega
      rw [D] at E
      simp at E
      have same : n=m := by omega
      exact outside (same ▸ listed)
    obtain ⟨p,hp,pd⟩ := Nat.exists_prime_and_dvd (show d≠1 by omega)
    obtain ⟨q,D⟩ := pd
    have po : p%2=1 := by by_contra! h; have even : 2 ∣ d := D ▸ dvd_mul_of_dvd_left (by omega) q; omega
    have qo : q%2=1 := by by_contra! h; have even : 2 ∣ d := D ▸ dvd_mul_of_dvd_right (by omega) p; omega
    let r := p^2*(8*m+1)/8
    have A : p^2%8=1 := by
      obtain ⟨_,_,h⟩ := strip_odd (n := n) (s := q^2*(8*m+1)) (d:=p) (by rw [E,D]; ring)
      exact h
    have B : (p^2*(8*m+1))%8=1 := by rw [Nat.mul_mod,A]; simp
    have R : 8*r+1=p^2*(8*m+1) := by dsimp [r]; omega
    apply scale_odd (a:=q/2) (d:=q) (m:=r) (by omega) (by rw [R,E,D]; ring)
    right
    by_cases small : p≤11
    · exact small_prime_lifts m p listed hp po small
    · exact lifts m listed p hp (by omega)
  · apply lift
    by_cases low : m<1030
    · rcases small m low with h|h|h
      · contradiction
      · exact Or.inl h
      · exact Or.inr h
    · exact Or.inr (free m (by omega) sfm)

end OMA.R_oeis_a282058_R2
