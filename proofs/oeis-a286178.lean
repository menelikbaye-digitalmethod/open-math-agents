import OMAStatements.S_oeis_a286178

open OMA.S_oeis_a286178

def mean (n : ℕ) : ℚ :=
  (∑ k ∈ Finset.range (n ^ 2), ((Nat.choose (2 * k) k : ℚ) / 4 ^ k)) / n
theorem c0 : Nat.choose 0 0 = 1 := by decide +kernel
theorem c1 : Nat.choose 2 1 = 2 := by decide +kernel
theorem c2 : Nat.choose 4 2 = 6 := by decide +kernel
theorem c3 : Nat.choose 6 3 = 20 := by decide +kernel
theorem c4 : Nat.choose 8 4 = 70 := by decide +kernel
theorem c5 : Nat.choose 10 5 = 252 := by decide +kernel
theorem c6 : Nat.choose 12 6 = 924 := by decide +kernel
theorem c7 : Nat.choose 14 7 = 3432 := by decide +kernel
theorem c8 : Nat.choose 16 8 = 12870 := by decide +kernel
theorem c9 : Nat.choose 18 9 = 48620 := by decide +kernel
theorem c10 : Nat.choose 20 10 = 184756 := by decide +kernel
theorem c11 : Nat.choose 22 11 = 705432 := by decide +kernel
theorem c12 : Nat.choose 24 12 = 2704156 := by decide +kernel
theorem c13 : Nat.choose 26 13 = 10400600 := by decide +kernel
theorem c14 : Nat.choose 28 14 = 40116600 := by decide +kernel
theorem c15 : Nat.choose 30 15 = 155117520 := by decide +kernel
theorem c16 : Nat.choose 32 16 = 601080390 := by decide +kernel
theorem c17 : Nat.choose 34 17 = 2333606220 := by decide +kernel
theorem c18 : Nat.choose 36 18 = 9075135300 := by decide +kernel
theorem c19 : Nat.choose 38 19 = 35345263800 := by decide +kernel
theorem c20 : Nat.choose 40 20 = 137846528820 := by decide +kernel
theorem c21 : Nat.choose 42 21 = 538257874440 := by decide +kernel
theorem c22 : Nat.choose 44 22 = 2104098963720 := by decide +kernel
theorem c23 : Nat.choose 46 23 = 8233430727600 := by decide +kernel
theorem c24 : Nat.choose 48 24 = 32247603683100 := by decide +kernel
theorem c25 : Nat.choose 50 25 = 126410606437752 := by decide +kernel
theorem c26 : Nat.choose 52 26 = 495918532948104 := by decide +kernel
theorem c27 : Nat.choose 54 27 = 1946939425648112 := by decide +kernel
theorem c28 : Nat.choose 56 28 = 7648690600760440 := by decide +kernel
theorem c29 : Nat.choose 58 29 = 30067266499541040 := by decide +kernel
theorem c30 : Nat.choose 60 30 = 118264581564861424 := by decide +kernel
theorem c31 : Nat.choose 62 31 = 465428353255261088 := by decide +kernel
theorem c32 : Nat.choose 64 32 = 1832624140942590534 := by decide +kernel
theorem c33 : Nat.choose 66 33 = 7219428434016265740 := by decide +kernel
theorem c34 : Nat.choose 68 34 = 28453041475240576740 := by decide +kernel
theorem c35 : Nat.choose 70 35 = 112186277816662845432 := by decide +kernel
theorem c36 : Nat.choose 72 36 = 442512540276836779204 := by decide +kernel
theorem c37 : Nat.choose 74 37 = 1746130564335626209832 := by decide +kernel
theorem c38 : Nat.choose 76 38 = 6892620648693261354600 := by decide +kernel
theorem c39 : Nat.choose 78 39 = 27217014869199032015600 := by decide +kernel
theorem c40 : Nat.choose 80 40 = 107507208733336176461620 := by decide +kernel
theorem c41 : Nat.choose 82 41 = 424784580848791721628840 := by decide +kernel
theorem c42 : Nat.choose 84 42 = 1678910486211891090247320 := by decide +kernel
theorem c43 : Nat.choose 86 43 = 6637553085023755473070800 := by decide +kernel
theorem c44 : Nat.choose 88 44 = 26248505381684851188961800 := by decide +kernel
theorem c45 : Nat.choose 90 45 = 103827421287553411369671120 := by decide +kernel
theorem c46 : Nat.choose 92 46 = 410795449442059149332177040 := by decide +kernel
theorem c47 : Nat.choose 94 47 = 1625701140345170250548615520 := by decide +kernel
theorem c48 : Nat.choose 96 48 = 6435067013866298908421603100 := by decide +kernel
theorem c49 : Nat.choose 98 49 = 25477612258980856902730428600 := by decide +kernel
theorem c50 : Nat.choose 100 50 = 100891344545564193334812497256 := by decide +kernel
theorem c51 : Nat.choose 102 51 = 399608854866744452032002440112 := by decide +kernel
theorem c52 : Nat.choose 104 52 = 1583065848125949175357548128136 := by decide +kernel
theorem c53 : Nat.choose 106 53 = 6272525058612251449529907677520 := by decide +kernel
theorem c54 : Nat.choose 108 54 = 24857784491537440929618523018320 := by decide +kernel
theorem c55 : Nat.choose 110 55 = 98527218530093856775578873054432 := by decide +kernel
theorem c56 : Nat.choose 112 56 = 390590044887157789360330532465784 := by decide +kernel
theorem c57 : Nat.choose 114 57 = 1548655265692941410446222812934512 := by decide +kernel
theorem c58 : Nat.choose 116 58 = 6141219157058215937976400809912720 := by decide +kernel
theorem c59 : Nat.choose 118 59 = 24356699707654619143838606602026720 := by decide +kernel
theorem c60 : Nat.choose 120 60 = 96614908840363322603893139521372656 := by decide +kernel
theorem c61 : Nat.choose 122 61 = 383291933432261050330199012527412832 := by decide +kernel
theorem c62 : Nat.choose 124 62 = 1520803477811874490019821888415218656 := by decide +kernel
theorem c63 : Nat.choose 126 63 = 6034934435761406706427864636568328000 := by decide +kernel
theorem c64 : Nat.choose 128 64 = 23951146041928082866135587776380551750 := by decide +kernel
theorem c65 : Nat.choose 130 65 = 95067625827960698145584333020095113100 := by decide +kernel
theorem c66 : Nat.choose 132 66 = 377389666165540953244592352291892721700 := by decide +kernel
theorem c67 : Nat.choose 134 67 = 1498293301493043187508381577755872596600 := by decide +kernel
theorem c68 : Nat.choose 136 68 = 5949105755928259715106809205795376486500 := by decide +kernel
theorem c69 : Nat.choose 138 69 = 23623985175715118288974865541854103729000 := by decide +kernel
theorem c70 : Nat.choose 140 70 = 93820969697840041204785894580506297666600 := by decide +kernel
theorem c71 : Nat.choose 142 71 = 372641034574519600278163693967644731577200 := by decide +kernel
theorem c72 : Nat.choose 144 72 = 1480212998448786189993816895482588794876100 := by decide +kernel
theorem c73 : Nat.choose 146 73 = 5880298213015725960249409584793845897453000 := by decide +kernel
theorem c74 : Nat.choose 148 74 = 23362265873332749085315221863910685052043000 := by decide +kernel
theorem c75 : Nat.choose 150 75 = 92826069736708789698985814872605121940117520 := by decide +kernel
theorem c76 : Nat.choose 152 76 = 368861487637974401172285738046404563498888040 := by decide +kernel
theorem c77 : Nat.choose 154 77 = 1465865132691170996866486179768828525073503120 := by decide +kernel
theorem c78 : Nat.choose 156 78 = 5825874245311064218315521996517139009907512400 := by decide +kernel
theorem c79 : Nat.choose 158 79 = 23156006494021191956342707682359261381151378400 := by decide +kernel
theorem c80 : Nat.choose 160 80 = 92045125813734238026462263037378063990076729140 := by decide +kernel
set_option maxHeartbeats 2500000 in
theorem mean1 : mean 1 = (1 : ℚ) / 1 := by
  norm_num [mean, Finset.sum_range_succ, c0]
set_option maxHeartbeats 2500000 in
theorem mean2 : mean 2 = (35 : ℚ) / 32 := by
  norm_num [mean, Finset.sum_range_succ, c0, c1, c2, c3]
set_option maxHeartbeats 2500000 in
theorem mean3 : mean 3 = (36465 : ℚ) / 32768 := by
  norm_num [mean, Finset.sum_range_succ, c0, c1, c2, c3, c4, c5, c6, c7, c8]
set_option maxHeartbeats 2500000 in
theorem mean4 : mean 4 = (300540195 : ℚ) / 268435456 := by
  norm_num [mean, Finset.sum_range_succ, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15]
set_option maxHeartbeats 2500000 in
theorem mean5 : mean 5 = (79006629023595 : ℚ) / 70368744177664 := by
  norm_num [mean, Finset.sum_range_succ, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24]
set_option maxHeartbeats 2500000 in
theorem mean6 : mean 6 = (331884405207627584403 : ℚ) / 295147905179352825856 := by
  norm_num [mean, Finset.sum_range_succ, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31, c32, c33, c34, c35]
set_option maxHeartbeats 2500000 in
theorem mean7 : mean 7 = (22292910726608249789889125025 : ℚ) / 19807040628566084398385987584 := by
  norm_num [mean, Finset.sum_range_succ, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31, c32, c33, c34, c35, c36, c37, c38, c39, c40, c41, c42, c43, c44, c45, c46, c47, c48]
set_option maxHeartbeats 2500000 in
theorem mean8 : mean 8 = (11975573020964041433067793888190275875 : ℚ) / 10633823966279326983230456482242756608 := by
  norm_num [mean, Finset.sum_range_succ, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31, c32, c33, c34, c35, c36, c37, c38, c39, c40, c41, c42, c43, c44, c45, c46, c47, c48, c49, c50, c51, c52, c53, c54, c55, c56, c57, c58, c59, c60, c61, c62, c63]
set_option maxHeartbeats 2500000 in
theorem mean9 : mean 9 = (411646257111422564507234009694940786177843149765 : ℚ) / 365375409332725729550921208179070754913983135744 := by
  norm_num [mean, Finset.sum_range_succ, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31, c32, c33, c34, c35, c36, c37, c38, c39, c40, c41, c42, c43, c44, c45, c46, c47, c48, c49, c50, c51, c52, c53, c54, c55, c56, c57, c58, c59, c60, c61, c62, c63, c64, c65, c66, c67, c68, c69, c70, c71, c72, c73, c74, c75, c76, c77, c78, c79, c80]
set_option maxHeartbeats 4000000 in
theorem den_eight : a 8 = 73222791895598040395939625423986137213129917738912050041051075 := by
  change (∑ i ∈ Finset.Icc 1 8,
    (((mean i).num : ℚ) * (mean (i+1)).den) /
      (((mean (i+1)).num : ℚ) * (mean i).den)).den = _
  have hI : Finset.Icc 1 8 = ({1,2,3,4,5,6,7,8} : Finset ℕ) := by decide
  rw [hI]
  norm_num [mean1, mean2, mean3, mean4, mean5, mean6, mean7, mean8, mean9]
  <;> decide +kernel

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a286178.main) := by
  intro h
  have hn : ¬ 31 ∣ a 8 := by rw [den_eight]; decide
  exact hn (h 8 (by decide) 31 (by decide) (by decide) (by decide))