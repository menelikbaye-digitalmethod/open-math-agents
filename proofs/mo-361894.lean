import OMAStatements.S_mo_361894

namespace OMA.P_mo_361894

open OMA.S_mo_361894

lemma pf_2 : Nat.primeFactorsList 2 = [2] := by
  simp only [Nat.primeFactorsList_ofNat]

lemma rad_2 : rad 2 = 2 := by
  rw [rad, Nat.primeFactors, pf_2]
  decide

lemma pf_6 : Nat.primeFactorsList 6 = [2, 3] := by
  simp only [Nat.primeFactorsList_ofNat]

lemma rad_6 : rad 6 = 6 := by
  rw [rad, Nat.primeFactors, pf_6]
  decide

lemma pf_12 : Nat.primeFactorsList 12 = [2, 2, 3] := by
  simp only [Nat.primeFactorsList_ofNat]

lemma rad_12 : rad 12 = 6 := by
  rw [rad, Nat.primeFactors, pf_12]
  decide

lemma pf_20 : Nat.primeFactorsList 20 = [2, 2, 5] := by
  simp only [Nat.primeFactorsList_ofNat]

lemma rad_20 : rad 20 = 10 := by
  rw [rad, Nat.primeFactors, pf_20]
  decide

lemma pf_30 : Nat.primeFactorsList 30 = [2, 3, 5] := by
  simp only [Nat.primeFactorsList_ofNat]

lemma rad_30 : rad 30 = 30 := by
  rw [rad, Nat.primeFactors, pf_30]
  decide

lemma pf_42 : Nat.primeFactorsList 42 = [2, 3, 7] := by
  simp only [Nat.primeFactorsList_ofNat]

lemma rad_42 : rad 42 = 42 := by
  rw [rad, Nat.primeFactors, pf_42]
  decide

lemma pf_72 : Nat.primeFactorsList 72 = [2, 2, 2, 3, 3] := by
  simp only [Nat.primeFactorsList_ofNat]

lemma rad_72 : rad 72 = 6 := by
  rw [rad, Nat.primeFactors, pf_72]
  decide

lemma pf_84 : Nat.primeFactorsList 84 = [2, 2, 3, 7] := by
  simp only [Nat.primeFactorsList_ofNat]

lemma rad_84 : rad 84 = 42 := by
  rw [rad, Nat.primeFactors, pf_84]
  decide

lemma pf_90 : Nat.primeFactorsList 90 = [2, 3, 3, 5] := by
  simp only [Nat.primeFactorsList_ofNat]

lemma rad_90 : rad 90 = 30 := by
  rw [rad, Nat.primeFactors, pf_90]
  decide

lemma pf_156 : Nat.primeFactorsList 156 = [2, 2, 3, 13] := by
  simp only [Nat.primeFactorsList_ofNat]

lemma rad_156 : rad 156 = 78 := by
  rw [rad, Nat.primeFactors, pf_156]
  decide

lemma pf_198 : Nat.primeFactorsList 198 = [2, 3, 3, 11] := by
  simp only [Nat.primeFactorsList_ofNat]

lemma rad_198 : rad 198 = 66 := by
  rw [rad, Nat.primeFactors, pf_198]
  decide

lemma pf_264 : Nat.primeFactorsList 264 = [2, 2, 2, 3, 11] := by
  simp only [Nat.primeFactorsList_ofNat]

lemma rad_264 : rad 264 = 66 := by
  rw [rad, Nat.primeFactors, pf_264]
  decide

lemma pf_272 : Nat.primeFactorsList 272 = [2, 2, 2, 2, 17] := by
  simp only [Nat.primeFactorsList_ofNat]

lemma rad_272 : rad 272 = 34 := by
  rw [rad, Nat.primeFactors, pf_272]
  decide

lemma pf_342 : Nat.primeFactorsList 342 = [2, 3, 3, 19] := by
  simp only [Nat.primeFactorsList_ofNat]

lemma rad_342 : rad 342 = 114 := by
  rw [rad, Nat.primeFactors, pf_342]
  decide

lemma pf_468 : Nat.primeFactorsList 468 = [2, 2, 3, 3, 13] := by
  simp only [Nat.primeFactorsList_ofNat]

lemma rad_468 : rad 468 = 78 := by
  rw [rad, Nat.primeFactors, pf_468]
  decide

lemma pf_600 : Nat.primeFactorsList 600 = [2, 2, 2, 3, 5, 5] := by
  simp only [Nat.primeFactorsList_ofNat]

lemma rad_600 : rad 600 = 30 := by
  rw [rad, Nat.primeFactors, pf_600]
  decide

lemma pf_912 : Nat.primeFactorsList 912 = [2, 2, 2, 2, 3, 19] := by
  simp only [Nat.primeFactorsList_ofNat]

lemma rad_912 : rad 912 = 114 := by
  rw [rad, Nat.primeFactors, pf_912]
  decide

lemma pf_1056 : Nat.primeFactorsList 1056 = [2, 2, 2, 2, 2, 3, 11] := by
  simp only [Nat.primeFactorsList_ofNat]

lemma rad_1056 : rad 1056 = 66 := by
  rw [rad, Nat.primeFactors, pf_1056]
  decide

lemma pf_1224 : Nat.primeFactorsList 1224 = [2, 2, 2, 3, 3, 17] := by
  simp only [Nat.primeFactorsList_ofNat]

lemma rad_1224 : rad 1224 = 102 := by
  rw [rad, Nat.primeFactors, pf_1224]
  decide

lemma pf_1332 : Nat.primeFactorsList 1332 = [2, 2, 3, 3, 37] := by
  simp only [Nat.primeFactorsList_ofNat]

lemma rad_1332 : rad 1332 = 222 := by
  rw [rad, Nat.primeFactors, pf_1332]
  decide

lemma pf_2352 : Nat.primeFactorsList 2352 = [2, 2, 2, 2, 3, 7, 7] := by
  simp only [Nat.primeFactorsList_ofNat]

lemma rad_2352 : rad 2352 = 42 := by
  rw [rad, Nat.primeFactors, pf_2352]
  decide

lemma pf_3360 : Nat.primeFactorsList 3360 = [2, 2, 2, 2, 2, 3, 5, 7] := by
  simp only [Nat.primeFactorsList_ofNat]

lemma rad_3360 : rad 3360 = 210 := by
  rw [rad, Nat.primeFactors, pf_3360]
  decide

lemma pf_3600 : Nat.primeFactorsList 3600 = [2, 2, 2, 2, 3, 3, 5, 5] := by
  simp only [Nat.primeFactorsList_ofNat]

lemma rad_3600 : rad 3600 = 30 := by
  rw [rad, Nat.primeFactors, pf_3600]
  decide

lemma pf_4160 : Nat.primeFactorsList 4160 = [2, 2, 2, 2, 2, 2, 5, 13] := by
  simp only [Nat.primeFactorsList_ofNat]

lemma rad_4160 : rad 4160 = 130 := by
  rw [rad, Nat.primeFactors, pf_4160]
  decide

lemma pf_5256 : Nat.primeFactorsList 5256 = [2, 2, 2, 3, 3, 73] := by
  simp only [Nat.primeFactorsList_ofNat]

lemma rad_5256 : rad 5256 = 438 := by
  rw [rad, Nat.primeFactors, pf_5256]
  decide

lemma pf_9312 : Nat.primeFactorsList 9312 = [2, 2, 2, 2, 2, 3, 97] := by
  simp only [Nat.primeFactorsList_ofNat]

lemma rad_9312 : rad 9312 = 582 := by
  rw [rad, Nat.primeFactors, pf_9312]
  decide

lemma pf_11808 : Nat.primeFactorsList 11808 = [2, 2, 2, 2, 2, 3, 3, 41] := by
  simp only [Nat.primeFactorsList_ofNat]

lemma rad_11808 : rad 11808 = 246 := by
  rw [rad, Nat.primeFactors, pf_11808]
  decide

lemma pf_12864 : Nat.primeFactorsList 12864 = [2, 2, 2, 2, 2, 2, 3, 67] := by
  simp only [Nat.primeFactorsList_ofNat]

lemma rad_12864 : rad 12864 = 402 := by
  rw [rad, Nat.primeFactors, pf_12864]
  decide

lemma pf_16512 : Nat.primeFactorsList 16512 = [2, 2, 2, 2, 2, 2, 2, 3, 43] := by
  simp only [Nat.primeFactorsList_ofNat]

lemma rad_16512 : rad 16512 = 258 := by
  rw [rad, Nat.primeFactors, pf_16512]
  decide

lemma pf_20880 : Nat.primeFactorsList 20880 = [2, 2, 2, 2, 3, 3, 5, 29] := by
  simp only [Nat.primeFactorsList_ofNat]

lemma rad_20880 : rad 20880 = 870 := by
  rw [rad, Nat.primeFactors, pf_20880]
  decide

lemma pf_37056 : Nat.primeFactorsList 37056 = [2, 2, 2, 2, 2, 2, 3, 193] := by
  simp only [Nat.primeFactorsList_ofNat]

lemma rad_37056 : rad 37056 = 1158 := by
  rw [rad, Nat.primeFactors, pf_37056]
  decide

lemma pf_42048 : Nat.primeFactorsList 42048 = [2, 2, 2, 2, 2, 2, 3, 3, 73] := by
  simp only [Nat.primeFactorsList_ofNat]

lemma rad_42048 : rad 42048 = 438 := by
  rw [rad, Nat.primeFactors, pf_42048]
  decide

lemma pf_50304 : Nat.primeFactorsList 50304 = [2, 2, 2, 2, 2, 2, 2, 3, 131] := by
  simp only [Nat.primeFactorsList_ofNat]

lemma rad_50304 : rad 50304 = 786 := by
  rw [rad, Nat.primeFactors, pf_50304]
  decide

lemma pf_83232 : Nat.primeFactorsList 83232 = [2, 2, 2, 2, 2, 3, 3, 17, 17] := by
  simp only [Nat.primeFactorsList_ofNat]

lemma rad_83232 : rad 83232 = 102 := by
  rw [rad, Nat.primeFactors, pf_83232]
  decide

lemma pf_147840 : Nat.primeFactorsList 147840 = [2, 2, 2, 2, 2, 2, 2, 3, 5, 7, 11] := by
  simp only [Nat.primeFactorsList_ofNat]

lemma rad_147840 : rad 147840 = 2310 := by
  rw [rad, Nat.primeFactors, pf_147840]
  decide

lemma pf_332352 : Nat.primeFactorsList 332352 = [2, 2, 2, 2, 2, 2, 3, 3, 577] := by
  simp only [Nat.primeFactorsList_ofNat]

lemma rad_332352 : rad 332352 = 3462 := by
  rw [rad, Nat.primeFactors, pf_332352]
  decide

lemma pf_1328256 : Nat.primeFactorsList 1328256 = [2, 2, 2, 2, 2, 2, 2, 3, 3, 1153] := by
  simp only [Nat.primeFactorsList_ofNat]

lemma rad_1328256 : rad 1328256 = 6918 := by
  rw [rad, Nat.primeFactors, pf_1328256]
  decide

/-- The finite set of positive integers carrying the test vector. -/
def S : Finset ℕ := [1, 2, 3, 4, 6, 8, 9, 12, 16, 18, 24, 32, 36, 48, 64, 72, 96, 144, 192, 288, 384, 576, 1152].toFinset

/-- The integer test vector. -/
noncomputable def c (a : ℕ) : ℝ :=
  if a = 1 then (-4 : ℝ) else (if a = 2 then (5 : ℝ) else (if a = 3 then (6 : ℝ) else (if a = 4 then (-5 : ℝ) else (if a = 6 then (-8 : ℝ) else (if a = 8 then (6 : ℝ) else (if a = 9 then (-4 : ℝ) else (if a = 12 then (7 : ℝ) else (if a = 16 then (-5 : ℝ) else (if a = 18 then (5 : ℝ) else (if a = 24 then (-10 : ℝ) else (if a = 32 then (5 : ℝ) else (if a = 36 then (-5 : ℝ) else (if a = 48 then (9 : ℝ) else (if a = 64 then (-4 : ℝ) else (if a = 72 then (7 : ℝ) else (if a = 96 then (-7 : ℝ) else (if a = 144 then (-7 : ℝ) else (if a = 192 then (8 : ℝ) else (if a = 288 then (5 : ℝ) else (if a = 384 then (-5 : ℝ) else (if a = 576 then (-5 : ℝ) else (if a = 1152 then (4 : ℝ) else (0)))))))))))))))))))))))

lemma inner_1 : ∑ b ∈ S, c b * k 1 b = (-81549123412363784292 : ℝ) / 1577114955000762512335 := by
  rw [S, List.sum_toFinset _ (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, c, k, Nat.reduceMul, Nat.reduceAdd, Nat.reduceGcd, Nat.reducePow, Nat.reduceDiv, rad_2, rad_6, rad_12, rad_20, rad_42, rad_72, rad_90, rad_156, rad_272, rad_342, rad_600, rad_1056, rad_1332, rad_2352, rad_4160, rad_5256, rad_9312, rad_20880, rad_37056, rad_83232, rad_147840, rad_332352, rad_1328256]
  norm_num

lemma inner_2 : ∑ b ∈ S, c b * k 2 b = (-37141111923910252 : ℝ) / 586215446041666155 := by
  rw [S, List.sum_toFinset _ (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, c, k, Nat.reduceMul, Nat.reduceAdd, Nat.reduceGcd, Nat.reducePow, Nat.reduceDiv, rad_2, rad_6, rad_12, rad_20, rad_30, rad_42, rad_72, rad_90, rad_156, rad_198, rad_272, rad_342, rad_600, rad_1056, rad_1332, rad_2352, rad_5256, rad_9312, rad_20880, rad_37056, rad_83232, rad_332352]
  norm_num

lemma inner_3 : ∑ b ∈ S, c b * k 3 b = (-51369890857618 : ℝ) / 261577364893845 := by
  rw [S, List.sum_toFinset _ (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, c, k, Nat.reduceMul, Nat.reduceAdd, Nat.reduceGcd, Nat.reducePow, Nat.reduceDiv, rad_2, rad_6, rad_12, rad_20, rad_30, rad_42, rad_72, rad_84, rad_156, rad_264, rad_272, rad_600, rad_912, rad_1056, rad_2352, rad_3360, rad_4160, rad_9312, rad_12864, rad_16512, rad_37056, rad_147840]
  norm_num

lemma inner_4 : ∑ b ∈ S, c b * k 4 b = (-1832012738099 : ℝ) / 36848700373485 := by
  rw [S, List.sum_toFinset _ (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, c, k, Nat.reduceMul, Nat.reduceAdd, Nat.reduceGcd, Nat.reducePow, Nat.reduceDiv, rad_2, rad_6, rad_12, rad_20, rad_30, rad_42, rad_72, rad_84, rad_90, rad_156, rad_198, rad_272, rad_342, rad_468, rad_600, rad_1332, rad_2352, rad_5256, rad_9312, rad_20880, rad_83232]
  norm_num

lemma inner_6 : ∑ b ∈ S, c b * k 6 b = (-21958653697 : ℝ) / 90793948245 := by
  rw [S, List.sum_toFinset _ (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, c, k, Nat.reduceMul, Nat.reduceAdd, Nat.reduceGcd, Nat.reducePow, Nat.reduceDiv, rad_2, rad_6, rad_12, rad_20, rad_30, rad_42, rad_72, rad_84, rad_156, rad_264, rad_272, rad_600, rad_912, rad_1056, rad_2352, rad_3360, rad_4160, rad_9312, rad_37056]
  norm_num

lemma inner_8 : ∑ b ∈ S, c b * k 8 b = (-47096223487 : ℝ) / 379883509005 := by
  rw [S, List.sum_toFinset _ (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, c, k, Nat.reduceMul, Nat.reduceAdd, Nat.reduceGcd, Nat.reducePow, Nat.reduceDiv, rad_2, rad_6, rad_12, rad_20, rad_30, rad_42, rad_72, rad_84, rad_90, rad_156, rad_198, rad_264, rad_342, rad_468, rad_600, rad_1224, rad_1332, rad_2352, rad_5256, rad_20880]
  norm_num

lemma inner_9 : ∑ b ∈ S, c b * k 9 b = (-4537280656378 : ℝ) / 71147296882155 := by
  rw [S, List.sum_toFinset _ (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, c, k, Nat.reduceMul, Nat.reduceAdd, Nat.reduceGcd, Nat.reducePow, Nat.reduceDiv, rad_2, rad_6, rad_12, rad_20, rad_30, rad_72, rad_84, rad_90, rad_198, rad_264, rad_272, rad_468, rad_912, rad_1056, rad_1224, rad_3360, rad_3600, rad_4160, rad_11808, rad_12864, rad_16512, rad_42048, rad_50304]
  norm_num

lemma inner_12 : ∑ b ∈ S, c b * k 12 b = (-12041657 : ℝ) / 42766815 := by
  rw [S, List.sum_toFinset _ (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, c, k, Nat.reduceMul, Nat.reduceAdd, Nat.reduceGcd, Nat.reducePow, Nat.reduceDiv, rad_2, rad_6, rad_12, rad_20, rad_30, rad_42, rad_72, rad_84, rad_156, rad_264, rad_272, rad_600, rad_912, rad_1056, rad_2352, rad_9312]
  norm_num

lemma inner_16 : ∑ b ∈ S, c b * k 16 b = (-38809437 : ℝ) / 623782445 := by
  rw [S, List.sum_toFinset _ (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, c, k, Nat.reduceMul, Nat.reduceAdd, Nat.reduceGcd, Nat.reducePow, Nat.reduceDiv, rad_2, rad_6, rad_12, rad_20, rad_30, rad_42, rad_72, rad_84, rad_90, rad_156, rad_198, rad_264, rad_272, rad_342, rad_468, rad_600, rad_912, rad_1224, rad_1332, rad_3600, rad_5256]
  norm_num

lemma inner_18 : ∑ b ∈ S, c b * k 18 b = (-2998705477 : ℝ) / 13322524215 := by
  rw [S, List.sum_toFinset _ (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, c, k, Nat.reduceMul, Nat.reduceAdd, Nat.reduceGcd, Nat.reducePow, Nat.reduceDiv, rad_2, rad_6, rad_12, rad_20, rad_30, rad_42, rad_72, rad_84, rad_90, rad_198, rad_264, rad_272, rad_342, rad_468, rad_912, rad_1056, rad_1224, rad_3360, rad_3600, rad_4160, rad_11808, rad_12864]
  norm_num

lemma inner_24 : ∑ b ∈ S, c b * k 24 b = (-15089 : ℝ) / 255255 := by
  rw [S, List.sum_toFinset _ (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, c, k, Nat.reduceMul, Nat.reduceAdd, Nat.reduceGcd, Nat.reducePow, Nat.reduceDiv, rad_2, rad_6, rad_12, rad_20, rad_30, rad_42, rad_72, rad_84, rad_156, rad_264, rad_272, rad_600, rad_2352]
  norm_num

lemma inner_32 : ∑ b ∈ S, c b * k 32 b = (80969908 : ℝ) / 490480991 := by
  rw [S, List.sum_toFinset _ (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, c, k, Nat.reduceMul, Nat.reduceAdd, Nat.reduceGcd, Nat.reducePow, Nat.reduceDiv, rad_2, rad_6, rad_12, rad_20, rad_30, rad_42, rad_72, rad_84, rad_90, rad_156, rad_198, rad_264, rad_272, rad_342, rad_468, rad_912, rad_1056, rad_1224, rad_1332, rad_3360, rad_3600, rad_11808]
  norm_num

lemma inner_36 : ∑ b ∈ S, c b * k 36 b = (-1513146 : ℝ) / 8544965 := by
  rw [S, List.sum_toFinset _ (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, c, k, Nat.reduceMul, Nat.reduceAdd, Nat.reduceGcd, Nat.reducePow, Nat.reduceDiv, rad_2, rad_6, rad_12, rad_20, rad_30, rad_42, rad_72, rad_84, rad_90, rad_156, rad_198, rad_264, rad_272, rad_342, rad_468, rad_912, rad_1056, rad_1224, rad_1332, rad_3360, rad_3600]
  norm_num

lemma inner_48 : ∑ b ∈ S, c b * k 48 b = (-418192 : ℝ) / 1616615 := by
  rw [S, List.sum_toFinset _ (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, c, k, Nat.reduceMul, Nat.reduceAdd, Nat.reduceGcd, Nat.reducePow, Nat.reduceDiv, rad_2, rad_6, rad_12, rad_20, rad_30, rad_42, rad_72, rad_84, rad_156, rad_264, rad_272, rad_600, rad_912, rad_2352]
  norm_num

lemma inner_64 : ∑ b ∈ S, c b * k 64 b = (476299420 : ℝ) / 5894207683 := by
  rw [S, List.sum_toFinset _ (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, c, k, Nat.reduceMul, Nat.reduceAdd, Nat.reduceGcd, Nat.reducePow, Nat.reduceDiv, rad_2, rad_6, rad_12, rad_20, rad_30, rad_42, rad_72, rad_84, rad_90, rad_198, rad_264, rad_272, rad_342, rad_468, rad_912, rad_1056, rad_1224, rad_3360, rad_3600, rad_4160, rad_11808, rad_12864, rad_42048]
  norm_num

lemma inner_72 : ∑ b ∈ S, c b * k 72 b = (27713729 : ℝ) / 623782445 := by
  rw [S, List.sum_toFinset _ (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, c, k, Nat.reduceMul, Nat.reduceAdd, Nat.reduceGcd, Nat.reducePow, Nat.reduceDiv, rad_2, rad_6, rad_12, rad_20, rad_30, rad_42, rad_72, rad_84, rad_90, rad_156, rad_198, rad_264, rad_272, rad_342, rad_468, rad_600, rad_912, rad_1224, rad_1332, rad_5256]
  norm_num

lemma inner_96 : ∑ b ∈ S, c b * k 96 b = (16771647 : ℝ) / 156811655 := by
  rw [S, List.sum_toFinset _ (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, c, k, Nat.reduceMul, Nat.reduceAdd, Nat.reduceGcd, Nat.reducePow, Nat.reduceDiv, rad_2, rad_6, rad_12, rad_20, rad_30, rad_42, rad_72, rad_84, rad_156, rad_264, rad_272, rad_600, rad_912, rad_1056, rad_2352, rad_3360, rad_9312]
  norm_num

lemma inner_144 : ∑ b ∈ S, c b * k 144 b = (-3926172436 : ℝ) / 34534864455 := by
  rw [S, List.sum_toFinset _ (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, c, k, Nat.reduceMul, Nat.reduceAdd, Nat.reduceGcd, Nat.reducePow, Nat.reduceDiv, rad_2, rad_6, rad_12, rad_20, rad_30, rad_42, rad_72, rad_84, rad_90, rad_156, rad_198, rad_264, rad_272, rad_342, rad_468, rad_600, rad_1332, rad_2352, rad_5256, rad_20880]
  norm_num

lemma inner_192 : ∑ b ∈ S, c b * k 192 b = (1073623052917 : ℝ) / 6083194532415 := by
  rw [S, List.sum_toFinset _ (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, c, k, Nat.reduceMul, Nat.reduceAdd, Nat.reduceGcd, Nat.reducePow, Nat.reduceDiv, rad_2, rad_6, rad_12, rad_20, rad_30, rad_42, rad_72, rad_84, rad_156, rad_264, rad_272, rad_600, rad_912, rad_1056, rad_2352, rad_3360, rad_4160, rad_9312, rad_12864, rad_37056]
  norm_num

lemma inner_288 : ∑ b ∈ S, c b * k 288 b = (216949386917 : ℝ) / 12282900124495 := by
  rw [S, List.sum_toFinset _ (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, c, k, Nat.reduceMul, Nat.reduceAdd, Nat.reduceGcd, Nat.reducePow, Nat.reduceDiv, rad_2, rad_6, rad_12, rad_20, rad_30, rad_42, rad_72, rad_84, rad_90, rad_156, rad_198, rad_272, rad_342, rad_600, rad_1056, rad_1332, rad_2352, rad_5256, rad_9312, rad_20880, rad_83232]
  norm_num

lemma inner_384 : ∑ b ∈ S, c b * k 384 b = (-1096835431217363 : ℝ) / 11422211600364565 := by
  rw [S, List.sum_toFinset _ (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, c, k, Nat.reduceMul, Nat.reduceAdd, Nat.reduceGcd, Nat.reducePow, Nat.reduceDiv, rad_2, rad_6, rad_12, rad_20, rad_30, rad_42, rad_72, rad_84, rad_156, rad_264, rad_272, rad_600, rad_912, rad_1056, rad_2352, rad_3360, rad_4160, rad_9312, rad_12864, rad_16512, rad_37056, rad_50304, rad_147840]
  norm_num

lemma inner_576 : ∑ b ∈ S, c b * k 576 b = (145715153009215316 : ℝ) / 586215446041666155 := by
  rw [S, List.sum_toFinset _ (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, c, k, Nat.reduceMul, Nat.reduceAdd, Nat.reduceGcd, Nat.reducePow, Nat.reduceDiv, rad_2, rad_6, rad_12, rad_20, rad_30, rad_42, rad_72, rad_90, rad_156, rad_272, rad_342, rad_600, rad_1056, rad_1332, rad_2352, rad_4160, rad_5256, rad_9312, rad_20880, rad_37056, rad_83232, rad_332352]
  norm_num

lemma inner_1152 : ∑ b ∈ S, c b * k 1152 b = (-5095339204575710873149 : ℝ) / 67815943065032788030405 := by
  rw [S, List.sum_toFinset _ (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, c, k, Nat.reduceMul, Nat.reduceAdd, Nat.reduceGcd, Nat.reducePow, Nat.reduceDiv, rad_2, rad_6, rad_12, rad_20, rad_42, rad_72, rad_156, rad_272, rad_342, rad_600, rad_1056, rad_1332, rad_2352, rad_4160, rad_5256, rad_9312, rad_16512, rad_20880, rad_37056, rad_83232, rad_147840, rad_332352, rad_1328256]
  norm_num

lemma outer_sum (f : ℕ → ℝ) : ∑ a ∈ S, f a = (([1, 2, 3, 4, 6, 8, 9, 12, 16, 18, 24, 32, 36, 48, 64, 72, 96, 144, 192, 288, 384, 576, 1152] : List ℕ).map f).sum := by
  rw [S, List.sum_toFinset _ (by decide)]

lemma key : ∑ a ∈ S, ∑ b ∈ S, c a * c b * k a b < 0 := by
  have h1 : ∀ a, ∑ b ∈ S, c a * c b * k a b = c a * ∑ b ∈ S, c b * k a b := by
    intro a
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun b _ => by ring)
  simp only [h1]
  rw [outer_sum]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [inner_1, inner_2, inner_3, inner_4, inner_6, inner_8, inner_9, inner_12, inner_16, inner_18, inner_24, inner_32, inner_36, inner_48, inner_64, inner_72, inner_96, inner_144, inner_192, inner_288, inner_384, inner_576, inner_1152]
  simp only [c]
  norm_num

lemma S_pos : ∀ a ∈ S, 1 ≤ a := by
  intro a ha
  rw [S] at ha
  simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega

end OMA.P_mo_361894

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_361894.main) := by
  intro h
  have h1 := h OMA.P_mo_361894.S OMA.P_mo_361894.c OMA.P_mo_361894.S_pos
  linarith [OMA.P_mo_361894.key]
