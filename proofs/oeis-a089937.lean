import OMAStatements.S_oeis_a089937
import Mathlib

open PowerSeries OMA.S_oeis_a089937 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a089937.main := by
  have hV : ∀ d : Fin (2 ^ 6), LineOK (finFunctionFinEquiv.symm d : Fin 6 → Fin 2) ↔ ((d.val ||| (d.val >>> 1)) &&& 31 = 31) := by
    unfold LineOK
    decide +kernel
  have hR : ∀ d c' : Fin (2 ^ 6), BlockOK (finFunctionFinEquiv.symm d : Fin 6 → Fin 2) (finFunctionFinEquiv.symm c') ↔ (d.val ||| c'.val = 63) := by
    unfold BlockOK
    decide +kernel
  have h0 : ∀ d : Fin (2 ^ 6), (if ((d.val ||| (d.val >>> 1)) &&& 31 = 31) then (1 : ℤ) else 0) = ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1] : List ℤ).getD d.val 0 := by
    decide +kernel
  have hs0 : ∀ d : Fin (2 ^ 6), (∑ c' : Fin (2 ^ 6), (if ((d.val ||| (d.val >>> 1)) &&& 31 = 31) ∧ (d.val ||| c'.val = 63) then (1 : ℤ) else 0) * ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1] : List ℤ).getD c'.val 0) = ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 6, 10, 0, 0, 6, 9, 0, 10, 8, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 12, 0, 12, 10, 16, 0, 0, 0, 0, 0, 12, 9, 15, 0, 0, 10, 15, 0, 16, 13, 21] : List ℤ).getD d.val 0 := by
    decide +kernel
  have hs1 : ∀ d : Fin (2 ^ 6), (∑ c' : Fin (2 ^ 6), (if ((d.val ||| (d.val >>> 1)) &&& 31 = 31) ∧ (d.val ||| c'.val = 63) then (1 : ℤ) else 0) * ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 6, 10, 0, 0, 6, 9, 0, 10, 8, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 12, 0, 12, 10, 16, 0, 0, 0, 0, 0, 12, 9, 15, 0, 0, 10, 15, 0, 16, 13, 21] : List ℤ).getD c'.val 0) = ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 105, 92, 133, 0, 0, 92, 124, 0, 129, 119, 169, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 105, 141, 0, 135, 129, 181, 0, 0, 0, 0, 0, 141, 124, 179, 0, 0, 133, 179, 0, 181, 169, 239] : List ℤ).getD d.val 0 := by
    decide +kernel
  have hs2 : ∀ d : Fin (2 ^ 6), (∑ c' : Fin (2 ^ 6), (if ((d.val ||| (d.val >>> 1)) &&& 31 = 31) ∧ (d.val ||| c'.val = 63) then (1 : ℤ) else 0) * ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 105, 92, 133, 0, 0, 92, 124, 0, 129, 119, 169, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 105, 141, 0, 135, 129, 181, 0, 0, 0, 0, 0, 141, 124, 179, 0, 0, 133, 179, 0, 181, 169, 239] : List ℤ).getD c'.val 0) = ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1276, 1056, 1592, 0, 0, 1056, 1478, 0, 1579, 1376, 2036, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1276, 1780, 0, 1752, 1579, 2308, 0, 0, 0, 0, 0, 1780, 1478, 2225, 0, 0, 1592, 2225, 0, 2308, 2036, 2999] : List ℤ).getD d.val 0 := by
    decide +kernel
  have hs3 : ∀ d : Fin (2 ^ 6), (∑ c' : Fin (2 ^ 6), (if ((d.val ||| (d.val >>> 1)) &&& 31 = 31) ∧ (d.val ||| c'.val = 63) then (1 : ℤ) else 0) * ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1276, 1056, 1592, 0, 0, 1056, 1478, 0, 1579, 1376, 2036, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1276, 1780, 0, 1752, 1579, 2308, 0, 0, 0, 0, 0, 1780, 1478, 2225, 0, 0, 1592, 2225, 0, 2308, 2036, 2999] : List ℤ).getD c'.val 0) = ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15795, 13372, 19855, 0, 0, 13372, 18465, 0, 19498, 17377, 25338, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15795, 21741, 0, 21149, 19498, 28092, 0, 0, 0, 0, 0, 21741, 18465, 27380, 0, 0, 19855, 27380, 0, 28092, 25338, 36787] : List ℤ).getD d.val 0 := by
    decide +kernel
  have hs4 : ∀ d : Fin (2 ^ 6), (∑ c' : Fin (2 ^ 6), (if ((d.val ||| (d.val >>> 1)) &&& 31 = 31) ∧ (d.val ||| c'.val = 63) then (1 : ℤ) else 0) * ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15795, 13372, 19855, 0, 0, 13372, 18465, 0, 19498, 17377, 25338, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15795, 21741, 0, 21149, 19498, 28092, 0, 0, 0, 0, 0, 21741, 18465, 27380, 0, 0, 19855, 27380, 0, 28092, 25338, 36787] : List ℤ).getD c'.val 0) = ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 194486, 163241, 243727, 0, 0, 163241, 226542, 0, 240331, 212362, 311313, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 194486, 269038, 0, 262984, 240331, 348110, 0, 0, 0, 0, 0, 269038, 226542, 337777, 0, 0, 243727, 337777, 0, 348110, 311313, 454385] : List ℤ).getD d.val 0 := by
    decide +kernel
  have hs5 : ∀ d : Fin (2 ^ 6), (∑ c' : Fin (2 ^ 6), (if ((d.val ||| (d.val >>> 1)) &&& 31 = 31) ∧ (d.val ||| c'.val = 63) then (1 : ℤ) else 0) * ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 194486, 163241, 243727, 0, 0, 163241, 226542, 0, 240331, 212362, 311313, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 194486, 269038, 0, 262984, 240331, 348110, 0, 0, 0, 0, 0, 269038, 226542, 337777, 0, 0, 243727, 337777, 0, 348110, 311313, 454385] : List ℤ).getD c'.val 0) = ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2399167, 2020404, 3010261, 0, 0, 2020404, 2798590, 0, 2963486, 2627219, 3843618, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2399167, 3312625, 0, 3231947, 2963486, 4283912, 0, 0, 0, 0, 0, 3312625, 2798590, 4164050, 0, 0, 3010261, 4164050, 0, 4283912, 3843618, 5598861] : List ℤ).getD d.val 0 := by
    decide +kernel
  have hs6 : ∀ d : Fin (2 ^ 6), (∑ c' : Fin (2 ^ 6), (if ((d.val ||| (d.val >>> 1)) &&& 31 = 31) ∧ (d.val ||| c'.val = 63) then (1 : ℤ) else 0) * ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2399167, 2020404, 3010261, 0, 0, 2020404, 2798590, 0, 2963486, 2627219, 3843618, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2399167, 3312625, 0, 3231947, 2963486, 4283912, 0, 0, 0, 0, 0, 3312625, 2798590, 4164050, 0, 0, 3010261, 4164050, 0, 4283912, 3843618, 5598861] : List ℤ).getD c'.val 0) = ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 29575980, 24875307, 37091839, 0, 0, 24875307, 34481001, 0, 36538620, 32351982, 47367104, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 29575980, 40865811, 0, 39899926, 36538620, 52859116, 0, 0, 0, 0, 0, 40865811, 34481001, 51345156, 0, 0, 37091839, 51345156, 0, 52859116, 47367104, 69050253] : List ℤ).getD d.val 0 := by
    decide +kernel
  have hs7 : ∀ d : Fin (2 ^ 6), (∑ c' : Fin (2 ^ 6), (if ((d.val ||| (d.val >>> 1)) &&& 31 = 31) ∧ (d.val ||| c'.val = 63) then (1 : ℤ) else 0) * ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 29575980, 24875307, 37091839, 0, 0, 24875307, 34481001, 0, 36538620, 32351982, 47367104, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 29575980, 40865811, 0, 39899926, 36538620, 52859116, 0, 0, 0, 0, 0, 40865811, 34481001, 51345156, 0, 0, 37091839, 51345156, 0, 52859116, 47367104, 69050253] : List ℤ).getD c'.val 0) = ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 364693879, 306879378, 457452921, 0, 0, 306879378, 425266103, 0, 450520036, 399090345, 584144889, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 364693879, 503769273, 0, 491723049, 450520036, 651562576, 0, 0, 0, 0, 0, 503769273, 425266103, 633066935, 0, 0, 457452921, 633066935, 0, 651562576, 584144889, 851302029] : List ℤ).getD d.val 0 := by
    decide +kernel
  have hs8 : ∀ d : Fin (2 ^ 6), (∑ c' : Fin (2 ^ 6), (if ((d.val ||| (d.val >>> 1)) &&& 31 = 31) ∧ (d.val ||| c'.val = 63) then (1 : ℤ) else 0) * ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 364693879, 306879378, 457452921, 0, 0, 306879378, 425266103, 0, 450520036, 399090345, 584144889, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 364693879, 503769273, 0, 491723049, 450520036, 651562576, 0, 0, 0, 0, 0, 503769273, 425266103, 633066935, 0, 0, 457452921, 633066935, 0, 651562576, 584144889, 851302029] : List ℤ).getD c'.val 0) = ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4496512538, 3782986438, 5639798163, 0, 0, 3782986438, 5242917466, 0, 5554845576, 4919822646, 7201900474, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4496512538, 6211893253, 0, 6064012826, 5554845576, 8034558590, 0, 0, 0, 0, 0, 6211893253, 5242917466, 7805698914, 0, 0, 5639798163, 7805698914, 0, 8034558590, 7201900474, 10496827403] : List ℤ).getD d.val 0 := by
    decide +kernel
  have hs9 : ∀ d : Fin (2 ^ 6), (∑ c' : Fin (2 ^ 6), (if ((d.val ||| (d.val >>> 1)) &&& 31 = 31) ∧ (d.val ||| c'.val = 63) then (1 : ℤ) else 0) * ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4496512538, 3782986438, 5639798163, 0, 0, 3782986438, 5242917466, 0, 5554845576, 4919822646, 7201900474, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4496512538, 6211893253, 0, 6064012826, 5554845576, 8034558590, 0, 0, 0, 0, 0, 6211893253, 5242917466, 7805698914, 0, 0, 5639798163, 7805698914, 0, 8034558590, 7201900474, 10496827403] : List ℤ).getD c'.val 0) = ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 55442034911, 46647549576, 69540606327, 0, 0, 46647549576, 64647213092, 0, 68490651291, 60665141743, 88801115960, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 55442034911, 76589661935, 0, 74763252959, 68490651291, 99061062916, 0, 0, 0, 0, 0, 76589661935, 64647213092, 96243078927, 0, 0, 69540606327, 96243078927, 0, 99061062916, 88801115960, 129422885699] : List ℤ).getD d.val 0 := by
    decide +kernel
  have hs10 : ∀ d : Fin (2 ^ 6), (∑ c' : Fin (2 ^ 6), (if ((d.val ||| (d.val >>> 1)) &&& 31 = 31) ∧ (d.val ||| c'.val = 63) then (1 : ℤ) else 0) * ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 55442034911, 46647549576, 69540606327, 0, 0, 46647549576, 64647213092, 0, 68490651291, 60665141743, 88801115960, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 55442034911, 76589661935, 0, 74763252959, 68490651291, 99061062916, 0, 0, 0, 0, 0, 76589661935, 64647213092, 96243078927, 0, 0, 69540606327, 96243078927, 0, 99061062916, 88801115960, 129422885699] : List ℤ).getD c'.val 0) = ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 683591097966, 575141005352, 857415413841, 0, 0, 575141005352, 797079985695, 0, 844481389985, 747973746214, 1094895367795, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 683591097966, 944352118337, 0, 921847155206, 844481389985, 1221430566259, 0, 0, 0, 0, 0, 944352118337, 797079985695, 1186667085503, 0, 0, 857415413841, 1186667085503, 0, 1221430566259, 1094895367795, 1595777230271] : List ℤ).getD d.val 0 := by
    decide +kernel
  have hbase : ∀ d : Fin (2 ^ 6), (1 : ℤ) * ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 683591097966, 575141005352, 857415413841, 0, 0, 575141005352, 797079985695, 0, 844481389985, 747973746214, 1094895367795, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 683591097966, 944352118337, 0, 921847155206, 844481389985, 1221430566259, 0, 0, 0, 0, 0, 944352118337, 797079985695, 1186667085503, 0, 0, 857415413841, 1186667085503, 0, 1221430566259, 1094895367795, 1595777230271] : List ℤ).getD d.val 0 + (-8 : ℤ) * ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 55442034911, 46647549576, 69540606327, 0, 0, 46647549576, 64647213092, 0, 68490651291, 60665141743, 88801115960, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 55442034911, 76589661935, 0, 74763252959, 68490651291, 99061062916, 0, 0, 0, 0, 0, 76589661935, 64647213092, 96243078927, 0, 0, 69540606327, 96243078927, 0, 99061062916, 88801115960, 129422885699] : List ℤ).getD d.val 0 + (-62 : ℤ) * ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4496512538, 3782986438, 5639798163, 0, 0, 3782986438, 5242917466, 0, 5554845576, 4919822646, 7201900474, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4496512538, 6211893253, 0, 6064012826, 5554845576, 8034558590, 0, 0, 0, 0, 0, 6211893253, 5242917466, 7805698914, 0, 0, 5639798163, 7805698914, 0, 8034558590, 7201900474, 10496827403] : List ℤ).getD d.val 0 + (78 : ℤ) * ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 364693879, 306879378, 457452921, 0, 0, 306879378, 425266103, 0, 450520036, 399090345, 584144889, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 364693879, 503769273, 0, 491723049, 450520036, 651562576, 0, 0, 0, 0, 0, 503769273, 425266103, 633066935, 0, 0, 457452921, 633066935, 0, 651562576, 584144889, 851302029] : List ℤ).getD d.val 0 + (375 : ℤ) * ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 29575980, 24875307, 37091839, 0, 0, 24875307, 34481001, 0, 36538620, 32351982, 47367104, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 29575980, 40865811, 0, 39899926, 36538620, 52859116, 0, 0, 0, 0, 0, 40865811, 34481001, 51345156, 0, 0, 37091839, 51345156, 0, 52859116, 47367104, 69050253] : List ℤ).getD d.val 0 + (-300 : ℤ) * ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2399167, 2020404, 3010261, 0, 0, 2020404, 2798590, 0, 2963486, 2627219, 3843618, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2399167, 3312625, 0, 3231947, 2963486, 4283912, 0, 0, 0, 0, 0, 3312625, 2798590, 4164050, 0, 0, 3010261, 4164050, 0, 4283912, 3843618, 5598861] : List ℤ).getD d.val 0 + (-486 : ℤ) * ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 194486, 163241, 243727, 0, 0, 163241, 226542, 0, 240331, 212362, 311313, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 194486, 269038, 0, 262984, 240331, 348110, 0, 0, 0, 0, 0, 269038, 226542, 337777, 0, 0, 243727, 337777, 0, 348110, 311313, 454385] : List ℤ).getD d.val 0 + (385 : ℤ) * ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15795, 13372, 19855, 0, 0, 13372, 18465, 0, 19498, 17377, 25338, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15795, 21741, 0, 21149, 19498, 28092, 0, 0, 0, 0, 0, 21741, 18465, 27380, 0, 0, 19855, 27380, 0, 28092, 25338, 36787] : List ℤ).getD d.val 0 + (30 : ℤ) * ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1276, 1056, 1592, 0, 0, 1056, 1478, 0, 1579, 1376, 2036, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1276, 1780, 0, 1752, 1579, 2308, 0, 0, 0, 0, 0, 1780, 1478, 2225, 0, 0, 1592, 2225, 0, 2308, 2036, 2999] : List ℤ).getD d.val 0 + (-52 : ℤ) * ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 105, 92, 133, 0, 0, 92, 124, 0, 129, 119, 169, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 105, 141, 0, 135, 129, 181, 0, 0, 0, 0, 0, 141, 124, 179, 0, 0, 133, 179, 0, 181, 169, 239] : List ℤ).getD d.val 0 + (2 : ℤ) * ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 6, 10, 0, 0, 6, 9, 0, 10, 8, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 12, 0, 12, 10, 16, 0, 0, 0, 0, 0, 12, 9, 15, 0, 0, 10, 15, 0, 16, 13, 21] : List ℤ).getD d.val 0 + (1 : ℤ) * ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1] : List ℤ).getD d.val 0 = 0 := by
    decide +kernel
  have hsum0 : (∑ d : Fin (2 ^ 6), ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1] : List ℤ).getD d.val 0) = 21 := by
    decide +kernel
  have hsum1 : (∑ d : Fin (2 ^ 6), ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 6, 10, 0, 0, 6, 9, 0, 10, 8, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 12, 0, 12, 10, 16, 0, 0, 0, 0, 0, 12, 9, 15, 0, 0, 10, 15, 0, 16, 13, 21] : List ℤ).getD d.val 0) = 239 := by
    decide +kernel
  have hsum2 : (∑ d : Fin (2 ^ 6), ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 105, 92, 133, 0, 0, 92, 124, 0, 129, 119, 169, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 105, 141, 0, 135, 129, 181, 0, 0, 0, 0, 0, 141, 124, 179, 0, 0, 133, 179, 0, 181, 169, 239] : List ℤ).getD d.val 0) = 2999 := by
    decide +kernel
  have hsum3 : (∑ d : Fin (2 ^ 6), ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1276, 1056, 1592, 0, 0, 1056, 1478, 0, 1579, 1376, 2036, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1276, 1780, 0, 1752, 1579, 2308, 0, 0, 0, 0, 0, 1780, 1478, 2225, 0, 0, 1592, 2225, 0, 2308, 2036, 2999] : List ℤ).getD d.val 0) = 36787 := by
    decide +kernel
  have hsum4 : (∑ d : Fin (2 ^ 6), ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15795, 13372, 19855, 0, 0, 13372, 18465, 0, 19498, 17377, 25338, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15795, 21741, 0, 21149, 19498, 28092, 0, 0, 0, 0, 0, 21741, 18465, 27380, 0, 0, 19855, 27380, 0, 28092, 25338, 36787] : List ℤ).getD d.val 0) = 454385 := by
    decide +kernel
  have hsum5 : (∑ d : Fin (2 ^ 6), ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 194486, 163241, 243727, 0, 0, 163241, 226542, 0, 240331, 212362, 311313, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 194486, 269038, 0, 262984, 240331, 348110, 0, 0, 0, 0, 0, 269038, 226542, 337777, 0, 0, 243727, 337777, 0, 348110, 311313, 454385] : List ℤ).getD d.val 0) = 5598861 := by
    decide +kernel
  have hsum6 : (∑ d : Fin (2 ^ 6), ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2399167, 2020404, 3010261, 0, 0, 2020404, 2798590, 0, 2963486, 2627219, 3843618, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2399167, 3312625, 0, 3231947, 2963486, 4283912, 0, 0, 0, 0, 0, 3312625, 2798590, 4164050, 0, 0, 3010261, 4164050, 0, 4283912, 3843618, 5598861] : List ℤ).getD d.val 0) = 69050253 := by
    decide +kernel
  have hsum7 : (∑ d : Fin (2 ^ 6), ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 29575980, 24875307, 37091839, 0, 0, 24875307, 34481001, 0, 36538620, 32351982, 47367104, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 29575980, 40865811, 0, 39899926, 36538620, 52859116, 0, 0, 0, 0, 0, 40865811, 34481001, 51345156, 0, 0, 37091839, 51345156, 0, 52859116, 47367104, 69050253] : List ℤ).getD d.val 0) = 851302029 := by
    decide +kernel
  have hsum8 : (∑ d : Fin (2 ^ 6), ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 364693879, 306879378, 457452921, 0, 0, 306879378, 425266103, 0, 450520036, 399090345, 584144889, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 364693879, 503769273, 0, 491723049, 450520036, 651562576, 0, 0, 0, 0, 0, 503769273, 425266103, 633066935, 0, 0, 457452921, 633066935, 0, 651562576, 584144889, 851302029] : List ℤ).getD d.val 0) = 10496827403 := by
    decide +kernel
  have hsum9 : (∑ d : Fin (2 ^ 6), ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4496512538, 3782986438, 5639798163, 0, 0, 3782986438, 5242917466, 0, 5554845576, 4919822646, 7201900474, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4496512538, 6211893253, 0, 6064012826, 5554845576, 8034558590, 0, 0, 0, 0, 0, 6211893253, 5242917466, 7805698914, 0, 0, 5639798163, 7805698914, 0, 8034558590, 7201900474, 10496827403] : List ℤ).getD d.val 0) = 129422885699 := by
    decide +kernel
  have hsum10 : (∑ d : Fin (2 ^ 6), ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 55442034911, 46647549576, 69540606327, 0, 0, 46647549576, 64647213092, 0, 68490651291, 60665141743, 88801115960, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 55442034911, 76589661935, 0, 74763252959, 68490651291, 99061062916, 0, 0, 0, 0, 0, 76589661935, 64647213092, 96243078927, 0, 0, 69540606327, 96243078927, 0, 99061062916, 88801115960, 129422885699] : List ℤ).getD d.val 0) = 1595777230271 := by
    decide +kernel
  classical
  have Lcons : ∀ (n : ℕ) (b : Fin 6 → Fin 2) (y : Fin (n + 1) → Fin 6 → Fin 2),
      Good (Fin.cons b y : Fin (n + 2) → Fin 6 → Fin 2) ↔
        LineOK b ∧ BlockOK b (y 0) ∧ Good y := by
    intro n b y
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1 0, ?_, fun i => h1 i.succ, fun i j hij => ?_⟩
      · exact h2 0 (Fin.succ 0) (by simp)
      · exact h2 i.succ j.succ (by simp [hij])
    · rintro ⟨hb, hby, hy1, hy2⟩
      refine ⟨fun i => ?_, fun i j => ?_⟩
      · refine Fin.cases ?_ (fun i' => ?_) i
        · exact hb
        · exact hy1 i'
      · refine Fin.cases ?_ (fun i' => ?_) i
        · refine Fin.cases ?_ (fun j' => ?_) j
          · intro h
            simp at h
          · intro h
            have h0 : j' = 0 := Fin.ext (by simpa using h)
            subst h0
            exact hby
        · refine Fin.cases ?_ (fun j' => ?_) j
          · intro h
            simp at h
          · intro h
            exact hy2 i' j' (by simpa using h)
  obtain ⟨c, hc⟩ : ∃ c : (n : ℕ) → (Fin 6 → Fin 2) → ℤ, c = fun n b =>
      ((Finset.univ.filter (fun x : Fin (n + 1) → Fin 6 → Fin 2 => Good x ∧ x 0 = b)).card : ℤ) :=
    ⟨_, rfl⟩
  have L1 : ∀ n : ℕ, (a (n + 1) : ℤ) = ∑ b : Fin 6 → Fin 2, c n b := by
    intro n
    have h0 : a (n + 1) =
        (Finset.univ.filter (fun x : Fin (n + 1) → Fin 6 → Fin 2 => Good x)).card := by
      unfold a
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [h0, Finset.card_eq_sum_card_fiberwise (f := fun x => x 0) (t := Finset.univ)
      (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)), hc]
    push_cast
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [Finset.filter_filter]
  have L2 : ∀ b : Fin 6 → Fin 2, c 0 b = if LineOK b then 1 else 0 := by
    intro b
    rw [hc]
    beta_reduce
    split_ifs with h
    · have : (Finset.univ.filter (fun x : Fin (0 + 1) → Fin 6 → Fin 2 => Good x ∧ x 0 = b)) =
          {fun _ => b} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨-, hx⟩
          funext i
          have hi : i = 0 := Fin.ext (by omega)
          rw [hi, hx]
        · rintro rfl
          exact ⟨⟨fun _ => h, fun i j hij => by omega⟩, rfl⟩
      rw [this]
      simp
    · have : (Finset.univ.filter (fun x : Fin (0 + 1) → Fin 6 → Fin 2 => Good x ∧ x 0 = b)) = ∅ := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨⟨h1, -⟩, hx⟩
        exact h (hx ▸ h1 0)
      rw [this]
      simp
  have L3 : ∀ (n : ℕ) (b : Fin 6 → Fin 2), c (n + 1) b =
      ∑ a' : Fin 6 → Fin 2, (if LineOK b ∧ BlockOK b a' then 1 else 0) * c n a' := by
    intro n b
    rw [hc]
    simp only
    rw [Finset.card_eq_sum_card_fiberwise (f := fun x => x (Fin.succ 0)) (t := Finset.univ)
      (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))]
    push_cast
    refine Finset.sum_congr rfl (fun a' _ => ?_)
    rw [Finset.filter_filter]
    split_ifs with h
    · rw [one_mul]
      congr 1
      refine Finset.card_nbij' (fun x => Fin.tail x) (fun y => Fin.cons b y) ?_ ?_ ?_ ?_
      · intro x hx
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
        obtain ⟨⟨hg, h0⟩, h1⟩ := hx
        rw [← Fin.cons_self_tail x, h0] at hg
        exact ⟨((Lcons n b _).mp hg).2.2, h1⟩
      · intro y hy
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hy ⊢
        obtain ⟨hg, h0⟩ := hy
        refine ⟨⟨(Lcons n b y).mpr ⟨h.1, h0 ▸ h.2, hg⟩, rfl⟩, h0⟩
      · intro x hx
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx
        obtain ⟨⟨hg, h0⟩, h1⟩ := hx
        show Fin.cons b (Fin.tail x) = x
        rw [← h0]
        exact Fin.cons_self_tail x
      · intro y hy
        simp
    · rw [zero_mul]
      have : (Finset.univ.filter (fun x : Fin (n + 1 + 1) → Fin 6 → Fin 2 =>
          (Good x ∧ x 0 = b) ∧ x (Fin.succ 0) = a')) = ∅ := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨⟨hg, h0⟩, h1⟩
        rw [← Fin.cons_self_tail x, h0] at hg
        have := (Lcons n b _).mp hg
        exact h ⟨this.1, h1 ▸ this.2.1⟩
      rw [this]
      simp
  have hT0 : ∀ d : Fin (2 ^ 6), c 0 (finFunctionFinEquiv.symm d) = ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1] : List ℤ).getD d.val 0 := by
    intro d
    rw [L2]
    simp only [hV]
    exact h0 d
  have hT1 : ∀ d : Fin (2 ^ 6), c 1 (finFunctionFinEquiv.symm d) = ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 6, 10, 0, 0, 6, 9, 0, 10, 8, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 12, 0, 12, 10, 16, 0, 0, 0, 0, 0, 12, 9, 15, 0, 0, 10, 15, 0, 16, 13, 21] : List ℤ).getD d.val 0 := by
    intro d
    rw [show c 1 = c (0 + 1) from rfl, L3, ← Equiv.sum_comp finFunctionFinEquiv.symm]
    simp only [hV, hR, hT0]
    exact hs0 d
  have hT2 : ∀ d : Fin (2 ^ 6), c 2 (finFunctionFinEquiv.symm d) = ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 105, 92, 133, 0, 0, 92, 124, 0, 129, 119, 169, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 105, 141, 0, 135, 129, 181, 0, 0, 0, 0, 0, 141, 124, 179, 0, 0, 133, 179, 0, 181, 169, 239] : List ℤ).getD d.val 0 := by
    intro d
    rw [show c 2 = c (1 + 1) from rfl, L3, ← Equiv.sum_comp finFunctionFinEquiv.symm]
    simp only [hV, hR, hT1]
    exact hs1 d
  have hT3 : ∀ d : Fin (2 ^ 6), c 3 (finFunctionFinEquiv.symm d) = ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1276, 1056, 1592, 0, 0, 1056, 1478, 0, 1579, 1376, 2036, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1276, 1780, 0, 1752, 1579, 2308, 0, 0, 0, 0, 0, 1780, 1478, 2225, 0, 0, 1592, 2225, 0, 2308, 2036, 2999] : List ℤ).getD d.val 0 := by
    intro d
    rw [show c 3 = c (2 + 1) from rfl, L3, ← Equiv.sum_comp finFunctionFinEquiv.symm]
    simp only [hV, hR, hT2]
    exact hs2 d
  have hT4 : ∀ d : Fin (2 ^ 6), c 4 (finFunctionFinEquiv.symm d) = ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15795, 13372, 19855, 0, 0, 13372, 18465, 0, 19498, 17377, 25338, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15795, 21741, 0, 21149, 19498, 28092, 0, 0, 0, 0, 0, 21741, 18465, 27380, 0, 0, 19855, 27380, 0, 28092, 25338, 36787] : List ℤ).getD d.val 0 := by
    intro d
    rw [show c 4 = c (3 + 1) from rfl, L3, ← Equiv.sum_comp finFunctionFinEquiv.symm]
    simp only [hV, hR, hT3]
    exact hs3 d
  have hT5 : ∀ d : Fin (2 ^ 6), c 5 (finFunctionFinEquiv.symm d) = ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 194486, 163241, 243727, 0, 0, 163241, 226542, 0, 240331, 212362, 311313, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 194486, 269038, 0, 262984, 240331, 348110, 0, 0, 0, 0, 0, 269038, 226542, 337777, 0, 0, 243727, 337777, 0, 348110, 311313, 454385] : List ℤ).getD d.val 0 := by
    intro d
    rw [show c 5 = c (4 + 1) from rfl, L3, ← Equiv.sum_comp finFunctionFinEquiv.symm]
    simp only [hV, hR, hT4]
    exact hs4 d
  have hT6 : ∀ d : Fin (2 ^ 6), c 6 (finFunctionFinEquiv.symm d) = ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2399167, 2020404, 3010261, 0, 0, 2020404, 2798590, 0, 2963486, 2627219, 3843618, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2399167, 3312625, 0, 3231947, 2963486, 4283912, 0, 0, 0, 0, 0, 3312625, 2798590, 4164050, 0, 0, 3010261, 4164050, 0, 4283912, 3843618, 5598861] : List ℤ).getD d.val 0 := by
    intro d
    rw [show c 6 = c (5 + 1) from rfl, L3, ← Equiv.sum_comp finFunctionFinEquiv.symm]
    simp only [hV, hR, hT5]
    exact hs5 d
  have hT7 : ∀ d : Fin (2 ^ 6), c 7 (finFunctionFinEquiv.symm d) = ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 29575980, 24875307, 37091839, 0, 0, 24875307, 34481001, 0, 36538620, 32351982, 47367104, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 29575980, 40865811, 0, 39899926, 36538620, 52859116, 0, 0, 0, 0, 0, 40865811, 34481001, 51345156, 0, 0, 37091839, 51345156, 0, 52859116, 47367104, 69050253] : List ℤ).getD d.val 0 := by
    intro d
    rw [show c 7 = c (6 + 1) from rfl, L3, ← Equiv.sum_comp finFunctionFinEquiv.symm]
    simp only [hV, hR, hT6]
    exact hs6 d
  have hT8 : ∀ d : Fin (2 ^ 6), c 8 (finFunctionFinEquiv.symm d) = ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 364693879, 306879378, 457452921, 0, 0, 306879378, 425266103, 0, 450520036, 399090345, 584144889, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 364693879, 503769273, 0, 491723049, 450520036, 651562576, 0, 0, 0, 0, 0, 503769273, 425266103, 633066935, 0, 0, 457452921, 633066935, 0, 651562576, 584144889, 851302029] : List ℤ).getD d.val 0 := by
    intro d
    rw [show c 8 = c (7 + 1) from rfl, L3, ← Equiv.sum_comp finFunctionFinEquiv.symm]
    simp only [hV, hR, hT7]
    exact hs7 d
  have hT9 : ∀ d : Fin (2 ^ 6), c 9 (finFunctionFinEquiv.symm d) = ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4496512538, 3782986438, 5639798163, 0, 0, 3782986438, 5242917466, 0, 5554845576, 4919822646, 7201900474, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4496512538, 6211893253, 0, 6064012826, 5554845576, 8034558590, 0, 0, 0, 0, 0, 6211893253, 5242917466, 7805698914, 0, 0, 5639798163, 7805698914, 0, 8034558590, 7201900474, 10496827403] : List ℤ).getD d.val 0 := by
    intro d
    rw [show c 9 = c (8 + 1) from rfl, L3, ← Equiv.sum_comp finFunctionFinEquiv.symm]
    simp only [hV, hR, hT8]
    exact hs8 d
  have hT10 : ∀ d : Fin (2 ^ 6), c 10 (finFunctionFinEquiv.symm d) = ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 55442034911, 46647549576, 69540606327, 0, 0, 46647549576, 64647213092, 0, 68490651291, 60665141743, 88801115960, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 55442034911, 76589661935, 0, 74763252959, 68490651291, 99061062916, 0, 0, 0, 0, 0, 76589661935, 64647213092, 96243078927, 0, 0, 69540606327, 96243078927, 0, 99061062916, 88801115960, 129422885699] : List ℤ).getD d.val 0 := by
    intro d
    rw [show c 10 = c (9 + 1) from rfl, L3, ← Equiv.sum_comp finFunctionFinEquiv.symm]
    simp only [hV, hR, hT9]
    exact hs9 d
  have hT11 : ∀ d : Fin (2 ^ 6), c 11 (finFunctionFinEquiv.symm d) = ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 683591097966, 575141005352, 857415413841, 0, 0, 575141005352, 797079985695, 0, 844481389985, 747973746214, 1094895367795, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 683591097966, 944352118337, 0, 921847155206, 844481389985, 1221430566259, 0, 0, 0, 0, 0, 944352118337, 797079985695, 1186667085503, 0, 0, 857415413841, 1186667085503, 0, 1221430566259, 1094895367795, 1595777230271] : List ℤ).getD d.val 0 := by
    intro d
    rw [show c 11 = c (10 + 1) from rfl, L3, ← Equiv.sum_comp finFunctionFinEquiv.symm]
    simp only [hV, hR, hT10]
    exact hs10 d
  have hrec : ∀ (n : ℕ) (b : Fin 6 → Fin 2), (1 : ℤ) * c (n + 11) b + (-8 : ℤ) * c (n + 10) b + (-62 : ℤ) * c (n + 9) b + (78 : ℤ) * c (n + 8) b + (375 : ℤ) * c (n + 7) b + (-300 : ℤ) * c (n + 6) b + (-486 : ℤ) * c (n + 5) b + (385 : ℤ) * c (n + 4) b + (30 : ℤ) * c (n + 3) b + (-52 : ℤ) * c (n + 2) b + (2 : ℤ) * c (n + 1) b + (1 : ℤ) * c (n + 0) b = 0 := by
    intro n
    induction n with
    | zero =>
      intro b
      rw [← finFunctionFinEquiv.symm_apply_apply b]
      simp only [Nat.zero_add, hT0, hT1, hT2, hT3, hT4, hT5, hT6, hT7, hT8, hT9, hT10, hT11]
      exact hbase (finFunctionFinEquiv b)
    | succ n ih =>
      intro b
      show (1 : ℤ) * c (n + 11 + 1) b + (-8 : ℤ) * c (n + 10 + 1) b + (-62 : ℤ) * c (n + 9 + 1) b + (78 : ℤ) * c (n + 8 + 1) b + (375 : ℤ) * c (n + 7 + 1) b + (-300 : ℤ) * c (n + 6 + 1) b + (-486 : ℤ) * c (n + 5 + 1) b + (385 : ℤ) * c (n + 4 + 1) b + (30 : ℤ) * c (n + 3 + 1) b + (-52 : ℤ) * c (n + 2 + 1) b + (2 : ℤ) * c (n + 1 + 1) b + (1 : ℤ) * c (n + 0 + 1) b = 0
      rw [L3 (n + 11) b, L3 (n + 10) b, L3 (n + 9) b, L3 (n + 8) b, L3 (n + 7) b, L3 (n + 6) b, L3 (n + 5) b, L3 (n + 4) b, L3 (n + 3) b, L3 (n + 2) b, L3 (n + 1) b, L3 (n + 0) b]
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero (fun a' _ => ?_)
      have := ih a'
      generalize (if LineOK b ∧ BlockOK b a' then (1 : ℤ) else 0) = m
      linear_combination m * this
  have hA : ∀ n : ℕ, (1 : ℤ) * (a (n + 11 + 1) : ℤ) + (-8 : ℤ) * (a (n + 10 + 1) : ℤ) + (-62 : ℤ) * (a (n + 9 + 1) : ℤ) + (78 : ℤ) * (a (n + 8 + 1) : ℤ) + (375 : ℤ) * (a (n + 7 + 1) : ℤ) + (-300 : ℤ) * (a (n + 6 + 1) : ℤ) + (-486 : ℤ) * (a (n + 5 + 1) : ℤ) + (385 : ℤ) * (a (n + 4 + 1) : ℤ) + (30 : ℤ) * (a (n + 3 + 1) : ℤ) + (-52 : ℤ) * (a (n + 2 + 1) : ℤ) + (2 : ℤ) * (a (n + 1 + 1) : ℤ) + (1 : ℤ) * (a (n + 0 + 1) : ℤ) = 0 := by
    intro n
    rw [L1 (n + 11), L1 (n + 10), L1 (n + 9), L1 (n + 8), L1 (n + 7), L1 (n + 6), L1 (n + 5), L1 (n + 4), L1 (n + 3), L1 (n + 2), L1 (n + 1), L1 (n + 0)]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero (fun b _ => hrec n b)
  have ha1 : (a 1 : ℤ) = 21 := by
    rw [show a 1 = a (0 + 1) from rfl, L1, ← Equiv.sum_comp finFunctionFinEquiv.symm]
    simp only [hT0]
    exact hsum0
  have ha2 : (a 2 : ℤ) = 239 := by
    rw [show a 2 = a (1 + 1) from rfl, L1, ← Equiv.sum_comp finFunctionFinEquiv.symm]
    simp only [hT1]
    exact hsum1
  have ha3 : (a 3 : ℤ) = 2999 := by
    rw [show a 3 = a (2 + 1) from rfl, L1, ← Equiv.sum_comp finFunctionFinEquiv.symm]
    simp only [hT2]
    exact hsum2
  have ha4 : (a 4 : ℤ) = 36787 := by
    rw [show a 4 = a (3 + 1) from rfl, L1, ← Equiv.sum_comp finFunctionFinEquiv.symm]
    simp only [hT3]
    exact hsum3
  have ha5 : (a 5 : ℤ) = 454385 := by
    rw [show a 5 = a (4 + 1) from rfl, L1, ← Equiv.sum_comp finFunctionFinEquiv.symm]
    simp only [hT4]
    exact hsum4
  have ha6 : (a 6 : ℤ) = 5598861 := by
    rw [show a 6 = a (5 + 1) from rfl, L1, ← Equiv.sum_comp finFunctionFinEquiv.symm]
    simp only [hT5]
    exact hsum5
  have ha7 : (a 7 : ℤ) = 69050253 := by
    rw [show a 7 = a (6 + 1) from rfl, L1, ← Equiv.sum_comp finFunctionFinEquiv.symm]
    simp only [hT6]
    exact hsum6
  have ha8 : (a 8 : ℤ) = 851302029 := by
    rw [show a 8 = a (7 + 1) from rfl, L1, ← Equiv.sum_comp finFunctionFinEquiv.symm]
    simp only [hT7]
    exact hsum7
  have ha9 : (a 9 : ℤ) = 10496827403 := by
    rw [show a 9 = a (8 + 1) from rfl, L1, ← Equiv.sum_comp finFunctionFinEquiv.symm]
    simp only [hT8]
    exact hsum8
  have ha10 : (a 10 : ℤ) = 129422885699 := by
    rw [show a 10 = a (9 + 1) from rfl, L1, ← Equiv.sum_comp finFunctionFinEquiv.symm]
    simp only [hT9]
    exact hsum9
  have ha11 : (a 11 : ℤ) = 1595777230271 := by
    rw [show a 11 = a (10 + 1) from rfl, L1, ← Equiv.sum_comp finFunctionFinEquiv.symm]
    simp only [hT10]
    exact hsum10
  clear hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 hs9 hs10 hsum0 hsum1 hsum2 hsum3 hsum4 hsum5 hsum6 hsum7 hsum8 hsum9 hsum10 hT0 hT1 hT2 hT3 hT4 hT5 hT6 hT7 hT8 hT9 hT10 hT11 hbase h0 hV hR hrec L1 L2 L3 Lcons hc
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℚ, f = fun n => if n = 0 then (0 : ℚ) else (a n : ℚ) := ⟨_, rfl⟩
  have hf0 : f 0 = 0 := by rw [hf]; simp
  have hf1 : f 1 = 21 := by
    rw [hf]
    simp only [show ¬ ((1 : ℕ) = 0) by norm_num, if_false]
    exact_mod_cast ha1
  have hf2 : f 2 = 239 := by
    rw [hf]
    simp only [show ¬ ((2 : ℕ) = 0) by norm_num, if_false]
    exact_mod_cast ha2
  have hf3 : f 3 = 2999 := by
    rw [hf]
    simp only [show ¬ ((3 : ℕ) = 0) by norm_num, if_false]
    exact_mod_cast ha3
  have hf4 : f 4 = 36787 := by
    rw [hf]
    simp only [show ¬ ((4 : ℕ) = 0) by norm_num, if_false]
    exact_mod_cast ha4
  have hf5 : f 5 = 454385 := by
    rw [hf]
    simp only [show ¬ ((5 : ℕ) = 0) by norm_num, if_false]
    exact_mod_cast ha5
  have hf6 : f 6 = 5598861 := by
    rw [hf]
    simp only [show ¬ ((6 : ℕ) = 0) by norm_num, if_false]
    exact_mod_cast ha6
  have hf7 : f 7 = 69050253 := by
    rw [hf]
    simp only [show ¬ ((7 : ℕ) = 0) by norm_num, if_false]
    exact_mod_cast ha7
  have hf8 : f 8 = 851302029 := by
    rw [hf]
    simp only [show ¬ ((8 : ℕ) = 0) by norm_num, if_false]
    exact_mod_cast ha8
  have hf9 : f 9 = 10496827403 := by
    rw [hf]
    simp only [show ¬ ((9 : ℕ) = 0) by norm_num, if_false]
    exact_mod_cast ha9
  have hf10 : f 10 = 129422885699 := by
    rw [hf]
    simp only [show ¬ ((10 : ℕ) = 0) by norm_num, if_false]
    exact_mod_cast ha10
  have hf11 : f 11 = 1595777230271 := by
    rw [hf]
    simp only [show ¬ ((11 : ℕ) = 0) by norm_num, if_false]
    exact_mod_cast ha11
  have hfr : ∀ n : ℕ, (1 : ℚ) * f (n + 12) + (-8 : ℚ) * f (n + 11) + (-62 : ℚ) * f (n + 10) + (78 : ℚ) * f (n + 9) + (375 : ℚ) * f (n + 8) + (-300 : ℚ) * f (n + 7) + (-486 : ℚ) * f (n + 6) + (385 : ℚ) * f (n + 5) + (30 : ℚ) * f (n + 4) + (-52 : ℚ) * f (n + 3) + (2 : ℚ) * f (n + 2) + (1 : ℚ) * f (n + 1) = 0 := by
    intro n
    rw [hf]
    simp only [show ∀ k : ℕ, ¬ (n + (k + 1) = 0) from fun k => by omega, if_false]
    exact_mod_cast hA n
  unfold G
  rw [← hf]
  have hQ0 : constantCoeff (1 - 8 * X - 62 * X ^ 2 + 78 * X ^ 3 + 375 * X ^ 4 - 300 * X ^ 5 - 486 * X ^ 6 + 385 * X ^ 7 + 30 * X ^ 8 - 52 * X ^ 9 + 2 * X ^ 10 + X ^ 11 : ℚ⟦X⟧) ≠ 0 := by simp
  rw [PowerSeries.eq_mul_inv_iff_mul_eq hQ0]
  have key : C (1 : ℚ) * (X ^ 0 * PowerSeries.mk f) + C (-8 : ℚ) * (X ^ 1 * PowerSeries.mk f) + C (-62 : ℚ) * (X ^ 2 * PowerSeries.mk f) + C (78 : ℚ) * (X ^ 3 * PowerSeries.mk f) + C (375 : ℚ) * (X ^ 4 * PowerSeries.mk f) + C (-300 : ℚ) * (X ^ 5 * PowerSeries.mk f) + C (-486 : ℚ) * (X ^ 6 * PowerSeries.mk f) + C (385 : ℚ) * (X ^ 7 * PowerSeries.mk f) + C (30 : ℚ) * (X ^ 8 * PowerSeries.mk f) + C (-52 : ℚ) * (X ^ 9 * PowerSeries.mk f) + C (2 : ℚ) * (X ^ 10 * PowerSeries.mk f) + C (1 : ℚ) * (X ^ 11 * PowerSeries.mk f) = C (21 : ℚ) * X ^ 1 + C (71 : ℚ) * X ^ 2 + C (-215 : ℚ) * X ^ 3 + C (-385 : ℚ) * X ^ 4 + C (668 : ℚ) * X ^ 5 + C (234 : ℚ) * X ^ 6 + C (-400 : ℚ) * X ^ 7 + C (9 : ℚ) * X ^ 8 + C (49 : ℚ) * X ^ 9 + C (-3 : ℚ) * X ^ 10 + C (-1 : ℚ) * X ^ 11 := by
    ext n
    simp only [map_add, coeff_C_mul, coeff_X_pow_mul', coeff_X_pow, coeff_mk]
    rcases Nat.lt_or_ge n 12 with h | h
    · interval_cases n <;> norm_num [hf0, hf1, hf2, hf3, hf4, hf5, hf6, hf7, hf8, hf9, hf10, hf11]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 12 := ⟨n - 12, by omega⟩
      have c0 : 0 ≤ m + 12 := by omega
      have e0 : m + 12 - 0 = m + 12 := by omega
      have c1 : 1 ≤ m + 12 := by omega
      have e1 : m + 12 - 1 = m + 11 := by omega
      have c2 : 2 ≤ m + 12 := by omega
      have e2 : m + 12 - 2 = m + 10 := by omega
      have c3 : 3 ≤ m + 12 := by omega
      have e3 : m + 12 - 3 = m + 9 := by omega
      have c4 : 4 ≤ m + 12 := by omega
      have e4 : m + 12 - 4 = m + 8 := by omega
      have c5 : 5 ≤ m + 12 := by omega
      have e5 : m + 12 - 5 = m + 7 := by omega
      have c6 : 6 ≤ m + 12 := by omega
      have e6 : m + 12 - 6 = m + 6 := by omega
      have c7 : 7 ≤ m + 12 := by omega
      have e7 : m + 12 - 7 = m + 5 := by omega
      have c8 : 8 ≤ m + 12 := by omega
      have e8 : m + 12 - 8 = m + 4 := by omega
      have c9 : 9 ≤ m + 12 := by omega
      have e9 : m + 12 - 9 = m + 3 := by omega
      have c10 : 10 ≤ m + 12 := by omega
      have e10 : m + 12 - 10 = m + 2 := by omega
      have c11 : 11 ≤ m + 12 := by omega
      have e11 : m + 12 - 11 = m + 1 := by omega
      have d0 : ¬ (m + 12 = 1) := by omega
      have d1 : ¬ (m + 12 = 2) := by omega
      have d2 : ¬ (m + 12 = 3) := by omega
      have d3 : ¬ (m + 12 = 4) := by omega
      have d4 : ¬ (m + 12 = 5) := by omega
      have d5 : ¬ (m + 12 = 6) := by omega
      have d6 : ¬ (m + 12 = 7) := by omega
      have d7 : ¬ (m + 12 = 8) := by omega
      have d8 : ¬ (m + 12 = 9) := by omega
      have d9 : ¬ (m + 12 = 10) := by omega
      have d10 : ¬ (m + 12 = 11) := by omega
      simp only [if_pos c0, e0, if_pos c1, e1, if_pos c2, e2, if_pos c3, e3, if_pos c4, e4, if_pos c5, e5, if_pos c6, e6, if_pos c7, e7, if_pos c8, e8, if_pos c9, e9, if_pos c10, e10, if_pos c11, e11, if_neg d0, if_neg d1, if_neg d2, if_neg d3, if_neg d4, if_neg d5, if_neg d6, if_neg d7, if_neg d8, if_neg d9, if_neg d10]
      linear_combination hfr m
  simp only [map_neg, map_ofNat, map_one] at key
  linear_combination key
