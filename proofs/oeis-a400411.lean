import OMAStatements.S_oeis_a400411

open OMA.S_oeis_a400411 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a400411.main) := fun h => by
  obtain ⟨m, _ | _ | v, -, h3, h1, he⟩ := h.1 34
    ([19,15,11,7,3,34,20,21,16,17,12,13,8,9,4,5,1], [26,32,27,33,28,22,18,29,14,23,10,30,6,24,2,31,25])
    5 2160 (by unfold ordinary legal; decide) (by unfold returns; decide) fun ⟨k, hk⟩ => by
      have := hk 1 1 (by unfold completeRun; decide)
      have := hk 9 2 (by unfold completeRun; decide)
      omega
  · simp at h1
  · simp at he; omega
  · exact absurd (he ▸ dvd_mul_of_dvd_right (pow_dvd_pow 2 (by omega : 2 ≤ v + 2)) m : 2 ^ 2 ∣ 34) (by decide)
