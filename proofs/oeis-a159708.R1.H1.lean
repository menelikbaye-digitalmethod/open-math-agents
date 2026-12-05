import OMAReductions.R_oeis_a159708_R1
-- Step oeis-a159708.R1.H1: hypothesis H1 of reduction oeis-a159708.R1
-- Credit: @muhuuh

/-!
A finite check. For each `4093 < n ≤ 4300` an explicit Goldbach pair `p < q` of `2n` with a prime
strictly between them (so they are not consecutive), each member being one end of an explicit pair
of consecutive primes differing by 6 (the gap has no prime, checked by `interval_cases`).
-/

namespace OMA.P_oeis_a159708_R1_H1

open OMA.S_oeis_a159708

theorem csp_23 : IsConsecutiveSexyPair 23 29 := by
  unfold IsConsecutiveSexyPair ConsecutivePrimes
  refine ⟨⟨by norm_num, by norm_num, by norm_num, fun z hz haz => ?_⟩, by norm_num⟩
  rcases Nat.lt_or_ge z 29 with hlt | hge
  · interval_cases z <;> norm_num at hz
  · exact hge

theorem csp_31 : IsConsecutiveSexyPair 31 37 := by
  unfold IsConsecutiveSexyPair ConsecutivePrimes
  refine ⟨⟨by norm_num, by norm_num, by norm_num, fun z hz haz => ?_⟩, by norm_num⟩
  rcases Nat.lt_or_ge z 37 with hlt | hge
  · interval_cases z <;> norm_num at hz
  · exact hge

theorem csp_47 : IsConsecutiveSexyPair 47 53 := by
  unfold IsConsecutiveSexyPair ConsecutivePrimes
  refine ⟨⟨by norm_num, by norm_num, by norm_num, fun z hz haz => ?_⟩, by norm_num⟩
  rcases Nat.lt_or_ge z 53 with hlt | hge
  · interval_cases z <;> norm_num at hz
  · exact hge

theorem csp_53 : IsConsecutiveSexyPair 53 59 := by
  unfold IsConsecutiveSexyPair ConsecutivePrimes
  refine ⟨⟨by norm_num, by norm_num, by norm_num, fun z hz haz => ?_⟩, by norm_num⟩
  rcases Nat.lt_or_ge z 59 with hlt | hge
  · interval_cases z <;> norm_num at hz
  · exact hge

theorem csp_61 : IsConsecutiveSexyPair 61 67 := by
  unfold IsConsecutiveSexyPair ConsecutivePrimes
  refine ⟨⟨by norm_num, by norm_num, by norm_num, fun z hz haz => ?_⟩, by norm_num⟩
  rcases Nat.lt_or_ge z 67 with hlt | hge
  · interval_cases z <;> norm_num at hz
  · exact hge

theorem csp_73 : IsConsecutiveSexyPair 73 79 := by
  unfold IsConsecutiveSexyPair ConsecutivePrimes
  refine ⟨⟨by norm_num, by norm_num, by norm_num, fun z hz haz => ?_⟩, by norm_num⟩
  rcases Nat.lt_or_ge z 79 with hlt | hge
  · interval_cases z <;> norm_num at hz
  · exact hge

theorem csp_83 : IsConsecutiveSexyPair 83 89 := by
  unfold IsConsecutiveSexyPair ConsecutivePrimes
  refine ⟨⟨by norm_num, by norm_num, by norm_num, fun z hz haz => ?_⟩, by norm_num⟩
  rcases Nat.lt_or_ge z 89 with hlt | hge
  · interval_cases z <;> norm_num at hz
  · exact hge

theorem csp_131 : IsConsecutiveSexyPair 131 137 := by
  unfold IsConsecutiveSexyPair ConsecutivePrimes
  refine ⟨⟨by norm_num, by norm_num, by norm_num, fun z hz haz => ?_⟩, by norm_num⟩
  rcases Nat.lt_or_ge z 137 with hlt | hge
  · interval_cases z <;> norm_num at hz
  · exact hge

theorem csp_151 : IsConsecutiveSexyPair 151 157 := by
  unfold IsConsecutiveSexyPair ConsecutivePrimes
  refine ⟨⟨by norm_num, by norm_num, by norm_num, fun z hz haz => ?_⟩, by norm_num⟩
  rcases Nat.lt_or_ge z 157 with hlt | hge
  · interval_cases z <;> norm_num at hz
  · exact hge

theorem csp_157 : IsConsecutiveSexyPair 157 163 := by
  unfold IsConsecutiveSexyPair ConsecutivePrimes
  refine ⟨⟨by norm_num, by norm_num, by norm_num, fun z hz haz => ?_⟩, by norm_num⟩
  rcases Nat.lt_or_ge z 163 with hlt | hge
  · interval_cases z <;> norm_num at hz
  · exact hge

theorem csp_167 : IsConsecutiveSexyPair 167 173 := by
  unfold IsConsecutiveSexyPair ConsecutivePrimes
  refine ⟨⟨by norm_num, by norm_num, by norm_num, fun z hz haz => ?_⟩, by norm_num⟩
  rcases Nat.lt_or_ge z 173 with hlt | hge
  · interval_cases z <;> norm_num at hz
  · exact hge

theorem csp_173 : IsConsecutiveSexyPair 173 179 := by
  unfold IsConsecutiveSexyPair ConsecutivePrimes
  refine ⟨⟨by norm_num, by norm_num, by norm_num, fun z hz haz => ?_⟩, by norm_num⟩
  rcases Nat.lt_or_ge z 179 with hlt | hge
  · interval_cases z <;> norm_num at hz
  · exact hge

theorem csp_233 : IsConsecutiveSexyPair 233 239 := by
  unfold IsConsecutiveSexyPair ConsecutivePrimes
  refine ⟨⟨by norm_num, by norm_num, by norm_num, fun z hz haz => ?_⟩, by norm_num⟩
  rcases Nat.lt_or_ge z 239 with hlt | hge
  · interval_cases z <;> norm_num at hz
  · exact hge

theorem csp_251 : IsConsecutiveSexyPair 251 257 := by
  unfold IsConsecutiveSexyPair ConsecutivePrimes
  refine ⟨⟨by norm_num, by norm_num, by norm_num, fun z hz haz => ?_⟩, by norm_num⟩
  rcases Nat.lt_or_ge z 257 with hlt | hge
  · interval_cases z <;> norm_num at hz
  · exact hge

theorem csp_263 : IsConsecutiveSexyPair 263 269 := by
  unfold IsConsecutiveSexyPair ConsecutivePrimes
  refine ⟨⟨by norm_num, by norm_num, by norm_num, fun z hz haz => ?_⟩, by norm_num⟩
  rcases Nat.lt_or_ge z 269 with hlt | hge
  · interval_cases z <;> norm_num at hz
  · exact hge

theorem csp_271 : IsConsecutiveSexyPair 271 277 := by
  unfold IsConsecutiveSexyPair ConsecutivePrimes
  refine ⟨⟨by norm_num, by norm_num, by norm_num, fun z hz haz => ?_⟩, by norm_num⟩
  rcases Nat.lt_or_ge z 277 with hlt | hge
  · interval_cases z <;> norm_num at hz
  · exact hge

theorem csp_331 : IsConsecutiveSexyPair 331 337 := by
  unfold IsConsecutiveSexyPair ConsecutivePrimes
  refine ⟨⟨by norm_num, by norm_num, by norm_num, fun z hz haz => ?_⟩, by norm_num⟩
  rcases Nat.lt_or_ge z 337 with hlt | hge
  · interval_cases z <;> norm_num at hz
  · exact hge

theorem csp_353 : IsConsecutiveSexyPair 353 359 := by
  unfold IsConsecutiveSexyPair ConsecutivePrimes
  refine ⟨⟨by norm_num, by norm_num, by norm_num, fun z hz haz => ?_⟩, by norm_num⟩
  rcases Nat.lt_or_ge z 359 with hlt | hge
  · interval_cases z <;> norm_num at hz
  · exact hge

theorem csp_373 : IsConsecutiveSexyPair 373 379 := by
  unfold IsConsecutiveSexyPair ConsecutivePrimes
  refine ⟨⟨by norm_num, by norm_num, by norm_num, fun z hz haz => ?_⟩, by norm_num⟩
  rcases Nat.lt_or_ge z 379 with hlt | hge
  · interval_cases z <;> norm_num at hz
  · exact hge

theorem csp_433 : IsConsecutiveSexyPair 433 439 := by
  unfold IsConsecutiveSexyPair ConsecutivePrimes
  refine ⟨⟨by norm_num, by norm_num, by norm_num, fun z hz haz => ?_⟩, by norm_num⟩
  rcases Nat.lt_or_ge z 439 with hlt | hge
  · interval_cases z <;> norm_num at hz
  · exact hge

theorem csp_443 : IsConsecutiveSexyPair 443 449 := by
  unfold IsConsecutiveSexyPair ConsecutivePrimes
  refine ⟨⟨by norm_num, by norm_num, by norm_num, fun z hz haz => ?_⟩, by norm_num⟩
  rcases Nat.lt_or_ge z 449 with hlt | hge
  · interval_cases z <;> norm_num at hz
  · exact hge

theorem csp_503 : IsConsecutiveSexyPair 503 509 := by
  unfold IsConsecutiveSexyPair ConsecutivePrimes
  refine ⟨⟨by norm_num, by norm_num, by norm_num, fun z hz haz => ?_⟩, by norm_num⟩
  rcases Nat.lt_or_ge z 509 with hlt | hge
  · interval_cases z <;> norm_num at hz
  · exact hge

theorem csp_541 : IsConsecutiveSexyPair 541 547 := by
  unfold IsConsecutiveSexyPair ConsecutivePrimes
  refine ⟨⟨by norm_num, by norm_num, by norm_num, fun z hz haz => ?_⟩, by norm_num⟩
  rcases Nat.lt_or_ge z 547 with hlt | hge
  · interval_cases z <;> norm_num at hz
  · exact hge

theorem csp_571 : IsConsecutiveSexyPair 571 577 := by
  unfold IsConsecutiveSexyPair ConsecutivePrimes
  refine ⟨⟨by norm_num, by norm_num, by norm_num, fun z hz haz => ?_⟩, by norm_num⟩
  rcases Nat.lt_or_ge z 577 with hlt | hge
  · interval_cases z <;> norm_num at hz
  · exact hge

theorem csp_587 : IsConsecutiveSexyPair 587 593 := by
  unfold IsConsecutiveSexyPair ConsecutivePrimes
  refine ⟨⟨by norm_num, by norm_num, by norm_num, fun z hz haz => ?_⟩, by norm_num⟩
  rcases Nat.lt_or_ge z 593 with hlt | hge
  · interval_cases z <;> norm_num at hz
  · exact hge

theorem csp_653 : IsConsecutiveSexyPair 653 659 := by
  unfold IsConsecutiveSexyPair ConsecutivePrimes
  refine ⟨⟨by norm_num, by norm_num, by norm_num, fun z hz haz => ?_⟩, by norm_num⟩
  rcases Nat.lt_or_ge z 659 with hlt | hge
  · interval_cases z <;> norm_num at hz
  · exact hge

theorem csp_677 : IsConsecutiveSexyPair 677 683 := by
  unfold IsConsecutiveSexyPair ConsecutivePrimes
  refine ⟨⟨by norm_num, by norm_num, by norm_num, fun z hz haz => ?_⟩, by norm_num⟩
  rcases Nat.lt_or_ge z 683 with hlt | hge
  · interval_cases z <;> norm_num at hz
  · exact hge

theorem csp_991 : IsConsecutiveSexyPair 991 997 := by
  unfold IsConsecutiveSexyPair ConsecutivePrimes
  refine ⟨⟨by norm_num, by norm_num, by norm_num, fun z hz haz => ?_⟩, by norm_num⟩
  rcases Nat.lt_or_ge z 997 with hlt | hge
  · interval_cases z <;> norm_num at hz
  · exact hge

theorem csp_1033 : IsConsecutiveSexyPair 1033 1039 := by
  unfold IsConsecutiveSexyPair ConsecutivePrimes
  refine ⟨⟨by norm_num, by norm_num, by norm_num, fun z hz haz => ?_⟩, by norm_num⟩
  rcases Nat.lt_or_ge z 1039 with hlt | hge
  · interval_cases z <;> norm_num at hz
  · exact hge

theorem csp_1291 : IsConsecutiveSexyPair 1291 1297 := by
  unfold IsConsecutiveSexyPair ConsecutivePrimes
  refine ⟨⟨by norm_num, by norm_num, by norm_num, fun z hz haz => ?_⟩, by norm_num⟩
  rcases Nat.lt_or_ge z 1297 with hlt | hge
  · interval_cases z <;> norm_num at hz
  · exact hge

theorem csp_1321 : IsConsecutiveSexyPair 1321 1327 := by
  unfold IsConsecutiveSexyPair ConsecutivePrimes
  refine ⟨⟨by norm_num, by norm_num, by norm_num, fun z hz haz => ?_⟩, by norm_num⟩
  rcases Nat.lt_or_ge z 1327 with hlt | hge
  · interval_cases z <;> norm_num at hz
  · exact hge

theorem csp_1861 : IsConsecutiveSexyPair 1861 1867 := by
  unfold IsConsecutiveSexyPair ConsecutivePrimes
  refine ⟨⟨by norm_num, by norm_num, by norm_num, fun z hz haz => ?_⟩, by norm_num⟩
  rcases Nat.lt_or_ge z 1867 with hlt | hge
  · interval_cases z <;> norm_num at hz
  · exact hge

theorem csp_6703 : IsConsecutiveSexyPair 6703 6709 := by
  unfold IsConsecutiveSexyPair ConsecutivePrimes
  refine ⟨⟨by norm_num, by norm_num, by norm_num, fun z hz haz => ?_⟩, by norm_num⟩
  rcases Nat.lt_or_ge z 6709 with hlt | hge
  · interval_cases z <;> norm_num at hz
  · exact hge

theorem csp_7213 : IsConsecutiveSexyPair 7213 7219 := by
  unfold IsConsecutiveSexyPair ConsecutivePrimes
  refine ⟨⟨by norm_num, by norm_num, by norm_num, fun z hz haz => ?_⟩, by norm_num⟩
  rcases Nat.lt_or_ge z 7219 with hlt | hge
  · interval_cases z <;> norm_num at hz
  · exact hge

theorem csp_7237 : IsConsecutiveSexyPair 7237 7243 := by
  unfold IsConsecutiveSexyPair ConsecutivePrimes
  refine ⟨⟨by norm_num, by norm_num, by norm_num, fun z hz haz => ?_⟩, by norm_num⟩
  rcases Nat.lt_or_ge z 7243 with hlt | hge
  · interval_cases z <;> norm_num at hz
  · exact hge

theorem csp_7411 : IsConsecutiveSexyPair 7411 7417 := by
  unfold IsConsecutiveSexyPair ConsecutivePrimes
  refine ⟨⟨by norm_num, by norm_num, by norm_num, fun z hz haz => ?_⟩, by norm_num⟩
  rcases Nat.lt_or_ge z 7417 with hlt | hge
  · interval_cases z <;> norm_num at hz
  · exact hge

theorem csp_7643 : IsConsecutiveSexyPair 7643 7649 := by
  unfold IsConsecutiveSexyPair ConsecutivePrimes
  refine ⟨⟨by norm_num, by norm_num, by norm_num, fun z hz haz => ?_⟩, by norm_num⟩
  rcases Nat.lt_or_ge z 7649 with hlt | hge
  · interval_cases z <;> norm_num at hz
  · exact hge

theorem csp_7823 : IsConsecutiveSexyPair 7823 7829 := by
  unfold IsConsecutiveSexyPair ConsecutivePrimes
  refine ⟨⟨by norm_num, by norm_num, by norm_num, fun z hz haz => ?_⟩, by norm_num⟩
  rcases Nat.lt_or_ge z 7829 with hlt | hge
  · interval_cases z <;> norm_num at hz
  · exact hge

theorem csp_7867 : IsConsecutiveSexyPair 7867 7873 := by
  unfold IsConsecutiveSexyPair ConsecutivePrimes
  refine ⟨⟨by norm_num, by norm_num, by norm_num, fun z hz haz => ?_⟩, by norm_num⟩
  rcases Nat.lt_or_ge z 7873 with hlt | hge
  · interval_cases z <;> norm_num at hz
  · exact hge

theorem csp_7901 : IsConsecutiveSexyPair 7901 7907 := by
  unfold IsConsecutiveSexyPair ConsecutivePrimes
  refine ⟨⟨by norm_num, by norm_num, by norm_num, fun z hz haz => ?_⟩, by norm_num⟩
  rcases Nat.lt_or_ge z 7907 with hlt | hge
  · interval_cases z <;> norm_num at hz
  · exact hge

theorem csp_7927 : IsConsecutiveSexyPair 7927 7933 := by
  unfold IsConsecutiveSexyPair ConsecutivePrimes
  refine ⟨⟨by norm_num, by norm_num, by norm_num, fun z hz haz => ?_⟩, by norm_num⟩
  rcases Nat.lt_or_ge z 7933 with hlt | hge
  · interval_cases z <;> norm_num at hz
  · exact hge

theorem csp_8011 : IsConsecutiveSexyPair 8011 8017 := by
  unfold IsConsecutiveSexyPair ConsecutivePrimes
  refine ⟨⟨by norm_num, by norm_num, by norm_num, fun z hz haz => ?_⟩, by norm_num⟩
  rcases Nat.lt_or_ge z 8017 with hlt | hge
  · interval_cases z <;> norm_num at hz
  · exact hge

theorem csp_8053 : IsConsecutiveSexyPair 8053 8059 := by
  unfold IsConsecutiveSexyPair ConsecutivePrimes
  refine ⟨⟨by norm_num, by norm_num, by norm_num, fun z hz haz => ?_⟩, by norm_num⟩
  rcases Nat.lt_or_ge z 8059 with hlt | hge
  · interval_cases z <;> norm_num at hz
  · exact hge

theorem csp_8081 : IsConsecutiveSexyPair 8081 8087 := by
  unfold IsConsecutiveSexyPair ConsecutivePrimes
  refine ⟨⟨by norm_num, by norm_num, by norm_num, fun z hz haz => ?_⟩, by norm_num⟩
  rcases Nat.lt_or_ge z 8087 with hlt | hge
  · interval_cases z <;> norm_num at hz
  · exact hge

theorem csp_8111 : IsConsecutiveSexyPair 8111 8117 := by
  unfold IsConsecutiveSexyPair ConsecutivePrimes
  refine ⟨⟨by norm_num, by norm_num, by norm_num, fun z hz haz => ?_⟩, by norm_num⟩
  rcases Nat.lt_or_ge z 8117 with hlt | hge
  · interval_cases z <;> norm_num at hz
  · exact hge

theorem csp_8117 : IsConsecutiveSexyPair 8117 8123 := by
  unfold IsConsecutiveSexyPair ConsecutivePrimes
  refine ⟨⟨by norm_num, by norm_num, by norm_num, fun z hz haz => ?_⟩, by norm_num⟩
  rcases Nat.lt_or_ge z 8123 with hlt | hge
  · interval_cases z <;> norm_num at hz
  · exact hge

theorem csp_8161 : IsConsecutiveSexyPair 8161 8167 := by
  unfold IsConsecutiveSexyPair ConsecutivePrimes
  refine ⟨⟨by norm_num, by norm_num, by norm_num, fun z hz haz => ?_⟩, by norm_num⟩
  rcases Nat.lt_or_ge z 8167 with hlt | hge
  · interval_cases z <;> norm_num at hz
  · exact hge

theorem csp_8237 : IsConsecutiveSexyPair 8237 8243 := by
  unfold IsConsecutiveSexyPair ConsecutivePrimes
  refine ⟨⟨by norm_num, by norm_num, by norm_num, fun z hz haz => ?_⟩, by norm_num⟩
  rcases Nat.lt_or_ge z 8243 with hlt | hge
  · interval_cases z <;> norm_num at hz
  · exact hge

theorem csp_8263 : IsConsecutiveSexyPair 8263 8269 := by
  unfold IsConsecutiveSexyPair ConsecutivePrimes
  refine ⟨⟨by norm_num, by norm_num, by norm_num, fun z hz haz => ?_⟩, by norm_num⟩
  rcases Nat.lt_or_ge z 8269 with hlt | hge
  · interval_cases z <;> norm_num at hz
  · exact hge

theorem csp_8311 : IsConsecutiveSexyPair 8311 8317 := by
  unfold IsConsecutiveSexyPair ConsecutivePrimes
  refine ⟨⟨by norm_num, by norm_num, by norm_num, fun z hz haz => ?_⟩, by norm_num⟩
  rcases Nat.lt_or_ge z 8317 with hlt | hge
  · interval_cases z <;> norm_num at hz
  · exact hge

theorem csp_8363 : IsConsecutiveSexyPair 8363 8369 := by
  unfold IsConsecutiveSexyPair ConsecutivePrimes
  refine ⟨⟨by norm_num, by norm_num, by norm_num, fun z hz haz => ?_⟩, by norm_num⟩
  rcases Nat.lt_or_ge z 8369 with hlt | hge
  · interval_cases z <;> norm_num at hz
  · exact hge

theorem csp_8423 : IsConsecutiveSexyPair 8423 8429 := by
  unfold IsConsecutiveSexyPair ConsecutivePrimes
  refine ⟨⟨by norm_num, by norm_num, by norm_num, fun z hz haz => ?_⟩, by norm_num⟩
  rcases Nat.lt_or_ge z 8429 with hlt | hge
  · interval_cases z <;> norm_num at hz
  · exact hge

theorem csp_8461 : IsConsecutiveSexyPair 8461 8467 := by
  unfold IsConsecutiveSexyPair ConsecutivePrimes
  refine ⟨⟨by norm_num, by norm_num, by norm_num, fun z hz haz => ?_⟩, by norm_num⟩
  rcases Nat.lt_or_ge z 8467 with hlt | hge
  · interval_cases z <;> norm_num at hz
  · exact hge

theorem csp_8521 : IsConsecutiveSexyPair 8521 8527 := by
  unfold IsConsecutiveSexyPair ConsecutivePrimes
  refine ⟨⟨by norm_num, by norm_num, by norm_num, fun z hz haz => ?_⟩, by norm_num⟩
  rcases Nat.lt_or_ge z 8527 with hlt | hge
  · interval_cases z <;> norm_num at hz
  · exact hge

end OMA.P_oeis_a159708_R1_H1

set_option maxHeartbeats 4000000 in
open OMA.S_oeis_a159708 OMA.P_oeis_a159708_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a159708_R1.H1 := by
  intro n hn h4
  unfold HasConsecutiveSexyNeighbor ConsecutivePrimes
  interval_cases n
  · exact ⟨359, 7829, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 367 (by norm_num) (by norm_num)) (by norm_num), ⟨353, 359, csp_353, Or.inr rfl⟩, ⟨7823, 7829, csp_7823, Or.inr rfl⟩⟩
  · exact ⟨23, 8167, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 29 (by norm_num) (by norm_num)) (by norm_num), ⟨23, 29, csp_23, Or.inl rfl⟩, ⟨8161, 8167, csp_8161, Or.inr rfl⟩⟩
  · exact ⟨31, 8161, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 37 (by norm_num) (by norm_num)) (by norm_num), ⟨31, 37, csp_31, Or.inl rfl⟩, ⟨8161, 8167, csp_8161, Or.inl rfl⟩⟩
  · exact ⟨83, 8111, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 89 (by norm_num) (by norm_num)) (by norm_num), ⟨83, 89, csp_83, Or.inl rfl⟩, ⟨8111, 8117, csp_8111, Or.inl rfl⟩⟩
  · exact ⟨29, 8167, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 31 (by norm_num) (by norm_num)) (by norm_num), ⟨23, 29, csp_23, Or.inr rfl⟩, ⟨8161, 8167, csp_8161, Or.inr rfl⟩⟩
  · exact ⟨31, 8167, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 37 (by norm_num) (by norm_num)) (by norm_num), ⟨31, 37, csp_31, Or.inl rfl⟩, ⟨8161, 8167, csp_8161, Or.inr rfl⟩⟩
  · exact ⟨83, 8117, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 89 (by norm_num) (by norm_num)) (by norm_num), ⟨83, 89, csp_83, Or.inl rfl⟩, ⟨8111, 8117, csp_8111, Or.inr rfl⟩⟩
  · exact ⟨79, 8123, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 83 (by norm_num) (by norm_num)) (by norm_num), ⟨73, 79, csp_73, Or.inr rfl⟩, ⟨8117, 8123, csp_8117, Or.inr rfl⟩⟩
  · exact ⟨37, 8167, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 41 (by norm_num) (by norm_num)) (by norm_num), ⟨31, 37, csp_31, Or.inr rfl⟩, ⟨8161, 8167, csp_8161, Or.inr rfl⟩⟩
  · exact ⟨83, 8123, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 89 (by norm_num) (by norm_num)) (by norm_num), ⟨83, 89, csp_83, Or.inl rfl⟩, ⟨8117, 8123, csp_8117, Or.inr rfl⟩⟩
  · exact ⟨47, 8161, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 53 (by norm_num) (by norm_num)) (by norm_num), ⟨47, 53, csp_47, Or.inl rfl⟩, ⟨8161, 8167, csp_8161, Or.inl rfl⟩⟩
  · exact ⟨151, 8059, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 157 (by norm_num) (by norm_num)) (by norm_num), ⟨151, 157, csp_151, Or.inl rfl⟩, ⟨8053, 8059, csp_8053, Or.inr rfl⟩⟩
  · exact ⟨89, 8123, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 97 (by norm_num) (by norm_num)) (by norm_num), ⟨83, 89, csp_83, Or.inr rfl⟩, ⟨8117, 8123, csp_8117, Or.inr rfl⟩⟩
  · exact ⟨47, 8167, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 53 (by norm_num) (by norm_num)) (by norm_num), ⟨47, 53, csp_47, Or.inl rfl⟩, ⟨8161, 8167, csp_8161, Or.inr rfl⟩⟩
  · exact ⟨157, 8059, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 163 (by norm_num) (by norm_num)) (by norm_num), ⟨151, 157, csp_151, Or.inr rfl⟩, ⟨8053, 8059, csp_8053, Or.inr rfl⟩⟩
  · exact ⟨131, 8087, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 137 (by norm_num) (by norm_num)) (by norm_num), ⟨131, 137, csp_131, Or.inl rfl⟩, ⟨8081, 8087, csp_8081, Or.inr rfl⟩⟩
  · exact ⟨53, 8167, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 59 (by norm_num) (by norm_num)) (by norm_num), ⟨47, 53, csp_47, Or.inr rfl⟩, ⟨8161, 8167, csp_8161, Or.inr rfl⟩⟩
  · exact ⟨61, 8161, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 67 (by norm_num) (by norm_num)) (by norm_num), ⟨61, 67, csp_61, Or.inl rfl⟩, ⟨8161, 8167, csp_8161, Or.inl rfl⟩⟩
  · exact ⟨137, 8087, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 139 (by norm_num) (by norm_num)) (by norm_num), ⟨131, 137, csp_131, Or.inr rfl⟩, ⟨8081, 8087, csp_8081, Or.inr rfl⟩⟩
  · exact ⟨59, 8167, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 61 (by norm_num) (by norm_num)) (by norm_num), ⟨53, 59, csp_53, Or.inr rfl⟩, ⟨8161, 8167, csp_8161, Or.inr rfl⟩⟩
  · exact ⟨61, 8167, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 67 (by norm_num) (by norm_num)) (by norm_num), ⟨61, 67, csp_61, Or.inl rfl⟩, ⟨8161, 8167, csp_8161, Or.inr rfl⟩⟩
  · exact ⟨587, 7643, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 593 (by norm_num) (by norm_num)) (by norm_num), ⟨587, 593, csp_587, Or.inl rfl⟩, ⟨7643, 7649, csp_7643, Or.inl rfl⟩⟩
  · exact ⟨151, 8081, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 157 (by norm_num) (by norm_num)) (by norm_num), ⟨151, 157, csp_151, Or.inl rfl⟩, ⟨8081, 8087, csp_8081, Or.inl rfl⟩⟩
  · exact ⟨67, 8167, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 71 (by norm_num) (by norm_num)) (by norm_num), ⟨61, 67, csp_61, Or.inr rfl⟩, ⟨8161, 8167, csp_8161, Or.inr rfl⟩⟩
  · exact ⟨587, 7649, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 593 (by norm_num) (by norm_num)) (by norm_num), ⟨587, 593, csp_587, Or.inl rfl⟩, ⟨7643, 7649, csp_7643, Or.inr rfl⟩⟩
  · exact ⟨151, 8087, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 157 (by norm_num) (by norm_num)) (by norm_num), ⟨151, 157, csp_151, Or.inl rfl⟩, ⟨8081, 8087, csp_8081, Or.inr rfl⟩⟩
  · exact ⟨73, 8167, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 79 (by norm_num) (by norm_num)) (by norm_num), ⟨73, 79, csp_73, Or.inl rfl⟩, ⟨8161, 8167, csp_8161, Or.inr rfl⟩⟩
  · exact ⟨131, 8111, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 137 (by norm_num) (by norm_num)) (by norm_num), ⟨131, 137, csp_131, Or.inl rfl⟩, ⟨8111, 8117, csp_8111, Or.inl rfl⟩⟩
  · exact ⟨83, 8161, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 89 (by norm_num) (by norm_num)) (by norm_num), ⟨83, 89, csp_83, Or.inl rfl⟩, ⟨8161, 8167, csp_8161, Or.inl rfl⟩⟩
  · exact ⟨79, 8167, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 83 (by norm_num) (by norm_num)) (by norm_num), ⟨73, 79, csp_73, Or.inr rfl⟩, ⟨8161, 8167, csp_8161, Or.inr rfl⟩⟩
  · exact ⟨131, 8117, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 137 (by norm_num) (by norm_num)) (by norm_num), ⟨131, 137, csp_131, Or.inl rfl⟩, ⟨8111, 8117, csp_8111, Or.inr rfl⟩⟩
  · exact ⟨83, 8167, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 89 (by norm_num) (by norm_num)) (by norm_num), ⟨83, 89, csp_83, Or.inl rfl⟩, ⟨8161, 8167, csp_8161, Or.inr rfl⟩⟩
  · exact ⟨379, 7873, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 383 (by norm_num) (by norm_num)) (by norm_num), ⟨373, 379, csp_373, Or.inr rfl⟩, ⟨7867, 7873, csp_7867, Or.inr rfl⟩⟩
  · exact ⟨131, 8123, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 137 (by norm_num) (by norm_num)) (by norm_num), ⟨131, 137, csp_131, Or.inl rfl⟩, ⟨8117, 8123, csp_8117, Or.inr rfl⟩⟩
  · exact ⟨89, 8167, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 97 (by norm_num) (by norm_num)) (by norm_num), ⟨83, 89, csp_83, Or.inr rfl⟩, ⟨8161, 8167, csp_8161, Or.inr rfl⟩⟩
  · exact ⟨331, 7927, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 337 (by norm_num) (by norm_num)) (by norm_num), ⟨331, 337, csp_331, Or.inl rfl⟩, ⟨7927, 7933, csp_7927, Or.inl rfl⟩⟩
  · exact ⟨23, 8237, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 29 (by norm_num) (by norm_num)) (by norm_num), ⟨23, 29, csp_23, Or.inl rfl⟩, ⟨8237, 8243, csp_8237, Or.inl rfl⟩⟩
  · exact ⟨151, 8111, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 157 (by norm_num) (by norm_num)) (by norm_num), ⟨151, 157, csp_151, Or.inl rfl⟩, ⟨8111, 8117, csp_8111, Or.inl rfl⟩⟩
  · exact ⟨331, 7933, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 337 (by norm_num) (by norm_num)) (by norm_num), ⟨331, 337, csp_331, Or.inl rfl⟩, ⟨7927, 7933, csp_7927, Or.inr rfl⟩⟩
  · exact ⟨23, 8243, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 29 (by norm_num) (by norm_num)) (by norm_num), ⟨23, 29, csp_23, Or.inl rfl⟩, ⟨8237, 8243, csp_8237, Or.inr rfl⟩⟩
  · exact ⟨31, 8237, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 37 (by norm_num) (by norm_num)) (by norm_num), ⟨31, 37, csp_31, Or.inl rfl⟩, ⟨8237, 8243, csp_8237, Or.inl rfl⟩⟩
  · exact ⟨337, 7933, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 347 (by norm_num) (by norm_num)) (by norm_num), ⟨331, 337, csp_331, Or.inr rfl⟩, ⟨7927, 7933, csp_7927, Or.inr rfl⟩⟩
  · exact ⟨29, 8243, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 31 (by norm_num) (by norm_num)) (by norm_num), ⟨23, 29, csp_23, Or.inr rfl⟩, ⟨8237, 8243, csp_8237, Or.inr rfl⟩⟩
  · exact ⟨31, 8243, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 37 (by norm_num) (by norm_num)) (by norm_num), ⟨31, 37, csp_31, Or.inl rfl⟩, ⟨8237, 8243, csp_8237, Or.inr rfl⟩⟩
  · exact ⟨1033, 7243, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 1039 (by norm_num) (by norm_num)) (by norm_num), ⟨1033, 1039, csp_1033, Or.inl rfl⟩, ⟨7237, 7243, csp_7237, Or.inr rfl⟩⟩
  · exact ⟨167, 8111, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 173 (by norm_num) (by norm_num)) (by norm_num), ⟨167, 173, csp_167, Or.inl rfl⟩, ⟨8111, 8117, csp_8111, Or.inl rfl⟩⟩
  · exact ⟨37, 8243, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 41 (by norm_num) (by norm_num)) (by norm_num), ⟨31, 37, csp_31, Or.inr rfl⟩, ⟨8237, 8243, csp_8237, Or.inr rfl⟩⟩
  · exact ⟨271, 8011, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 277 (by norm_num) (by norm_num)) (by norm_num), ⟨271, 277, csp_271, Or.inl rfl⟩, ⟨8011, 8017, csp_8011, Or.inl rfl⟩⟩
  · exact ⟨47, 8237, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 53 (by norm_num) (by norm_num)) (by norm_num), ⟨47, 53, csp_47, Or.inl rfl⟩, ⟨8237, 8243, csp_8237, Or.inl rfl⟩⟩
  · exact ⟨23, 8263, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 29 (by norm_num) (by norm_num)) (by norm_num), ⟨23, 29, csp_23, Or.inl rfl⟩, ⟨8263, 8269, csp_8263, Or.inl rfl⟩⟩
  · exact ⟨271, 8017, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 277 (by norm_num) (by norm_num)) (by norm_num), ⟨271, 277, csp_271, Or.inl rfl⟩, ⟨8011, 8017, csp_8011, Or.inr rfl⟩⟩
  · exact ⟨47, 8243, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 53 (by norm_num) (by norm_num)) (by norm_num), ⟨47, 53, csp_47, Or.inl rfl⟩, ⟨8237, 8243, csp_8237, Or.inr rfl⟩⟩
  · exact ⟨23, 8269, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 29 (by norm_num) (by norm_num)) (by norm_num), ⟨23, 29, csp_23, Or.inl rfl⟩, ⟨8263, 8269, csp_8263, Or.inr rfl⟩⟩
  · exact ⟨31, 8263, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 37 (by norm_num) (by norm_num)) (by norm_num), ⟨31, 37, csp_31, Or.inl rfl⟩, ⟨8263, 8269, csp_8263, Or.inl rfl⟩⟩
  · exact ⟨53, 8243, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 59 (by norm_num) (by norm_num)) (by norm_num), ⟨47, 53, csp_47, Or.inr rfl⟩, ⟨8237, 8243, csp_8237, Or.inr rfl⟩⟩
  · exact ⟨29, 8269, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 31 (by norm_num) (by norm_num)) (by norm_num), ⟨23, 29, csp_23, Or.inr rfl⟩, ⟨8263, 8269, csp_8263, Or.inr rfl⟩⟩
  · exact ⟨31, 8269, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 37 (by norm_num) (by norm_num)) (by norm_num), ⟨31, 37, csp_31, Or.inl rfl⟩, ⟨8263, 8269, csp_8263, Or.inr rfl⟩⟩
  · exact ⟨59, 8243, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 61 (by norm_num) (by norm_num)) (by norm_num), ⟨53, 59, csp_53, Or.inr rfl⟩, ⟨8237, 8243, csp_8237, Or.inr rfl⟩⟩
  · exact ⟨61, 8243, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 67 (by norm_num) (by norm_num)) (by norm_num), ⟨61, 67, csp_61, Or.inl rfl⟩, ⟨8237, 8243, csp_8237, Or.inr rfl⟩⟩
  · exact ⟨37, 8269, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 41 (by norm_num) (by norm_num)) (by norm_num), ⟨31, 37, csp_31, Or.inr rfl⟩, ⟨8263, 8269, csp_8263, Or.inr rfl⟩⟩
  · exact ⟨659, 7649, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 661 (by norm_num) (by norm_num)) (by norm_num), ⟨653, 659, csp_653, Or.inr rfl⟩, ⟨7643, 7649, csp_7643, Or.inr rfl⟩⟩
  · exact ⟨47, 8263, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 53 (by norm_num) (by norm_num)) (by norm_num), ⟨47, 53, csp_47, Or.inl rfl⟩, ⟨8263, 8269, csp_8263, Or.inl rfl⟩⟩
  · exact ⟨151, 8161, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 157 (by norm_num) (by norm_num)) (by norm_num), ⟨151, 157, csp_151, Or.inl rfl⟩, ⟨8161, 8167, csp_8161, Or.inl rfl⟩⟩
  · exact ⟨233, 8081, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 239 (by norm_num) (by norm_num)) (by norm_num), ⟨233, 239, csp_233, Or.inl rfl⟩, ⟨8081, 8087, csp_8081, Or.inl rfl⟩⟩
  · exact ⟨47, 8269, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 53 (by norm_num) (by norm_num)) (by norm_num), ⟨47, 53, csp_47, Or.inl rfl⟩, ⟨8263, 8269, csp_8263, Or.inr rfl⟩⟩
  · exact ⟨151, 8167, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 157 (by norm_num) (by norm_num)) (by norm_num), ⟨151, 157, csp_151, Or.inl rfl⟩, ⟨8161, 8167, csp_8161, Or.inr rfl⟩⟩
  · exact ⟨83, 8237, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 89 (by norm_num) (by norm_num)) (by norm_num), ⟨83, 89, csp_83, Or.inl rfl⟩, ⟨8237, 8243, csp_8237, Or.inl rfl⟩⟩
  · exact ⟨53, 8269, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 59 (by norm_num) (by norm_num)) (by norm_num), ⟨47, 53, csp_47, Or.inr rfl⟩, ⟨8263, 8269, csp_8263, Or.inr rfl⟩⟩
  · exact ⟨61, 8263, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 67 (by norm_num) (by norm_num)) (by norm_num), ⟨61, 67, csp_61, Or.inl rfl⟩, ⟨8263, 8269, csp_8263, Or.inl rfl⟩⟩
  · exact ⟨83, 8243, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 89 (by norm_num) (by norm_num)) (by norm_num), ⟨83, 89, csp_83, Or.inl rfl⟩, ⟨8237, 8243, csp_8237, Or.inr rfl⟩⟩
  · exact ⟨59, 8269, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 61 (by norm_num) (by norm_num)) (by norm_num), ⟨53, 59, csp_53, Or.inr rfl⟩, ⟨8263, 8269, csp_8263, Or.inr rfl⟩⟩
  · exact ⟨61, 8269, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 67 (by norm_num) (by norm_num)) (by norm_num), ⟨61, 67, csp_61, Or.inl rfl⟩, ⟨8263, 8269, csp_8263, Or.inr rfl⟩⟩
  · exact ⟨89, 8243, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 97 (by norm_num) (by norm_num)) (by norm_num), ⟨83, 89, csp_83, Or.inr rfl⟩, ⟨8237, 8243, csp_8237, Or.inr rfl⟩⟩
  · exact ⟨23, 8311, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 29 (by norm_num) (by norm_num)) (by norm_num), ⟨23, 29, csp_23, Or.inl rfl⟩, ⟨8311, 8317, csp_8311, Or.inl rfl⟩⟩
  · exact ⟨67, 8269, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 71 (by norm_num) (by norm_num)) (by norm_num), ⟨61, 67, csp_61, Or.inr rfl⟩, ⟨8263, 8269, csp_8263, Or.inr rfl⟩⟩
  · exact ⟨251, 8087, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 257 (by norm_num) (by norm_num)) (by norm_num), ⟨251, 257, csp_251, Or.inl rfl⟩, ⟨8081, 8087, csp_8081, Or.inr rfl⟩⟩
  · exact ⟨23, 8317, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 29 (by norm_num) (by norm_num)) (by norm_num), ⟨23, 29, csp_23, Or.inl rfl⟩, ⟨8311, 8317, csp_8311, Or.inr rfl⟩⟩
  · exact ⟨31, 8311, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 37 (by norm_num) (by norm_num)) (by norm_num), ⟨31, 37, csp_31, Or.inl rfl⟩, ⟨8311, 8317, csp_8311, Or.inl rfl⟩⟩
  · exact ⟨233, 8111, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 239 (by norm_num) (by norm_num)) (by norm_num), ⟨233, 239, csp_233, Or.inl rfl⟩, ⟨8111, 8117, csp_8111, Or.inl rfl⟩⟩
  · exact ⟨29, 8317, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 31 (by norm_num) (by norm_num)) (by norm_num), ⟨23, 29, csp_23, Or.inr rfl⟩, ⟨8311, 8317, csp_8311, Or.inr rfl⟩⟩
  · exact ⟨31, 8317, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 37 (by norm_num) (by norm_num)) (by norm_num), ⟨31, 37, csp_31, Or.inl rfl⟩, ⟨8311, 8317, csp_8311, Or.inr rfl⟩⟩
  · exact ⟨233, 8117, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 239 (by norm_num) (by norm_num)) (by norm_num), ⟨233, 239, csp_233, Or.inl rfl⟩, ⟨8111, 8117, csp_8111, Or.inr rfl⟩⟩
  · exact ⟨83, 8269, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 89 (by norm_num) (by norm_num)) (by norm_num), ⟨83, 89, csp_83, Or.inl rfl⟩, ⟨8263, 8269, csp_8263, Or.inr rfl⟩⟩
  · exact ⟨37, 8317, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 41 (by norm_num) (by norm_num)) (by norm_num), ⟨31, 37, csp_31, Or.inr rfl⟩, ⟨8311, 8317, csp_8311, Or.inr rfl⟩⟩
  · exact ⟨233, 8123, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 239 (by norm_num) (by norm_num)) (by norm_num), ⟨233, 239, csp_233, Or.inl rfl⟩, ⟨8117, 8123, csp_8117, Or.inr rfl⟩⟩
  · exact ⟨47, 8311, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 53 (by norm_num) (by norm_num)) (by norm_num), ⟨47, 53, csp_47, Or.inl rfl⟩, ⟨8311, 8317, csp_8311, Or.inl rfl⟩⟩
  · exact ⟨433, 7927, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 439 (by norm_num) (by norm_num)) (by norm_num), ⟨433, 439, csp_433, Or.inl rfl⟩, ⟨7927, 7933, csp_7927, Or.inl rfl⟩⟩
  · exact ⟨239, 8123, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 241 (by norm_num) (by norm_num)) (by norm_num), ⟨233, 239, csp_233, Or.inr rfl⟩, ⟨8117, 8123, csp_8117, Or.inr rfl⟩⟩
  · exact ⟨47, 8317, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 53 (by norm_num) (by norm_num)) (by norm_num), ⟨47, 53, csp_47, Or.inl rfl⟩, ⟨8311, 8317, csp_8311, Or.inr rfl⟩⟩
  · exact ⟨433, 7933, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 439 (by norm_num) (by norm_num)) (by norm_num), ⟨433, 439, csp_433, Or.inl rfl⟩, ⟨7927, 7933, csp_7927, Or.inr rfl⟩⟩
  · exact ⟨131, 8237, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 137 (by norm_num) (by norm_num)) (by norm_num), ⟨131, 137, csp_131, Or.inl rfl⟩, ⟨8237, 8243, csp_8237, Or.inl rfl⟩⟩
  · exact ⟨53, 8317, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 59 (by norm_num) (by norm_num)) (by norm_num), ⟨47, 53, csp_47, Or.inr rfl⟩, ⟨8311, 8317, csp_8311, Or.inr rfl⟩⟩
  · exact ⟨61, 8311, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 67 (by norm_num) (by norm_num)) (by norm_num), ⟨61, 67, csp_61, Or.inl rfl⟩, ⟨8311, 8317, csp_8311, Or.inl rfl⟩⟩
  · exact ⟨131, 8243, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 137 (by norm_num) (by norm_num)) (by norm_num), ⟨131, 137, csp_131, Or.inl rfl⟩, ⟨8237, 8243, csp_8237, Or.inr rfl⟩⟩
  · exact ⟨59, 8317, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 61 (by norm_num) (by norm_num)) (by norm_num), ⟨53, 59, csp_53, Or.inr rfl⟩, ⟨8311, 8317, csp_8311, Or.inr rfl⟩⟩
  · exact ⟨61, 8317, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 67 (by norm_num) (by norm_num)) (by norm_num), ⟨61, 67, csp_61, Or.inl rfl⟩, ⟨8311, 8317, csp_8311, Or.inr rfl⟩⟩
  · exact ⟨137, 8243, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 139 (by norm_num) (by norm_num)) (by norm_num), ⟨131, 137, csp_131, Or.inr rfl⟩, ⟨8237, 8243, csp_8237, Or.inr rfl⟩⟩
  · exact ⟨271, 8111, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 277 (by norm_num) (by norm_num)) (by norm_num), ⟨271, 277, csp_271, Or.inl rfl⟩, ⟨8111, 8117, csp_8111, Or.inl rfl⟩⟩
  · exact ⟨67, 8317, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 71 (by norm_num) (by norm_num)) (by norm_num), ⟨61, 67, csp_61, Or.inr rfl⟩, ⟨8311, 8317, csp_8311, Or.inr rfl⟩⟩
  · exact ⟨23, 8363, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 29 (by norm_num) (by norm_num)) (by norm_num), ⟨23, 29, csp_23, Or.inl rfl⟩, ⟨8363, 8369, csp_8363, Or.inl rfl⟩⟩
  · exact ⟨151, 8237, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 157 (by norm_num) (by norm_num)) (by norm_num), ⟨151, 157, csp_151, Or.inl rfl⟩, ⟨8237, 8243, csp_8237, Or.inl rfl⟩⟩
  · exact ⟨73, 8317, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 79 (by norm_num) (by norm_num)) (by norm_num), ⟨73, 79, csp_73, Or.inl rfl⟩, ⟨8311, 8317, csp_8311, Or.inr rfl⟩⟩
  · exact ⟨23, 8369, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 29 (by norm_num) (by norm_num)) (by norm_num), ⟨23, 29, csp_23, Or.inl rfl⟩, ⟨8363, 8369, csp_8363, Or.inr rfl⟩⟩
  · exact ⟨31, 8363, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 37 (by norm_num) (by norm_num)) (by norm_num), ⟨31, 37, csp_31, Or.inl rfl⟩, ⟨8363, 8369, csp_8363, Or.inl rfl⟩⟩
  · exact ⟨79, 8317, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 83 (by norm_num) (by norm_num)) (by norm_num), ⟨73, 79, csp_73, Or.inr rfl⟩, ⟨8311, 8317, csp_8311, Or.inr rfl⟩⟩
  · exact ⟨29, 8369, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 31 (by norm_num) (by norm_num)) (by norm_num), ⟨23, 29, csp_23, Or.inr rfl⟩, ⟨8363, 8369, csp_8363, Or.inr rfl⟩⟩
  · exact ⟨31, 8369, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 37 (by norm_num) (by norm_num)) (by norm_num), ⟨31, 37, csp_31, Or.inl rfl⟩, ⟨8363, 8369, csp_8363, Or.inr rfl⟩⟩
  · exact ⟨991, 7411, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 997 (by norm_num) (by norm_num)) (by norm_num), ⟨991, 997, csp_991, Or.inl rfl⟩, ⟨7411, 7417, csp_7411, Or.inl rfl⟩⟩
  · exact ⟨167, 8237, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 173 (by norm_num) (by norm_num)) (by norm_num), ⟨167, 173, csp_167, Or.inl rfl⟩, ⟨8237, 8243, csp_8237, Or.inl rfl⟩⟩
  · exact ⟨37, 8369, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 41 (by norm_num) (by norm_num)) (by norm_num), ⟨31, 37, csp_31, Or.inr rfl⟩, ⟨8363, 8369, csp_8363, Or.inr rfl⟩⟩
  · exact ⟨541, 7867, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 547 (by norm_num) (by norm_num)) (by norm_num), ⟨541, 547, csp_541, Or.inl rfl⟩, ⟨7867, 7873, csp_7867, Or.inl rfl⟩⟩
  · exact ⟨47, 8363, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 53 (by norm_num) (by norm_num)) (by norm_num), ⟨47, 53, csp_47, Or.inl rfl⟩, ⟨8363, 8369, csp_8363, Or.inl rfl⟩⟩
  · exact ⟨251, 8161, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 257 (by norm_num) (by norm_num)) (by norm_num), ⟨251, 257, csp_251, Or.inl rfl⟩, ⟨8161, 8167, csp_8161, Or.inl rfl⟩⟩
  · exact ⟨151, 8263, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 157 (by norm_num) (by norm_num)) (by norm_num), ⟨151, 157, csp_151, Or.inl rfl⟩, ⟨8263, 8269, csp_8263, Or.inl rfl⟩⟩
  · exact ⟨47, 8369, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 53 (by norm_num) (by norm_num)) (by norm_num), ⟨47, 53, csp_47, Or.inl rfl⟩, ⟨8363, 8369, csp_8363, Or.inr rfl⟩⟩
  · exact ⟨251, 8167, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 257 (by norm_num) (by norm_num)) (by norm_num), ⟨251, 257, csp_251, Or.inl rfl⟩, ⟨8161, 8167, csp_8161, Or.inr rfl⟩⟩
  · exact ⟨151, 8269, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 157 (by norm_num) (by norm_num)) (by norm_num), ⟨151, 157, csp_151, Or.inl rfl⟩, ⟨8263, 8269, csp_8263, Or.inr rfl⟩⟩
  · exact ⟨53, 8369, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 59 (by norm_num) (by norm_num)) (by norm_num), ⟨47, 53, csp_47, Or.inr rfl⟩, ⟨8363, 8369, csp_8363, Or.inr rfl⟩⟩
  · exact ⟨61, 8363, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 67 (by norm_num) (by norm_num)) (by norm_num), ⟨61, 67, csp_61, Or.inl rfl⟩, ⟨8363, 8369, csp_8363, Or.inl rfl⟩⟩
  · exact ⟨157, 8269, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 163 (by norm_num) (by norm_num)) (by norm_num), ⟨151, 157, csp_151, Or.inr rfl⟩, ⟨8263, 8269, csp_8263, Or.inr rfl⟩⟩
  · exact ⟨59, 8369, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 61 (by norm_num) (by norm_num)) (by norm_num), ⟨53, 59, csp_53, Or.inr rfl⟩, ⟨8363, 8369, csp_8363, Or.inr rfl⟩⟩
  · exact ⟨61, 8369, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 67 (by norm_num) (by norm_num)) (by norm_num), ⟨61, 67, csp_61, Or.inl rfl⟩, ⟨8363, 8369, csp_8363, Or.inr rfl⟩⟩
  · exact ⟨163, 8269, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 167 (by norm_num) (by norm_num)) (by norm_num), ⟨157, 163, csp_157, Or.inr rfl⟩, ⟨8263, 8269, csp_8263, Or.inr rfl⟩⟩
  · exact ⟨353, 8081, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 359 (by norm_num) (by norm_num)) (by norm_num), ⟨353, 359, csp_353, Or.inl rfl⟩, ⟨8081, 8087, csp_8081, Or.inl rfl⟩⟩
  · exact ⟨67, 8369, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 71 (by norm_num) (by norm_num)) (by norm_num), ⟨61, 67, csp_61, Or.inr rfl⟩, ⟨8363, 8369, csp_8363, Or.inr rfl⟩⟩
  · exact ⟨271, 8167, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 277 (by norm_num) (by norm_num)) (by norm_num), ⟨271, 277, csp_271, Or.inl rfl⟩, ⟨8161, 8167, csp_8161, Or.inr rfl⟩⟩
  · exact ⟨353, 8087, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 359 (by norm_num) (by norm_num)) (by norm_num), ⟨353, 359, csp_353, Or.inl rfl⟩, ⟨8081, 8087, csp_8081, Or.inr rfl⟩⟩
  · exact ⟨73, 8369, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 79 (by norm_num) (by norm_num)) (by norm_num), ⟨73, 79, csp_73, Or.inl rfl⟩, ⟨8363, 8369, csp_8363, Or.inr rfl⟩⟩
  · exact ⟨277, 8167, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 281 (by norm_num) (by norm_num)) (by norm_num), ⟨271, 277, csp_271, Or.inr rfl⟩, ⟨8161, 8167, csp_8161, Or.inr rfl⟩⟩
  · exact ⟨23, 8423, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 29 (by norm_num) (by norm_num)) (by norm_num), ⟨23, 29, csp_23, Or.inl rfl⟩, ⟨8423, 8429, csp_8423, Or.inl rfl⟩⟩
  · exact ⟨79, 8369, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 83 (by norm_num) (by norm_num)) (by norm_num), ⟨73, 79, csp_73, Or.inr rfl⟩, ⟨8363, 8369, csp_8363, Or.inr rfl⟩⟩
  · exact ⟨433, 8017, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 439 (by norm_num) (by norm_num)) (by norm_num), ⟨433, 439, csp_433, Or.inl rfl⟩, ⟨8011, 8017, csp_8011, Or.inr rfl⟩⟩
  · exact ⟨23, 8429, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 29 (by norm_num) (by norm_num)) (by norm_num), ⟨23, 29, csp_23, Or.inl rfl⟩, ⟨8423, 8429, csp_8423, Or.inr rfl⟩⟩
  · exact ⟨31, 8423, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 37 (by norm_num) (by norm_num)) (by norm_num), ⟨31, 37, csp_31, Or.inl rfl⟩, ⟨8423, 8429, csp_8423, Or.inl rfl⟩⟩
  · exact ⟨439, 8017, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 443 (by norm_num) (by norm_num)) (by norm_num), ⟨433, 439, csp_433, Or.inr rfl⟩, ⟨8011, 8017, csp_8011, Or.inr rfl⟩⟩
  · exact ⟨29, 8429, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 31 (by norm_num) (by norm_num)) (by norm_num), ⟨23, 29, csp_23, Or.inr rfl⟩, ⟨8423, 8429, csp_8423, Or.inr rfl⟩⟩
  · exact ⟨31, 8429, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 37 (by norm_num) (by norm_num)) (by norm_num), ⟨31, 37, csp_31, Or.inl rfl⟩, ⟨8423, 8429, csp_8423, Or.inr rfl⟩⟩
  · exact ⟨151, 8311, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 157 (by norm_num) (by norm_num)) (by norm_num), ⟨151, 157, csp_151, Or.inl rfl⟩, ⟨8311, 8317, csp_8311, Or.inl rfl⟩⟩
  · exact ⟨353, 8111, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 359 (by norm_num) (by norm_num)) (by norm_num), ⟨353, 359, csp_353, Or.inl rfl⟩, ⟨8111, 8117, csp_8111, Or.inl rfl⟩⟩
  · exact ⟨37, 8429, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 41 (by norm_num) (by norm_num)) (by norm_num), ⟨31, 37, csp_31, Or.inr rfl⟩, ⟨8423, 8429, csp_8423, Or.inr rfl⟩⟩
  · exact ⟨151, 8317, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 157 (by norm_num) (by norm_num)) (by norm_num), ⟨151, 157, csp_151, Or.inl rfl⟩, ⟨8311, 8317, csp_8311, Or.inr rfl⟩⟩
  · exact ⟨47, 8423, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 53 (by norm_num) (by norm_num)) (by norm_num), ⟨47, 53, csp_47, Or.inl rfl⟩, ⟨8423, 8429, csp_8423, Or.inl rfl⟩⟩
  · exact ⟨571, 7901, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 577 (by norm_num) (by norm_num)) (by norm_num), ⟨571, 577, csp_571, Or.inl rfl⟩, ⟨7901, 7907, csp_7901, Or.inl rfl⟩⟩
  · exact ⟨157, 8317, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 163 (by norm_num) (by norm_num)) (by norm_num), ⟨151, 157, csp_151, Or.inr rfl⟩, ⟨8311, 8317, csp_8311, Or.inr rfl⟩⟩
  · exact ⟨47, 8429, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 53 (by norm_num) (by norm_num)) (by norm_num), ⟨47, 53, csp_47, Or.inl rfl⟩, ⟨8423, 8429, csp_8423, Or.inr rfl⟩⟩
  · exact ⟨167, 8311, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 173 (by norm_num) (by norm_num)) (by norm_num), ⟨167, 173, csp_167, Or.inl rfl⟩, ⟨8311, 8317, csp_8311, Or.inl rfl⟩⟩
  · exact ⟨163, 8317, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 167 (by norm_num) (by norm_num)) (by norm_num), ⟨157, 163, csp_157, Or.inr rfl⟩, ⟨8311, 8317, csp_8311, Or.inr rfl⟩⟩
  · exact ⟨53, 8429, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 59 (by norm_num) (by norm_num)) (by norm_num), ⟨47, 53, csp_47, Or.inr rfl⟩, ⟨8423, 8429, csp_8423, Or.inr rfl⟩⟩
  · exact ⟨23, 8461, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 29 (by norm_num) (by norm_num)) (by norm_num), ⟨23, 29, csp_23, Or.inl rfl⟩, ⟨8461, 8467, csp_8461, Or.inl rfl⟩⟩
  · exact ⟨433, 8053, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 439 (by norm_num) (by norm_num)) (by norm_num), ⟨433, 439, csp_433, Or.inl rfl⟩, ⟨8053, 8059, csp_8053, Or.inl rfl⟩⟩
  · exact ⟨59, 8429, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 61 (by norm_num) (by norm_num)) (by norm_num), ⟨53, 59, csp_53, Or.inr rfl⟩, ⟨8423, 8429, csp_8423, Or.inr rfl⟩⟩
  · exact ⟨23, 8467, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 29 (by norm_num) (by norm_num)) (by norm_num), ⟨23, 29, csp_23, Or.inl rfl⟩, ⟨8461, 8467, csp_8461, Or.inr rfl⟩⟩
  · exact ⟨31, 8461, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 37 (by norm_num) (by norm_num)) (by norm_num), ⟨31, 37, csp_31, Or.inl rfl⟩, ⟨8461, 8467, csp_8461, Or.inl rfl⟩⟩
  · exact ⟨131, 8363, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 137 (by norm_num) (by norm_num)) (by norm_num), ⟨131, 137, csp_131, Or.inl rfl⟩, ⟨8363, 8369, csp_8363, Or.inl rfl⟩⟩
  · exact ⟨29, 8467, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 31 (by norm_num) (by norm_num)) (by norm_num), ⟨23, 29, csp_23, Or.inr rfl⟩, ⟨8461, 8467, csp_8461, Or.inr rfl⟩⟩
  · exact ⟨31, 8467, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 37 (by norm_num) (by norm_num)) (by norm_num), ⟨31, 37, csp_31, Or.inl rfl⟩, ⟨8461, 8467, csp_8461, Or.inr rfl⟩⟩
  · exact ⟨131, 8369, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 137 (by norm_num) (by norm_num)) (by norm_num), ⟨131, 137, csp_131, Or.inl rfl⟩, ⟨8363, 8369, csp_8363, Or.inr rfl⟩⟩
  · exact ⟨73, 8429, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 79 (by norm_num) (by norm_num)) (by norm_num), ⟨73, 79, csp_73, Or.inl rfl⟩, ⟨8423, 8429, csp_8423, Or.inr rfl⟩⟩
  · exact ⟨37, 8467, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 41 (by norm_num) (by norm_num)) (by norm_num), ⟨31, 37, csp_31, Or.inr rfl⟩, ⟨8461, 8467, csp_8461, Or.inr rfl⟩⟩
  · exact ⟨83, 8423, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 89 (by norm_num) (by norm_num)) (by norm_num), ⟨83, 89, csp_83, Or.inl rfl⟩, ⟨8423, 8429, csp_8423, Or.inl rfl⟩⟩
  · exact ⟨47, 8461, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 53 (by norm_num) (by norm_num)) (by norm_num), ⟨47, 53, csp_47, Or.inl rfl⟩, ⟨8461, 8467, csp_8461, Or.inl rfl⟩⟩
  · exact ⟨577, 7933, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 587 (by norm_num) (by norm_num)) (by norm_num), ⟨571, 577, csp_571, Or.inr rfl⟩, ⟨7927, 7933, csp_7927, Or.inr rfl⟩⟩
  · exact ⟨83, 8429, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 89 (by norm_num) (by norm_num)) (by norm_num), ⟨83, 89, csp_83, Or.inl rfl⟩, ⟨8423, 8429, csp_8423, Or.inr rfl⟩⟩
  · exact ⟨47, 8467, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 53 (by norm_num) (by norm_num)) (by norm_num), ⟨47, 53, csp_47, Or.inl rfl⟩, ⟨8461, 8467, csp_8461, Or.inr rfl⟩⟩
  · exact ⟨1297, 7219, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 1301 (by norm_num) (by norm_num)) (by norm_num), ⟨1291, 1297, csp_1291, Or.inr rfl⟩, ⟨7213, 7219, csp_7213, Or.inr rfl⟩⟩
  · exact ⟨89, 8429, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 97 (by norm_num) (by norm_num)) (by norm_num), ⟨83, 89, csp_83, Or.inr rfl⟩, ⟨8423, 8429, csp_8423, Or.inr rfl⟩⟩
  · exact ⟨53, 8467, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 59 (by norm_num) (by norm_num)) (by norm_num), ⟨47, 53, csp_47, Or.inr rfl⟩, ⟨8461, 8467, csp_8461, Or.inr rfl⟩⟩
  · exact ⟨61, 8461, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 67 (by norm_num) (by norm_num)) (by norm_num), ⟨61, 67, csp_61, Or.inl rfl⟩, ⟨8461, 8467, csp_8461, Or.inl rfl⟩⟩
  · exact ⟨443, 8081, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 449 (by norm_num) (by norm_num)) (by norm_num), ⟨443, 449, csp_443, Or.inl rfl⟩, ⟨8081, 8087, csp_8081, Or.inl rfl⟩⟩
  · exact ⟨59, 8467, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 61 (by norm_num) (by norm_num)) (by norm_num), ⟨53, 59, csp_53, Or.inr rfl⟩, ⟨8461, 8467, csp_8461, Or.inr rfl⟩⟩
  · exact ⟨61, 8467, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 67 (by norm_num) (by norm_num)) (by norm_num), ⟨61, 67, csp_61, Or.inl rfl⟩, ⟨8461, 8467, csp_8461, Or.inr rfl⟩⟩
  · exact ⟨167, 8363, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 173 (by norm_num) (by norm_num)) (by norm_num), ⟨167, 173, csp_167, Or.inl rfl⟩, ⟨8363, 8369, csp_8363, Or.inl rfl⟩⟩
  · exact ⟨163, 8369, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 167 (by norm_num) (by norm_num)) (by norm_num), ⟨157, 163, csp_157, Or.inr rfl⟩, ⟨8363, 8369, csp_8363, Or.inr rfl⟩⟩
  · exact ⟨67, 8467, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 71 (by norm_num) (by norm_num)) (by norm_num), ⟨61, 67, csp_61, Or.inr rfl⟩, ⟨8461, 8467, csp_8461, Or.inr rfl⟩⟩
  · exact ⟨167, 8369, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 173 (by norm_num) (by norm_num)) (by norm_num), ⟨167, 173, csp_167, Or.inl rfl⟩, ⟨8363, 8369, csp_8363, Or.inr rfl⟩⟩
  · exact ⟨269, 8269, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 271 (by norm_num) (by norm_num)) (by norm_num), ⟨263, 269, csp_263, Or.inr rfl⟩, ⟨8263, 8269, csp_8263, Or.inr rfl⟩⟩
  · exact ⟨73, 8467, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 79 (by norm_num) (by norm_num)) (by norm_num), ⟨73, 79, csp_73, Or.inl rfl⟩, ⟨8461, 8467, csp_8461, Or.inr rfl⟩⟩
  · exact ⟨173, 8369, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 179 (by norm_num) (by norm_num)) (by norm_num), ⟨167, 173, csp_167, Or.inr rfl⟩, ⟨8363, 8369, csp_8363, Or.inr rfl⟩⟩
  · exact ⟨23, 8521, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 29 (by norm_num) (by norm_num)) (by norm_num), ⟨23, 29, csp_23, Or.inl rfl⟩, ⟨8521, 8527, csp_8521, Or.inl rfl⟩⟩
  · exact ⟨79, 8467, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 83 (by norm_num) (by norm_num)) (by norm_num), ⟨73, 79, csp_73, Or.inr rfl⟩, ⟨8461, 8467, csp_8461, Or.inr rfl⟩⟩
  · exact ⟨179, 8369, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 181 (by norm_num) (by norm_num)) (by norm_num), ⟨173, 179, csp_173, Or.inr rfl⟩, ⟨8363, 8369, csp_8363, Or.inr rfl⟩⟩
  · exact ⟨23, 8527, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 29 (by norm_num) (by norm_num)) (by norm_num), ⟨23, 29, csp_23, Or.inl rfl⟩, ⟨8521, 8527, csp_8521, Or.inr rfl⟩⟩
  · exact ⟨31, 8521, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 37 (by norm_num) (by norm_num)) (by norm_num), ⟨31, 37, csp_31, Or.inl rfl⟩, ⟨8521, 8527, csp_8521, Or.inl rfl⟩⟩
  · exact ⟨131, 8423, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 137 (by norm_num) (by norm_num)) (by norm_num), ⟨131, 137, csp_131, Or.inl rfl⟩, ⟨8423, 8429, csp_8423, Or.inl rfl⟩⟩
  · exact ⟨29, 8527, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 31 (by norm_num) (by norm_num)) (by norm_num), ⟨23, 29, csp_23, Or.inr rfl⟩, ⟨8521, 8527, csp_8521, Or.inr rfl⟩⟩
  · exact ⟨31, 8527, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 37 (by norm_num) (by norm_num)) (by norm_num), ⟨31, 37, csp_31, Or.inl rfl⟩, ⟨8521, 8527, csp_8521, Or.inr rfl⟩⟩
  · exact ⟨131, 8429, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 137 (by norm_num) (by norm_num)) (by norm_num), ⟨131, 137, csp_131, Or.inl rfl⟩, ⟨8423, 8429, csp_8423, Or.inr rfl⟩⟩
  · exact ⟨251, 8311, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 257 (by norm_num) (by norm_num)) (by norm_num), ⟨251, 257, csp_251, Or.inl rfl⟩, ⟨8311, 8317, csp_8311, Or.inl rfl⟩⟩
  · exact ⟨37, 8527, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 41 (by norm_num) (by norm_num)) (by norm_num), ⟨31, 37, csp_31, Or.inr rfl⟩, ⟨8521, 8527, csp_8521, Or.inr rfl⟩⟩
  · exact ⟨137, 8429, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 139 (by norm_num) (by norm_num)) (by norm_num), ⟨131, 137, csp_131, Or.inr rfl⟩, ⟨8423, 8429, csp_8423, Or.inr rfl⟩⟩
  · exact ⟨47, 8521, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 53 (by norm_num) (by norm_num)) (by norm_num), ⟨47, 53, csp_47, Or.inl rfl⟩, ⟨8521, 8527, csp_8521, Or.inl rfl⟩⟩
  · exact ⟨1327, 7243, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 1361 (by norm_num) (by norm_num)) (by norm_num), ⟨1321, 1327, csp_1321, Or.inr rfl⟩, ⟨7237, 7243, csp_7237, Or.inr rfl⟩⟩
  · exact ⟨449, 8123, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 457 (by norm_num) (by norm_num)) (by norm_num), ⟨443, 449, csp_443, Or.inr rfl⟩, ⟨8117, 8123, csp_8117, Or.inr rfl⟩⟩
  · exact ⟨47, 8527, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 53 (by norm_num) (by norm_num)) (by norm_num), ⟨47, 53, csp_47, Or.inl rfl⟩, ⟨8521, 8527, csp_8521, Or.inr rfl⟩⟩
  · exact ⟨1867, 6709, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 1871 (by norm_num) (by norm_num)) (by norm_num), ⟨1861, 1867, csp_1861, Or.inr rfl⟩, ⟨6703, 6709, csp_6703, Or.inr rfl⟩⟩
  · exact ⟨677, 7901, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 683 (by norm_num) (by norm_num)) (by norm_num), ⟨677, 683, csp_677, Or.inl rfl⟩, ⟨7901, 7907, csp_7901, Or.inl rfl⟩⟩
  · exact ⟨53, 8527, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 59 (by norm_num) (by norm_num)) (by norm_num), ⟨47, 53, csp_47, Or.inr rfl⟩, ⟨8521, 8527, csp_8521, Or.inr rfl⟩⟩
  · exact ⟨61, 8521, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 67 (by norm_num) (by norm_num)) (by norm_num), ⟨61, 67, csp_61, Or.inl rfl⟩, ⟨8521, 8527, csp_8521, Or.inl rfl⟩⟩
  · exact ⟨503, 8081, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 509 (by norm_num) (by norm_num)) (by norm_num), ⟨503, 509, csp_503, Or.inl rfl⟩, ⟨8081, 8087, csp_8081, Or.inl rfl⟩⟩
  · exact ⟨59, 8527, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 61 (by norm_num) (by norm_num)) (by norm_num), ⟨53, 59, csp_53, Or.inr rfl⟩, ⟨8521, 8527, csp_8521, Or.inr rfl⟩⟩
  · exact ⟨61, 8527, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 67 (by norm_num) (by norm_num)) (by norm_num), ⟨61, 67, csp_61, Or.inl rfl⟩, ⟨8521, 8527, csp_8521, Or.inr rfl⟩⟩
  · exact ⟨167, 8423, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 173 (by norm_num) (by norm_num)) (by norm_num), ⟨167, 173, csp_167, Or.inl rfl⟩, ⟨8423, 8429, csp_8423, Or.inl rfl⟩⟩
  · exact ⟨131, 8461, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 137 (by norm_num) (by norm_num)) (by norm_num), ⟨131, 137, csp_131, Or.inl rfl⟩, ⟨8461, 8467, csp_8461, Or.inl rfl⟩⟩
  · exact ⟨67, 8527, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 71 (by norm_num) (by norm_num)) (by norm_num), ⟨61, 67, csp_61, Or.inr rfl⟩, ⟨8521, 8527, csp_8521, Or.inr rfl⟩⟩
  · exact ⟨167, 8429, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 173 (by norm_num) (by norm_num)) (by norm_num), ⟨167, 173, csp_167, Or.inl rfl⟩, ⟨8423, 8429, csp_8423, Or.inr rfl⟩⟩
  · exact ⟨131, 8467, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 137 (by norm_num) (by norm_num)) (by norm_num), ⟨131, 137, csp_131, Or.inl rfl⟩, ⟨8461, 8467, csp_8461, Or.inr rfl⟩⟩
  · exact ⟨73, 8527, by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd (h.2.2.2 79 (by norm_num) (by norm_num)) (by norm_num), ⟨73, 79, csp_73, Or.inl rfl⟩, ⟨8521, 8527, csp_8521, Or.inr rfl⟩⟩
