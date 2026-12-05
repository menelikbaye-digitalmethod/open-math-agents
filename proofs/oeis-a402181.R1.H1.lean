import OMAReductions.R_oeis_a402181_R1
import Mathlib

private lemma digits_cert (n : ℕ) (ds : List ℕ)
    (hne : ds ≠ [])
    (hbd : ∀ d ∈ ds, d < 10)
    (hlast : ds.getLast hne ≠ 0)
    (hval : Nat.ofDigits 10 ds = n) :
    Nat.digits 10 n = ds := by
  rw [← hval]
  exact Nat.digits_ofDigits 10 (by decide) ds hbd (fun _ => hlast)

private lemma not_pow2 (v a m : ℕ) (hlo : 2 ^ a < v) (hhi : v < 2 ^ (a + 1)) (heq : v = 2 ^ m) : False := by
  rw [heq] at hlo hhi
  have hm1 : a < m := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlo
  have hm2 : m < a + 1 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hhi
  omega

set_option maxHeartbeats 6400000 in
theorem OMA.solution : OMA.R_oeis_a402181_R1.H1 := by
  constructor
  · intro k hk
    interval_cases k
    · have hdig : Nat.digits 10 (2 ^ 0) = [1] := digits_cert (2 ^ 0) [1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]
      simp only [show ([1] : List ℕ).sum = 1 by decide, show ([1] : List ℕ).prod = 1 by decide]
      have hds : Nat.digits 10 1 = [1] := digits_cert 1 [1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hds]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact False.elim (not_pow2 11 3 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft))
      · exact False.elim (not_pow2 11 3 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright))
    · have hdig : Nat.digits 10 (2 ^ 1) = [2] := digits_cert (2 ^ 1) [2] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]
      simp only [show ([2] : List ℕ).sum = 2 by decide, show ([2] : List ℕ).prod = 2 by decide]
      have hds : Nat.digits 10 2 = [2] := digits_cert 2 [2] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hds]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact False.elim (not_pow2 22 4 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft))
      · exact False.elim (not_pow2 22 4 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright))
    · have hdig : Nat.digits 10 (2 ^ 2) = [4] := digits_cert (2 ^ 2) [4] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]
      simp only [show ([4] : List ℕ).sum = 4 by decide, show ([4] : List ℕ).prod = 4 by decide]
      have hds : Nat.digits 10 4 = [4] := digits_cert 4 [4] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hds]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact False.elim (not_pow2 44 5 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft))
      · exact False.elim (not_pow2 44 5 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright))
    · have hdig : Nat.digits 10 (2 ^ 3) = [8] := digits_cert (2 ^ 3) [8] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]
      simp only [show ([8] : List ℕ).sum = 8 by decide, show ([8] : List ℕ).prod = 8 by decide]
      have hds : Nat.digits 10 8 = [8] := digits_cert 8 [8] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hds]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact False.elim (not_pow2 88 6 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft))
      · exact False.elim (not_pow2 88 6 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright))
    · have hdig : Nat.digits 10 (2 ^ 4) = [6, 1] := digits_cert (2 ^ 4) [6, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]
      simp only [show ([6, 1] : List ℕ).sum = 7 by decide, show ([6, 1] : List ℕ).prod = 6 by decide]
      have hds : Nat.digits 10 7 = [7] := digits_cert 7 [7] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      have hdp : Nat.digits 10 6 = [6] := digits_cert 6 [6] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hds, hdp]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact False.elim (not_pow2 76 6 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft))
      · exact False.elim (not_pow2 67 6 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright))
    · have hdig : Nat.digits 10 (2 ^ 5) = [2, 3] := digits_cert (2 ^ 5) [2, 3] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]
      simp only [show ([2, 3] : List ℕ).sum = 5 by decide, show ([2, 3] : List ℕ).prod = 6 by decide]
      have hds : Nat.digits 10 5 = [5] := digits_cert 5 [5] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      have hdp : Nat.digits 10 6 = [6] := digits_cert 6 [6] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hds, hdp]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact False.elim (not_pow2 56 5 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft))
      · exact False.elim (not_pow2 65 6 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright))
    · have hdig : Nat.digits 10 (2 ^ 6) = [4, 6] := digits_cert (2 ^ 6) [4, 6] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]
      simp only [show ([4, 6] : List ℕ).sum = 10 by decide, show ([4, 6] : List ℕ).prod = 24 by decide]
      have hds : Nat.digits 10 10 = [0, 1] := digits_cert 10 [0, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      have hdp : Nat.digits 10 24 = [4, 2] := digits_cert 24 [4, 2] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hds, hdp]
      exact ⟨fun _ => by decide, fun _ => ⟨10, Or.inl (by norm_num)⟩⟩
    · have hdig : Nat.digits 10 (2 ^ 7) = [8, 2, 1] := digits_cert (2 ^ 7) [8, 2, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]
      simp only [show ([8, 2, 1] : List ℕ).sum = 11 by decide, show ([8, 2, 1] : List ℕ).prod = 16 by decide]
      have hds : Nat.digits 10 11 = [1, 1] := digits_cert 11 [1, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      have hdp : Nat.digits 10 16 = [6, 1] := digits_cert 16 [6, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hds, hdp]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact False.elim (not_pow2 1116 10 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft))
      · exact False.elim (not_pow2 1611 10 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright))
    · have hdig : Nat.digits 10 (2 ^ 8) = [6, 5, 2] := digits_cert (2 ^ 8) [6, 5, 2] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]
      simp only [show ([6, 5, 2] : List ℕ).sum = 13 by decide, show ([6, 5, 2] : List ℕ).prod = 60 by decide]
      have hds : Nat.digits 10 13 = [3, 1] := digits_cert 13 [3, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      have hdp : Nat.digits 10 60 = [0, 6] := digits_cert 60 [0, 6] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hds, hdp]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact False.elim (not_pow2 1360 10 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft))
      · exact False.elim (not_pow2 6013 12 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright))
    · have hdig : Nat.digits 10 (2 ^ 9) = [2, 1, 5] := digits_cert (2 ^ 9) [2, 1, 5] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]
      simp only [show ([2, 1, 5] : List ℕ).sum = 8 by decide, show ([2, 1, 5] : List ℕ).prod = 10 by decide]
      have hds : Nat.digits 10 8 = [8] := digits_cert 8 [8] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      have hdp : Nat.digits 10 10 = [0, 1] := digits_cert 10 [0, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hds, hdp]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact False.elim (not_pow2 810 9 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft))
      · exact False.elim (not_pow2 108 6 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright))
    · have hdig : Nat.digits 10 (2 ^ 10) = [4, 2, 0, 1] := digits_cert (2 ^ 10) [4, 2, 0, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]
      simp only [show ([4, 2, 0, 1] : List ℕ).sum = 7 by decide, show ([4, 2, 0, 1] : List ℕ).prod = 0 by decide]
      have hds : Nat.digits 10 7 = [7] := digits_cert 7 [7] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      have hdp : Nat.digits 10 0 = [] := Nat.digits_zero 10
      rw [hds, hdp]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact False.elim (not_pow2 70 6 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft))
      · exact False.elim (not_pow2 7 2 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright))
    · have hdig : Nat.digits 10 (2 ^ 11) = [8, 4, 0, 2] := digits_cert (2 ^ 11) [8, 4, 0, 2] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]
      simp only [show ([8, 4, 0, 2] : List ℕ).sum = 14 by decide, show ([8, 4, 0, 2] : List ℕ).prod = 0 by decide]
      have hds : Nat.digits 10 14 = [4, 1] := digits_cert 14 [4, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      have hdp : Nat.digits 10 0 = [] := Nat.digits_zero 10
      rw [hds, hdp]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact False.elim (not_pow2 140 7 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft))
      · exact False.elim (not_pow2 14 3 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright))
    · have hdig : Nat.digits 10 (2 ^ 12) = [6, 9, 0, 4] := digits_cert (2 ^ 12) [6, 9, 0, 4] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]
      simp only [show ([6, 9, 0, 4] : List ℕ).sum = 19 by decide, show ([6, 9, 0, 4] : List ℕ).prod = 0 by decide]
      have hds : Nat.digits 10 19 = [9, 1] := digits_cert 19 [9, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      have hdp : Nat.digits 10 0 = [] := Nat.digits_zero 10
      rw [hds, hdp]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact False.elim (not_pow2 190 7 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft))
      · exact False.elim (not_pow2 19 4 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright))
    · have hdig : Nat.digits 10 (2 ^ 13) = [2, 9, 1, 8] := digits_cert (2 ^ 13) [2, 9, 1, 8] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]
      simp only [show ([2, 9, 1, 8] : List ℕ).sum = 20 by decide, show ([2, 9, 1, 8] : List ℕ).prod = 144 by decide]
      have hds : Nat.digits 10 20 = [0, 2] := digits_cert 20 [0, 2] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      have hdp : Nat.digits 10 144 = [4, 4, 1] := digits_cert 144 [4, 4, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hds, hdp]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact False.elim (not_pow2 20144 14 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft))
      · exact False.elim (not_pow2 14420 13 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright))
    · have hdig : Nat.digits 10 (2 ^ 14) = [4, 8, 3, 6, 1] := digits_cert (2 ^ 14) [4, 8, 3, 6, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]
      simp only [show ([4, 8, 3, 6, 1] : List ℕ).sum = 22 by decide, show ([4, 8, 3, 6, 1] : List ℕ).prod = 576 by decide]
      have hds : Nat.digits 10 22 = [2, 2] := digits_cert 22 [2, 2] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      have hdp : Nat.digits 10 576 = [6, 7, 5] := digits_cert 576 [6, 7, 5] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hds, hdp]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact False.elim (not_pow2 22576 14 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft))
      · exact False.elim (not_pow2 57622 15 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright))
    · have hdig : Nat.digits 10 (2 ^ 15) = [8, 6, 7, 2, 3] := digits_cert (2 ^ 15) [8, 6, 7, 2, 3] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]
      simp only [show ([8, 6, 7, 2, 3] : List ℕ).sum = 26 by decide, show ([8, 6, 7, 2, 3] : List ℕ).prod = 2016 by decide]
      have hds : Nat.digits 10 26 = [6, 2] := digits_cert 26 [6, 2] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      have hdp : Nat.digits 10 2016 = [6, 1, 0, 2] := digits_cert 2016 [6, 1, 0, 2] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hds, hdp]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact False.elim (not_pow2 262016 17 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft))
      · exact False.elim (not_pow2 201626 17 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright))
    · have hdig : Nat.digits 10 (2 ^ 16) = [6, 3, 5, 5, 6] := digits_cert (2 ^ 16) [6, 3, 5, 5, 6] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]
      simp only [show ([6, 3, 5, 5, 6] : List ℕ).sum = 25 by decide, show ([6, 3, 5, 5, 6] : List ℕ).prod = 2700 by decide]
      have hds : Nat.digits 10 25 = [5, 2] := digits_cert 25 [5, 2] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      have hdp : Nat.digits 10 2700 = [0, 0, 7, 2] := digits_cert 2700 [0, 0, 7, 2] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hds, hdp]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact False.elim (not_pow2 252700 17 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft))
      · exact False.elim (not_pow2 270025 18 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright))
    · have hdig : Nat.digits 10 (2 ^ 17) = [2, 7, 0, 1, 3, 1] := digits_cert (2 ^ 17) [2, 7, 0, 1, 3, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]
      simp only [show ([2, 7, 0, 1, 3, 1] : List ℕ).sum = 14 by decide, show ([2, 7, 0, 1, 3, 1] : List ℕ).prod = 0 by decide]
      have hds : Nat.digits 10 14 = [4, 1] := digits_cert 14 [4, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      have hdp : Nat.digits 10 0 = [] := Nat.digits_zero 10
      rw [hds, hdp]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact False.elim (not_pow2 140 7 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft))
      · exact False.elim (not_pow2 14 3 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright))
    · have hdig : Nat.digits 10 (2 ^ 18) = [4, 4, 1, 2, 6, 2] := digits_cert (2 ^ 18) [4, 4, 1, 2, 6, 2] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]
      simp only [show ([4, 4, 1, 2, 6, 2] : List ℕ).sum = 19 by decide, show ([4, 4, 1, 2, 6, 2] : List ℕ).prod = 384 by decide]
      have hds : Nat.digits 10 19 = [9, 1] := digits_cert 19 [9, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      have hdp : Nat.digits 10 384 = [4, 8, 3] := digits_cert 384 [4, 8, 3] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hds, hdp]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact False.elim (not_pow2 19384 14 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft))
      · exact False.elim (not_pow2 38419 15 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright))
    · have hdig : Nat.digits 10 (2 ^ 19) = [8, 8, 2, 4, 2, 5] := digits_cert (2 ^ 19) [8, 8, 2, 4, 2, 5] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]
      simp only [show ([8, 8, 2, 4, 2, 5] : List ℕ).sum = 29 by decide, show ([8, 8, 2, 4, 2, 5] : List ℕ).prod = 5120 by decide]
      have hds : Nat.digits 10 29 = [9, 2] := digits_cert 29 [9, 2] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      have hdp : Nat.digits 10 5120 = [0, 2, 1, 5] := digits_cert 5120 [0, 2, 1, 5] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hds, hdp]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact False.elim (not_pow2 295120 18 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft))
      · exact False.elim (not_pow2 512029 18 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright))
    · have hdig : Nat.digits 10 (2 ^ 20) = [6, 7, 5, 8, 4, 0, 1] := digits_cert (2 ^ 20) [6, 7, 5, 8, 4, 0, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]
      simp only [show ([6, 7, 5, 8, 4, 0, 1] : List ℕ).sum = 31 by decide, show ([6, 7, 5, 8, 4, 0, 1] : List ℕ).prod = 0 by decide]
      have hds : Nat.digits 10 31 = [1, 3] := digits_cert 31 [1, 3] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      have hdp : Nat.digits 10 0 = [] := Nat.digits_zero 10
      rw [hds, hdp]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact False.elim (not_pow2 310 8 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft))
      · exact False.elim (not_pow2 31 4 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright))
    · have hdig : Nat.digits 10 (2 ^ 21) = [2, 5, 1, 7, 9, 0, 2] := digits_cert (2 ^ 21) [2, 5, 1, 7, 9, 0, 2] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]
      simp only [show ([2, 5, 1, 7, 9, 0, 2] : List ℕ).sum = 26 by decide, show ([2, 5, 1, 7, 9, 0, 2] : List ℕ).prod = 0 by decide]
      have hds : Nat.digits 10 26 = [6, 2] := digits_cert 26 [6, 2] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      have hdp : Nat.digits 10 0 = [] := Nat.digits_zero 10
      rw [hds, hdp]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact False.elim (not_pow2 260 8 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft))
      · exact False.elim (not_pow2 26 4 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright))
    · have hdig : Nat.digits 10 (2 ^ 22) = [4, 0, 3, 4, 9, 1, 4] := digits_cert (2 ^ 22) [4, 0, 3, 4, 9, 1, 4] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]
      simp only [show ([4, 0, 3, 4, 9, 1, 4] : List ℕ).sum = 25 by decide, show ([4, 0, 3, 4, 9, 1, 4] : List ℕ).prod = 0 by decide]
      have hds : Nat.digits 10 25 = [5, 2] := digits_cert 25 [5, 2] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      have hdp : Nat.digits 10 0 = [] := Nat.digits_zero 10
      rw [hds, hdp]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact False.elim (not_pow2 250 7 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft))
      · exact False.elim (not_pow2 25 4 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright))
    · have hdig : Nat.digits 10 (2 ^ 23) = [8, 0, 6, 8, 8, 3, 8] := digits_cert (2 ^ 23) [8, 0, 6, 8, 8, 3, 8] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]
      simp only [show ([8, 0, 6, 8, 8, 3, 8] : List ℕ).sum = 41 by decide, show ([8, 0, 6, 8, 8, 3, 8] : List ℕ).prod = 0 by decide]
      have hds : Nat.digits 10 41 = [1, 4] := digits_cert 41 [1, 4] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      have hdp : Nat.digits 10 0 = [] := Nat.digits_zero 10
      rw [hds, hdp]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact False.elim (not_pow2 410 8 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft))
      · exact False.elim (not_pow2 41 5 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright))
    · have hdig : Nat.digits 10 (2 ^ 24) = [6, 1, 2, 7, 7, 7, 6, 1] := digits_cert (2 ^ 24) [6, 1, 2, 7, 7, 7, 6, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]
      simp only [show ([6, 1, 2, 7, 7, 7, 6, 1] : List ℕ).sum = 37 by decide, show ([6, 1, 2, 7, 7, 7, 6, 1] : List ℕ).prod = 24696 by decide]
      have hds : Nat.digits 10 37 = [7, 3] := digits_cert 37 [7, 3] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      have hdp : Nat.digits 10 24696 = [6, 9, 6, 4, 2] := digits_cert 24696 [6, 9, 6, 4, 2] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hds, hdp]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact False.elim (not_pow2 3724696 21 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft))
      · exact False.elim (not_pow2 2469637 21 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright))
    · have hdig : Nat.digits 10 (2 ^ 25) = [2, 3, 4, 4, 5, 5, 3, 3] := digits_cert (2 ^ 25) [2, 3, 4, 4, 5, 5, 3, 3] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]
      simp only [show ([2, 3, 4, 4, 5, 5, 3, 3] : List ℕ).sum = 29 by decide, show ([2, 3, 4, 4, 5, 5, 3, 3] : List ℕ).prod = 21600 by decide]
      have hds : Nat.digits 10 29 = [9, 2] := digits_cert 29 [9, 2] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      have hdp : Nat.digits 10 21600 = [0, 0, 6, 1, 2] := digits_cert 21600 [0, 0, 6, 1, 2] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hds, hdp]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact False.elim (not_pow2 2921600 21 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft))
      · exact False.elim (not_pow2 2160029 21 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright))
    · have hdig : Nat.digits 10 (2 ^ 26) = [4, 6, 8, 8, 0, 1, 7, 6] := digits_cert (2 ^ 26) [4, 6, 8, 8, 0, 1, 7, 6] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]
      simp only [show ([4, 6, 8, 8, 0, 1, 7, 6] : List ℕ).sum = 40 by decide, show ([4, 6, 8, 8, 0, 1, 7, 6] : List ℕ).prod = 0 by decide]
      have hds : Nat.digits 10 40 = [0, 4] := digits_cert 40 [0, 4] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      have hdp : Nat.digits 10 0 = [] := Nat.digits_zero 10
      rw [hds, hdp]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact False.elim (not_pow2 400 8 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft))
      · exact False.elim (not_pow2 40 5 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright))
    · have hdig : Nat.digits 10 (2 ^ 27) = [8, 2, 7, 7, 1, 2, 4, 3, 1] := digits_cert (2 ^ 27) [8, 2, 7, 7, 1, 2, 4, 3, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]
      simp only [show ([8, 2, 7, 7, 1, 2, 4, 3, 1] : List ℕ).sum = 35 by decide, show ([8, 2, 7, 7, 1, 2, 4, 3, 1] : List ℕ).prod = 18816 by decide]
      have hds : Nat.digits 10 35 = [5, 3] := digits_cert 35 [5, 3] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      have hdp : Nat.digits 10 18816 = [6, 1, 8, 8, 1] := digits_cert 18816 [6, 1, 8, 8, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hds, hdp]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact False.elim (not_pow2 3518816 21 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft))
      · exact False.elim (not_pow2 1881635 20 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright))
    · have hdig : Nat.digits 10 (2 ^ 28) = [6, 5, 4, 5, 3, 4, 8, 6, 2] := digits_cert (2 ^ 28) [6, 5, 4, 5, 3, 4, 8, 6, 2] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]
      simp only [show ([6, 5, 4, 5, 3, 4, 8, 6, 2] : List ℕ).sum = 43 by decide, show ([6, 5, 4, 5, 3, 4, 8, 6, 2] : List ℕ).prod = 691200 by decide]
      have hds : Nat.digits 10 43 = [3, 4] := digits_cert 43 [3, 4] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      have hdp : Nat.digits 10 691200 = [0, 0, 2, 1, 9, 6] := digits_cert 691200 [0, 0, 2, 1, 9, 6] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hds, hdp]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact False.elim (not_pow2 43691200 25 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft))
      · exact False.elim (not_pow2 69120043 26 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright))
    · have hdig : Nat.digits 10 (2 ^ 29) = [2, 1, 9, 0, 7, 8, 6, 3, 5] := digits_cert (2 ^ 29) [2, 1, 9, 0, 7, 8, 6, 3, 5] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]
      simp only [show ([2, 1, 9, 0, 7, 8, 6, 3, 5] : List ℕ).sum = 41 by decide, show ([2, 1, 9, 0, 7, 8, 6, 3, 5] : List ℕ).prod = 0 by decide]
      have hds : Nat.digits 10 41 = [1, 4] := digits_cert 41 [1, 4] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      have hdp : Nat.digits 10 0 = [] := Nat.digits_zero 10
      rw [hds, hdp]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact False.elim (not_pow2 410 8 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft))
      · exact False.elim (not_pow2 41 5 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright))
    · have hdig : Nat.digits 10 (2 ^ 30) = [4, 2, 8, 1, 4, 7, 3, 7, 0, 1] := digits_cert (2 ^ 30) [4, 2, 8, 1, 4, 7, 3, 7, 0, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]
      simp only [show ([4, 2, 8, 1, 4, 7, 3, 7, 0, 1] : List ℕ).sum = 37 by decide, show ([4, 2, 8, 1, 4, 7, 3, 7, 0, 1] : List ℕ).prod = 0 by decide]
      have hds : Nat.digits 10 37 = [7, 3] := digits_cert 37 [7, 3] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      have hdp : Nat.digits 10 0 = [] := Nat.digits_zero 10
      rw [hds, hdp]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact False.elim (not_pow2 370 8 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft))
      · exact False.elim (not_pow2 37 5 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright))
    · have hdig : Nat.digits 10 (2 ^ 31) = [8, 4, 6, 3, 8, 4, 7, 4, 1, 2] := digits_cert (2 ^ 31) [8, 4, 6, 3, 8, 4, 7, 4, 1, 2] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]
      simp only [show ([8, 4, 6, 3, 8, 4, 7, 4, 1, 2] : List ℕ).sum = 47 by decide, show ([8, 4, 6, 3, 8, 4, 7, 4, 1, 2] : List ℕ).prod = 1032192 by decide]
      have hds : Nat.digits 10 47 = [7, 4] := digits_cert 47 [7, 4] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      have hdp : Nat.digits 10 1032192 = [2, 9, 1, 2, 3, 0, 1] := digits_cert 1032192 [2, 9, 1, 2, 3, 0, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hds, hdp]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact False.elim (not_pow2 471032192 28 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft))
      · exact False.elim (not_pow2 103219247 26 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright))
    · have hdig : Nat.digits 10 (2 ^ 32) = [6, 9, 2, 7, 6, 9, 4, 9, 2, 4] := digits_cert (2 ^ 32) [6, 9, 2, 7, 6, 9, 4, 9, 2, 4] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]
      simp only [show ([6, 9, 2, 7, 6, 9, 4, 9, 2, 4] : List ℕ).sum = 58 by decide, show ([6, 9, 2, 7, 6, 9, 4, 9, 2, 4] : List ℕ).prod = 11757312 by decide]
      have hds : Nat.digits 10 58 = [8, 5] := digits_cert 58 [8, 5] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      have hdp : Nat.digits 10 11757312 = [2, 1, 3, 7, 5, 7, 1, 1] := digits_cert 11757312 [2, 1, 3, 7, 5, 7, 1, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hds, hdp]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact False.elim (not_pow2 5811757312 32 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft))
      · exact False.elim (not_pow2 1175731258 30 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright))
    · have hdig : Nat.digits 10 (2 ^ 33) = [2, 9, 5, 4, 3, 9, 9, 8, 5, 8] := digits_cert (2 ^ 33) [2, 9, 5, 4, 3, 9, 9, 8, 5, 8] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]
      simp only [show ([2, 9, 5, 4, 3, 9, 9, 8, 5, 8] : List ℕ).sum = 62 by decide, show ([2, 9, 5, 4, 3, 9, 9, 8, 5, 8] : List ℕ).prod = 27993600 by decide]
      have hds : Nat.digits 10 62 = [2, 6] := digits_cert 62 [2, 6] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      have hdp : Nat.digits 10 27993600 = [0, 0, 6, 3, 9, 9, 7, 2] := digits_cert 27993600 [0, 0, 6, 3, 9, 9, 7, 2] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hds, hdp]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact False.elim (not_pow2 6227993600 32 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft))
      · exact False.elim (not_pow2 2799360062 31 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright))
    · have hdig : Nat.digits 10 (2 ^ 34) = [4, 8, 1, 9, 6, 8, 9, 7, 1, 7, 1] := digits_cert (2 ^ 34) [4, 8, 1, 9, 6, 8, 9, 7, 1, 7, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]
      simp only [show ([4, 8, 1, 9, 6, 8, 9, 7, 1, 7, 1] : List ℕ).sum = 61 by decide, show ([4, 8, 1, 9, 6, 8, 9, 7, 1, 7, 1] : List ℕ).prod = 6096384 by decide]
      have hds : Nat.digits 10 61 = [1, 6] := digits_cert 61 [1, 6] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      have hdp : Nat.digits 10 6096384 = [4, 8, 3, 6, 9, 0, 6] := digits_cert 6096384 [4, 8, 3, 6, 9, 0, 6] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hds, hdp]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact False.elim (not_pow2 616096384 29 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft))
      · exact False.elim (not_pow2 609638461 29 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright))
    · have hdig : Nat.digits 10 (2 ^ 35) = [8, 6, 3, 8, 3, 7, 9, 5, 3, 4, 3] := digits_cert (2 ^ 35) [8, 6, 3, 8, 3, 7, 9, 5, 3, 4, 3] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]
      simp only [show ([8, 6, 3, 8, 3, 7, 9, 5, 3, 4, 3] : List ℕ).sum = 59 by decide, show ([8, 6, 3, 8, 3, 7, 9, 5, 3, 4, 3] : List ℕ).prod = 39191040 by decide]
      have hds : Nat.digits 10 59 = [9, 5] := digits_cert 59 [9, 5] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      have hdp : Nat.digits 10 39191040 = [0, 4, 0, 1, 9, 1, 9, 3] := digits_cert 39191040 [0, 4, 0, 1, 9, 1, 9, 3] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hds, hdp]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact False.elim (not_pow2 5939191040 32 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft))
      · exact False.elim (not_pow2 3919104059 31 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright))
    · have hdig : Nat.digits 10 (2 ^ 36) = [6, 3, 7, 6, 7, 4, 9, 1, 7, 8, 6] := digits_cert (2 ^ 36) [6, 3, 7, 6, 7, 4, 9, 1, 7, 8, 6] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]
      simp only [show ([6, 3, 7, 6, 7, 4, 9, 1, 7, 8, 6] : List ℕ).sum = 64 by decide, show ([6, 3, 7, 6, 7, 4, 9, 1, 7, 8, 6] : List ℕ).prod = 64012032 by decide]
      have hds : Nat.digits 10 64 = [4, 6] := digits_cert 64 [4, 6] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      have hdp : Nat.digits 10 64012032 = [2, 3, 0, 2, 1, 0, 4, 6] := digits_cert 64012032 [2, 3, 0, 2, 1, 0, 4, 6] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hds, hdp]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact False.elim (not_pow2 6464012032 32 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft))
      · exact False.elim (not_pow2 6401203264 32 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright))
    · have hdig : Nat.digits 10 (2 ^ 37) = [2, 7, 4, 3, 5, 9, 8, 3, 4, 7, 3, 1] := digits_cert (2 ^ 37) [2, 7, 4, 3, 5, 9, 8, 3, 4, 7, 3, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]
      simp only [show ([2, 7, 4, 3, 5, 9, 8, 3, 4, 7, 3, 1] : List ℕ).sum = 56 by decide, show ([2, 7, 4, 3, 5, 9, 8, 3, 4, 7, 3, 1] : List ℕ).prod = 15240960 by decide]
      have hds : Nat.digits 10 56 = [6, 5] := digits_cert 56 [6, 5] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      have hdp : Nat.digits 10 15240960 = [0, 6, 9, 0, 4, 2, 5, 1] := digits_cert 15240960 [0, 6, 9, 0, 4, 2, 5, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hds, hdp]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact False.elim (not_pow2 5615240960 32 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft))
      · exact False.elim (not_pow2 1524096056 30 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright))
    · have hdig : Nat.digits 10 (2 ^ 38) = [4, 4, 9, 6, 0, 9, 7, 7, 8, 4, 7, 2] := digits_cert (2 ^ 38) [4, 4, 9, 6, 0, 9, 7, 7, 8, 4, 7, 2] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]
      simp only [show ([4, 4, 9, 6, 0, 9, 7, 7, 8, 4, 7, 2] : List ℕ).sum = 67 by decide, show ([4, 4, 9, 6, 0, 9, 7, 7, 8, 4, 7, 2] : List ℕ).prod = 0 by decide]
      have hds : Nat.digits 10 67 = [7, 6] := digits_cert 67 [7, 6] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      have hdp : Nat.digits 10 0 = [] := Nat.digits_zero 10
      rw [hds, hdp]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact False.elim (not_pow2 670 9 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft))
      · exact False.elim (not_pow2 67 6 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright))
    · have hdig : Nat.digits 10 (2 ^ 39) = [8, 8, 8, 3, 1, 8, 5, 5, 7, 9, 4, 5] := digits_cert (2 ^ 39) [8, 8, 8, 3, 1, 8, 5, 5, 7, 9, 4, 5] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]
      simp only [show ([8, 8, 8, 3, 1, 8, 5, 5, 7, 9, 4, 5] : List ℕ).sum = 71 by decide, show ([8, 8, 8, 3, 1, 8, 5, 5, 7, 9, 4, 5] : List ℕ).prod = 387072000 by decide]
      have hds : Nat.digits 10 71 = [1, 7] := digits_cert 71 [1, 7] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      have hdp : Nat.digits 10 387072000 = [0, 0, 0, 2, 7, 0, 7, 8, 3] := digits_cert 387072000 [0, 0, 0, 2, 7, 0, 7, 8, 3] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hds, hdp]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact False.elim (not_pow2 71387072000 36 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft))
      · exact False.elim (not_pow2 38707200071 35 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright))
    · have hdig : Nat.digits 10 (2 ^ 40) = [6, 7, 7, 7, 2, 6, 1, 1, 5, 9, 9, 0, 1] := digits_cert (2 ^ 40) [6, 7, 7, 7, 2, 6, 1, 1, 5, 9, 9, 0, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]
      simp only [show ([6, 7, 7, 7, 2, 6, 1, 1, 5, 9, 9, 0, 1] : List ℕ).sum = 61 by decide, show ([6, 7, 7, 7, 2, 6, 1, 1, 5, 9, 9, 0, 1] : List ℕ).prod = 0 by decide]
      have hds : Nat.digits 10 61 = [1, 6] := digits_cert 61 [1, 6] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      have hdp : Nat.digits 10 0 = [] := Nat.digits_zero 10
      rw [hds, hdp]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact False.elim (not_pow2 610 9 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft))
      · exact False.elim (not_pow2 61 5 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright))
    · have hdig : Nat.digits 10 (2 ^ 41) = [2, 5, 5, 5, 5, 2, 3, 2, 0, 9, 9, 1, 2] := digits_cert (2 ^ 41) [2, 5, 5, 5, 5, 2, 3, 2, 0, 9, 9, 1, 2] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]
      simp only [show ([2, 5, 5, 5, 5, 2, 3, 2, 0, 9, 9, 1, 2] : List ℕ).sum = 50 by decide, show ([2, 5, 5, 5, 5, 2, 3, 2, 0, 9, 9, 1, 2] : List ℕ).prod = 0 by decide]
      have hds : Nat.digits 10 50 = [0, 5] := digits_cert 50 [0, 5] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      have hdp : Nat.digits 10 0 = [] := Nat.digits_zero 10
      rw [hds, hdp]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact False.elim (not_pow2 500 8 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft))
      · exact False.elim (not_pow2 50 5 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright))
    · have hdig : Nat.digits 10 (2 ^ 42) = [4, 0, 1, 1, 1, 5, 6, 4, 0, 8, 9, 3, 4] := digits_cert (2 ^ 42) [4, 0, 1, 1, 1, 5, 6, 4, 0, 8, 9, 3, 4] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]
      simp only [show ([4, 0, 1, 1, 1, 5, 6, 4, 0, 8, 9, 3, 4] : List ℕ).sum = 46 by decide, show ([4, 0, 1, 1, 1, 5, 6, 4, 0, 8, 9, 3, 4] : List ℕ).prod = 0 by decide]
      have hds : Nat.digits 10 46 = [6, 4] := digits_cert 46 [6, 4] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      have hdp : Nat.digits 10 0 = [] := Nat.digits_zero 10
      rw [hds, hdp]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact False.elim (not_pow2 460 8 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft))
      · exact False.elim (not_pow2 46 5 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright))
    · have hdig : Nat.digits 10 (2 ^ 43) = [8, 0, 2, 2, 2, 0, 3, 9, 0, 6, 9, 7, 8] := digits_cert (2 ^ 43) [8, 0, 2, 2, 2, 0, 3, 9, 0, 6, 9, 7, 8] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]
      simp only [show ([8, 0, 2, 2, 2, 0, 3, 9, 0, 6, 9, 7, 8] : List ℕ).sum = 56 by decide, show ([8, 0, 2, 2, 2, 0, 3, 9, 0, 6, 9, 7, 8] : List ℕ).prod = 0 by decide]
      have hds : Nat.digits 10 56 = [6, 5] := digits_cert 56 [6, 5] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      have hdp : Nat.digits 10 0 = [] := Nat.digits_zero 10
      rw [hds, hdp]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact False.elim (not_pow2 560 9 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft))
      · exact False.elim (not_pow2 56 5 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright))
    · have hdig : Nat.digits 10 (2 ^ 44) = [6, 1, 4, 4, 4, 0, 6, 8, 1, 2, 9, 5, 7, 1] := digits_cert (2 ^ 44) [6, 1, 4, 4, 4, 0, 6, 8, 1, 2, 9, 5, 7, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]
      simp only [show ([6, 1, 4, 4, 4, 0, 6, 8, 1, 2, 9, 5, 7, 1] : List ℕ).sum = 58 by decide, show ([6, 1, 4, 4, 4, 0, 6, 8, 1, 2, 9, 5, 7, 1] : List ℕ).prod = 0 by decide]
      have hds : Nat.digits 10 58 = [8, 5] := digits_cert 58 [8, 5] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      have hdp : Nat.digits 10 0 = [] := Nat.digits_zero 10
      rw [hds, hdp]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact False.elim (not_pow2 580 9 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft))
      · exact False.elim (not_pow2 58 5 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright))
    · have hdig : Nat.digits 10 (2 ^ 45) = [2, 3, 8, 8, 8, 0, 2, 7, 3, 4, 8, 1, 5, 3] := digits_cert (2 ^ 45) [2, 3, 8, 8, 8, 0, 2, 7, 3, 4, 8, 1, 5, 3] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]
      simp only [show ([2, 3, 8, 8, 8, 0, 2, 7, 3, 4, 8, 1, 5, 3] : List ℕ).sum = 62 by decide, show ([2, 3, 8, 8, 8, 0, 2, 7, 3, 4, 8, 1, 5, 3] : List ℕ).prod = 0 by decide]
      have hds : Nat.digits 10 62 = [2, 6] := digits_cert 62 [2, 6] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      have hdp : Nat.digits 10 0 = [] := Nat.digits_zero 10
      rw [hds, hdp]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact False.elim (not_pow2 620 9 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft))
      · exact False.elim (not_pow2 62 5 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright))
    · have hdig : Nat.digits 10 (2 ^ 46) = [4, 6, 6, 7, 7, 1, 4, 4, 7, 8, 6, 3, 0, 7] := digits_cert (2 ^ 46) [4, 6, 6, 7, 7, 1, 4, 4, 7, 8, 6, 3, 0, 7] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]
      simp only [show ([4, 6, 6, 7, 7, 1, 4, 4, 7, 8, 6, 3, 0, 7] : List ℕ).sum = 70 by decide, show ([4, 6, 6, 7, 7, 1, 4, 4, 7, 8, 6, 3, 0, 7] : List ℕ).prod = 0 by decide]
      have hds : Nat.digits 10 70 = [0, 7] := digits_cert 70 [0, 7] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      have hdp : Nat.digits 10 0 = [] := Nat.digits_zero 10
      rw [hds, hdp]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact False.elim (not_pow2 700 9 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft))
      · exact False.elim (not_pow2 70 6 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright))
    · have hdig : Nat.digits 10 (2 ^ 47) = [8, 2, 3, 5, 5, 3, 8, 8, 4, 7, 3, 7, 0, 4, 1] := digits_cert (2 ^ 47) [8, 2, 3, 5, 5, 3, 8, 8, 4, 7, 3, 7, 0, 4, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]
      simp only [show ([8, 2, 3, 5, 5, 3, 8, 8, 4, 7, 3, 7, 0, 4, 1] : List ℕ).sum = 68 by decide, show ([8, 2, 3, 5, 5, 3, 8, 8, 4, 7, 3, 7, 0, 4, 1] : List ℕ).prod = 0 by decide]
      have hds : Nat.digits 10 68 = [8, 6] := digits_cert 68 [8, 6] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      have hdp : Nat.digits 10 0 = [] := Nat.digits_zero 10
      rw [hds, hdp]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact False.elim (not_pow2 680 9 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft))
      · exact False.elim (not_pow2 68 6 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright))
    · have hdig : Nat.digits 10 (2 ^ 48) = [6, 5, 6, 0, 1, 7, 6, 7, 9, 4, 7, 4, 1, 8, 2] := digits_cert (2 ^ 48) [6, 5, 6, 0, 1, 7, 6, 7, 9, 4, 7, 4, 1, 8, 2] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]
      simp only [show ([6, 5, 6, 0, 1, 7, 6, 7, 9, 4, 7, 4, 1, 8, 2] : List ℕ).sum = 73 by decide, show ([6, 5, 6, 0, 1, 7, 6, 7, 9, 4, 7, 4, 1, 8, 2] : List ℕ).prod = 0 by decide]
      have hds : Nat.digits 10 73 = [3, 7] := digits_cert 73 [3, 7] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      have hdp : Nat.digits 10 0 = [] := Nat.digits_zero 10
      rw [hds, hdp]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact False.elim (not_pow2 730 9 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft))
      · exact False.elim (not_pow2 73 6 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright))
    · have hdig : Nat.digits 10 (2 ^ 49) = [2, 1, 3, 1, 2, 4, 3, 5, 9, 9, 4, 9, 2, 6, 5] := digits_cert (2 ^ 49) [2, 1, 3, 1, 2, 4, 3, 5, 9, 9, 4, 9, 2, 6, 5] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]
      simp only [show ([2, 1, 3, 1, 2, 4, 3, 5, 9, 9, 4, 9, 2, 6, 5] : List ℕ).sum = 65 by decide, show ([2, 1, 3, 1, 2, 4, 3, 5, 9, 9, 4, 9, 2, 6, 5] : List ℕ).prod = 125971200 by decide]
      have hds : Nat.digits 10 65 = [5, 6] := digits_cert 65 [5, 6] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      have hdp : Nat.digits 10 125971200 = [0, 0, 2, 1, 7, 9, 5, 2, 1] := digits_cert 125971200 [0, 0, 2, 1, 7, 9, 5, 2, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hds, hdp]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact False.elim (not_pow2 65125971200 35 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft))
      · exact False.elim (not_pow2 12597120065 33 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright))
    · have hdig : Nat.digits 10 (2 ^ 50) = [4, 2, 6, 2, 4, 8, 6, 0, 9, 9, 9, 8, 5, 2, 1, 1] := digits_cert (2 ^ 50) [4, 2, 6, 2, 4, 8, 6, 0, 9, 9, 9, 8, 5, 2, 1, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]
      simp only [show ([4, 2, 6, 2, 4, 8, 6, 0, 9, 9, 9, 8, 5, 2, 1, 1] : List ℕ).sum = 76 by decide, show ([4, 2, 6, 2, 4, 8, 6, 0, 9, 9, 9, 8, 5, 2, 1, 1] : List ℕ).prod = 0 by decide]
      have hds : Nat.digits 10 76 = [6, 7] := digits_cert 76 [6, 7] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      have hdp : Nat.digits 10 0 = [] := Nat.digits_zero 10
      rw [hds, hdp]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact False.elim (not_pow2 760 9 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft))
      · exact False.elim (not_pow2 76 6 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright))
    · have hdig : Nat.digits 10 (2 ^ 51) = [8, 4, 2, 5, 8, 6, 3, 1, 8, 9, 9, 7, 1, 5, 2, 2] := digits_cert (2 ^ 51) [8, 4, 2, 5, 8, 6, 3, 1, 8, 9, 9, 7, 1, 5, 2, 2] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]
      simp only [show ([8, 4, 2, 5, 8, 6, 3, 1, 8, 9, 9, 7, 1, 5, 2, 2] : List ℕ).sum = 80 by decide, show ([8, 4, 2, 5, 8, 6, 3, 1, 8, 9, 9, 7, 1, 5, 2, 2] : List ℕ).prod = 4180377600 by decide]
      have hds : Nat.digits 10 80 = [0, 8] := digits_cert 80 [0, 8] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      have hdp : Nat.digits 10 4180377600 = [0, 0, 6, 7, 7, 3, 0, 8, 1, 4] := digits_cert 4180377600 [0, 0, 6, 7, 7, 3, 0, 8, 1, 4] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hds, hdp]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact False.elim (not_pow2 804180377600 39 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft))
      · exact False.elim (not_pow2 418037760080 38 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright))
    · have hdig : Nat.digits 10 (2 ^ 52) = [6, 9, 4, 0, 7, 3, 7, 2, 6, 9, 9, 5, 3, 0, 5, 4] := digits_cert (2 ^ 52) [6, 9, 4, 0, 7, 3, 7, 2, 6, 9, 9, 5, 3, 0, 5, 4] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]
      simp only [show ([6, 9, 4, 0, 7, 3, 7, 2, 6, 9, 9, 5, 3, 0, 5, 4] : List ℕ).sum = 79 by decide, show ([6, 9, 4, 0, 7, 3, 7, 2, 6, 9, 9, 5, 3, 0, 5, 4] : List ℕ).prod = 0 by decide]
      have hds : Nat.digits 10 79 = [9, 7] := digits_cert 79 [9, 7] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      have hdp : Nat.digits 10 0 = [] := Nat.digits_zero 10
      rw [hds, hdp]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact False.elim (not_pow2 790 9 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft))
      · exact False.elim (not_pow2 79 6 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright))
    · have hdig : Nat.digits 10 (2 ^ 53) = [2, 9, 9, 0, 4, 7, 4, 5, 2, 9, 9, 1, 7, 0, 0, 9] := digits_cert (2 ^ 53) [2, 9, 9, 0, 4, 7, 4, 5, 2, 9, 9, 1, 7, 0, 0, 9] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]
      simp only [show ([2, 9, 9, 0, 4, 7, 4, 5, 2, 9, 9, 1, 7, 0, 0, 9] : List ℕ).sum = 77 by decide, show ([2, 9, 9, 0, 4, 7, 4, 5, 2, 9, 9, 1, 7, 0, 0, 9] : List ℕ).prod = 0 by decide]
      have hds : Nat.digits 10 77 = [7, 7] := digits_cert 77 [7, 7] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      have hdp : Nat.digits 10 0 = [] := Nat.digits_zero 10
      rw [hds, hdp]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact False.elim (not_pow2 770 9 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft))
      · exact False.elim (not_pow2 77 6 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright))
    · have hdig : Nat.digits 10 (2 ^ 54) = [4, 8, 9, 1, 8, 4, 9, 0, 5, 8, 9, 3, 4, 1, 0, 8, 1] := digits_cert (2 ^ 54) [4, 8, 9, 1, 8, 4, 9, 0, 5, 8, 9, 3, 4, 1, 0, 8, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]
      simp only [show ([4, 8, 9, 1, 8, 4, 9, 0, 5, 8, 9, 3, 4, 1, 0, 8, 1] : List ℕ).sum = 82 by decide, show ([4, 8, 9, 1, 8, 4, 9, 0, 5, 8, 9, 3, 4, 1, 0, 8, 1] : List ℕ).prod = 0 by decide]
      have hds : Nat.digits 10 82 = [2, 8] := digits_cert 82 [2, 8] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      have hdp : Nat.digits 10 0 = [] := Nat.digits_zero 10
      rw [hds, hdp]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact False.elim (not_pow2 820 9 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft))
      · exact False.elim (not_pow2 82 6 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright))
    · have hdig : Nat.digits 10 (2 ^ 55) = [8, 6, 9, 3, 6, 9, 8, 1, 0, 7, 9, 7, 8, 2, 0, 6, 3] := digits_cert (2 ^ 55) [8, 6, 9, 3, 6, 9, 8, 1, 0, 7, 9, 7, 8, 2, 0, 6, 3] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]
      simp only [show ([8, 6, 9, 3, 6, 9, 8, 1, 0, 7, 9, 7, 8, 2, 0, 6, 3] : List ℕ).sum = 92 by decide, show ([8, 6, 9, 3, 6, 9, 8, 1, 0, 7, 9, 7, 8, 2, 0, 6, 3] : List ℕ).prod = 0 by decide]
      have hds : Nat.digits 10 92 = [2, 9] := digits_cert 92 [2, 9] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      have hdp : Nat.digits 10 0 = [] := Nat.digits_zero 10
      rw [hds, hdp]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact False.elim (not_pow2 920 9 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft))
      · exact False.elim (not_pow2 92 6 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright))
    · have hdig : Nat.digits 10 (2 ^ 56) = [6, 3, 9, 7, 2, 9, 7, 3, 0, 4, 9, 5, 7, 5, 0, 2, 7] := digits_cert (2 ^ 56) [6, 3, 9, 7, 2, 9, 7, 3, 0, 4, 9, 5, 7, 5, 0, 2, 7] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]
      simp only [show ([6, 3, 9, 7, 2, 9, 7, 3, 0, 4, 9, 5, 7, 5, 0, 2, 7] : List ℕ).sum = 85 by decide, show ([6, 3, 9, 7, 2, 9, 7, 3, 0, 4, 9, 5, 7, 5, 0, 2, 7] : List ℕ).prod = 0 by decide]
      have hds : Nat.digits 10 85 = [5, 8] := digits_cert 85 [5, 8] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      have hdp : Nat.digits 10 0 = [] := Nat.digits_zero 10
      rw [hds, hdp]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact False.elim (not_pow2 850 9 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft))
      · exact False.elim (not_pow2 85 6 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright))
    · have hdig : Nat.digits 10 (2 ^ 57) = [2, 7, 8, 5, 5, 8, 5, 7, 0, 8, 8, 1, 5, 1, 1, 4, 4, 1] := digits_cert (2 ^ 57) [2, 7, 8, 5, 5, 8, 5, 7, 0, 8, 8, 1, 5, 1, 1, 4, 4, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]
      simp only [show ([2, 7, 8, 5, 5, 8, 5, 7, 0, 8, 8, 1, 5, 1, 1, 4, 4, 1] : List ℕ).sum = 80 by decide, show ([2, 7, 8, 5, 5, 8, 5, 7, 0, 8, 8, 1, 5, 1, 1, 4, 4, 1] : List ℕ).prod = 0 by decide]
      have hds : Nat.digits 10 80 = [0, 8] := digits_cert 80 [0, 8] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      have hdp : Nat.digits 10 0 = [] := Nat.digits_zero 10
      rw [hds, hdp]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact False.elim (not_pow2 800 9 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft))
      · exact False.elim (not_pow2 80 6 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright))
    · have hdig : Nat.digits 10 (2 ^ 58) = [4, 4, 7, 1, 1, 7, 1, 5, 1, 6, 7, 3, 0, 3, 2, 8, 8, 2] := digits_cert (2 ^ 58) [4, 4, 7, 1, 1, 7, 1, 5, 1, 6, 7, 3, 0, 3, 2, 8, 8, 2] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]
      simp only [show ([4, 4, 7, 1, 1, 7, 1, 5, 1, 6, 7, 3, 0, 3, 2, 8, 8, 2] : List ℕ).sum = 70 by decide, show ([4, 4, 7, 1, 1, 7, 1, 5, 1, 6, 7, 3, 0, 3, 2, 8, 8, 2] : List ℕ).prod = 0 by decide]
      have hds : Nat.digits 10 70 = [0, 7] := digits_cert 70 [0, 7] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      have hdp : Nat.digits 10 0 = [] := Nat.digits_zero 10
      rw [hds, hdp]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact False.elim (not_pow2 700 9 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft))
      · exact False.elim (not_pow2 70 6 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright))
    · have hdig : Nat.digits 10 (2 ^ 59) = [8, 8, 4, 3, 2, 4, 3, 0, 3, 2, 5, 7, 0, 6, 4, 6, 7, 5] := digits_cert (2 ^ 59) [8, 8, 4, 3, 2, 4, 3, 0, 3, 2, 5, 7, 0, 6, 4, 6, 7, 5] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]
      simp only [show ([8, 8, 4, 3, 2, 4, 3, 0, 3, 2, 5, 7, 0, 6, 4, 6, 7, 5] : List ℕ).sum = 77 by decide, show ([8, 8, 4, 3, 2, 4, 3, 0, 3, 2, 5, 7, 0, 6, 4, 6, 7, 5] : List ℕ).prod = 0 by decide]
      have hds : Nat.digits 10 77 = [7, 7] := digits_cert 77 [7, 7] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      have hdp : Nat.digits 10 0 = [] := Nat.digits_zero 10
      rw [hds, hdp]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact False.elim (not_pow2 770 9 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft))
      · exact False.elim (not_pow2 77 6 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright))
    · have hdig : Nat.digits 10 (2 ^ 60) = [6, 7, 9, 6, 4, 8, 6, 0, 6, 4, 0, 5, 1, 2, 9, 2, 5, 1, 1] := digits_cert (2 ^ 60) [6, 7, 9, 6, 4, 8, 6, 0, 6, 4, 0, 5, 1, 2, 9, 2, 5, 1, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]
      simp only [show ([6, 7, 9, 6, 4, 8, 6, 0, 6, 4, 0, 5, 1, 2, 9, 2, 5, 1, 1] : List ℕ).sum = 82 by decide, show ([6, 7, 9, 6, 4, 8, 6, 0, 6, 4, 0, 5, 1, 2, 9, 2, 5, 1, 1] : List ℕ).prod = 0 by decide]
      have hds : Nat.digits 10 82 = [2, 8] := digits_cert 82 [2, 8] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      have hdp : Nat.digits 10 0 = [] := Nat.digits_zero 10
      rw [hds, hdp]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact False.elim (not_pow2 820 9 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft))
      · exact False.elim (not_pow2 82 6 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright))
    · have hdig : Nat.digits 10 (2 ^ 61) = [2, 5, 9, 3, 9, 6, 3, 1, 2, 9, 0, 0, 3, 4, 8, 5, 0, 3, 2] := digits_cert (2 ^ 61) [2, 5, 9, 3, 9, 6, 3, 1, 2, 9, 0, 0, 3, 4, 8, 5, 0, 3, 2] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]
      simp only [show ([2, 5, 9, 3, 9, 6, 3, 1, 2, 9, 0, 0, 3, 4, 8, 5, 0, 3, 2] : List ℕ).sum = 74 by decide, show ([2, 5, 9, 3, 9, 6, 3, 1, 2, 9, 0, 0, 3, 4, 8, 5, 0, 3, 2] : List ℕ).prod = 0 by decide]
      have hds : Nat.digits 10 74 = [4, 7] := digits_cert 74 [4, 7] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      have hdp : Nat.digits 10 0 = [] := Nat.digits_zero 10
      rw [hds, hdp]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact False.elim (not_pow2 740 9 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft))
      · exact False.elim (not_pow2 74 6 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright))
    · have hdig : Nat.digits 10 (2 ^ 62) = [4, 0, 9, 7, 8, 3, 7, 2, 4, 8, 1, 0, 6, 8, 6, 1, 1, 6, 4] := digits_cert (2 ^ 62) [4, 0, 9, 7, 8, 3, 7, 2, 4, 8, 1, 0, 6, 8, 6, 1, 1, 6, 4] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]
      simp only [show ([4, 0, 9, 7, 8, 3, 7, 2, 4, 8, 1, 0, 6, 8, 6, 1, 1, 6, 4] : List ℕ).sum = 85 by decide, show ([4, 0, 9, 7, 8, 3, 7, 2, 4, 8, 1, 0, 6, 8, 6, 1, 1, 6, 4] : List ℕ).prod = 0 by decide]
      have hds : Nat.digits 10 85 = [5, 8] := digits_cert 85 [5, 8] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      have hdp : Nat.digits 10 0 = [] := Nat.digits_zero 10
      rw [hds, hdp]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact False.elim (not_pow2 850 9 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft))
      · exact False.elim (not_pow2 85 6 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright))
    · have hdig : Nat.digits 10 (2 ^ 63) = [8, 0, 8, 5, 7, 7, 4, 5, 8, 6, 3, 0, 2, 7, 3, 3, 2, 2, 9] := digits_cert (2 ^ 63) [8, 0, 8, 5, 7, 7, 4, 5, 8, 6, 3, 0, 2, 7, 3, 3, 2, 2, 9] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]
      simp only [show ([8, 0, 8, 5, 7, 7, 4, 5, 8, 6, 3, 0, 2, 7, 3, 3, 2, 2, 9] : List ℕ).sum = 89 by decide, show ([8, 0, 8, 5, 7, 7, 4, 5, 8, 6, 3, 0, 2, 7, 3, 3, 2, 2, 9] : List ℕ).prod = 0 by decide]
      have hds : Nat.digits 10 89 = [9, 8] := digits_cert 89 [9, 8] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      have hdp : Nat.digits 10 0 = [] := Nat.digits_zero 10
      rw [hds, hdp]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact False.elim (not_pow2 890 9 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft))
      · exact False.elim (not_pow2 89 6 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright))
    · have hdig : Nat.digits 10 (2 ^ 64) = [6, 1, 6, 1, 5, 5, 9, 0, 7, 3, 7, 0, 4, 4, 7, 6, 4, 4, 8, 1] := digits_cert (2 ^ 64) [6, 1, 6, 1, 5, 5, 9, 0, 7, 3, 7, 0, 4, 4, 7, 6, 4, 4, 8, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]
      simp only [show ([6, 1, 6, 1, 5, 5, 9, 0, 7, 3, 7, 0, 4, 4, 7, 6, 4, 4, 8, 1] : List ℕ).sum = 88 by decide, show ([6, 1, 6, 1, 5, 5, 9, 0, 7, 3, 7, 0, 4, 4, 7, 6, 4, 4, 8, 1] : List ℕ).prod = 0 by decide]
      have hds : Nat.digits 10 88 = [8, 8] := digits_cert 88 [8, 8] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      have hdp : Nat.digits 10 0 = [] := Nat.digits_zero 10
      rw [hds, hdp]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact False.elim (not_pow2 880 9 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft))
      · exact False.elim (not_pow2 88 6 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright))
    · have hdig : Nat.digits 10 (2 ^ 65) = [2, 3, 2, 3, 0, 1, 9, 1, 4, 7, 4, 1, 8, 8, 4, 3, 9, 8, 6, 3] := digits_cert (2 ^ 65) [2, 3, 2, 3, 0, 1, 9, 1, 4, 7, 4, 1, 8, 8, 4, 3, 9, 8, 6, 3] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]
      simp only [show ([2, 3, 2, 3, 0, 1, 9, 1, 4, 7, 4, 1, 8, 8, 4, 3, 9, 8, 6, 3] : List ℕ).sum = 86 by decide, show ([2, 3, 2, 3, 0, 1, 9, 1, 4, 7, 4, 1, 8, 8, 4, 3, 9, 8, 6, 3] : List ℕ).prod = 0 by decide]
      have hds : Nat.digits 10 86 = [6, 8] := digits_cert 86 [6, 8] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      have hdp : Nat.digits 10 0 = [] := Nat.digits_zero 10
      rw [hds, hdp]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact False.elim (not_pow2 860 9 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft))
      · exact False.elim (not_pow2 86 6 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright))
    · have hdig : Nat.digits 10 (2 ^ 66) = [4, 6, 4, 6, 0, 2, 8, 3, 8, 4, 9, 2, 6, 7, 9, 6, 8, 7, 3, 7] := digits_cert (2 ^ 66) [4, 6, 4, 6, 0, 2, 8, 3, 8, 4, 9, 2, 6, 7, 9, 6, 8, 7, 3, 7] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]
      simp only [show ([4, 6, 4, 6, 0, 2, 8, 3, 8, 4, 9, 2, 6, 7, 9, 6, 8, 7, 3, 7] : List ℕ).sum = 109 by decide, show ([4, 6, 4, 6, 0, 2, 8, 3, 8, 4, 9, 2, 6, 7, 9, 6, 8, 7, 3, 7] : List ℕ).prod = 0 by decide]
      have hds : Nat.digits 10 109 = [9, 0, 1] := digits_cert 109 [9, 0, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      have hdp : Nat.digits 10 0 = [] := Nat.digits_zero 10
      rw [hds, hdp]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact False.elim (not_pow2 1090 10 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft))
      · exact False.elim (not_pow2 109 6 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright))
    · have hdig : Nat.digits 10 (2 ^ 67) = [8, 2, 9, 2, 1, 4, 6, 7, 6, 9, 8, 5, 2, 5, 9, 3, 7, 5, 7, 4, 1] := digits_cert (2 ^ 67) [8, 2, 9, 2, 1, 4, 6, 7, 6, 9, 8, 5, 2, 5, 9, 3, 7, 5, 7, 4, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]
      simp only [show ([8, 2, 9, 2, 1, 4, 6, 7, 6, 9, 8, 5, 2, 5, 9, 3, 7, 5, 7, 4, 1] : List ℕ).sum = 110 by decide, show ([8, 2, 9, 2, 1, 4, 6, 7, 6, 9, 8, 5, 2, 5, 9, 3, 7, 5, 7, 4, 1] : List ℕ).prod = 27653197824000 by decide]
      have hds : Nat.digits 10 110 = [0, 1, 1] := digits_cert 110 [0, 1, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      have hdp : Nat.digits 10 27653197824000 = [0, 0, 0, 4, 2, 8, 7, 9, 1, 3, 5, 6, 7, 2] := digits_cert 27653197824000 [0, 0, 0, 4, 2, 8, 7, 9, 1, 3, 5, 6, 7, 2] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hds, hdp]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact False.elim (not_pow2 11027653197824000 53 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft))
      · exact False.elim (not_pow2 27653197824000110 54 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright))
    · have hdig : Nat.digits 10 (2 ^ 68) = [6, 5, 8, 5, 2, 8, 2, 5, 3, 9, 7, 1, 5, 0, 9, 7, 4, 1, 5, 9, 2] := digits_cert (2 ^ 68) [6, 5, 8, 5, 2, 8, 2, 5, 3, 9, 7, 1, 5, 0, 9, 7, 4, 1, 5, 9, 2] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]
      simp only [show ([6, 5, 8, 5, 2, 8, 2, 5, 3, 9, 7, 1, 5, 0, 9, 7, 4, 1, 5, 9, 2] : List ℕ).sum = 103 by decide, show ([6, 5, 8, 5, 2, 8, 2, 5, 3, 9, 7, 1, 5, 0, 9, 7, 4, 1, 5, 9, 2] : List ℕ).prod = 0 by decide]
      have hds : Nat.digits 10 103 = [3, 0, 1] := digits_cert 103 [3, 0, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      have hdp : Nat.digits 10 0 = [] := Nat.digits_zero 10
      rw [hds, hdp]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact False.elim (not_pow2 1030 10 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft))
      · exact False.elim (not_pow2 103 6 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright))
    · have hdig : Nat.digits 10 (2 ^ 69) = [2, 1, 7, 1, 5, 6, 5, 0, 7, 8, 5, 3, 0, 1, 8, 5, 9, 2, 0, 9, 5] := digits_cert (2 ^ 69) [2, 1, 7, 1, 5, 6, 5, 0, 7, 8, 5, 3, 0, 1, 8, 5, 9, 2, 0, 9, 5] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]
      simp only [show ([2, 1, 7, 1, 5, 6, 5, 0, 7, 8, 5, 3, 0, 1, 8, 5, 9, 2, 0, 9, 5] : List ℕ).sum = 89 by decide, show ([2, 1, 7, 1, 5, 6, 5, 0, 7, 8, 5, 3, 0, 1, 8, 5, 9, 2, 0, 9, 5] : List ℕ).prod = 0 by decide]
      have hds : Nat.digits 10 89 = [9, 8] := digits_cert 89 [9, 8] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      have hdp : Nat.digits 10 0 = [] := Nat.digits_zero 10
      rw [hds, hdp]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact False.elim (not_pow2 890 9 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft))
      · exact False.elim (not_pow2 89 6 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright))
    · have hdig : Nat.digits 10 (2 ^ 70) = [4, 2, 4, 3, 0, 3, 1, 1, 4, 7, 1, 7, 0, 2, 6, 1, 9, 5, 0, 8, 1, 1] := digits_cert (2 ^ 70) [4, 2, 4, 3, 0, 3, 1, 1, 4, 7, 1, 7, 0, 2, 6, 1, 9, 5, 0, 8, 1, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]
      simp only [show ([4, 2, 4, 3, 0, 3, 1, 1, 4, 7, 1, 7, 0, 2, 6, 1, 9, 5, 0, 8, 1, 1] : List ℕ).sum = 70 by decide, show ([4, 2, 4, 3, 0, 3, 1, 1, 4, 7, 1, 7, 0, 2, 6, 1, 9, 5, 0, 8, 1, 1] : List ℕ).prod = 0 by decide]
      have hds : Nat.digits 10 70 = [0, 7] := digits_cert 70 [0, 7] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      have hdp : Nat.digits 10 0 = [] := Nat.digits_zero 10
      rw [hds, hdp]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact False.elim (not_pow2 700 9 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft))
      · exact False.elim (not_pow2 70 6 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright))
    · have hdig : Nat.digits 10 (2 ^ 71) = [8, 4, 8, 6, 0, 6, 2, 2, 8, 4, 3, 4, 1, 4, 2, 3, 8, 1, 1, 6, 3, 2] := digits_cert (2 ^ 71) [8, 4, 8, 6, 0, 6, 2, 2, 8, 4, 3, 4, 1, 4, 2, 3, 8, 1, 1, 6, 3, 2] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]
      simp only [show ([8, 4, 8, 6, 0, 6, 2, 2, 8, 4, 3, 4, 1, 4, 2, 3, 8, 1, 1, 6, 3, 2] : List ℕ).sum = 86 by decide, show ([8, 4, 8, 6, 0, 6, 2, 2, 8, 4, 3, 4, 1, 4, 2, 3, 8, 1, 1, 6, 3, 2] : List ℕ).prod = 0 by decide]
      have hds : Nat.digits 10 86 = [6, 8] := digits_cert 86 [6, 8] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      have hdp : Nat.digits 10 0 = [] := Nat.digits_zero 10
      rw [hds, hdp]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact False.elim (not_pow2 860 9 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft))
      · exact False.elim (not_pow2 86 6 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright))
    · have hdig : Nat.digits 10 (2 ^ 72) = [6, 9, 6, 3, 1, 2, 5, 4, 6, 9, 6, 8, 2, 8, 4, 6, 6, 3, 2, 2, 7, 4] := digits_cert (2 ^ 72) [6, 9, 6, 3, 1, 2, 5, 4, 6, 9, 6, 8, 2, 8, 4, 6, 6, 3, 2, 2, 7, 4] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]
      simp only [show ([6, 9, 6, 3, 1, 2, 5, 4, 6, 9, 6, 8, 2, 8, 4, 6, 6, 3, 2, 2, 7, 4] : List ℕ).sum = 109 by decide, show ([6, 9, 6, 3, 1, 2, 5, 4, 6, 9, 6, 8, 2, 8, 4, 6, 6, 3, 2, 2, 7, 4] : List ℕ).prod = 78015878922240 by decide]
      have hds : Nat.digits 10 109 = [9, 0, 1] := digits_cert 109 [9, 0, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      have hdp : Nat.digits 10 78015878922240 = [0, 4, 2, 2, 2, 9, 8, 7, 8, 5, 1, 0, 8, 7] := digits_cert 78015878922240 [0, 4, 2, 2, 2, 9, 8, 7, 8, 5, 1, 0, 8, 7] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hds, hdp]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact False.elim (not_pow2 10978015878922240 53 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft))
      · exact False.elim (not_pow2 78015878922240109 56 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright))
    · have hdig : Nat.digits 10 (2 ^ 73) = [2, 9, 3, 7, 2, 4, 0, 9, 2, 9, 3, 7, 5, 6, 9, 2, 3, 7, 4, 4, 4, 9] := digits_cert (2 ^ 73) [2, 9, 3, 7, 2, 4, 0, 9, 2, 9, 3, 7, 5, 6, 9, 2, 3, 7, 4, 4, 4, 9] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]
      simp only [show ([2, 9, 3, 7, 2, 4, 0, 9, 2, 9, 3, 7, 5, 6, 9, 2, 3, 7, 4, 4, 4, 9] : List ℕ).sum = 110 by decide, show ([2, 9, 3, 7, 2, 4, 0, 9, 2, 9, 3, 7, 5, 6, 9, 2, 3, 7, 4, 4, 4, 9] : List ℕ).prod = 0 by decide]
      have hds : Nat.digits 10 110 = [0, 1, 1] := digits_cert 110 [0, 1, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      have hdp : Nat.digits 10 0 = [] := Nat.digits_zero 10
      rw [hds, hdp]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact False.elim (not_pow2 1100 10 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft))
      · exact False.elim (not_pow2 110 6 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright))
    · have hdig : Nat.digits 10 (2 ^ 74) = [4, 8, 7, 4, 5, 8, 0, 8, 5, 8, 7, 4, 1, 3, 9, 5, 6, 4, 9, 8, 8, 8, 1] := digits_cert (2 ^ 74) [4, 8, 7, 4, 5, 8, 0, 8, 5, 8, 7, 4, 1, 3, 9, 5, 6, 4, 9, 8, 8, 8, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]
      simp only [show ([4, 8, 7, 4, 5, 8, 0, 8, 5, 8, 7, 4, 1, 3, 9, 5, 6, 4, 9, 8, 8, 8, 1] : List ℕ).sum = 130 by decide, show ([4, 8, 7, 4, 5, 8, 0, 8, 5, 8, 7, 4, 1, 3, 9, 5, 6, 4, 9, 8, 8, 8, 1] : List ℕ).prod = 0 by decide]
      have hds : Nat.digits 10 130 = [0, 3, 1] := digits_cert 130 [0, 3, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      have hdp : Nat.digits 10 0 = [] := Nat.digits_zero 10
      rw [hds, hdp]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact False.elim (not_pow2 1300 10 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft))
      · exact False.elim (not_pow2 130 7 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright))
    · have hdig : Nat.digits 10 (2 ^ 75) = [8, 6, 5, 9, 0, 7, 1, 6, 1, 7, 5, 9, 2, 6, 8, 1, 3, 9, 8, 7, 7, 7, 3] := digits_cert (2 ^ 75) [8, 6, 5, 9, 0, 7, 1, 6, 1, 7, 5, 9, 2, 6, 8, 1, 3, 9, 8, 7, 7, 7, 3] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]
      simp only [show ([8, 6, 5, 9, 0, 7, 1, 6, 1, 7, 5, 9, 2, 6, 8, 1, 3, 9, 8, 7, 7, 7, 3] : List ℕ).sum = 125 by decide, show ([8, 6, 5, 9, 0, 7, 1, 6, 1, 7, 5, 9, 2, 6, 8, 1, 3, 9, 8, 7, 7, 7, 3] : List ℕ).prod = 0 by decide]
      have hds : Nat.digits 10 125 = [5, 2, 1] := digits_cert 125 [5, 2, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      have hdp : Nat.digits 10 0 = [] := Nat.digits_zero 10
      rw [hds, hdp]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact False.elim (not_pow2 1250 10 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft))
      · exact False.elim (not_pow2 125 6 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright))
    · have hdig : Nat.digits 10 (2 ^ 76) = [6, 3, 1, 9, 1, 4, 3, 2, 3, 4, 1, 9, 5, 2, 7, 3, 6, 8, 7, 5, 5, 5, 7] := digits_cert (2 ^ 76) [6, 3, 1, 9, 1, 4, 3, 2, 3, 4, 1, 9, 5, 2, 7, 3, 6, 8, 7, 5, 5, 5, 7] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]
      simp only [show ([6, 3, 1, 9, 1, 4, 3, 2, 3, 4, 1, 9, 5, 2, 7, 3, 6, 8, 7, 5, 5, 5, 7] : List ℕ).sum = 106 by decide, show ([6, 3, 1, 9, 1, 4, 3, 2, 3, 4, 1, 9, 5, 2, 7, 3, 6, 8, 7, 5, 5, 5, 7] : List ℕ).prod = 25924872960000 by decide]
      have hds : Nat.digits 10 106 = [6, 0, 1] := digits_cert 106 [6, 0, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      have hdp : Nat.digits 10 25924872960000 = [0, 0, 0, 0, 6, 9, 2, 7, 8, 4, 2, 9, 5, 2] := digits_cert 25924872960000 [0, 0, 0, 0, 6, 9, 2, 7, 8, 4, 2, 9, 5, 2] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hds, hdp]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact False.elim (not_pow2 10625924872960000 53 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft))
      · exact False.elim (not_pow2 25924872960000106 54 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright))
    · have hdig : Nat.digits 10 (2 ^ 77) = [2, 7, 2, 8, 3, 8, 6, 4, 6, 8, 2, 8, 1, 5, 4, 7, 2, 7, 5, 1, 1, 1, 5, 1] := digits_cert (2 ^ 77) [2, 7, 2, 8, 3, 8, 6, 4, 6, 8, 2, 8, 1, 5, 4, 7, 2, 7, 5, 1, 1, 1, 5, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]
      simp only [show ([2, 7, 2, 8, 3, 8, 6, 4, 6, 8, 2, 8, 1, 5, 4, 7, 2, 7, 5, 1, 1, 1, 5, 1] : List ℕ).sum = 104 by decide, show ([2, 7, 2, 8, 3, 8, 6, 4, 6, 8, 2, 8, 1, 5, 4, 7, 2, 7, 5, 1, 1, 1, 5, 1] : List ℕ).prod = 4855431168000 by decide]
      have hds : Nat.digits 10 104 = [4, 0, 1] := digits_cert 104 [4, 0, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      have hdp : Nat.digits 10 4855431168000 = [0, 0, 0, 8, 6, 1, 1, 3, 4, 5, 5, 8, 4] := digits_cert 4855431168000 [0, 0, 0, 8, 6, 1, 1, 3, 4, 5, 5, 8, 4] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hds, hdp]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact False.elim (not_pow2 1044855431168000 49 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft))
      · exact False.elim (not_pow2 4855431168000104 52 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright))
    · have hdig : Nat.digits 10 (2 ^ 78) = [4, 4, 5, 6, 7, 6, 3, 9, 2, 7, 5, 6, 3, 0, 9, 4, 5, 4, 1, 3, 2, 2, 0, 3] := digits_cert (2 ^ 78) [4, 4, 5, 6, 7, 6, 3, 9, 2, 7, 5, 6, 3, 0, 9, 4, 5, 4, 1, 3, 2, 2, 0, 3] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]
      simp only [show ([4, 4, 5, 6, 7, 6, 3, 9, 2, 7, 5, 6, 3, 0, 9, 4, 5, 4, 1, 3, 2, 2, 0, 3] : List ℕ).sum = 100 by decide, show ([4, 4, 5, 6, 7, 6, 3, 9, 2, 7, 5, 6, 3, 0, 9, 4, 5, 4, 1, 3, 2, 2, 0, 3] : List ℕ).prod = 0 by decide]
      have hds : Nat.digits 10 100 = [0, 0, 1] := digits_cert 100 [0, 0, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      have hdp : Nat.digits 10 0 = [] := Nat.digits_zero 10
      rw [hds, hdp]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact False.elim (not_pow2 1000 9 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft))
      · exact False.elim (not_pow2 100 6 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright))
    · have hdig : Nat.digits 10 (2 ^ 79) = [8, 8, 0, 3, 5, 3, 7, 8, 5, 4, 1, 3, 7, 0, 8, 9, 0, 9, 2, 6, 4, 4, 0, 6] := digits_cert (2 ^ 79) [8, 8, 0, 3, 5, 3, 7, 8, 5, 4, 1, 3, 7, 0, 8, 9, 0, 9, 2, 6, 4, 4, 0, 6] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]
      simp only [show ([8, 8, 0, 3, 5, 3, 7, 8, 5, 4, 1, 3, 7, 0, 8, 9, 0, 9, 2, 6, 4, 4, 0, 6] : List ℕ).sum = 110 by decide, show ([8, 8, 0, 3, 5, 3, 7, 8, 5, 4, 1, 3, 7, 0, 8, 9, 0, 9, 2, 6, 4, 4, 0, 6] : List ℕ).prod = 0 by decide]
      have hds : Nat.digits 10 110 = [0, 1, 1] := digits_cert 110 [0, 1, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      have hdp : Nat.digits 10 0 = [] := Nat.digits_zero 10
      rw [hds, hdp]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact False.elim (not_pow2 1100 10 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft))
      · exact False.elim (not_pow2 110 6 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright))
    · have hdig : Nat.digits 10 (2 ^ 80) = [6, 7, 1, 6, 0, 7, 4, 7, 1, 9, 2, 6, 4, 1, 6, 9, 1, 8, 5, 2, 9, 8, 0, 2, 1] := digits_cert (2 ^ 80) [6, 7, 1, 6, 0, 7, 4, 7, 1, 9, 2, 6, 4, 1, 6, 9, 1, 8, 5, 2, 9, 8, 0, 2, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]
      simp only [show ([6, 7, 1, 6, 0, 7, 4, 7, 1, 9, 2, 6, 4, 1, 6, 9, 1, 8, 5, 2, 9, 8, 0, 2, 1] : List ℕ).sum = 112 by decide, show ([6, 7, 1, 6, 0, 7, 4, 7, 1, 9, 2, 6, 4, 1, 6, 9, 1, 8, 5, 2, 9, 8, 0, 2, 1] : List ℕ).prod = 0 by decide]
      have hds : Nat.digits 10 112 = [2, 1, 1] := digits_cert 112 [2, 1, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      have hdp : Nat.digits 10 0 = [] := Nat.digits_zero 10
      rw [hds, hdp]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact False.elim (not_pow2 1120 10 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft))
      · exact False.elim (not_pow2 112 6 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright))
    · have hdig : Nat.digits 10 (2 ^ 81) = [2, 5, 3, 2, 1, 4, 9, 4, 3, 8, 5, 2, 9, 2, 2, 9, 3, 6, 1, 5, 8, 7, 1, 4, 2] := digits_cert (2 ^ 81) [2, 5, 3, 2, 1, 4, 9, 4, 3, 8, 5, 2, 9, 2, 2, 9, 3, 6, 1, 5, 8, 7, 1, 4, 2] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]
      simp only [show ([2, 5, 3, 2, 1, 4, 9, 4, 3, 8, 5, 2, 9, 2, 2, 9, 3, 6, 1, 5, 8, 7, 1, 4, 2] : List ℕ).sum = 107 by decide, show ([2, 5, 3, 2, 1, 4, 9, 4, 3, 8, 5, 2, 9, 2, 2, 9, 3, 6, 1, 5, 8, 7, 1, 4, 2] : List ℕ).prod = 27088846848000 by decide]
      have hds : Nat.digits 10 107 = [7, 0, 1] := digits_cert 107 [7, 0, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      have hdp : Nat.digits 10 27088846848000 = [0, 0, 0, 8, 4, 8, 6, 4, 8, 8, 8, 0, 7, 2] := digits_cert 27088846848000 [0, 0, 0, 8, 4, 8, 6, 4, 8, 8, 8, 0, 7, 2] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hds, hdp]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact False.elim (not_pow2 10727088846848000 53 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft))
      · exact False.elim (not_pow2 27088846848000107 54 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright))
    · have hdig : Nat.digits 10 (2 ^ 82) = [4, 0, 7, 4, 2, 8, 8, 9, 6, 6, 1, 5, 8, 5, 4, 8, 7, 2, 3, 0, 7, 5, 3, 8, 4] := digits_cert (2 ^ 82) [4, 0, 7, 4, 2, 8, 8, 9, 6, 6, 1, 5, 8, 5, 4, 8, 7, 2, 3, 0, 7, 5, 3, 8, 4] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]
      simp only [show ([4, 0, 7, 4, 2, 8, 8, 9, 6, 6, 1, 5, 8, 5, 4, 8, 7, 2, 3, 0, 7, 5, 3, 8, 4] : List ℕ).sum = 124 by decide, show ([4, 0, 7, 4, 2, 8, 8, 9, 6, 6, 1, 5, 8, 5, 4, 8, 7, 2, 3, 0, 7, 5, 3, 8, 4] : List ℕ).prod = 0 by decide]
      have hds : Nat.digits 10 124 = [4, 2, 1] := digits_cert 124 [4, 2, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      have hdp : Nat.digits 10 0 = [] := Nat.digits_zero 10
      rw [hds, hdp]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact False.elim (not_pow2 1240 10 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft))
      · exact False.elim (not_pow2 124 6 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright))
    · have hdig : Nat.digits 10 (2 ^ 83) = [8, 0, 4, 9, 4, 6, 7, 9, 3, 3, 3, 0, 7, 1, 9, 6, 5, 5, 6, 0, 4, 1, 7, 6, 9] := digits_cert (2 ^ 83) [8, 0, 4, 9, 4, 6, 7, 9, 3, 3, 3, 0, 7, 1, 9, 6, 5, 5, 6, 0, 4, 1, 7, 6, 9] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]
      simp only [show ([8, 0, 4, 9, 4, 6, 7, 9, 3, 3, 3, 0, 7, 1, 9, 6, 5, 5, 6, 0, 4, 1, 7, 6, 9] : List ℕ).sum = 122 by decide, show ([8, 0, 4, 9, 4, 6, 7, 9, 3, 3, 3, 0, 7, 1, 9, 6, 5, 5, 6, 0, 4, 1, 7, 6, 9] : List ℕ).prod = 0 by decide]
      have hds : Nat.digits 10 122 = [2, 2, 1] := digits_cert 122 [2, 2, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      have hdp : Nat.digits 10 0 = [] := Nat.digits_zero 10
      rw [hds, hdp]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact False.elim (not_pow2 1220 10 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft))
      · exact False.elim (not_pow2 122 6 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright))
    · have hdig : Nat.digits 10 (2 ^ 84) = [6, 1, 8, 8, 9, 2, 5, 9, 7, 6, 6, 0, 4, 3, 8, 3, 1, 1, 3, 1, 8, 2, 4, 3, 9, 1] := digits_cert (2 ^ 84) [6, 1, 8, 8, 9, 2, 5, 9, 7, 6, 6, 0, 4, 3, 8, 3, 1, 1, 3, 1, 8, 2, 4, 3, 9, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]
      simp only [show ([6, 1, 8, 8, 9, 2, 5, 9, 7, 6, 6, 0, 4, 3, 8, 3, 1, 1, 3, 1, 8, 2, 4, 3, 9, 1] : List ℕ).sum = 118 by decide, show ([6, 1, 8, 8, 9, 2, 5, 9, 7, 6, 6, 0, 4, 3, 8, 3, 1, 1, 3, 1, 8, 2, 4, 3, 9, 1] : List ℕ).prod = 0 by decide]
      have hds : Nat.digits 10 118 = [8, 1, 1] := digits_cert 118 [8, 1, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      have hdp : Nat.digits 10 0 = [] := Nat.digits_zero 10
      rw [hds, hdp]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact False.elim (not_pow2 1180 10 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft))
      · exact False.elim (not_pow2 118 6 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright))
    · have hdig : Nat.digits 10 (2 ^ 85) = [2, 3, 6, 7, 9, 5, 0, 9, 5, 3, 3, 1, 8, 6, 6, 7, 2, 2, 6, 2, 6, 5, 8, 6, 8, 3] := digits_cert (2 ^ 85) [2, 3, 6, 7, 9, 5, 0, 9, 5, 3, 3, 1, 8, 6, 6, 7, 2, 2, 6, 2, 6, 5, 8, 6, 8, 3] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]
      simp only [show ([2, 3, 6, 7, 9, 5, 0, 9, 5, 3, 3, 1, 8, 6, 6, 7, 2, 2, 6, 2, 6, 5, 8, 6, 8, 3] : List ℕ).sum = 128 by decide, show ([2, 3, 6, 7, 9, 5, 0, 9, 5, 3, 3, 1, 8, 6, 6, 7, 2, 2, 6, 2, 6, 5, 8, 6, 8, 3] : List ℕ).prod = 0 by decide]
      have hds : Nat.digits 10 128 = [8, 2, 1] := digits_cert 128 [8, 2, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      have hdp : Nat.digits 10 0 = [] := Nat.digits_zero 10
      rw [hds, hdp]
      exact ⟨fun _ => by decide, fun _ => ⟨7, Or.inr (by norm_num)⟩⟩
    · have hdig : Nat.digits 10 (2 ^ 86) = [4, 6, 2, 5, 9, 1, 1, 8, 1, 7, 6, 2, 6, 3, 3, 5, 5, 4, 2, 5, 2, 1, 7, 3, 7, 7] := digits_cert (2 ^ 86) [4, 6, 2, 5, 9, 1, 1, 8, 1, 7, 6, 2, 6, 3, 3, 5, 5, 4, 2, 5, 2, 1, 7, 3, 7, 7] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]
      simp only [show ([4, 6, 2, 5, 9, 1, 1, 8, 1, 7, 6, 2, 6, 3, 3, 5, 5, 4, 2, 5, 2, 1, 7, 3, 7, 7] : List ℕ).sum = 112 by decide, show ([4, 6, 2, 5, 9, 1, 1, 8, 1, 7, 6, 2, 6, 3, 3, 5, 5, 4, 2, 5, 2, 1, 7, 3, 7, 7] : List ℕ).prod = 161310320640000 by decide]
      have hds : Nat.digits 10 112 = [2, 1, 1] := digits_cert 112 [2, 1, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      have hdp : Nat.digits 10 161310320640000 = [0, 0, 0, 0, 4, 6, 0, 2, 3, 0, 1, 3, 1, 6, 1] := digits_cert 161310320640000 [0, 0, 0, 0, 4, 6, 0, 2, 3, 0, 1, 3, 1, 6, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hds, hdp]
      simp only [List.length_cons, List.length_nil]
      refine ⟨?_, fun h => by omega⟩
      rintro ⟨m, hleft | hright⟩
      · exact False.elim (not_pow2 112161310320640000 56 m (by norm_num) (by norm_num) (by norm_num at hleft; exact hleft))
      · exact False.elim (not_pow2 161310320640000112 57 m (by norm_num) (by norm_num) (by norm_num at hright; exact hright))
  · intro k hk
    interval_cases k
    · have hdig : Nat.digits 10 (2 ^ 0) = [1] := digits_cert (2 ^ 0) [1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]; simp only [show ([1] : List ℕ).sum = 1 by decide]
      exact ⟨fun _ => by decide, fun _ => ⟨0, by norm_num⟩⟩
    · have hdig : Nat.digits 10 (2 ^ 1) = [2] := digits_cert (2 ^ 1) [2] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]; simp only [show ([2] : List ℕ).sum = 2 by decide]
      exact ⟨fun _ => by decide, fun _ => ⟨1, by norm_num⟩⟩
    · have hdig : Nat.digits 10 (2 ^ 2) = [4] := digits_cert (2 ^ 2) [4] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]; simp only [show ([4] : List ℕ).sum = 4 by decide]
      exact ⟨fun _ => by decide, fun _ => ⟨2, by norm_num⟩⟩
    · have hdig : Nat.digits 10 (2 ^ 3) = [8] := digits_cert (2 ^ 3) [8] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]; simp only [show ([8] : List ℕ).sum = 8 by decide]
      exact ⟨fun _ => by decide, fun _ => ⟨3, by norm_num⟩⟩
    · have hdig : Nat.digits 10 (2 ^ 4) = [6, 1] := digits_cert (2 ^ 4) [6, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]; simp only [show ([6, 1] : List ℕ).sum = 7 by decide]
      exact ⟨fun ⟨m, hm⟩ => False.elim (not_pow2 7 2 m (by norm_num) (by norm_num) hm), fun h => by omega⟩
    · have hdig : Nat.digits 10 (2 ^ 5) = [2, 3] := digits_cert (2 ^ 5) [2, 3] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]; simp only [show ([2, 3] : List ℕ).sum = 5 by decide]
      exact ⟨fun ⟨m, hm⟩ => False.elim (not_pow2 5 2 m (by norm_num) (by norm_num) hm), fun h => by omega⟩
    · have hdig : Nat.digits 10 (2 ^ 6) = [4, 6] := digits_cert (2 ^ 6) [4, 6] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]; simp only [show ([4, 6] : List ℕ).sum = 10 by decide]
      exact ⟨fun ⟨m, hm⟩ => False.elim (not_pow2 10 3 m (by norm_num) (by norm_num) hm), fun h => by omega⟩
    · have hdig : Nat.digits 10 (2 ^ 7) = [8, 2, 1] := digits_cert (2 ^ 7) [8, 2, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]; simp only [show ([8, 2, 1] : List ℕ).sum = 11 by decide]
      exact ⟨fun ⟨m, hm⟩ => False.elim (not_pow2 11 3 m (by norm_num) (by norm_num) hm), fun h => by omega⟩
    · have hdig : Nat.digits 10 (2 ^ 8) = [6, 5, 2] := digits_cert (2 ^ 8) [6, 5, 2] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]; simp only [show ([6, 5, 2] : List ℕ).sum = 13 by decide]
      exact ⟨fun ⟨m, hm⟩ => False.elim (not_pow2 13 3 m (by norm_num) (by norm_num) hm), fun h => by omega⟩
    · have hdig : Nat.digits 10 (2 ^ 9) = [2, 1, 5] := digits_cert (2 ^ 9) [2, 1, 5] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]; simp only [show ([2, 1, 5] : List ℕ).sum = 8 by decide]
      exact ⟨fun _ => by decide, fun _ => ⟨3, by norm_num⟩⟩
    · have hdig : Nat.digits 10 (2 ^ 10) = [4, 2, 0, 1] := digits_cert (2 ^ 10) [4, 2, 0, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]; simp only [show ([4, 2, 0, 1] : List ℕ).sum = 7 by decide]
      exact ⟨fun ⟨m, hm⟩ => False.elim (not_pow2 7 2 m (by norm_num) (by norm_num) hm), fun h => by omega⟩
    · have hdig : Nat.digits 10 (2 ^ 11) = [8, 4, 0, 2] := digits_cert (2 ^ 11) [8, 4, 0, 2] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]; simp only [show ([8, 4, 0, 2] : List ℕ).sum = 14 by decide]
      exact ⟨fun ⟨m, hm⟩ => False.elim (not_pow2 14 3 m (by norm_num) (by norm_num) hm), fun h => by omega⟩
    · have hdig : Nat.digits 10 (2 ^ 12) = [6, 9, 0, 4] := digits_cert (2 ^ 12) [6, 9, 0, 4] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]; simp only [show ([6, 9, 0, 4] : List ℕ).sum = 19 by decide]
      exact ⟨fun ⟨m, hm⟩ => False.elim (not_pow2 19 4 m (by norm_num) (by norm_num) hm), fun h => by omega⟩
    · have hdig : Nat.digits 10 (2 ^ 13) = [2, 9, 1, 8] := digits_cert (2 ^ 13) [2, 9, 1, 8] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]; simp only [show ([2, 9, 1, 8] : List ℕ).sum = 20 by decide]
      exact ⟨fun ⟨m, hm⟩ => False.elim (not_pow2 20 4 m (by norm_num) (by norm_num) hm), fun h => by omega⟩
    · have hdig : Nat.digits 10 (2 ^ 14) = [4, 8, 3, 6, 1] := digits_cert (2 ^ 14) [4, 8, 3, 6, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]; simp only [show ([4, 8, 3, 6, 1] : List ℕ).sum = 22 by decide]
      exact ⟨fun ⟨m, hm⟩ => False.elim (not_pow2 22 4 m (by norm_num) (by norm_num) hm), fun h => by omega⟩
    · have hdig : Nat.digits 10 (2 ^ 15) = [8, 6, 7, 2, 3] := digits_cert (2 ^ 15) [8, 6, 7, 2, 3] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]; simp only [show ([8, 6, 7, 2, 3] : List ℕ).sum = 26 by decide]
      exact ⟨fun ⟨m, hm⟩ => False.elim (not_pow2 26 4 m (by norm_num) (by norm_num) hm), fun h => by omega⟩
    · have hdig : Nat.digits 10 (2 ^ 16) = [6, 3, 5, 5, 6] := digits_cert (2 ^ 16) [6, 3, 5, 5, 6] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]; simp only [show ([6, 3, 5, 5, 6] : List ℕ).sum = 25 by decide]
      exact ⟨fun ⟨m, hm⟩ => False.elim (not_pow2 25 4 m (by norm_num) (by norm_num) hm), fun h => by omega⟩
    · have hdig : Nat.digits 10 (2 ^ 17) = [2, 7, 0, 1, 3, 1] := digits_cert (2 ^ 17) [2, 7, 0, 1, 3, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]; simp only [show ([2, 7, 0, 1, 3, 1] : List ℕ).sum = 14 by decide]
      exact ⟨fun ⟨m, hm⟩ => False.elim (not_pow2 14 3 m (by norm_num) (by norm_num) hm), fun h => by omega⟩
    · have hdig : Nat.digits 10 (2 ^ 18) = [4, 4, 1, 2, 6, 2] := digits_cert (2 ^ 18) [4, 4, 1, 2, 6, 2] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]; simp only [show ([4, 4, 1, 2, 6, 2] : List ℕ).sum = 19 by decide]
      exact ⟨fun ⟨m, hm⟩ => False.elim (not_pow2 19 4 m (by norm_num) (by norm_num) hm), fun h => by omega⟩
    · have hdig : Nat.digits 10 (2 ^ 19) = [8, 8, 2, 4, 2, 5] := digits_cert (2 ^ 19) [8, 8, 2, 4, 2, 5] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]; simp only [show ([8, 8, 2, 4, 2, 5] : List ℕ).sum = 29 by decide]
      exact ⟨fun ⟨m, hm⟩ => False.elim (not_pow2 29 4 m (by norm_num) (by norm_num) hm), fun h => by omega⟩
    · have hdig : Nat.digits 10 (2 ^ 20) = [6, 7, 5, 8, 4, 0, 1] := digits_cert (2 ^ 20) [6, 7, 5, 8, 4, 0, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]; simp only [show ([6, 7, 5, 8, 4, 0, 1] : List ℕ).sum = 31 by decide]
      exact ⟨fun ⟨m, hm⟩ => False.elim (not_pow2 31 4 m (by norm_num) (by norm_num) hm), fun h => by omega⟩
    · have hdig : Nat.digits 10 (2 ^ 21) = [2, 5, 1, 7, 9, 0, 2] := digits_cert (2 ^ 21) [2, 5, 1, 7, 9, 0, 2] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]; simp only [show ([2, 5, 1, 7, 9, 0, 2] : List ℕ).sum = 26 by decide]
      exact ⟨fun ⟨m, hm⟩ => False.elim (not_pow2 26 4 m (by norm_num) (by norm_num) hm), fun h => by omega⟩
    · have hdig : Nat.digits 10 (2 ^ 22) = [4, 0, 3, 4, 9, 1, 4] := digits_cert (2 ^ 22) [4, 0, 3, 4, 9, 1, 4] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]; simp only [show ([4, 0, 3, 4, 9, 1, 4] : List ℕ).sum = 25 by decide]
      exact ⟨fun ⟨m, hm⟩ => False.elim (not_pow2 25 4 m (by norm_num) (by norm_num) hm), fun h => by omega⟩
    · have hdig : Nat.digits 10 (2 ^ 23) = [8, 0, 6, 8, 8, 3, 8] := digits_cert (2 ^ 23) [8, 0, 6, 8, 8, 3, 8] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]; simp only [show ([8, 0, 6, 8, 8, 3, 8] : List ℕ).sum = 41 by decide]
      exact ⟨fun ⟨m, hm⟩ => False.elim (not_pow2 41 5 m (by norm_num) (by norm_num) hm), fun h => by omega⟩
    · have hdig : Nat.digits 10 (2 ^ 24) = [6, 1, 2, 7, 7, 7, 6, 1] := digits_cert (2 ^ 24) [6, 1, 2, 7, 7, 7, 6, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]; simp only [show ([6, 1, 2, 7, 7, 7, 6, 1] : List ℕ).sum = 37 by decide]
      exact ⟨fun ⟨m, hm⟩ => False.elim (not_pow2 37 5 m (by norm_num) (by norm_num) hm), fun h => by omega⟩
    · have hdig : Nat.digits 10 (2 ^ 25) = [2, 3, 4, 4, 5, 5, 3, 3] := digits_cert (2 ^ 25) [2, 3, 4, 4, 5, 5, 3, 3] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]; simp only [show ([2, 3, 4, 4, 5, 5, 3, 3] : List ℕ).sum = 29 by decide]
      exact ⟨fun ⟨m, hm⟩ => False.elim (not_pow2 29 4 m (by norm_num) (by norm_num) hm), fun h => by omega⟩
    · have hdig : Nat.digits 10 (2 ^ 26) = [4, 6, 8, 8, 0, 1, 7, 6] := digits_cert (2 ^ 26) [4, 6, 8, 8, 0, 1, 7, 6] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]; simp only [show ([4, 6, 8, 8, 0, 1, 7, 6] : List ℕ).sum = 40 by decide]
      exact ⟨fun ⟨m, hm⟩ => False.elim (not_pow2 40 5 m (by norm_num) (by norm_num) hm), fun h => by omega⟩
    · have hdig : Nat.digits 10 (2 ^ 27) = [8, 2, 7, 7, 1, 2, 4, 3, 1] := digits_cert (2 ^ 27) [8, 2, 7, 7, 1, 2, 4, 3, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]; simp only [show ([8, 2, 7, 7, 1, 2, 4, 3, 1] : List ℕ).sum = 35 by decide]
      exact ⟨fun ⟨m, hm⟩ => False.elim (not_pow2 35 5 m (by norm_num) (by norm_num) hm), fun h => by omega⟩
    · have hdig : Nat.digits 10 (2 ^ 28) = [6, 5, 4, 5, 3, 4, 8, 6, 2] := digits_cert (2 ^ 28) [6, 5, 4, 5, 3, 4, 8, 6, 2] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]; simp only [show ([6, 5, 4, 5, 3, 4, 8, 6, 2] : List ℕ).sum = 43 by decide]
      exact ⟨fun ⟨m, hm⟩ => False.elim (not_pow2 43 5 m (by norm_num) (by norm_num) hm), fun h => by omega⟩
    · have hdig : Nat.digits 10 (2 ^ 29) = [2, 1, 9, 0, 7, 8, 6, 3, 5] := digits_cert (2 ^ 29) [2, 1, 9, 0, 7, 8, 6, 3, 5] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]; simp only [show ([2, 1, 9, 0, 7, 8, 6, 3, 5] : List ℕ).sum = 41 by decide]
      exact ⟨fun ⟨m, hm⟩ => False.elim (not_pow2 41 5 m (by norm_num) (by norm_num) hm), fun h => by omega⟩
    · have hdig : Nat.digits 10 (2 ^ 30) = [4, 2, 8, 1, 4, 7, 3, 7, 0, 1] := digits_cert (2 ^ 30) [4, 2, 8, 1, 4, 7, 3, 7, 0, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]; simp only [show ([4, 2, 8, 1, 4, 7, 3, 7, 0, 1] : List ℕ).sum = 37 by decide]
      exact ⟨fun ⟨m, hm⟩ => False.elim (not_pow2 37 5 m (by norm_num) (by norm_num) hm), fun h => by omega⟩
    · have hdig : Nat.digits 10 (2 ^ 31) = [8, 4, 6, 3, 8, 4, 7, 4, 1, 2] := digits_cert (2 ^ 31) [8, 4, 6, 3, 8, 4, 7, 4, 1, 2] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]; simp only [show ([8, 4, 6, 3, 8, 4, 7, 4, 1, 2] : List ℕ).sum = 47 by decide]
      exact ⟨fun ⟨m, hm⟩ => False.elim (not_pow2 47 5 m (by norm_num) (by norm_num) hm), fun h => by omega⟩
    · have hdig : Nat.digits 10 (2 ^ 32) = [6, 9, 2, 7, 6, 9, 4, 9, 2, 4] := digits_cert (2 ^ 32) [6, 9, 2, 7, 6, 9, 4, 9, 2, 4] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]; simp only [show ([6, 9, 2, 7, 6, 9, 4, 9, 2, 4] : List ℕ).sum = 58 by decide]
      exact ⟨fun ⟨m, hm⟩ => False.elim (not_pow2 58 5 m (by norm_num) (by norm_num) hm), fun h => by omega⟩
    · have hdig : Nat.digits 10 (2 ^ 33) = [2, 9, 5, 4, 3, 9, 9, 8, 5, 8] := digits_cert (2 ^ 33) [2, 9, 5, 4, 3, 9, 9, 8, 5, 8] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]; simp only [show ([2, 9, 5, 4, 3, 9, 9, 8, 5, 8] : List ℕ).sum = 62 by decide]
      exact ⟨fun ⟨m, hm⟩ => False.elim (not_pow2 62 5 m (by norm_num) (by norm_num) hm), fun h => by omega⟩
    · have hdig : Nat.digits 10 (2 ^ 34) = [4, 8, 1, 9, 6, 8, 9, 7, 1, 7, 1] := digits_cert (2 ^ 34) [4, 8, 1, 9, 6, 8, 9, 7, 1, 7, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]; simp only [show ([4, 8, 1, 9, 6, 8, 9, 7, 1, 7, 1] : List ℕ).sum = 61 by decide]
      exact ⟨fun ⟨m, hm⟩ => False.elim (not_pow2 61 5 m (by norm_num) (by norm_num) hm), fun h => by omega⟩
    · have hdig : Nat.digits 10 (2 ^ 35) = [8, 6, 3, 8, 3, 7, 9, 5, 3, 4, 3] := digits_cert (2 ^ 35) [8, 6, 3, 8, 3, 7, 9, 5, 3, 4, 3] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]; simp only [show ([8, 6, 3, 8, 3, 7, 9, 5, 3, 4, 3] : List ℕ).sum = 59 by decide]
      exact ⟨fun ⟨m, hm⟩ => False.elim (not_pow2 59 5 m (by norm_num) (by norm_num) hm), fun h => by omega⟩
    · have hdig : Nat.digits 10 (2 ^ 36) = [6, 3, 7, 6, 7, 4, 9, 1, 7, 8, 6] := digits_cert (2 ^ 36) [6, 3, 7, 6, 7, 4, 9, 1, 7, 8, 6] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]; simp only [show ([6, 3, 7, 6, 7, 4, 9, 1, 7, 8, 6] : List ℕ).sum = 64 by decide]
      exact ⟨fun _ => by decide, fun _ => ⟨6, by norm_num⟩⟩
    · have hdig : Nat.digits 10 (2 ^ 37) = [2, 7, 4, 3, 5, 9, 8, 3, 4, 7, 3, 1] := digits_cert (2 ^ 37) [2, 7, 4, 3, 5, 9, 8, 3, 4, 7, 3, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]; simp only [show ([2, 7, 4, 3, 5, 9, 8, 3, 4, 7, 3, 1] : List ℕ).sum = 56 by decide]
      exact ⟨fun ⟨m, hm⟩ => False.elim (not_pow2 56 5 m (by norm_num) (by norm_num) hm), fun h => by omega⟩
    · have hdig : Nat.digits 10 (2 ^ 38) = [4, 4, 9, 6, 0, 9, 7, 7, 8, 4, 7, 2] := digits_cert (2 ^ 38) [4, 4, 9, 6, 0, 9, 7, 7, 8, 4, 7, 2] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]; simp only [show ([4, 4, 9, 6, 0, 9, 7, 7, 8, 4, 7, 2] : List ℕ).sum = 67 by decide]
      exact ⟨fun ⟨m, hm⟩ => False.elim (not_pow2 67 6 m (by norm_num) (by norm_num) hm), fun h => by omega⟩
    · have hdig : Nat.digits 10 (2 ^ 39) = [8, 8, 8, 3, 1, 8, 5, 5, 7, 9, 4, 5] := digits_cert (2 ^ 39) [8, 8, 8, 3, 1, 8, 5, 5, 7, 9, 4, 5] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]; simp only [show ([8, 8, 8, 3, 1, 8, 5, 5, 7, 9, 4, 5] : List ℕ).sum = 71 by decide]
      exact ⟨fun ⟨m, hm⟩ => False.elim (not_pow2 71 6 m (by norm_num) (by norm_num) hm), fun h => by omega⟩
    · have hdig : Nat.digits 10 (2 ^ 40) = [6, 7, 7, 7, 2, 6, 1, 1, 5, 9, 9, 0, 1] := digits_cert (2 ^ 40) [6, 7, 7, 7, 2, 6, 1, 1, 5, 9, 9, 0, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]; simp only [show ([6, 7, 7, 7, 2, 6, 1, 1, 5, 9, 9, 0, 1] : List ℕ).sum = 61 by decide]
      exact ⟨fun ⟨m, hm⟩ => False.elim (not_pow2 61 5 m (by norm_num) (by norm_num) hm), fun h => by omega⟩
    · have hdig : Nat.digits 10 (2 ^ 41) = [2, 5, 5, 5, 5, 2, 3, 2, 0, 9, 9, 1, 2] := digits_cert (2 ^ 41) [2, 5, 5, 5, 5, 2, 3, 2, 0, 9, 9, 1, 2] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]; simp only [show ([2, 5, 5, 5, 5, 2, 3, 2, 0, 9, 9, 1, 2] : List ℕ).sum = 50 by decide]
      exact ⟨fun ⟨m, hm⟩ => False.elim (not_pow2 50 5 m (by norm_num) (by norm_num) hm), fun h => by omega⟩
    · have hdig : Nat.digits 10 (2 ^ 42) = [4, 0, 1, 1, 1, 5, 6, 4, 0, 8, 9, 3, 4] := digits_cert (2 ^ 42) [4, 0, 1, 1, 1, 5, 6, 4, 0, 8, 9, 3, 4] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]; simp only [show ([4, 0, 1, 1, 1, 5, 6, 4, 0, 8, 9, 3, 4] : List ℕ).sum = 46 by decide]
      exact ⟨fun ⟨m, hm⟩ => False.elim (not_pow2 46 5 m (by norm_num) (by norm_num) hm), fun h => by omega⟩
    · have hdig : Nat.digits 10 (2 ^ 43) = [8, 0, 2, 2, 2, 0, 3, 9, 0, 6, 9, 7, 8] := digits_cert (2 ^ 43) [8, 0, 2, 2, 2, 0, 3, 9, 0, 6, 9, 7, 8] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]; simp only [show ([8, 0, 2, 2, 2, 0, 3, 9, 0, 6, 9, 7, 8] : List ℕ).sum = 56 by decide]
      exact ⟨fun ⟨m, hm⟩ => False.elim (not_pow2 56 5 m (by norm_num) (by norm_num) hm), fun h => by omega⟩
    · have hdig : Nat.digits 10 (2 ^ 44) = [6, 1, 4, 4, 4, 0, 6, 8, 1, 2, 9, 5, 7, 1] := digits_cert (2 ^ 44) [6, 1, 4, 4, 4, 0, 6, 8, 1, 2, 9, 5, 7, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]; simp only [show ([6, 1, 4, 4, 4, 0, 6, 8, 1, 2, 9, 5, 7, 1] : List ℕ).sum = 58 by decide]
      exact ⟨fun ⟨m, hm⟩ => False.elim (not_pow2 58 5 m (by norm_num) (by norm_num) hm), fun h => by omega⟩
    · have hdig : Nat.digits 10 (2 ^ 45) = [2, 3, 8, 8, 8, 0, 2, 7, 3, 4, 8, 1, 5, 3] := digits_cert (2 ^ 45) [2, 3, 8, 8, 8, 0, 2, 7, 3, 4, 8, 1, 5, 3] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]; simp only [show ([2, 3, 8, 8, 8, 0, 2, 7, 3, 4, 8, 1, 5, 3] : List ℕ).sum = 62 by decide]
      exact ⟨fun ⟨m, hm⟩ => False.elim (not_pow2 62 5 m (by norm_num) (by norm_num) hm), fun h => by omega⟩
    · have hdig : Nat.digits 10 (2 ^ 46) = [4, 6, 6, 7, 7, 1, 4, 4, 7, 8, 6, 3, 0, 7] := digits_cert (2 ^ 46) [4, 6, 6, 7, 7, 1, 4, 4, 7, 8, 6, 3, 0, 7] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]; simp only [show ([4, 6, 6, 7, 7, 1, 4, 4, 7, 8, 6, 3, 0, 7] : List ℕ).sum = 70 by decide]
      exact ⟨fun ⟨m, hm⟩ => False.elim (not_pow2 70 6 m (by norm_num) (by norm_num) hm), fun h => by omega⟩
    · have hdig : Nat.digits 10 (2 ^ 47) = [8, 2, 3, 5, 5, 3, 8, 8, 4, 7, 3, 7, 0, 4, 1] := digits_cert (2 ^ 47) [8, 2, 3, 5, 5, 3, 8, 8, 4, 7, 3, 7, 0, 4, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]; simp only [show ([8, 2, 3, 5, 5, 3, 8, 8, 4, 7, 3, 7, 0, 4, 1] : List ℕ).sum = 68 by decide]
      exact ⟨fun ⟨m, hm⟩ => False.elim (not_pow2 68 6 m (by norm_num) (by norm_num) hm), fun h => by omega⟩
    · have hdig : Nat.digits 10 (2 ^ 48) = [6, 5, 6, 0, 1, 7, 6, 7, 9, 4, 7, 4, 1, 8, 2] := digits_cert (2 ^ 48) [6, 5, 6, 0, 1, 7, 6, 7, 9, 4, 7, 4, 1, 8, 2] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]; simp only [show ([6, 5, 6, 0, 1, 7, 6, 7, 9, 4, 7, 4, 1, 8, 2] : List ℕ).sum = 73 by decide]
      exact ⟨fun ⟨m, hm⟩ => False.elim (not_pow2 73 6 m (by norm_num) (by norm_num) hm), fun h => by omega⟩
    · have hdig : Nat.digits 10 (2 ^ 49) = [2, 1, 3, 1, 2, 4, 3, 5, 9, 9, 4, 9, 2, 6, 5] := digits_cert (2 ^ 49) [2, 1, 3, 1, 2, 4, 3, 5, 9, 9, 4, 9, 2, 6, 5] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]; simp only [show ([2, 1, 3, 1, 2, 4, 3, 5, 9, 9, 4, 9, 2, 6, 5] : List ℕ).sum = 65 by decide]
      exact ⟨fun ⟨m, hm⟩ => False.elim (not_pow2 65 6 m (by norm_num) (by norm_num) hm), fun h => by omega⟩
    · have hdig : Nat.digits 10 (2 ^ 50) = [4, 2, 6, 2, 4, 8, 6, 0, 9, 9, 9, 8, 5, 2, 1, 1] := digits_cert (2 ^ 50) [4, 2, 6, 2, 4, 8, 6, 0, 9, 9, 9, 8, 5, 2, 1, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]; simp only [show ([4, 2, 6, 2, 4, 8, 6, 0, 9, 9, 9, 8, 5, 2, 1, 1] : List ℕ).sum = 76 by decide]
      exact ⟨fun ⟨m, hm⟩ => False.elim (not_pow2 76 6 m (by norm_num) (by norm_num) hm), fun h => by omega⟩
    · have hdig : Nat.digits 10 (2 ^ 51) = [8, 4, 2, 5, 8, 6, 3, 1, 8, 9, 9, 7, 1, 5, 2, 2] := digits_cert (2 ^ 51) [8, 4, 2, 5, 8, 6, 3, 1, 8, 9, 9, 7, 1, 5, 2, 2] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]; simp only [show ([8, 4, 2, 5, 8, 6, 3, 1, 8, 9, 9, 7, 1, 5, 2, 2] : List ℕ).sum = 80 by decide]
      exact ⟨fun ⟨m, hm⟩ => False.elim (not_pow2 80 6 m (by norm_num) (by norm_num) hm), fun h => by omega⟩
    · have hdig : Nat.digits 10 (2 ^ 52) = [6, 9, 4, 0, 7, 3, 7, 2, 6, 9, 9, 5, 3, 0, 5, 4] := digits_cert (2 ^ 52) [6, 9, 4, 0, 7, 3, 7, 2, 6, 9, 9, 5, 3, 0, 5, 4] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]; simp only [show ([6, 9, 4, 0, 7, 3, 7, 2, 6, 9, 9, 5, 3, 0, 5, 4] : List ℕ).sum = 79 by decide]
      exact ⟨fun ⟨m, hm⟩ => False.elim (not_pow2 79 6 m (by norm_num) (by norm_num) hm), fun h => by omega⟩
    · have hdig : Nat.digits 10 (2 ^ 53) = [2, 9, 9, 0, 4, 7, 4, 5, 2, 9, 9, 1, 7, 0, 0, 9] := digits_cert (2 ^ 53) [2, 9, 9, 0, 4, 7, 4, 5, 2, 9, 9, 1, 7, 0, 0, 9] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]; simp only [show ([2, 9, 9, 0, 4, 7, 4, 5, 2, 9, 9, 1, 7, 0, 0, 9] : List ℕ).sum = 77 by decide]
      exact ⟨fun ⟨m, hm⟩ => False.elim (not_pow2 77 6 m (by norm_num) (by norm_num) hm), fun h => by omega⟩
    · have hdig : Nat.digits 10 (2 ^ 54) = [4, 8, 9, 1, 8, 4, 9, 0, 5, 8, 9, 3, 4, 1, 0, 8, 1] := digits_cert (2 ^ 54) [4, 8, 9, 1, 8, 4, 9, 0, 5, 8, 9, 3, 4, 1, 0, 8, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]; simp only [show ([4, 8, 9, 1, 8, 4, 9, 0, 5, 8, 9, 3, 4, 1, 0, 8, 1] : List ℕ).sum = 82 by decide]
      exact ⟨fun ⟨m, hm⟩ => False.elim (not_pow2 82 6 m (by norm_num) (by norm_num) hm), fun h => by omega⟩
    · have hdig : Nat.digits 10 (2 ^ 55) = [8, 6, 9, 3, 6, 9, 8, 1, 0, 7, 9, 7, 8, 2, 0, 6, 3] := digits_cert (2 ^ 55) [8, 6, 9, 3, 6, 9, 8, 1, 0, 7, 9, 7, 8, 2, 0, 6, 3] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]; simp only [show ([8, 6, 9, 3, 6, 9, 8, 1, 0, 7, 9, 7, 8, 2, 0, 6, 3] : List ℕ).sum = 92 by decide]
      exact ⟨fun ⟨m, hm⟩ => False.elim (not_pow2 92 6 m (by norm_num) (by norm_num) hm), fun h => by omega⟩
    · have hdig : Nat.digits 10 (2 ^ 56) = [6, 3, 9, 7, 2, 9, 7, 3, 0, 4, 9, 5, 7, 5, 0, 2, 7] := digits_cert (2 ^ 56) [6, 3, 9, 7, 2, 9, 7, 3, 0, 4, 9, 5, 7, 5, 0, 2, 7] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]; simp only [show ([6, 3, 9, 7, 2, 9, 7, 3, 0, 4, 9, 5, 7, 5, 0, 2, 7] : List ℕ).sum = 85 by decide]
      exact ⟨fun ⟨m, hm⟩ => False.elim (not_pow2 85 6 m (by norm_num) (by norm_num) hm), fun h => by omega⟩
    · have hdig : Nat.digits 10 (2 ^ 57) = [2, 7, 8, 5, 5, 8, 5, 7, 0, 8, 8, 1, 5, 1, 1, 4, 4, 1] := digits_cert (2 ^ 57) [2, 7, 8, 5, 5, 8, 5, 7, 0, 8, 8, 1, 5, 1, 1, 4, 4, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]; simp only [show ([2, 7, 8, 5, 5, 8, 5, 7, 0, 8, 8, 1, 5, 1, 1, 4, 4, 1] : List ℕ).sum = 80 by decide]
      exact ⟨fun ⟨m, hm⟩ => False.elim (not_pow2 80 6 m (by norm_num) (by norm_num) hm), fun h => by omega⟩
    · have hdig : Nat.digits 10 (2 ^ 58) = [4, 4, 7, 1, 1, 7, 1, 5, 1, 6, 7, 3, 0, 3, 2, 8, 8, 2] := digits_cert (2 ^ 58) [4, 4, 7, 1, 1, 7, 1, 5, 1, 6, 7, 3, 0, 3, 2, 8, 8, 2] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]; simp only [show ([4, 4, 7, 1, 1, 7, 1, 5, 1, 6, 7, 3, 0, 3, 2, 8, 8, 2] : List ℕ).sum = 70 by decide]
      exact ⟨fun ⟨m, hm⟩ => False.elim (not_pow2 70 6 m (by norm_num) (by norm_num) hm), fun h => by omega⟩
    · have hdig : Nat.digits 10 (2 ^ 59) = [8, 8, 4, 3, 2, 4, 3, 0, 3, 2, 5, 7, 0, 6, 4, 6, 7, 5] := digits_cert (2 ^ 59) [8, 8, 4, 3, 2, 4, 3, 0, 3, 2, 5, 7, 0, 6, 4, 6, 7, 5] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]; simp only [show ([8, 8, 4, 3, 2, 4, 3, 0, 3, 2, 5, 7, 0, 6, 4, 6, 7, 5] : List ℕ).sum = 77 by decide]
      exact ⟨fun ⟨m, hm⟩ => False.elim (not_pow2 77 6 m (by norm_num) (by norm_num) hm), fun h => by omega⟩
    · have hdig : Nat.digits 10 (2 ^ 60) = [6, 7, 9, 6, 4, 8, 6, 0, 6, 4, 0, 5, 1, 2, 9, 2, 5, 1, 1] := digits_cert (2 ^ 60) [6, 7, 9, 6, 4, 8, 6, 0, 6, 4, 0, 5, 1, 2, 9, 2, 5, 1, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]; simp only [show ([6, 7, 9, 6, 4, 8, 6, 0, 6, 4, 0, 5, 1, 2, 9, 2, 5, 1, 1] : List ℕ).sum = 82 by decide]
      exact ⟨fun ⟨m, hm⟩ => False.elim (not_pow2 82 6 m (by norm_num) (by norm_num) hm), fun h => by omega⟩
    · have hdig : Nat.digits 10 (2 ^ 61) = [2, 5, 9, 3, 9, 6, 3, 1, 2, 9, 0, 0, 3, 4, 8, 5, 0, 3, 2] := digits_cert (2 ^ 61) [2, 5, 9, 3, 9, 6, 3, 1, 2, 9, 0, 0, 3, 4, 8, 5, 0, 3, 2] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]; simp only [show ([2, 5, 9, 3, 9, 6, 3, 1, 2, 9, 0, 0, 3, 4, 8, 5, 0, 3, 2] : List ℕ).sum = 74 by decide]
      exact ⟨fun ⟨m, hm⟩ => False.elim (not_pow2 74 6 m (by norm_num) (by norm_num) hm), fun h => by omega⟩
    · have hdig : Nat.digits 10 (2 ^ 62) = [4, 0, 9, 7, 8, 3, 7, 2, 4, 8, 1, 0, 6, 8, 6, 1, 1, 6, 4] := digits_cert (2 ^ 62) [4, 0, 9, 7, 8, 3, 7, 2, 4, 8, 1, 0, 6, 8, 6, 1, 1, 6, 4] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]; simp only [show ([4, 0, 9, 7, 8, 3, 7, 2, 4, 8, 1, 0, 6, 8, 6, 1, 1, 6, 4] : List ℕ).sum = 85 by decide]
      exact ⟨fun ⟨m, hm⟩ => False.elim (not_pow2 85 6 m (by norm_num) (by norm_num) hm), fun h => by omega⟩
    · have hdig : Nat.digits 10 (2 ^ 63) = [8, 0, 8, 5, 7, 7, 4, 5, 8, 6, 3, 0, 2, 7, 3, 3, 2, 2, 9] := digits_cert (2 ^ 63) [8, 0, 8, 5, 7, 7, 4, 5, 8, 6, 3, 0, 2, 7, 3, 3, 2, 2, 9] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]; simp only [show ([8, 0, 8, 5, 7, 7, 4, 5, 8, 6, 3, 0, 2, 7, 3, 3, 2, 2, 9] : List ℕ).sum = 89 by decide]
      exact ⟨fun ⟨m, hm⟩ => False.elim (not_pow2 89 6 m (by norm_num) (by norm_num) hm), fun h => by omega⟩
    · have hdig : Nat.digits 10 (2 ^ 64) = [6, 1, 6, 1, 5, 5, 9, 0, 7, 3, 7, 0, 4, 4, 7, 6, 4, 4, 8, 1] := digits_cert (2 ^ 64) [6, 1, 6, 1, 5, 5, 9, 0, 7, 3, 7, 0, 4, 4, 7, 6, 4, 4, 8, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]; simp only [show ([6, 1, 6, 1, 5, 5, 9, 0, 7, 3, 7, 0, 4, 4, 7, 6, 4, 4, 8, 1] : List ℕ).sum = 88 by decide]
      exact ⟨fun ⟨m, hm⟩ => False.elim (not_pow2 88 6 m (by norm_num) (by norm_num) hm), fun h => by omega⟩
    · have hdig : Nat.digits 10 (2 ^ 65) = [2, 3, 2, 3, 0, 1, 9, 1, 4, 7, 4, 1, 8, 8, 4, 3, 9, 8, 6, 3] := digits_cert (2 ^ 65) [2, 3, 2, 3, 0, 1, 9, 1, 4, 7, 4, 1, 8, 8, 4, 3, 9, 8, 6, 3] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]; simp only [show ([2, 3, 2, 3, 0, 1, 9, 1, 4, 7, 4, 1, 8, 8, 4, 3, 9, 8, 6, 3] : List ℕ).sum = 86 by decide]
      exact ⟨fun ⟨m, hm⟩ => False.elim (not_pow2 86 6 m (by norm_num) (by norm_num) hm), fun h => by omega⟩
    · have hdig : Nat.digits 10 (2 ^ 66) = [4, 6, 4, 6, 0, 2, 8, 3, 8, 4, 9, 2, 6, 7, 9, 6, 8, 7, 3, 7] := digits_cert (2 ^ 66) [4, 6, 4, 6, 0, 2, 8, 3, 8, 4, 9, 2, 6, 7, 9, 6, 8, 7, 3, 7] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]; simp only [show ([4, 6, 4, 6, 0, 2, 8, 3, 8, 4, 9, 2, 6, 7, 9, 6, 8, 7, 3, 7] : List ℕ).sum = 109 by decide]
      exact ⟨fun ⟨m, hm⟩ => False.elim (not_pow2 109 6 m (by norm_num) (by norm_num) hm), fun h => by omega⟩
    · have hdig : Nat.digits 10 (2 ^ 67) = [8, 2, 9, 2, 1, 4, 6, 7, 6, 9, 8, 5, 2, 5, 9, 3, 7, 5, 7, 4, 1] := digits_cert (2 ^ 67) [8, 2, 9, 2, 1, 4, 6, 7, 6, 9, 8, 5, 2, 5, 9, 3, 7, 5, 7, 4, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]; simp only [show ([8, 2, 9, 2, 1, 4, 6, 7, 6, 9, 8, 5, 2, 5, 9, 3, 7, 5, 7, 4, 1] : List ℕ).sum = 110 by decide]
      exact ⟨fun ⟨m, hm⟩ => False.elim (not_pow2 110 6 m (by norm_num) (by norm_num) hm), fun h => by omega⟩
    · have hdig : Nat.digits 10 (2 ^ 68) = [6, 5, 8, 5, 2, 8, 2, 5, 3, 9, 7, 1, 5, 0, 9, 7, 4, 1, 5, 9, 2] := digits_cert (2 ^ 68) [6, 5, 8, 5, 2, 8, 2, 5, 3, 9, 7, 1, 5, 0, 9, 7, 4, 1, 5, 9, 2] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]; simp only [show ([6, 5, 8, 5, 2, 8, 2, 5, 3, 9, 7, 1, 5, 0, 9, 7, 4, 1, 5, 9, 2] : List ℕ).sum = 103 by decide]
      exact ⟨fun ⟨m, hm⟩ => False.elim (not_pow2 103 6 m (by norm_num) (by norm_num) hm), fun h => by omega⟩
    · have hdig : Nat.digits 10 (2 ^ 69) = [2, 1, 7, 1, 5, 6, 5, 0, 7, 8, 5, 3, 0, 1, 8, 5, 9, 2, 0, 9, 5] := digits_cert (2 ^ 69) [2, 1, 7, 1, 5, 6, 5, 0, 7, 8, 5, 3, 0, 1, 8, 5, 9, 2, 0, 9, 5] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]; simp only [show ([2, 1, 7, 1, 5, 6, 5, 0, 7, 8, 5, 3, 0, 1, 8, 5, 9, 2, 0, 9, 5] : List ℕ).sum = 89 by decide]
      exact ⟨fun ⟨m, hm⟩ => False.elim (not_pow2 89 6 m (by norm_num) (by norm_num) hm), fun h => by omega⟩
    · have hdig : Nat.digits 10 (2 ^ 70) = [4, 2, 4, 3, 0, 3, 1, 1, 4, 7, 1, 7, 0, 2, 6, 1, 9, 5, 0, 8, 1, 1] := digits_cert (2 ^ 70) [4, 2, 4, 3, 0, 3, 1, 1, 4, 7, 1, 7, 0, 2, 6, 1, 9, 5, 0, 8, 1, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]; simp only [show ([4, 2, 4, 3, 0, 3, 1, 1, 4, 7, 1, 7, 0, 2, 6, 1, 9, 5, 0, 8, 1, 1] : List ℕ).sum = 70 by decide]
      exact ⟨fun ⟨m, hm⟩ => False.elim (not_pow2 70 6 m (by norm_num) (by norm_num) hm), fun h => by omega⟩
    · have hdig : Nat.digits 10 (2 ^ 71) = [8, 4, 8, 6, 0, 6, 2, 2, 8, 4, 3, 4, 1, 4, 2, 3, 8, 1, 1, 6, 3, 2] := digits_cert (2 ^ 71) [8, 4, 8, 6, 0, 6, 2, 2, 8, 4, 3, 4, 1, 4, 2, 3, 8, 1, 1, 6, 3, 2] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]; simp only [show ([8, 4, 8, 6, 0, 6, 2, 2, 8, 4, 3, 4, 1, 4, 2, 3, 8, 1, 1, 6, 3, 2] : List ℕ).sum = 86 by decide]
      exact ⟨fun ⟨m, hm⟩ => False.elim (not_pow2 86 6 m (by norm_num) (by norm_num) hm), fun h => by omega⟩
    · have hdig : Nat.digits 10 (2 ^ 72) = [6, 9, 6, 3, 1, 2, 5, 4, 6, 9, 6, 8, 2, 8, 4, 6, 6, 3, 2, 2, 7, 4] := digits_cert (2 ^ 72) [6, 9, 6, 3, 1, 2, 5, 4, 6, 9, 6, 8, 2, 8, 4, 6, 6, 3, 2, 2, 7, 4] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]; simp only [show ([6, 9, 6, 3, 1, 2, 5, 4, 6, 9, 6, 8, 2, 8, 4, 6, 6, 3, 2, 2, 7, 4] : List ℕ).sum = 109 by decide]
      exact ⟨fun ⟨m, hm⟩ => False.elim (not_pow2 109 6 m (by norm_num) (by norm_num) hm), fun h => by omega⟩
    · have hdig : Nat.digits 10 (2 ^ 73) = [2, 9, 3, 7, 2, 4, 0, 9, 2, 9, 3, 7, 5, 6, 9, 2, 3, 7, 4, 4, 4, 9] := digits_cert (2 ^ 73) [2, 9, 3, 7, 2, 4, 0, 9, 2, 9, 3, 7, 5, 6, 9, 2, 3, 7, 4, 4, 4, 9] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]; simp only [show ([2, 9, 3, 7, 2, 4, 0, 9, 2, 9, 3, 7, 5, 6, 9, 2, 3, 7, 4, 4, 4, 9] : List ℕ).sum = 110 by decide]
      exact ⟨fun ⟨m, hm⟩ => False.elim (not_pow2 110 6 m (by norm_num) (by norm_num) hm), fun h => by omega⟩
    · have hdig : Nat.digits 10 (2 ^ 74) = [4, 8, 7, 4, 5, 8, 0, 8, 5, 8, 7, 4, 1, 3, 9, 5, 6, 4, 9, 8, 8, 8, 1] := digits_cert (2 ^ 74) [4, 8, 7, 4, 5, 8, 0, 8, 5, 8, 7, 4, 1, 3, 9, 5, 6, 4, 9, 8, 8, 8, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]; simp only [show ([4, 8, 7, 4, 5, 8, 0, 8, 5, 8, 7, 4, 1, 3, 9, 5, 6, 4, 9, 8, 8, 8, 1] : List ℕ).sum = 130 by decide]
      exact ⟨fun ⟨m, hm⟩ => False.elim (not_pow2 130 7 m (by norm_num) (by norm_num) hm), fun h => by omega⟩
    · have hdig : Nat.digits 10 (2 ^ 75) = [8, 6, 5, 9, 0, 7, 1, 6, 1, 7, 5, 9, 2, 6, 8, 1, 3, 9, 8, 7, 7, 7, 3] := digits_cert (2 ^ 75) [8, 6, 5, 9, 0, 7, 1, 6, 1, 7, 5, 9, 2, 6, 8, 1, 3, 9, 8, 7, 7, 7, 3] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]; simp only [show ([8, 6, 5, 9, 0, 7, 1, 6, 1, 7, 5, 9, 2, 6, 8, 1, 3, 9, 8, 7, 7, 7, 3] : List ℕ).sum = 125 by decide]
      exact ⟨fun ⟨m, hm⟩ => False.elim (not_pow2 125 6 m (by norm_num) (by norm_num) hm), fun h => by omega⟩
    · have hdig : Nat.digits 10 (2 ^ 76) = [6, 3, 1, 9, 1, 4, 3, 2, 3, 4, 1, 9, 5, 2, 7, 3, 6, 8, 7, 5, 5, 5, 7] := digits_cert (2 ^ 76) [6, 3, 1, 9, 1, 4, 3, 2, 3, 4, 1, 9, 5, 2, 7, 3, 6, 8, 7, 5, 5, 5, 7] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]; simp only [show ([6, 3, 1, 9, 1, 4, 3, 2, 3, 4, 1, 9, 5, 2, 7, 3, 6, 8, 7, 5, 5, 5, 7] : List ℕ).sum = 106 by decide]
      exact ⟨fun ⟨m, hm⟩ => False.elim (not_pow2 106 6 m (by norm_num) (by norm_num) hm), fun h => by omega⟩
    · have hdig : Nat.digits 10 (2 ^ 77) = [2, 7, 2, 8, 3, 8, 6, 4, 6, 8, 2, 8, 1, 5, 4, 7, 2, 7, 5, 1, 1, 1, 5, 1] := digits_cert (2 ^ 77) [2, 7, 2, 8, 3, 8, 6, 4, 6, 8, 2, 8, 1, 5, 4, 7, 2, 7, 5, 1, 1, 1, 5, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]; simp only [show ([2, 7, 2, 8, 3, 8, 6, 4, 6, 8, 2, 8, 1, 5, 4, 7, 2, 7, 5, 1, 1, 1, 5, 1] : List ℕ).sum = 104 by decide]
      exact ⟨fun ⟨m, hm⟩ => False.elim (not_pow2 104 6 m (by norm_num) (by norm_num) hm), fun h => by omega⟩
    · have hdig : Nat.digits 10 (2 ^ 78) = [4, 4, 5, 6, 7, 6, 3, 9, 2, 7, 5, 6, 3, 0, 9, 4, 5, 4, 1, 3, 2, 2, 0, 3] := digits_cert (2 ^ 78) [4, 4, 5, 6, 7, 6, 3, 9, 2, 7, 5, 6, 3, 0, 9, 4, 5, 4, 1, 3, 2, 2, 0, 3] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]; simp only [show ([4, 4, 5, 6, 7, 6, 3, 9, 2, 7, 5, 6, 3, 0, 9, 4, 5, 4, 1, 3, 2, 2, 0, 3] : List ℕ).sum = 100 by decide]
      exact ⟨fun ⟨m, hm⟩ => False.elim (not_pow2 100 6 m (by norm_num) (by norm_num) hm), fun h => by omega⟩
    · have hdig : Nat.digits 10 (2 ^ 79) = [8, 8, 0, 3, 5, 3, 7, 8, 5, 4, 1, 3, 7, 0, 8, 9, 0, 9, 2, 6, 4, 4, 0, 6] := digits_cert (2 ^ 79) [8, 8, 0, 3, 5, 3, 7, 8, 5, 4, 1, 3, 7, 0, 8, 9, 0, 9, 2, 6, 4, 4, 0, 6] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]; simp only [show ([8, 8, 0, 3, 5, 3, 7, 8, 5, 4, 1, 3, 7, 0, 8, 9, 0, 9, 2, 6, 4, 4, 0, 6] : List ℕ).sum = 110 by decide]
      exact ⟨fun ⟨m, hm⟩ => False.elim (not_pow2 110 6 m (by norm_num) (by norm_num) hm), fun h => by omega⟩
    · have hdig : Nat.digits 10 (2 ^ 80) = [6, 7, 1, 6, 0, 7, 4, 7, 1, 9, 2, 6, 4, 1, 6, 9, 1, 8, 5, 2, 9, 8, 0, 2, 1] := digits_cert (2 ^ 80) [6, 7, 1, 6, 0, 7, 4, 7, 1, 9, 2, 6, 4, 1, 6, 9, 1, 8, 5, 2, 9, 8, 0, 2, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]; simp only [show ([6, 7, 1, 6, 0, 7, 4, 7, 1, 9, 2, 6, 4, 1, 6, 9, 1, 8, 5, 2, 9, 8, 0, 2, 1] : List ℕ).sum = 112 by decide]
      exact ⟨fun ⟨m, hm⟩ => False.elim (not_pow2 112 6 m (by norm_num) (by norm_num) hm), fun h => by omega⟩
    · have hdig : Nat.digits 10 (2 ^ 81) = [2, 5, 3, 2, 1, 4, 9, 4, 3, 8, 5, 2, 9, 2, 2, 9, 3, 6, 1, 5, 8, 7, 1, 4, 2] := digits_cert (2 ^ 81) [2, 5, 3, 2, 1, 4, 9, 4, 3, 8, 5, 2, 9, 2, 2, 9, 3, 6, 1, 5, 8, 7, 1, 4, 2] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]; simp only [show ([2, 5, 3, 2, 1, 4, 9, 4, 3, 8, 5, 2, 9, 2, 2, 9, 3, 6, 1, 5, 8, 7, 1, 4, 2] : List ℕ).sum = 107 by decide]
      exact ⟨fun ⟨m, hm⟩ => False.elim (not_pow2 107 6 m (by norm_num) (by norm_num) hm), fun h => by omega⟩
    · have hdig : Nat.digits 10 (2 ^ 82) = [4, 0, 7, 4, 2, 8, 8, 9, 6, 6, 1, 5, 8, 5, 4, 8, 7, 2, 3, 0, 7, 5, 3, 8, 4] := digits_cert (2 ^ 82) [4, 0, 7, 4, 2, 8, 8, 9, 6, 6, 1, 5, 8, 5, 4, 8, 7, 2, 3, 0, 7, 5, 3, 8, 4] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]; simp only [show ([4, 0, 7, 4, 2, 8, 8, 9, 6, 6, 1, 5, 8, 5, 4, 8, 7, 2, 3, 0, 7, 5, 3, 8, 4] : List ℕ).sum = 124 by decide]
      exact ⟨fun ⟨m, hm⟩ => False.elim (not_pow2 124 6 m (by norm_num) (by norm_num) hm), fun h => by omega⟩
    · have hdig : Nat.digits 10 (2 ^ 83) = [8, 0, 4, 9, 4, 6, 7, 9, 3, 3, 3, 0, 7, 1, 9, 6, 5, 5, 6, 0, 4, 1, 7, 6, 9] := digits_cert (2 ^ 83) [8, 0, 4, 9, 4, 6, 7, 9, 3, 3, 3, 0, 7, 1, 9, 6, 5, 5, 6, 0, 4, 1, 7, 6, 9] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]; simp only [show ([8, 0, 4, 9, 4, 6, 7, 9, 3, 3, 3, 0, 7, 1, 9, 6, 5, 5, 6, 0, 4, 1, 7, 6, 9] : List ℕ).sum = 122 by decide]
      exact ⟨fun ⟨m, hm⟩ => False.elim (not_pow2 122 6 m (by norm_num) (by norm_num) hm), fun h => by omega⟩
    · have hdig : Nat.digits 10 (2 ^ 84) = [6, 1, 8, 8, 9, 2, 5, 9, 7, 6, 6, 0, 4, 3, 8, 3, 1, 1, 3, 1, 8, 2, 4, 3, 9, 1] := digits_cert (2 ^ 84) [6, 1, 8, 8, 9, 2, 5, 9, 7, 6, 6, 0, 4, 3, 8, 3, 1, 1, 3, 1, 8, 2, 4, 3, 9, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]; simp only [show ([6, 1, 8, 8, 9, 2, 5, 9, 7, 6, 6, 0, 4, 3, 8, 3, 1, 1, 3, 1, 8, 2, 4, 3, 9, 1] : List ℕ).sum = 118 by decide]
      exact ⟨fun ⟨m, hm⟩ => False.elim (not_pow2 118 6 m (by norm_num) (by norm_num) hm), fun h => by omega⟩
    · have hdig : Nat.digits 10 (2 ^ 85) = [2, 3, 6, 7, 9, 5, 0, 9, 5, 3, 3, 1, 8, 6, 6, 7, 2, 2, 6, 2, 6, 5, 8, 6, 8, 3] := digits_cert (2 ^ 85) [2, 3, 6, 7, 9, 5, 0, 9, 5, 3, 3, 1, 8, 6, 6, 7, 2, 2, 6, 2, 6, 5, 8, 6, 8, 3] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]; simp only [show ([2, 3, 6, 7, 9, 5, 0, 9, 5, 3, 3, 1, 8, 6, 6, 7, 2, 2, 6, 2, 6, 5, 8, 6, 8, 3] : List ℕ).sum = 128 by decide]
      exact ⟨fun _ => by decide, fun _ => ⟨7, by norm_num⟩⟩
    · have hdig : Nat.digits 10 (2 ^ 86) = [4, 6, 2, 5, 9, 1, 1, 8, 1, 7, 6, 2, 6, 3, 3, 5, 5, 4, 2, 5, 2, 1, 7, 3, 7, 7] := digits_cert (2 ^ 86) [4, 6, 2, 5, 9, 1, 1, 8, 1, 7, 6, 2, 6, 3, 3, 5, 5, 4, 2, 5, 2, 1, 7, 3, 7, 7] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits])
      rw [hdig]; simp only [show ([4, 6, 2, 5, 9, 1, 1, 8, 1, 7, 6, 2, 6, 3, 3, 5, 5, 4, 2, 5, 2, 1, 7, 3, 7, 7] : List ℕ).sum = 112 by decide]
      exact ⟨fun ⟨m, hm⟩ => False.elim (not_pow2 112 6 m (by norm_num) (by norm_num) hm), fun h => by omega⟩
