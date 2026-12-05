import OMAReductions.R_Erdos1065_erdos_1065_parts_ii_R1
import Mathlib

-- Step Erdos1065.erdos_1065.parts.ii.R1.H1: hypothesis H1 of reduction Erdos1065.erdos_1065.parts.ii.R1
-- Credit: @ehsanmok

theorem OMA.solution : OMA.R_Erdos1065_erdos_1065_parts_ii_R1.H1 := by
  intro h
  apply Set.infinite_of_not_bddAbove
  rintro ⟨M, hM⟩
  obtain ⟨p, hNp, h5, hp, ht⟩ := h (M + 1)
  dsimp only at ht
  have hd : 2 ^ (p - 1).factorization 2 * 3 ^ (p - 1).factorization 3 ∣ p - 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (Nat.Coprime.pow _ _ (by norm_num)) (Nat.ordProj_dvd _ _) (Nat.ordProj_dvd _ _)
  have hdec := Nat.mul_div_cancel' hd
  generalize (p - 1).factorization 2 = a at hdec ht
  generalize (p - 1).factorization 3 = b at hdec ht
  generalize (p - 1) / (2 ^ a * 3 ^ b) = t at hdec ht
  have hmem : p ∈ {p | ∃ q k l, p.Prime ∧ q.Prime ∧ p = 2^k * 3^l * q + 1} := by
    rcases ht with ht | ht
    · subst ht
      rw [mul_one] at hdec
      rcases a with _ | k
      · rcases b with _ | l
        · simp at hdec; omega
        · refine ⟨3, 0, l, hp, Nat.prime_three, ?_⟩
          rw [pow_succ] at hdec
          simp only [pow_zero, one_mul] at hdec ⊢
          omega
      · refine ⟨2, k, b, hp, Nat.prime_two, ?_⟩
        rw [pow_succ] at hdec
        have : 2 ^ k * 2 * 3 ^ b = 2 ^ k * 3 ^ b * 2 := by ring
        omega
    · exact ⟨t, a, b, hp, ht, by omega⟩
  have := hM hmem
  omega
