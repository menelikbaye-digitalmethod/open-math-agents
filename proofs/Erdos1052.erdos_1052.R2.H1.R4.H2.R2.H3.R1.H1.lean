import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R2_H3_R1
import Mathlib

-- Credit: @bgross0
-- Separate each prime exponent into its quotient and remainder modulo three.

open Finset

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R2_H3_R1.H1 := by
  intro P
  refine ⟨∏ p ∈ range (P + 1), (p + 1) ^ 2, ?_⟩
  intro m hm hs
  let d := ∏ p ∈ m.primeFactors, p ^ (m.factorization p % 3)
  let y := ∏ p ∈ m.primeFactors, p ^ (m.factorization p / 3)
  refine ⟨d, y, ?_, ?_, ?_⟩
  · exact prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  · calc
      d ≤ ∏ p ∈ m.primeFactors, (p + 1) ^ 2 := by
        apply prod_le_prod'
        intro p hp
        calc
          p ^ (m.factorization p % 3) ≤ p ^ 2 :=
            Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).pos (by omega)
          _ ≤ (p + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ ≤ ∏ p ∈ range (P + 1), (p + 1) ^ 2 := by
        apply prod_le_prod_of_subset_of_one_le'
        · intro p hp
          exact mem_range.mpr (Nat.lt_succ_of_le (hs p (Nat.prime_of_mem_primeFactors hp)
            (Nat.dvd_of_mem_primeFactors hp)))
        · intro p _ _
          exact Nat.one_le_pow _ _ (by omega)
  · dsimp [d, y]
    rw [← prod_pow, ← prod_mul_distrib]
    calc
      m = ∏ p ∈ m.primeFactors, p ^ m.factorization p :=
        (Nat.prod_factorization_pow_eq_self (Nat.ne_of_gt hm)).symm
      _ = _ := by
        apply prod_congr rfl
        intro p _
        rw [← pow_mul, ← pow_add]
        congr 1
        omega
