import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H1_R2
import Mathlib

namespace Scratch1052R3H1

open scoped BigOperators ArithmeticFunction.Omega
open ArithmeticFunction

theorem r2_h1 :
    ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
      ∀ A : Finset ℕ, A ⊆ Finset.Icc 3 (4096 * (Ω c + 1)) → 4 ≤ A.card →
      ∀ a : ℕ, ∀ S : Finset ℕ,
        let b := 2 ^ a * c
        let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
        5 ≤ a → S.filter (· ≤ 4096 * (Ω c + 1)) = A → S ⊆ Finset.Icc 3 u →
        (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
        (S.filter (fun t => ordCompl[2] (1 + t) = 1 ∧ t ≤ 4096 * (Ω c + 1))).card ≤ A.card ∧
        ∀ t ∈ S, ordCompl[2] (1 + t) = 1 → 4096 * (Ω c + 1) < t →
          13 ≤ (1 + t).factorization 2 ∧ 1 + t = 2 ^ (1 + t).factorization 2 := by
  intro c _ _ A _ _ a S b u _ hpref _ _
  refine ⟨?_, ?_⟩
  · have hsub : S.filter (fun t => ordCompl[2] (1 + t) = 1 ∧ t ≤ 4096 * (Ω c + 1)) ⊆ A := by
      rw [← hpref]
      intro t ht
      obtain ⟨htS, _, hle⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_filter.mpr ⟨htS, hle⟩
    exact Finset.card_le_card hsub
  · intro t _ hoc hgt
    have heq : 1 + t = 2 ^ (1 + t).factorization 2 := by
      have h := Nat.ordProj_mul_ordCompl_eq_self (1 + t) 2
      rw [hoc, mul_one] at h
      exact h.symm
    refine ⟨?_, heq⟩
    by_contra hlt
    push Not at hlt
    have hpow : 2 ^ (1 + t).factorization 2 ≤ 2 ^ 12 :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have h4096 : 4096 ≤ 4096 * (Ω c + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    omega

end Scratch1052R3H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H1_R2.H1 := Scratch1052R3H1.r2_h1
