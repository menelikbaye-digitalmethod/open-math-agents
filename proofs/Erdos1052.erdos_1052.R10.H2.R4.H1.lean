import OMAReductions.R_Erdos1052_erdos_1052_R10_H2_R4

-- Step Erdos1052.erdos_1052.R10.H2.R4.H1
-- Each odd prime p with p ^ e % 5 = 4 has 5 dividing 1 + p ^ e, and 2 ^ a % 5 = 4 when a % 4 = 2,
-- so each counted term contributes at least one to the 5-adic balance identity.

namespace A9Erdos1052FiveCount

open Finset

lemma card_filter_le_sum (s : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] (f : ℕ → ℕ)
    (h : ∀ p ∈ s, P p → 1 ≤ f p) : (s.filter P).card ≤ ∑ p ∈ s, f p := by
  calc (s.filter P).card = ∑ _p ∈ s.filter P, 1 := by simp
    _ ≤ ∑ p ∈ s.filter P, f p :=
        sum_le_sum fun p hp => h p (mem_filter.1 hp).1 (mem_filter.1 hp).2
    _ ≤ ∑ p ∈ s, f p := sum_le_sum_of_subset (filter_subset _ _)

lemma two_pow_mod_five (a : ℕ) (h : a % 4 = 2) : 2 ^ a % 5 = 4 := by
  rw [← Nat.div_add_mod a 4, h, pow_add, pow_mul]
  norm_num [Nat.mul_mod, Nat.pow_mod]

end A9Erdos1052FiveCount

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R10_H2_R4.H1 := by
  intro n _hn h2 _h5 hbal
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp at h2
  refine ⟨Nat.Prime.factorization_pos_of_dvd Nat.prime_five hn0 _h5, ?_⟩
  rw [hbal]
  have hc := A9Erdos1052FiveCount.card_filter_le_sum ((n.primeFactors.erase 2).erase 5)
    (fun p => p ^ n.factorization p % 5 = 4) (fun p => (1 + p ^ n.factorization p).factorization 5)
    (by
      intro p _ hp
      apply Nat.Prime.factorization_pos_of_dvd Nat.prime_five (by positivity)
      omega)
  have hite : (if padicValNat 2 n % 4 = 2 then 1 else 0) ≤
      (1 + 2 ^ padicValNat 2 n).factorization 5 := by
    split_ifs with h
    · apply Nat.Prime.factorization_pos_of_dvd Nat.prime_five (by positivity)
      have := A9Erdos1052FiveCount.two_pow_mod_five _ h
      omega
    · exact Nat.zero_le _
  omega
