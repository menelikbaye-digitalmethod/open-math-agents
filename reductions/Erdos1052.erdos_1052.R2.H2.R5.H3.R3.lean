import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R5

/-! Partition the odd prime support modulo three and apply bounded-support finiteness. -/
-- Reduction Erdos1052.erdos_1052.R2.H2.R5.H3.R3 of step Erdos1052.erdos_1052.R2.H2.R5.H3
-- Credit: @bennybuoy

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H3_R3

def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      4 ∣ a →
      ((2 ^ a + 1).primeFactors.filter (fun p => p % 3 = 2)).Nonempty →
      ((2 ^ a + 1).primeFactors.filter (fun p => p % 3 = 2)).card ≤
        c.primeFactors.card + c.factorization 3 + 1 → (S.filter (fun p => p % 3 = 1)).card ≤ K

def H2 : Prop :=
  ∀ c K : ℕ, Odd c → ∃ A : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
    let b := 2 ^ a * c
    let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
    S.card ≤ K → (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
    u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p → a ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R5.H3 := by
  intro one bounded c hc powerful
  obtain ⟨K, hK⟩ := one c hc powerful
  obtain ⟨A, hA⟩ := bounded c (K + (c.factorization 3 + 1) + 1) hc
  refine ⟨A, ?_⟩
  intro a S b u ha hcard hsub hp E hfour hne hseed
  have h1 := hK a S ha hcard hsub hp E hfour hne hseed
  let T := S.filter (fun p => p % 3 = 2)
  have h2 := FixedCoreBudget.power_budget hc.pos.ne'
    (by simp : 3 ^ 0 ∣ 2 ^ a + 1) (fun p h => (hp p h).1)
    (FixedCoreBudget.seed_dvd_u (by omega : 0 < a) hc) E
    (show T ⊆ S from Finset.filter_subset _ _) (fun p h => (Finset.mem_filter.mp h).2)
  let U := S.filter (fun p => p % 3 = 1)
  have cover : S ⊆ insert 3 (U ∪ T) := by
    intro p h
    by_cases hz : p % 3 = 0
    · have he := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (hp p h).1).mp
          (Nat.dvd_of_mod_eq_zero hz)
      exact Finset.mem_insert.mpr (Or.inl he.symm)
    · apply Finset.mem_insert.mpr
      right
      by_cases hr : p % 3 = 1
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h, hr⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h, by omega⟩)
  have hu : U.card ≤ K := h1
  have htotal := Finset.card_le_card cover
  have hins := Finset.card_insert_le 3 (U ∪ T)
  have hunion := Finset.card_union_le U T
  refine hA a S ?_ hp E
  split_ifs at h2 <;> omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H3_R3
