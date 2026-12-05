import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R9_H2_R1

-- Reduction Erdos1052.erdos_1052.R2.H2.R9.H2.R1.H1.R2 of step Erdos1052.erdos_1052.R2.H2.R9.H2.R1.H1
-- Credit: @bennybuoy

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H2_R1_H1_R2

def H1 : Prop :=
  ∀ (a K n : ℕ) (S : Finset ℕ), 0 < K →
    (2^a+1)*K*(∏ q ∈ S, (1+q)) = n*(∏ q ∈ S, q) →
    (∀ p ∈ S, p.Prime) →
    (S.filter (fun p => ordCompl[2] (1+p) = 1 ∧ ¬ ∃ q ∈ S, p ∣ 1+q)).card ≤ K+3

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    ∃ B : ℕ, ∀ a : ℕ, Odd a → (c = 3^7*139^2 → ∀ q ∈ a.primeFactors, 43 < q) →
      5 ≤ a → ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1 + q^b.factorization q)
      4 ≤ S.card → S ⊆ Finset.Icc 3 u → (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p) →
      (S.filter (fun p => ordCompl[2] (1+p) = 1 ∧ ∃ q ∈ S, p ∣ 1+q)).card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H2_R1.H1 := by
  classical
  intro unshifted shifted c hc powerful
  obtain ⟨B, hB⟩ := shifted c hc powerful
  let K := ∏ q ∈ c.primeFactors, (1 + q^c.factorization q)
  refine ⟨K+3+B, ?_⟩
  intro a ha hr h5 S
  dsimp only
  intro hcard hsub hp bal
  have hs := hB a ha hr h5 S hcard hsub hp bal
  rw [Core42255027.sigma_power_two_times (by omega) hc hc.pos.ne'] at bal
  have hu := unshifted a K _ S (Finset.prod_pos fun _ _ => by omega) bal
    (fun p h => (hp p h).1)
  apply le_trans _ (Nat.add_le_add hu hs)
  apply le_trans _ (Finset.card_union_le _ _)
  apply Finset.card_le_card
  intro p h
  obtain ⟨hm, he⟩ := Finset.mem_filter.mp h
  by_cases hd : ∃ q ∈ S, p ∣ 1+q
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hm, he, hd⟩)
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hm, he, hd⟩)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H2_R1_H1_R2
