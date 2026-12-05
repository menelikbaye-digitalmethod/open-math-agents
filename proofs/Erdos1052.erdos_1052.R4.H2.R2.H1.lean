import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R2

/-! Keep the empty and singleton terms of the product expansion, then clear the positive denominator. -/

-- First proof: @futurum-dev (#54443).
open Finset in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H2_R2.H1 := by
  have bernoulli (S : Finset ℕ) (f : ℕ → ℚ) (hf : ∀ i ∈ S, 0 ≤ f i) :
      1 + ∑ i ∈ S, f i ≤ ∏ i ∈ S, (1 + f i) := by
    rw [prod_one_add]
    have hsub : insert ∅ (S.powersetCard 1) ⊆ S.powerset := by grind
    have h := sum_le_sum_of_subset_of_nonneg (f := fun t => ∏ i ∈ t, f i) hsub fun t ht _ =>
      prod_nonneg fun i hi => hf i (mem_powerset.mp ht hi)
    rw [sum_insert (show ∅ ∉ S.powersetCard 1 by simp), prod_empty, powersetCard_one, sum_map] at h
    simpa using h
  refine ⟨bernoulli, fun a S f _ hf h => ?_⟩
  have ht : 0 < (2 : ℚ) ^ a := by positivity
  have hb := (mul_le_mul_of_nonneg_left (bernoulli S f hf)
    (by positivity : 0 ≤ 1 + (1 : ℚ) / 2 ^ a)).trans h
  field_simp [ht.ne'] at hb
  rw [le_div_iff₀ (by positivity)]
  grind
