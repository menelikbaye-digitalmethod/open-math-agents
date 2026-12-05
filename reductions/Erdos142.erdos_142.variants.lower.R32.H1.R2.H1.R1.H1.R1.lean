import OMAReductions.R_Erdos142_erdos_142_variants_lower_R32_H1_R2_H1_R1

namespace OMA.R_Erdos142_erdos_142_variants_lower_R32_H1_R2_H1_R1_H1_R1

/-- Quantitative Varnavides bound, counting progressions by their start and
common difference, including the constant progressions. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ C D : ℝ, 0 < C ∧ 0 < D ∧
    ∀ (N : ℕ) (S : Finset ℕ), 2 ≤ N → S ⊆ Finset.Icc 1 N → 0 < S.card →
      (N : ℝ) ^ 2 * Real.exp (-C * (2 + Real.log (N / (S.card : ℝ))) ^ D) ≤
        ∑ a ∈ S, (((Finset.range (N + 1)).filter
          (fun d => ∀ i ∈ Finset.range k, a + i * d ∈ S)).card : ℝ)

/-- Invert the counting bound when only a linear number of progressions survive. -/
def H2 : Prop :=
  ∀ C D : ℝ, 0 < C → 0 < D → ∃ A c ε : ℝ, 0 < A ∧ 0 < c ∧ 0 < ε ∧
    ∀ x y : ℝ, 2 ≤ x → 0 < y → y ≤ x →
      x ^ 2 * Real.exp (-C * (2 + Real.log (x / y)) ^ D) ≤ y →
      y ≤ A * x * Real.exp (-c * (Real.log x) ^ ε)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R32_H1_R2_H1_R1.H1 := by
  intro hcount hinvert k hk
  obtain ⟨C, D, hC, hD, h⟩ := hcount k hk
  obtain ⟨A, c, ε, hA, hc, hε, hb⟩ := hinvert C D hC hD
  refine ⟨A, c, ε, hA, hc, hε, ?_⟩
  intro N S hN hS hfree
  by_cases hs : S.card = 0
  · rw [hs, Nat.cast_zero]
    positivity
  have hpos : 0 < S.card := Nat.pos_of_ne_zero hs
  have hsize := Finset.card_le_card hS
  simp at hsize
  apply hb N S.card (by exact_mod_cast hN) (by exact_mod_cast hpos) (by exact_mod_cast hsize)
  apply (h N S hN hS hpos).trans
  calc
    _ ≤ ∑ _a ∈ S, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro a ha
      have hsub : (Finset.range (N + 1)).filter
          (fun d => ∀ i ∈ Finset.range k, a + i * d ∈ S) ⊆ {0} := by
        intro d hd
        obtain ⟨_, hall⟩ := Finset.mem_filter.mp hd
        by_contra hn
        have hdpos : 0 < d := Nat.pos_of_ne_zero (by simpa using hn)
        exact hfree ⟨a, d, hdpos, fun i hi => hall i (Finset.mem_range.mpr hi)⟩
      have hle := Finset.card_le_card hsub
      simpa using (Nat.cast_le (α := ℝ)).mpr hle
    _ = _ := by simp

end OMA.R_Erdos142_erdos_142_variants_lower_R32_H1_R2_H1_R1_H1_R1
