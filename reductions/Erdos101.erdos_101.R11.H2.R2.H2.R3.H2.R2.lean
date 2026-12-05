import OMAReductions.R_Erdos101_erdos_101_R11_H2_R2_H2_R3

namespace OMA.R_Erdos101_erdos_101_R11_H2_R2_H2_R3_H2_R2

open scoped Classical Finset

-- The triangle removal lemma applied to the graph of covered pairs.
-- Triangles inside individual blocks contribute only linearly in the block count.
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ,
    ∀ (Z : Finset ℂ) (Q : Finset (Finset ℂ)), N ≤ Z.card →
      (∀ F ∈ Q, F ⊆ Z ∧ F.card = 4) →
      (∀ L ∈ Q, ∀ M ∈ Q, 2 ≤ (L ∩ M).card → L = M) →
      η * (Z.card : ℝ) ^ 2 ≤ Q.card →
      δ * (Z.card : ℝ) ^ 3 ≤ (((Z ×ˢ (Z ×ˢ Z)).filter (fun t =>
          ∃ L ∈ Q, ∃ M ∈ Q, ∃ K ∈ Q,
            L ≠ M ∧ M ≠ K ∧ K ≠ L ∧
            t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1 ∧
            t.1 ∈ L ∧ t.2.1 ∈ L ∧ t.2.1 ∈ M ∧ t.2.2 ∈ M ∧
            t.2.2 ∈ K ∧ t.1 ∈ K)).card : ℝ)

-- Count triangles supported on three distinct four-point lines.
def H2 : Prop :=
  ∀ η δ : ℝ, 0 < η → η < 1 / 12 → 0 < δ → ∃ N : ℕ,
    ∀ (Z : Finset ℂ) (Q : Finset (Finset ℂ)), N ≤ Z.card →
      (∀ F : Finset ℂ, F ⊆ Z → F.card = 5 →
        ¬ (∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F, ((b - a) * starRingEnd ℂ (c - a)).im = 0)) →
      (∀ F ∈ Q, F ⊆ Z ∧ F.card = 4 ∧
        ∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F, ((b - a) * starRingEnd ℂ (c - a)).im = 0) →
      (∃ (W : Finset ℂ) (A B : ℂ → Finset ℂ), W ⊆ Z ∧
        η ^ 2 * (Z.card : ℝ) ≤ 8 * (W.card : ℝ) ∧
        Set.InjOn A (W : Set ℂ) ∧ Set.InjOn B (W : Set ℂ) ∧
        ∀ w ∈ W, A w ∈ Q ∧ B w ∈ Q ∧ A w ≠ B w ∧
          (0 : ℂ) ∈ A w ∧ w ∈ A w ∧ (1 : ℂ) ∈ B w ∧ w ∈ B w) →
      (((Z ×ˢ (Z ×ˢ Z)).filter (fun t =>
          ∃ L ∈ Q, ∃ M ∈ Q, ∃ K ∈ Q,
            L ≠ M ∧ M ≠ K ∧ K ≠ L ∧
            t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1 ∧
            t.1 ∈ L ∧ t.2.1 ∈ L ∧ t.2.1 ∈ M ∧ t.2.2 ∈ M ∧
            t.2.2 ∈ K ∧ t.1 ∈ K)).card : ℝ) < δ * (Z.card : ℝ) ^ 3

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R11_H2_R2_H2_R3.H2 := by
  intro removal geometry η hpos hsmall
  obtain ⟨δ, hd, n, lower⟩ := removal η hpos
  obtain ⟨m, upper⟩ := geometry η δ hpos hsmall hd
  refine ⟨max n m, ?_⟩
  intro Z Q hsize _ _ hf hu hq hw
  by_contra! dense
  have lo := lower Z Q ((le_max_left n m).trans hsize)
    (fun F hF => ⟨(hq F hF).1, (hq F hF).2.1⟩) hu dense
  exact (not_lt_of_ge lo) (upper Z Q ((le_max_right n m).trans hsize) hf
    (fun F hF => ⟨(hq F hF).1, (hq F hF).2.1, (hq F hF).2.2.1⟩) hw)

end OMA.R_Erdos101_erdos_101_R11_H2_R2_H2_R3_H2_R2
