import OMAReductions.R_Erdos101_erdos_101_R5_H2_R1_H2_R1

-- Step Erdos101.erdos_101.R5.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R5.H2.R1.H2.R1
-- Credit: @futurum-dev

/-! Pigeonhole over the four open quadrants: every point of W has nonzero coordinates, so W is covered by the four
sets W(s0, s1) = {u in W : 0 < s0 u_0 and 0 < s1 u_1} with s0, s1 in {1, -1}, and one of them has at least
|W| / 4 >= (c / 4) |U| points. -/

open EuclideanGeometry in
open scoped Classical in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R5_H2_R1_H2_R1.H1 := by
  intro c hc U W hWU hnz hcard
  let Wf : ℝ → ℝ → Finset ℝ² := fun s0 s1 => W.filter (fun u => 0 < s0 * u 0 ∧ 0 < s1 * u 1)
  have hcov : W ⊆ Wf 1 1 ∪ (Wf 1 (-1) ∪ (Wf (-1) 1 ∪ Wf (-1) (-1))) := by
    intro u hu
    obtain ⟨h0, h1⟩ := hnz u hu
    simp only [Wf, Finset.mem_union, Finset.mem_filter]
    rcases lt_or_gt_of_ne h0 with a | a <;> rcases lt_or_gt_of_ne h1 with b | b
    · aesop
    · aesop
    · aesop
    · aesop
  have hle : W.card ≤ (Wf 1 1).card + ((Wf 1 (-1)).card + ((Wf (-1) 1).card + (Wf (-1) (-1)).card)) :=
    (Finset.card_le_card hcov).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _)) _))
  have hle' : (W.card : ℝ) ≤ ((Wf 1 1).card : ℝ) + (((Wf 1 (-1)).card : ℝ) +
      (((Wf (-1) 1).card : ℝ) + ((Wf (-1) (-1)).card : ℝ))) := by exact_mod_cast hle
  have main : ∀ s0 s1 : ℝ, (s0 = 1 ∨ s0 = -1) → (s1 = 1 ∨ s1 = -1) →
      (c / 4) * (U.card : ℝ) ≤ ((Wf s0 s1).card : ℝ) →
      ∃ s0 s1 : ℝ, (s0 = 1 ∨ s0 = -1) ∧ (s1 = 1 ∨ s1 = -1) ∧
        ∃ W' : Finset ℝ², W' ⊆ W ∧ (c / 4) * (U.card : ℝ) ≤ W'.card ∧
          ∀ u ∈ W', 0 < s0 * u 0 ∧ 0 < s1 * u 1 :=
    fun s0 s1 h0 h1 h => ⟨s0, s1, h0, h1, Wf s0 s1, Finset.filter_subset _ _, h,
      fun u hu => (Finset.mem_filter.mp hu).2⟩
  by_cases h1 : (c / 4) * (U.card : ℝ) ≤ ((Wf 1 1).card : ℝ)
  · exact main 1 1 (Or.inl rfl) (Or.inl rfl) h1
  by_cases h2 : (c / 4) * (U.card : ℝ) ≤ ((Wf 1 (-1)).card : ℝ)
  · exact main 1 (-1) (Or.inl rfl) (Or.inr rfl) h2
  by_cases h3 : (c / 4) * (U.card : ℝ) ≤ ((Wf (-1) 1).card : ℝ)
  · exact main (-1) 1 (Or.inr rfl) (Or.inl rfl) h3
  by_cases h4 : (c / 4) * (U.card : ℝ) ≤ ((Wf (-1) (-1)).card : ℝ)
  · exact main (-1) (-1) (Or.inr rfl) (Or.inr rfl) h4
  grind
