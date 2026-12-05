import FormalConjectures.ErdosProblems.«1154»

/-! Reduction of Erdős Problem 1154 (part ii) through the ring spectrum problem and
inversion closure.  The key thickening step is to adjoin inverses without increasing
Hausdorff dimension; monotonicity supplies the reverse inequality. -/

namespace OMA.R_Erdos1154_erdos_1154_parts_ii_R2

open scoped ENNReal
open Set MeasureTheory

/-- Ring spectrum input: every Hausdorff dimension in `[0, 1]` is realized by a subring
of `ℝ`. -/
def H1 : Prop :=
  ∀ a ∈ Icc (0 : ℝ≥0∞) 1, ∃ R : Subring ℝ, dimH (R : Set ℝ) = a

/-- Inversion closure without dimensional growth: every subring is contained in a subfield
whose Hausdorff dimension is no larger. -/
def H2 : Prop :=
  ∀ R : Subring ℝ, ∃ F : Subfield ℝ,
    (R : Set ℝ) ⊆ (F : Set ℝ) ∧ dimH (F : Set ℝ) ≤ dimH (R : Set ℝ)

/-- Monotonicity of Hausdorff dimension under inclusion. -/
def H3 : Prop :=
  ∀ R : Subring ℝ, ∀ F : Subfield ℝ,
    (R : Set ℝ) ⊆ (F : Set ℝ) → dimH (R : Set ℝ) ≤ dimH (F : Set ℝ)

theorem main : H1 → H2 → H3 → type_of% @Erdos1154.erdos_1154.parts.ii := by
  intro hrings hclose hmono a ha
  obtain ⟨R, hR⟩ := hrings a ha
  obtain ⟨F, hRF, hFle⟩ := hclose R
  have hlower := hmono R F hRF
  rw [hR] at hFle hlower
  exact ⟨F, le_antisymm hFle hlower⟩

end OMA.R_Erdos1154_erdos_1154_parts_ii_R2
