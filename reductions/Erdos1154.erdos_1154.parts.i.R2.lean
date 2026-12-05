import FormalConjectures.ErdosProblems.«1154»

/-! Reduction of Erdős Problem 1154 (part i) through the Erdős–Volkmann additive-group
spectrum and the multiplicative thickening problem.  The ring closure must be performed
without increasing Hausdorff dimension; monotonicity then gives equality. -/

namespace OMA.R_Erdos1154_erdos_1154_parts_i_R2

open scoped ENNReal
open Set MeasureTheory

/-- Erdős–Volkmann additive-group spectrum: every Hausdorff dimension in `[0, 1]` is realized
by an additive subgroup of `ℝ`. -/
def H1 : Prop :=
  ∀ a ∈ Icc (0 : ℝ≥0∞) 1, ∃ G : AddSubgroup ℝ, dimH (G : Set ℝ) = a

/-- Multiplicative thickening without dimensional growth: every additive subgroup is contained
in a subring whose Hausdorff dimension is no larger. -/
def H2 : Prop :=
  ∀ G : AddSubgroup ℝ, ∃ R : Subring ℝ,
    (G : Set ℝ) ⊆ (R : Set ℝ) ∧ dimH (R : Set ℝ) ≤ dimH (G : Set ℝ)

/-- Monotonicity of Hausdorff dimension under inclusion. -/
def H3 : Prop :=
  ∀ G : AddSubgroup ℝ, ∀ R : Subring ℝ,
    (G : Set ℝ) ⊆ (R : Set ℝ) → dimH (G : Set ℝ) ≤ dimH (R : Set ℝ)

theorem main : H1 → H2 → H3 → type_of% @Erdos1154.erdos_1154.parts.i := by
  intro hgroups hclose hmono a ha
  obtain ⟨G, hG⟩ := hgroups a ha
  obtain ⟨R, hGR, hRle⟩ := hclose G
  have hlower := hmono G R hGR
  rw [hG] at hRle hlower
  exact ⟨R, le_antisymm hRle hlower⟩

end OMA.R_Erdos1154_erdos_1154_parts_i_R2
