import Mathlib

namespace OMA.S_mo_309376
open scoped ContDiff

/-- Coefficients of two-forms in an oriented orthonormal coframe, ordered
01,02,03,12,13,23. -/
abbrev TwoForm := Fin 6 → ℝ
/-- Coefficients of three-forms ordered 012,013,023,123. -/
abbrev ThreeForm := Fin 4 → ℝ
abbrev OneForm := Fin 4 → ℝ

/-- The Hodge star on two-forms in an oriented orthonormal coframe. -/
def hodge (a : TwoForm) : TwoForm := ![a 5, -a 4, a 3, a 2, -a 1, a 0]

/-- The exterior product of a two-form and a one-form. -/
def wedge (a : TwoForm) (v : OneForm) : ThreeForm :=
  ![a 0 * v 2 - a 1 * v 1 + a 3 * v 0,
    a 0 * v 3 - a 2 * v 1 + a 4 * v 0,
    a 1 * v 3 - a 2 * v 2 + a 5 * v 0,
    a 3 * v 3 - a 4 * v 2 + a 5 * v 1]

/--
Does Λ²₊ generate a differential ideal for a self-dual 4-manifold?
Source: https://mathoverflow.net/questions/309376

In fact no curvature hypothesis is needed: the degree-three part of the
ideal is ALL three-forms. This is stated in local oriented orthonormal
coframe coefficients. The coframe need not be a coordinate coframe.
For every smooth field of three-forms there are smooth self-dual two-form
and one-form fields whose wedge equals it. Thus this applies, in particular,
to dα for a smooth self-dual α. This local assertion is the requested
bundle inclusion; local expressions also patch by partitions of unity.
The stronger statement avoids needing to encode curvature or d.
-/
theorem main :
    ∀ β : (Fin 4 → ℝ) → ThreeForm,
    ∀ U : Set (Fin 4 → ℝ),
    ContDiffOn ℝ ∞ β U →
    ∃ a : (Fin 4 → ℝ) → TwoForm,
    ∃ v : (Fin 4 → ℝ) → OneForm,
      ContDiffOn ℝ ∞ a U ∧ ContDiffOn ℝ ∞ v U ∧
      (∀ x, hodge (a x) = a x) ∧ (∀ x, wedge (a x) (v x) = β x) := by
  sorry
end OMA.S_mo_309376
