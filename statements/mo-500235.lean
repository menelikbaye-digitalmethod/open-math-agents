import Mathlib

/-!
# Pullbacks of Lie algebroids 2.0
https://mathoverflow.net/questions/500235

Local-coordinate formulation on arbitrary base charts and bundle trivializations.
The fibre maps of the anchor and morphism are `a` and `φ`. The conclusion gives
smooth coefficients of the lifted bundle morphism and pointwise uniqueness,
so the local lifts agree on overlaps. Only values on the chart domain matter.
-/
namespace OMA.S_mo_500235
open Set
open scoped ContDiff

theorem main :
    ∀ (N M F E : Type) [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]
      [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
      [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
      [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (U : Set N) (V : Set M) (f : N → M) (a : M → E →L[ℝ] M) (φ : N → F →L[ℝ] E),
      IsOpen U → IsOpen V → MapsTo f U V → InjOn f U → ContDiffOn ℝ ∞ f U →
      ContDiffOn ℝ ∞ a V → ContDiffOn ℝ ∞ φ U →
      (∀ x ∈ U, Function.Injective (fderiv ℝ f x)) →
      (∀ x ∈ U, ∀ v, a (f x) (φ x v) ∈ range (fderiv ℝ f x)) →
      ∃ L : N → F →L[ℝ] N, ContDiffOn ℝ ∞ L U ∧
        ∀ x ∈ U, ∀ v w, fderiv ℝ f x w = a (f x) (φ x v) ↔ w = L x v := by
  sorry

end OMA.S_mo_500235
