import Mathlib

/-!
# Direct uniqueness of integral curves of a Lipschitz vector field

Source: https://mathoverflow.net/questions/361420

Two integral curves of a Lipschitz vector field on an open subset of Euclidean
space that start at the same point agree throughout their common time interval.
The proof uses a differential inequality for the difference of the curves.
-/

namespace OMA.S_mo_361420

open scoped NNReal
open Set

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

theorem main :
    ∀ (n : ℕ) (U : Set (Space n)) (_ : IsOpen U) (V : Space n → Space n)
      (K : ℝ≥0) (_ : LipschitzOnWith K V U) (ε : ℝ) (_ : 0 < ε)
      (p : Space n) (_ : p ∈ U) (f g : ℝ → Space n),
      (∀ t ∈ Ioo (-ε) ε, f t ∈ U ∧ HasDerivAt f (V (f t)) t) →
      (∀ t ∈ Ioo (-ε) ε, g t ∈ U ∧ HasDerivAt g (V (g t)) t) →
      f 0 = p → g 0 = p → EqOn f g (Ioo (-ε) ε) := by
  sorry

end OMA.S_mo_361420
