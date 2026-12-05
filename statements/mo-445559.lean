import Mathlib

/-!
# Centrally symmetric lattice polytopes with one interior lattice point

Source: https://mathoverflow.net/questions/445559
Credit: @marcusbuffett

A finite centrally symmetric set of lattice points generates the polytope.
A translated unimodular image is contained in the unit cube exactly when
all its generating points have each transformed coordinate in [-1,1].
-/
namespace OMA.S_mo_445559

abbrev Z4 := Fin 4 → ℤ
abbrev R4 := Fin 4 → ℝ
def liftZ (z : Z4) : R4 := fun i => z i
def poly (V : Finset Z4) := convexHull ℝ (liftZ '' (V : Set Z4))

theorem main : ∃ V : Finset Z4, (∀ z ∈ V, -z ∈ V) ∧
    (∀ z : Z4, liftZ z ∈ interior (poly V) ↔ z = 0) ∧
    ¬ ∃ (A : Matrix (Fin 4) (Fin 4) ℤ) (t : Z4), IsUnit A.det ∧
      ∀ z ∈ V, ∀ i, |A.mulVec z i + t i| ≤ 1 := by sorry

end OMA.S_mo_445559
