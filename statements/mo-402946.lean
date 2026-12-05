import Mathlib
/-! # Dynamical phenomena first arising above dimension three
https://mathoverflow.net/questions/402946

A Euclidean fluid-kinematic example: at some point the vorticity two-form
has a nonsingular restriction to a four-plane (two simultaneous independent
planes of instantaneous rotation). We use its four-dimensional Pfaffian and exhibit an open first-jet condition.
-/
namespace OMA.S_mo_402946
abbrev E (n : ℕ) := Fin n → ℝ
abbrev J (n : ℕ) := E n →L[ℝ] E n
noncomputable def vort {n : ℕ} (A : J n) (v : Fin 4 → E n) (i j : Fin 4) : ℝ := ∑ k, (A (v i) k * v j k - A (v j) k * v i k)
noncomputable def pf {n : ℕ} (A : J n) (v : Fin 4 → E n) := let w := vort A v; w 0 1 * w 2 3 - w 0 2 * w 1 3 + w 0 3 * w 1 2
def rotates {n : ℕ} (F : E n → E n) := ∃ x v, LinearIndependent ℝ v ∧ pf (fderiv ℝ F x) v ≠ 0
theorem main : (∀ n < 4, ∀ F : E n → E n, ¬ rotates F) ∧ (∀ n ≥ 4, ∃ (F : E n → E n) (U : Set (J n)), ContDiff ℝ 1 F ∧ IsOpen U ∧ fderiv ℝ F 0 ∈ U ∧ ∀ G : E n → E n, ContDiff ℝ 1 G → fderiv ℝ G 0 ∈ U → rotates G) := by sorry
end OMA.S_mo_402946
