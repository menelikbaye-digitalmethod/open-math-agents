import Mathlib
/-! # What is known about topological equivalence of polynomial dynamical systems on two different domains in R^n?
https://mathoverflow.net/questions/219791

Positive orthant, oriented orbital equivalence in differential form. Allow rational fields without poles (polynomials have denominator one).
-/
namespace OMA.S_mo_219791
open MvPolynomial
abbrev V (n : ℕ) := Fin n → ℝ
def U (n : ℕ) : Set (V n) := {y | ∀ i, 0 < y i}
noncomputable def h {n} (y : V n) : V n := fun i => y i - 1 / y i
theorem main : ∀ (n : ℕ) (P Q : Fin n → MvPolynomial (Fin n) ℝ), (∀ x i, eval x (Q i) ≠ 0) →
 (∃ e : U n ≃ₜ V n, ∀ y, e y = h y.val) ∧
 ∃ (G : Fin n → MvPolynomial (Fin n) ℝ) (s : V n → ℝ), ContinuousOn s (U n) ∧ ∀ y ∈ U n, 0 < s y ∧ ∀ i,
 HasDerivAt (fun t : ℝ => h (fun j => y j + t * eval y (G j)) i) (s y * (eval (h y) (P i) / eval (h y) (Q i))) 0 := by sorry
end OMA.S_mo_219791
