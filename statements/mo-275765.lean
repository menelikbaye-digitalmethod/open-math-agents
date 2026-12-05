import Mathlib
/-! # Question about Nash functions
https://mathoverflow.net/questions/275765

Global finiteness of the Lagrange system for a smooth polynomial complete intersection, on a neighborhood of the zero set. We allow shrinking the neighborhood.
-/
namespace OMA.S_mo_275765
open MvPolynomial
abbrev Pt (n : ℕ) := Fin n → ℝ
noncomputable def grad {n : ℕ} (f : MvPolynomial (Fin n) ℝ) (x : Pt n) : Pt n := fun j => eval x (pderiv j f)
def zeros {n r : ℕ} (F : Fin r → MvPolynomial (Fin n) ℝ) : Set (Pt n) := {x | ∀ i, eval x (F i) = 0}
def sols {n r : ℕ} (F : Fin r → MvPolynomial (Fin n) ℝ) (p : Pt n) : Set (Pt n × Pt r) := {s | s.1 ∈ zeros F ∧ ∀ j, s.1 j - p j = ∑ i, s.2 i * grad (F i) s.1 j}
theorem main : ∀ (n r : ℕ), 0 < r → r < n → ∀ (F : Fin r → MvPolynomial (Fin n) ℝ), (zeros F).Nonempty → (∀ x ∈ zeros F, LinearIndependent ℝ (fun i => grad (F i) x)) → ∃ U : Set (Pt n), IsOpen U ∧ zeros F ⊆ U ∧ ∀ p ∈ U, (sols F p).Finite := by sorry
end OMA.S_mo_275765
