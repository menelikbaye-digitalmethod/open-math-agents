import Mathlib
/-! # When is a finite matrix a good approximate representation of an operator?
https://mathoverflow.net/questions/36409

For a bounded real Hilbert-space operator, the Gram system identifies its compressed matrix. Trial-space accuracy is measured by leakage; accuracy on arbitrary densities additionally requires control of the discarded input. The global operator-norm criterion is included separately from the trial-space criterion. -/
namespace OMA.S_mo_36409
 theorem main : ∀ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
 (V : Submodule ℝ H) [FiniteDimensional ℝ V] {n : ℕ} (b : Module.Basis (Fin n) ℝ V) (A : H →L[ℝ] H),
 let P := V.starProjection
 let G : Matrix (Fin n) (Fin n) ℝ := fun i j => inner ℝ (b i : H) (b j : H)
 let J : Matrix (Fin n) (Fin n) ℝ := fun i j => inner ℝ (b i : H) (A (b j))
 let C : Matrix (Fin n) (Fin n) ℝ := fun i j => b.repr (V.orthogonalProjectionOnto (A (b j))) i
 G * C = J ∧
 (∀ ε : ℝ, 0 ≤ ε → (‖(A - P.comp A).comp P‖ ≤ ε ↔ ∀ x ∈ V, ‖A x - P (A x)‖ ≤ ε * ‖x‖)) ∧
 (∀ x : H, ‖A x - P (A (P x))‖ ≤ ‖A‖ * ‖x - P x‖ + ‖(A - P.comp A).comp P‖ * ‖x‖) ∧
 (∀ ε : ℝ, 0 ≤ ε → (‖A - (P.comp A).comp P‖ ≤ ε ↔ ∀ x : H, ‖A x - P (A (P x))‖ ≤ ε * ‖x‖)) := by sorry
end OMA.S_mo_36409
