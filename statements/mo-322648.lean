import Mathlib

/-! # Vector bundle endomorphism diffeomorphism invariant?
Source: https://mathoverflow.net/questions/322648

Counterexample on the flat circle `ℝ/(2πℤ)` in its covering coordinate. Sections of the trivial real line are smooth periodic functions. The unit parallel vector field is `d/dx`; under a smooth change of covering coordinate `x=h(t)` it becomes `(1/h') d/dt`. Thus the connection Laplacian and any zero-order endomorphism term transform covariantly, while the coefficient of the endomorphism need not be invariant under a diffeomorphism.
-/
namespace OMA.S_mo_322648

open scoped ContDiff

noncomputable def D (a u : ℝ → ℝ) (x : ℝ) := deriv u x / a x

noncomputable def P (a E u : ℝ → ℝ) (x : ℝ) := -D a (D a u) x + E x * u x

theorem main : ∃ (E phi psi : ℝ → ℝ),
    ContDiff ℝ ∞ E ∧ Function.Periodic E (2 * Real.pi) ∧
    (∀ h u : ℝ → ℝ, ContDiff ℝ ∞ h → (∀ x, deriv h x ≠ 0) → ContDiff ℝ ∞ u →
      P (deriv h) (E ∘ h) (u ∘ h) = (P (fun _ => 1) E u) ∘ h) ∧
    ContDiff ℝ ∞ phi ∧ ContDiff ℝ ∞ psi ∧
    (∀ x, phi (x + 2 * Real.pi) = phi x + 2 * Real.pi) ∧
    (∀ x, psi (x + 2 * Real.pi) = psi x + 2 * Real.pi) ∧
    Function.LeftInverse psi phi ∧ Function.RightInverse psi phi ∧
    ∃ x, E (phi x) ≠ E x := by sorry

end OMA.S_mo_322648
