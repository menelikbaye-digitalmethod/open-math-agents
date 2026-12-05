import Mathlib

/-! Source: https://mathoverflow.net/questions/453931 -/

namespace OMA.S_mo_453931

open Polynomial

/-- Over any topological parameter space, real-rooted monic polynomials of
fixed degree admit continuous ordered root functions, counting multiplicity.
In particular continuous Hermitian matrix families admit continuous ordered
eigenvalues, including for a multivariate real parameter. -/
theorem main :
    ∀ (T : Type) [TopologicalSpace T] (n : ℕ),
      (∀ p : T → ℂ[X],
        (∀ w : ℂ, Continuous (fun t => (p t).eval w)) →
        (∀ t, ∃ r : Fin n → ℝ, p t = ∏ i, (X - C (r i : ℂ))) →
        ∃ r : T → Fin n → ℝ, Continuous r ∧
          (∀ t, Antitone (r t)) ∧ ∀ t, p t = ∏ i, (X - C (r t i : ℂ))) ∧
      (∀ a : T → Matrix (Fin n) (Fin n) ℂ, Continuous a →
        (∀ t, (a t).IsHermitian) →
        ∃ r : T → Fin n → ℝ, Continuous r ∧
          (∀ t, Antitone (r t)) ∧ ∀ t, (a t).charpoly = ∏ i, (X - C (r t i : ℂ))) := by sorry

end OMA.S_mo_453931
