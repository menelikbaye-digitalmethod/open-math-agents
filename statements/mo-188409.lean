import Mathlib

/-! # SIRS Stability Analysis
https://mathoverflow.net/questions/188409

Equilibria, spectrum of the linearization, and a nonlinear Lyapunov function for the nonnegative population dynamics at and below threshold.
-/
namespace OMA.S_mo_188409

abbrev State := Fin 4 → ℝ
noncomputable def field (a b z r : ℝ) (x : State) : State :=
  ![-a*x 0*x 1 + z*x 2, a*x 0*x 1-b*x 1-r*x 1, b*x 1-z*x 2, r*x 1]
noncomputable def J (a b z r s : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0,-a*s,z,0; 0,a*s-b-r,0,0; 0,b,-z,0; 0,r,0,0]
noncomputable def energy (a b r s d : ℝ) (x : State) : ℝ :=
  (x 0+x 1+x 2-s)^2 + 2*r/a*x 1 + r/b*(x 2)^2 +
    (x 0+x 1+x 2+x 3-s-d)^2

open Polynomial in
theorem main : ∀ a b z r : ℝ, 0 < a → 0 < b → 0 < z → 0 < r →
    (∀ x : State, field a b z r x = 0 ↔ x 1 = 0 ∧ x 2 = 0) ∧
    ∀ s d : ℝ, 0 ≤ s → 0 ≤ d →
    (∀ h : State, field a b z r (![s,0,0,d] + h) =
      (J a b z r s).mulVec h + ![-a*h 0*h 1,a*h 0*h 1,0,0]) ∧
    (J a b z r s).charpoly = X^2 * (X+C z) * (X-C (a*s-b-r)) ∧
    (a*s ≤ b+r →
      (∀ x : State, 0 ≤ x 1 → 0 ≤ energy a b r s d x ∧
        (energy a b r s d x = 0 ↔ x = ![s,0,0,d])) ∧
      ∀ (x : ℝ → State) (t : ℝ), (∀ i, HasDerivAt (fun u => x u i) (field a b z r (x t) i) t) →
        0 ≤ x t 1 → 0 ≤ x t 2 → deriv (fun u => energy a b r s d (x u)) t ≤ 0) := by
  sorry
end OMA.S_mo_188409
