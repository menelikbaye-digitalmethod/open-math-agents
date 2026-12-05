import Mathlib

/-! # Certain partial integrations in quantum mechanics
Source: https://mathoverflow.net/questions/134256

A natural sufficient function space is the Schwartz space of smooth rapidly
decreasing wavefunctions. The first assertion applies to Aψ and Bψ whenever
these belong to this space (in particular for operators preserving it).
The second assertion is the kinetic-energy integration by parts for ψ itself.
No boundary limit or integrability assumption is imposed: these follow from
Schwartz regularity.
-/
namespace OMA.S_mo_134256
open MeasureTheory

theorem main :
    (∀ f g : SchwartzMap ℝ ℂ,
      (∫ x : ℝ, star (f x) * deriv (fun y => g y) x) =
        -(∫ x : ℝ, star (deriv (fun y => f y) x) * g x)) ∧
    (∀ ψ : SchwartzMap ℝ ℂ,
      (∫ x : ℝ, star (ψ x) * deriv (deriv (fun y => ψ y)) x) =
        -(∫ x : ℝ, star (deriv (fun y => ψ y) x) * deriv (fun y => ψ y) x)) := by
  sorry
end OMA.S_mo_134256
