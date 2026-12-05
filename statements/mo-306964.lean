import Mathlib

/-! # Quotient by a non-free action of a Lie group and manifolds with corners
https://mathoverflow.net/questions/306964

Counterexample to the fixed-point/boundary picture: the half-turn of the
complex plane. Squaring realizes the ordinary plane as the topological
orbit space, including at the image of the unique fixed point. -/
namespace OMA.S_mo_306964

theorem main :
    ContDiff ℝ ⊤ (fun z : ℂ => -z) ∧
    Function.Involutive (fun z : ℂ => -z) ∧
    (∀ z : ℂ, -z = z ↔ z = 0) ∧
    Topology.IsQuotientMap (fun z : ℂ => z ^ 2) ∧
    (∀ z w : ℂ, z ^ 2 = w ^ 2 ↔ z = w ∨ z = -w) := by sorry
end OMA.S_mo_306964
