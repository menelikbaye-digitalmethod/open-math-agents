import Mathlib
/-! # Conformally mapping around an interior spatial tree
https://mathoverflow.net/questions/476454

A disk obstruction to the proposed composition: a tree contained in a disk strictly inside the upper half-plane cannot be cut out by a biholomorphism. The proof only needs one missing point at the disk center and its surrounding circle in the target. -/
namespace OMA.S_mo_476454

def H : Set ℂ := {z | 0 < z.im}

theorem main : ∀ (K : Set ℂ) (c : ℂ) (r : ℝ), IsClosed K → c ∈ K → 0 < r → r < c.im → K ⊆ Metric.ball c r →
 ¬ ∃ f g : ℂ → ℂ, DifferentiableOn ℂ f H ∧ DifferentiableOn ℂ g (H \ K) ∧ Set.MapsTo f H (H \ K) ∧ Set.MapsTo g (H \ K) H ∧ Set.RightInvOn g f (H \ K) := by sorry
end OMA.S_mo_476454
