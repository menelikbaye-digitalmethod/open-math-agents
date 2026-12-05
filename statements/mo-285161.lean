import Mathlib
/-! # Do all symmetries of a Kähler quotient come from the original space?
https://mathoverflow.net/questions/285161

Use the open flat Kähler manifold ℂ² minus the origin. The circle acts by
rotation in the second coordinate; its Hamiltonian is (|w|²-1)/2
(up to moment-map sign convention). At zero its orbits are exactly the
fibers of (z,w) ↦ z, and the horizontal first coordinate has the usual
flat Hermitian metric. We exhibit a holomorphic isometry of this reduced
plane not induced even by a distance-preserving ambient lift.
-/
namespace OMA.S_mo_285161
abbrev M := {p : ℂ × ℂ // p ≠ (0,0)}
def sq (p q : M) : ℝ := Complex.normSq (p.val.1-q.val.1) + Complex.normSq (p.val.2-q.val.2)
noncomputable def moment (p : M) : ℝ := (Complex.normSq p.val.2 - 1)/2
theorem main : ∃ f : ℂ ≃ ℂ, Differentiable ℂ f ∧ Isometry f ∧
  ¬ ∃ F : M ≃ M, (∀ p q, sq (F p) (F q) = sq p q) ∧
    (∀ p, moment p = 0 → moment (F p) = 0 ∧ (F p).val.1 = f p.val.1) := by sorry
end OMA.S_mo_285161
