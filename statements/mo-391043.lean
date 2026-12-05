import Mathlib

/-!
# Density of weak-star support points

Source: https://mathoverflow.net/questions/391043
Credit: @Aryan-Poonacha

The author asks for a proof: Let X be a Banach space, D ⊆ X* a
weak-star closed, convex set with nonempty interior. Then the weak-star
support points of D are dense in ∂D. No ask is omitted.
There was no accepted answer on 2026-11-29 UTC. Tomer proposed an
affirmative argument on 2021-04-26 and noted a gap. The formalization
here uses a separate cone argument. The ordered evaluations are real.
Interior, boundary and density refer to the norm topology of the dual.
-/

namespace OMA.S_mo_391043

theorem main : ∀ (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (D : Set (X →L[ℝ] ℝ)),
    IsClosed ((fun f : WeakDual ℝ X => (show X →L[ℝ] ℝ from f)) ⁻¹' D) →
    Convex ℝ D → (interior D).Nonempty →
    closure {f : X →L[ℝ] ℝ | f ∈ D ∧ ∃ x : X, x ≠ 0 ∧ ∀ g ∈ D, g x ≤ f x} =
      frontier D := by
  sorry

end OMA.S_mo_391043
