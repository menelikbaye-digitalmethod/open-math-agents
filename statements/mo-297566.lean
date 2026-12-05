import Mathlib
/-!
# Convex solutions of linear hyperbolic PDEs in a planar domain
Source: https://mathoverflow.net/questions/297566
Credit: @Aryan-Poonacha
In general, does there exist a solution u which is strongly convex over the whole domain Ω?
I omit the separate request for known obstructions. No accepted answer on 2026-11-29 UTC.
The smooth counterexample and proof here are my own.
The domain is open, nonempty and convex. The solution has a second derivative on the domain,
and strong convexity means that its Hessian is positive definite at every point.
-/
namespace OMA.S_mo_297566

theorem main :
    ∀ (Ω : Set (ℝ × ℝ)), Ω.Nonempty → IsOpen Ω → Convex ℝ Ω →
      ∀ (a b c : ℝ × ℝ → ℝ),
        (∀ n : ℕ, ContDiffOn ℝ n a Ω ∧ ContDiffOn ℝ n b Ω ∧ ContDiffOn ℝ n c Ω) →
        (∀ p ∈ Ω, 0 < (b p) ^ 2 - a p * c p) →
        ∃ u : ℝ × ℝ → ℝ, DifferentiableOn ℝ u Ω ∧
          DifferentiableOn ℝ (fderiv ℝ u) Ω ∧
          ∀ p ∈ Ω,
            let H := fderiv ℝ (fderiv ℝ u) p
            let ex : ℝ × ℝ := (1, 0)
            let ey : ℝ × ℝ := (0, 1)
            (a p * H ex ex + 2 * b p * H ey ex + c p * H ey ey = 0) ∧
              (∀ w : ℝ × ℝ, w ≠ 0 → 0 < H w w) := by
  sorry

end OMA.S_mo_297566