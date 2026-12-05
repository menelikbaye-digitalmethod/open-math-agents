import Mathlib
/-!
# Euclidean parallel-curvature comparison
The principal curvature of a parallel hypersurface at signed distance t is
κ/(1+tκ). It solves the Riccati equation k'=-k². If its initial curvature
is at least ε>0 and t≥0, it is bounded below by (t+1/ε)⁻¹; this is the
scalar curvature comparison underlying the distance-Hessian bound in the
question.
Source: https://mathoverflow.net/questions/431828
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_431828

noncomputable def parallel (κ t : ℝ) : ℝ := κ/(1+t*κ)

theorem main : ∀ ε κ t : ℝ, 0 < ε → ε ≤ κ → 0 ≤ t →
  HasDerivAt (parallel κ) (-(parallel κ t)^2) t ∧
  (t + 1/ε)⁻¹ ≤ parallel κ t := by sorry
end OMA.S_mo_431828