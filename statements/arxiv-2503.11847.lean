import Mathlib

/-!
# Front-wheel radius of the polar square-root spiral

Stan Wagon, *A Spiral Bicycle Track that Can Be Traced by a Unicycle*,
the formula for R₀ immediately before Theorem 1.
https://arxiv.org/abs/2503.11847

The rear track starts at parameter 2π. One unit along its forward tangent,
the front-wheel radius depends on the parameter via the displayed formula.
-/

namespace OMA.S_arxiv_2503_11847

noncomputable def rearRadius (t : ℝ) : ℝ := Real.sqrt (t / (2 * Real.pi))
noncomputable def rearX (t : ℝ) : ℝ := rearRadius t * Real.cos t
noncomputable def rearY (t : ℝ) : ℝ := rearRadius t * Real.sin t

noncomputable def frontRadius (t : ℝ) : ℝ :=
  let dx := deriv rearX t
  let dy := deriv rearY t
  let speed := Real.sqrt (dx^2 + dy^2)
  Real.sqrt ((rearX t + dx / speed)^2 + (rearY t + dy / speed)^2)

theorem main : ∀ t : ℝ, 2 * Real.pi ≤ t →
    frontRadius t =
      Real.sqrt (1 + t / (2 * Real.pi) +
        Real.sqrt (2 * t / Real.pi) / Real.sqrt (1 + 4*t^2)) := by
  sorry

end OMA.S_arxiv_2503_11847
