import Mathlib

/-!
# Timed rotations of boost-symmetric Heisenberg surfaces

Samuël Borza, Andrea Pinamonti, and Omar Zoghlami, *Constant mean curvature surfaces
in the sub-Lorentzian Heisenberg group*, Proposition 3.2.
https://arxiv.org/abs/2605.31397

The surface is the image of the parametrization in (20), with both parameters
ranging over the reals. Every timed rotation sends the surface with parameters
(c, d) onto the surface with parameters (c, -d).
-/

namespace OMA.S_arxiv_2605_31397

noncomputable def surface (c d : ℝ) (p : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (Real.cosh (p.1 + p.2) + c * Real.cosh p.2 + d * Real.sinh p.2,
   Real.sinh (p.1 + p.2) + c * Real.sinh p.2 + d * Real.cosh p.2,
   (p.1 + c * Real.sinh p.1 - d * Real.cosh p.1 + d) / 2)

noncomputable def timedRotation (v : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1 * Real.cosh v + p.2.1 * Real.sinh v,
   -(p.1 * Real.sinh v + p.2.1 * Real.cosh v),
   -p.2.2)

theorem main : ∀ c d v : ℝ,
    timedRotation v '' Set.range (surface c d) = Set.range (surface c (-d)) := by
  sorry

end OMA.S_arxiv_2605_31397
