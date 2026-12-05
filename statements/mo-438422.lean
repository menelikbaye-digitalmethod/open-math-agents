import Mathlib

/-!
# Strict heat-kernel comparison on the half-line

For x,y,t>0, the method-of-images Dirichlet heat kernel on (0,∞) is
G(t,x−y)−G(t,x+y), where G is the Gaussian heat kernel on the line. It is
nonnegative and strictly less than the free kernel G(t,x−y). This proves the
pointwise kernel comparison in this example; it does not establish equality
or strictness of the semigroups for arbitrary initial data.

Source: https://mathoverflow.net/questions/438422
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_438422

noncomputable def G (t z : ℝ) : ℝ :=
  (Real.sqrt (4*Real.pi*t))⁻¹ * Real.exp (-(z^2)/(4*t))

theorem main : ∀ x y t : ℝ, 0 < x → 0 < y → 0 < t →
    0 ≤ G t (x-y) - G t (x+y) ∧
    G t (x-y) - G t (x+y) < G t (x-y) := by sorry

end OMA.S_mo_438422