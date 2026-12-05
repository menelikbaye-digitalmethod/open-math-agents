import Mathlib

/-!
# A signature obstruction for the two-dimensional metrics

The real quadratic forms −t²+z² and t²+z² cannot be related by a real
linear isometry. This is the tangent-space signature obstruction relevant
to Lorentzian AdS₂ versus the Riemannian hyperbolic plane. The geometric
identification of either metric and their symmetry groups is not formalized.

Source: https://mathoverflow.net/questions/337202
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_337202

theorem main : ∀ a b c d : ℝ,
  -a^2+c^2=1 → -b^2+d^2=1 → -a*b+c*d=0 → False := by sorry

end OMA.S_mo_337202