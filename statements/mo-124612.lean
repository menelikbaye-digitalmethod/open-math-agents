import Mathlib

/-!
# Decoupled coordinate of the infinite ODE system

When φ=0 and a coordinate starts at 1, its solution is exp(−bt). This
checks its derivative and its exact finite-time logarithmic growth rate −b.
No infinite-dimensional well-posedness or route to chaos is claimed.

Source: https://mathoverflow.net/questions/124612
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_124612

theorem main : ∀ b t : ℝ, 0 < b →
  HasDerivAt (fun s : ℝ => Real.exp (-b*s)) (-b*Real.exp (-b*t)) t ∧
  (t ≠ 0 → Real.log |Real.exp (-b*t)| / t = -b) := by sorry

end OMA.S_mo_124612