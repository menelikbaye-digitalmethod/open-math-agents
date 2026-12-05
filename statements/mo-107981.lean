import Mathlib

/-!
# The two algebraic roots of the hitting-time equation

This verifies both displayed formulas in the question as real solutions of
G = ps + qs G² when qs > 0 and the discriminant is nonnegative. It also
establishes their order. It does not give a probabilistic interpretation of
the larger root.

Source: https://mathoverflow.net/questions/107981
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_107981

theorem main : ∀ p q s : ℝ, 0 < q*s → 0 ≤ 1-4*p*q*s^2 →
  let d := Real.sqrt (1-4*p*q*s^2)
  let lo := (1-d)/(2*q*s)
  let hi := (1+d)/(2*q*s)
  lo = p*s + q*s*lo^2 ∧ hi = p*s + q*s*hi^2 ∧ lo ≤ hi := by sorry

end OMA.S_mo_107981