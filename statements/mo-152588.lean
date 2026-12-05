import Mathlib

/-!
# The modular curve X_0(11) is not a CM elliptic curve

The question asks which modular curves X_0(N) have complex multiplication and mentions
that "the only one which comes to my mind is N = 11 (if I am not mistaken X_0(11) is a CM
elliptic curve)". This statement formalizes a check of that example: X_0(11) is the elliptic
curve y^2 + y = x^3 - x^2 - 10 x - 20 (Cremona 11a1) over Q, with discriminant -11^5, c4 = 496
and j-invariant c4^3 / Delta = -122023936 / 161051, which is not an integer. An elliptic curve
over Q with complex multiplication has an integral j-invariant, so this j-invariant shows
the curve is not CM (that last implication is background knowledge and is not part of the
formal statement; the formal statement is the exact computation of the invariants and the
non-integrality of j). The classification question itself is not formalized.

Source: https://mathoverflow.net/questions/152588
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_152588

/-- The Weierstrass curve `y^2 + y = x^3 - x^2 - 10 x - 20` over `Q` (a model of `X_0(11)`). -/
def X0_11 : WeierstrassCurve ℚ := ⟨0, -1, 1, -10, -20⟩

theorem main : X0_11.c₄ = 496 ∧ X0_11.Δ = -161051 ∧
    X0_11.c₄ ^ 3 / X0_11.Δ = -122023936 / 161051 ∧
    ¬ ∃ n : ℤ, X0_11.c₄ ^ 3 / X0_11.Δ = (n : ℚ) := by
  sorry

end OMA.S_mo_152588
