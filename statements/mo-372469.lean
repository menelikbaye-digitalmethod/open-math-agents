import Mathlib

/-!
# Angles of identical and opposite images

Source: https://mathoverflow.net/questions/372469

Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.

For any nonzero real inner-product vector v, the angle between v and
itself is zero, while the angle between v and -v is π. Thus, in the
question, the cases y=x and y=-x have deterministic angles whenever Wx
is nonzero. No assertion is made here about the probability that Wx=0
or about the general Gaussian angle distribution.
-/
open scoped InnerProductSpace

namespace OMA.S_mo_372469

theorem main : ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (v : E) (hv : v ≠ 0),
    Real.arccos (⟪v, v⟫_ℝ / (‖v‖ * ‖v‖)) = 0 ∧
    Real.arccos (⟪v, -v⟫_ℝ / (‖v‖ * ‖-v‖)) = Real.pi := by
  sorry
end OMA.S_mo_372469
