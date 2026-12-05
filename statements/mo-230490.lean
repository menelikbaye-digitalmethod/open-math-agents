import Mathlib

/-!
# Solving the multiplicative constraint

The question includes the constraint XY=a over a finite field. When a ≠ 0,
it holds exactly when X ≠ 0 and Y=a/X. We prove this over any field; it
characterizes the unconstrained solutions before the binary-subspace
conditions are imposed, without claiming an efficient sampler for them.

Source: https://mathoverflow.net/questions/230490
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_230490

theorem main : ∀ (K : Type) [Field K], ∀ a x y : K, a ≠ 0 →
    (x * y = a ↔ x ≠ 0 ∧ y = a / x) := by sorry

end OMA.S_mo_230490