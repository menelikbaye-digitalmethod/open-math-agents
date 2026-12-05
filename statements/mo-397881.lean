import Mathlib

/-!
# Convexity criterion for a fan support

A set closed under nonnegative scalar multiplication is convex exactly when
it is closed under addition. The support of a fan of real polyhedral cones
has the scaling property, so this reduces its convexity test to addition
closure. This does not give a complexity bound or a full algorithm.

Source: https://mathoverflow.net/questions/397881
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_397881

theorem main : ∀ (V : Type*) [AddCommGroup V] [Module ℝ V] (S : Set V),
  (∀ (r : ℝ), 0 ≤ r → ∀ x ∈ S, r • x ∈ S) →
  (Convex ℝ S ↔ ∀ x ∈ S, ∀ y ∈ S, x+y ∈ S) := by sorry

end OMA.S_mo_397881