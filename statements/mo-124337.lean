import Mathlib

/-!
Source: https://mathoverflow.net/questions/124337
Formalization: AI-generated with Codex, submitted by @Genbox.

For M = F₂² and q(x,y) = xy, the largest subset of the null quadric whose
polar pairing is nonzero on distinct pairs has cardinality two. This gives
an exact finite example of the requested extremal problem, not a general
bound for other modules and quadratic forms.
-/
namespace OMA.S_mo_124337

def good (S : Finset (ZMod 2 × ZMod 2)) : Prop :=
  (∀ u ∈ S, u.1*u.2 = 0) ∧
  (∀ u ∈ S, ∀ v ∈ S, u ≠ v → u.1*v.2 + u.2*v.1 ≠ 0)

theorem main : (∀ S, good S → S.card ≤ 2) ∧ ∃ S, good S ∧ S.card = 2 := by
  sorry

end OMA.S_mo_124337