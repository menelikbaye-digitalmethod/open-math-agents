import Mathlib

namespace OMA.S_mo_126607

/-!
MathOverflow 126607, "Centralizers in non-abelian groups"
(https://mathoverflow.net/questions/126607).

"Let G be a non-abelian group. Assume that for every two non-central elements x and y there is a
non-central element w ∈ C_G(x) ∩ C_G(y). Then what can we say about G?"

The discussion in the comments (on commuting graphs: the condition says the commuting graph on the
non-central elements has diameter at most 2) settles that the hypothesis is not vacuous for finite
groups: there is a group of order 32 with this property.

Formalization: "what can we say about G?" is open-ended; `main` is the existence claim made in the
comments: some finite non-abelian group satisfies the hypothesis exactly as stated (for all
non-central x, y there is a non-central w commuting with both). (A GAP observation, not part of
`main`: among non-abelian groups of order ≤ 32 only SmallGroup(32,49) and SmallGroup(32,50), the
extraspecial groups of order 32, have this property.)
-/

theorem main : ∃ (G : Type) (_ : Group G) (_ : Finite G),
    (∃ a b : G, a * b ≠ b * a) ∧
    ∀ x y : G, x ∉ Subgroup.center G → y ∉ Subgroup.center G →
      ∃ w : G, w ∉ Subgroup.center G ∧ w * x = x * w ∧ w * y = y * w := by
  sorry

end OMA.S_mo_126607
