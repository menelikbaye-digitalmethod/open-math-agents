import Mathlib

/-!
# Outer group automorphisms preserving conjugacy classes of pairs of commuting elements

Source: https://mathoverflow.net/questions/142842 (Dmitri Nikshych, 22 September 2013)
Credit: @sobrien032

Question: Is there an example of a finite group $G$ and an outer automorphism $\alpha$ of $G$ such
that $\alpha$ induces a trivial permutation of $P(G)$?

`main` states the affirmative answer.

Conventions:
* `Group G` and `Finite G` specify a finite group. Every finite group is isomorphic to one
  on a small finite type, so the carrier can be taken in `Type`.
* `MulAut G` is the type of group automorphisms of `G`. The automorphism is outer exactly
  when it differs from every `MulAut.conj z`, the map `x ↦ z * x * z⁻¹`.
* `Commute a b` means `a * b = b * a`. The elements form an ordered pair, with no
  restrictions on repeated, identity or central entries. An automorphism sends the
  simultaneous conjugacy class of `(a, b)` to that of `(α a, α b)`. The two classes are
  equal exactly when both image coordinates are obtained using the same conjugator
  `z`. The universal condition therefore expresses the identity permutation of `P(G)`.
* The motivation from Drinfeld doubles and the history of ordinary class-preserving
  automorphisms are background for the existence question.
-/

namespace OMA.S_mo_142842

theorem main : ∃ (G : Type) (_ : Group G) (_ : Finite G) (α : MulAut G),
    (∀ z : G, α ≠ MulAut.conj z) ∧
    (∀ a b : G, Commute a b → ∃ z : G, α a = MulAut.conj z a ∧ α b = MulAut.conj z b) := by
  sorry

end OMA.S_mo_142842
