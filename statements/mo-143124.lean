import Mathlib

/-!
# Does every locally finite acyclic directed set embed into a linear order locally isomorphic to the integers? (Edit: extend, not merely embed.)

Source: https://mathoverflow.net/questions/143124
Credit: @faddat

The question: Let `S = (S, ≺)` be a set together with an acyclic binary relation, generally
nontransitive. `S` is locally finite if, for every element `x ∈ S`, the sets `{w | w ≺ x}`
(direct past of `x`) and `{y | x ≺ y}` (direct future of `x`) are finite. A linearly ordered set
`(L, ≤)` is locally isomorphic to `ℤ` if every element of `L` has a maximal predecessor and a
minimal successor. An embedding of `(S, ≺)` into `(L, ≤)` is a set map `f : S → L` such that
`f x < f y` in `L` whenever `x ≺ y` in `S`. The question is then: does every locally finite
acyclic directed set `S` embed into a linearly ordered set `L` locally isomorphic to `ℤ`?

Interpretation choices.
* Acyclic: there is no directed cycle, i.e. no `x` is related to itself by the transitive closure
  `Relation.TransGen r` of the relation `r` (this also excludes loops `x ≺ x`).
* A maximal predecessor of `a` is an element `p < a` with nothing strictly between, i.e. `p ⋖ a`
  (Mathlib's covering relation); a minimal successor is `s` with `a ⋖ s`.
* An embedding is, exactly as defined in the question, a map preserving `≺` strictly; it is not
  required to be injective.
* We formalize the question as originally and precisely posed (the sentence quoted above). In a
  later edit the asker says that what was really wanted is a stronger extension property; that
  edited variant is not what is stated here.
* Sets are modelled as types in `Type`.
-/

namespace OMA.S_mo_143124

/-- Every locally finite acyclic relation maps strictly monotonically into a linear order in which
every element has an immediate predecessor and an immediate successor. -/
theorem main : ∀ (S : Type) (r : S → S → Prop),
    (∀ x, ¬ Relation.TransGen r x x) →
    (∀ x, {w | r w x}.Finite ∧ {y | r x y}.Finite) →
    ∃ (L : Type) (_ : LinearOrder L),
      (∀ a : L, (∃ p, p ⋖ a) ∧ (∃ s, a ⋖ s)) ∧
      ∃ f : S → L, ∀ x y, r x y → f x < f y := by
  sorry

end OMA.S_mo_143124
