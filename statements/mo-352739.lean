import Mathlib

/-!
# Is the action of the endomorphism monoid a complete invariant of a group?

Source: https://mathoverflow.net/questions/352739
Credit: @petepp2

Actions of semigroups `A` on `X` and `B` on `Y` are isomorphic if there are a semigroup
isomorphism `φ : A → B` and a bijection `ψ : X → Y` with `ψ(f(x)) = φ(f)(ψ(x))`. For groups `G`, `H`
consider the natural actions of `End(G)` on `G` and `End(H)` on `H`. If these actions are
isomorphic, must `G` and `H` be isomorphic?

We state the positive answer.
-/

namespace OMA.S_mo_352739

/-- MathOverflow 352739: groups whose endomorphism-monoid actions are isomorphic are
isomorphic. -/
theorem main : ∀ (G H : Type) [Group G] [Group H],
    (∃ (φ : Monoid.End G ≃* Monoid.End H) (ψ : G ≃ H),
      ∀ (f : Monoid.End G) (x : G), ψ (f x) = (φ f) (ψ x)) →
    Nonempty (G ≃* H) := by
  sorry

end OMA.S_mo_352739
