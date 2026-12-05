import Mathlib

/-!
# Non-isomorphic finitely presented groups that are retracts of each other

Source: https://mathoverflow.net/questions/282667
Credit: @petepp2

There are infinite rank abelian groups `A ≇ A²` that are retracts of each other. Are there two
non-isomorphic finitely presented groups `G` and `H` which are retracts of each other?

We state the positive answer. `G` is a retract of `H` if there are homomorphisms `i : G → H`,
`r : H → G` with `r ∘ i = id`.
-/

namespace OMA.S_mo_282667

/-- `G` is a retract of `H`. -/
def IsRetract (G H : Type) [Group G] [Group H] : Prop :=
  ∃ (i : G →* H) (r : H →* G), r.comp i = MonoidHom.id G

/-- MathOverflow 282667: there are non-isomorphic finitely presented groups which are retracts of
each other. -/
theorem main : ∃ (G H : Type) (_ : Group G) (_ : Group H),
    Group.IsFinitelyPresented G ∧ Group.IsFinitelyPresented H ∧ IsEmpty (G ≃* H) ∧
    IsRetract G H ∧ IsRetract H G := by
  sorry

end OMA.S_mo_282667
