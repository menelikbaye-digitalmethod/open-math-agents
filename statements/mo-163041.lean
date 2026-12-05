import Mathlib

/-!
# Non split extension isomorphic (as a group) to a split extension

Source: https://mathoverflow.net/questions/163041
Credit: @huddster2000

Let `A` be a finite abelian group and `G` a finite group acting on `A`. The question asks
whether one can find such `A`, `G` and an action such that two extensions
`1 → A → E → G → 1` inducing this same action have isomorphic middle groups `E`, while
one of them splits and the other does not.

The action of `G` on `A` induced by an extension is conjugation in the middle group by
any lift of `g` (well defined because `A` is abelian). The two extensions inducing the
same action means: whenever `e₁` and `e₂` lie over the same `g`, conjugation by `e₁` and
by `e₂` act on `A` in the same way.
-/

namespace OMA.S_mo_163041

theorem main : ∃ (A G E₁ E₂ : Type) (_ : CommGroup A) (_ : Finite A) (_ : Group G)
    (_ : Finite G) (_ : Group E₁) (_ : Group E₂)
    (S₁ : GroupExtension A E₁ G) (S₂ : GroupExtension A E₂ G),
    (∀ (e₁ : E₁) (e₂ : E₂), S₁.rightHom e₁ = S₂.rightHom e₂ →
      S₁.conjAct e₁ = S₂.conjAct e₂) ∧
    Nonempty S₁.Splitting ∧ IsEmpty S₂.Splitting ∧ Nonempty (E₁ ≃* E₂) := by
  sorry

end OMA.S_mo_163041
