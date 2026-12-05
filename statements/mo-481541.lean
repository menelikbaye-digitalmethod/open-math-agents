import Mathlib

/-!
# MathOverflow 481541: When does a short exact sequence of abelian groups with B ≅ A ⊕ C split?

Source: https://mathoverflow.net/questions/481541
Credit: @YevhenDiachenko0

The post asks for sufficient conditions on an abelian group `B` such that every short exact sequence
`0 → A → B → C → 0` of abelian groups with `B ≅ A ⊕ C` splits, and singles out one precise yes/no
question: is `B ≤ ℚ^n` (for some natural number `n`) a sufficient condition?  We state exactly that
claim.  `B` is a subgroup of `Fin n → ℚ`; the sequence is given by an injective homomorphism `f : A → B`
and a surjective homomorphism `g : B → C` with `range f = ker g`; `B ≅ A ⊕ C` is an abstract additive
isomorphism `B ≃+ A × C`; the sequence splits when `g` has a homomorphic section `s` (`g ∘ s = id`),
which for abelian groups is equivalent to `f` having a retraction.
-/

namespace OMA.S_mo_481541

theorem main : ∀ (n : ℕ) (B : AddSubgroup (Fin n → ℚ)) (A C : Type) [AddCommGroup A] [AddCommGroup C]
    (f : A →+ B) (g : B →+ C),
    Function.Injective f → Function.Surjective g → f.range = g.ker →
    Nonempty (B ≃+ A × C) →
    ∃ s : C →+ B, g.comp s = AddMonoidHom.id C := by
  sorry

end OMA.S_mo_481541
