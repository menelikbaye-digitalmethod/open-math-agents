import Mathlib

/-!
# Linearly ordered extensions of `ℚ`

Source: https://mathoverflow.net/questions/497642
Credit: @yhay81

The question asks whether every short exact sequence `0 → B → A → ℚ → 0` of linearly ordered
abelian groups (with order-preserving maps) splits. Such a sequence is the same as a linearly
ordered abelian group `A` with a surjective order-preserving homomorphism `φ : A → ℚ`; its kernel
`B` is a convex subgroup with the induced order. The statement below claims that every such `φ`
has a section, that is, a group homomorphism `s : ℚ → A` with `φ ∘ s = id`. This is the weakest
form of splitting: a section is automatically order-preserving, and with it `A` is the
lexicographic sum of `B` and `ℚ`.
-/

namespace OMA.S_mo_497642

theorem main :
    ∀ (A : Type) [AddCommGroup A] [LinearOrder A] [IsOrderedAddMonoid A] (φ : A →+ ℚ),
      Monotone φ → Function.Surjective φ → ∃ s : ℚ →+ A, ∀ q, φ (s q) = q := by
  sorry

end OMA.S_mo_497642
