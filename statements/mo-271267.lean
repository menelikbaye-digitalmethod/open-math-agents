import Mathlib
/-! # Deciding equality in free models of a (generalized) Lawvere theory
https://mathoverflow.net/questions/271267

Special case: group completion of a cancellative commutative monoid. Fraction terms
are pairs of input elements, so the cross-product comparison uses only input operations.
-/
namespace OMA.S_mo_271267

theorem main : ∀ (M : Type) [CancelCommMonoid M] [DecidableEq M],
    ∀ a b c d : M, Localization.mk a (⟨b, by simp⟩ : (⊤ : Submonoid M)) =
      Localization.mk c (⟨d, by simp⟩ : (⊤ : Submonoid M)) ↔
      decide (a * d = c * b) = true := by sorry
end OMA.S_mo_271267
