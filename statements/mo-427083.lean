import Mathlib

/-! # Do pseudo 2-limits commute?
https://mathoverflow.net/questions/427083

Test the proposed unrestricted existence-and-commutation assertion on locally
discrete posetal 2-categories, discrete shapes and terminal weights. In this
case cone categories are empty or terminal, so their representing objects
are precisely greatest lower bounds. The curried diagram takes values in
the pointwise ordered functor poset `J → P`. -/
namespace OMA.S_mo_427083

theorem main : ∀ (I J P : Type) [PartialOrder P] (F : I → J → P),
  (∃ p : P, ∀ x : P, x ≤ p ↔ ∀ i j, x ≤ F i j) ↔
  ∃ L : J → P, (∀ X : J → P, X ≤ L ↔ ∀ i, X ≤ F i) ∧
    ∃ p : P, (∀ x : P, x ≤ p ↔ ∀ j, x ≤ L j) ∧
      (∀ x : P, x ≤ p ↔ ∀ i j, x ≤ F i j) := by sorry
end OMA.S_mo_427083
