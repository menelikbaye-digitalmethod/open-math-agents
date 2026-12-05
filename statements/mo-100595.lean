import Mathlib

/-!
# Bounds for unions of sets at a fixed Wadge rank
Source: https://mathoverflow.net/questions/100595
-/
namespace OMA.S_mo_100595

open Set Topology
abbrev Baire := ℕ → ℕ

def WRed (A B : Set Baire) : Prop :=
  ∃ f : Baire → Baire, Continuous f ∧ (f ⁻¹' B = A ∨ f ⁻¹' Bᶜ = A)

def WEq (A B : Set Baire) : Prop := WRed A B ∧ WRed B A

/-- Each fixed degree has uniform upper bounds for binary and countable unions. -/
theorem main : ∀ R : Set Baire,
    (∃ U : Set Baire, ∀ A B : Set Baire, WEq A R → WEq B R → WRed (A ∪ B) U) ∧
    (∃ U : Set Baire, ∀ A : ℕ → Set Baire, (∀ n, WEq (A n) R) → WRed (⋃ n, A n) U) := by sorry

end OMA.S_mo_100595
