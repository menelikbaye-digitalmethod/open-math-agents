import Mathlib

/-! # The definition of Drinfeld modules
Source: https://mathoverflow.net/questions/292654

Local-chart formulation over arbitrary affine opens. A line is glued by linear
changes of coordinate (its frames differ by units); forgetting scalars it
therefore glues as an additive group with zero. In contrast, changes between
trivializations of a torsor for the *fixed* additive group must commute with
translations. The two transition laws intersect only in the identity.
-/
namespace OMA.S_mo_292654

theorem main : ∀ (R : Type*) [CommRing R] [Nontrivial R],
    (∀ f : R ≃ₗ[R] R, ∃! u : Rˣ, ∀ x, f x = ↑u * x) ∧
    (∀ u : Rˣ, ∃ f : R ≃ₗ[R] R, ∀ x, f x = ↑u * x) ∧
    (∀ f : R ≃ R, (∀ a x, f (a + x) = a + f x) ↔ ∃! b : R, ∀ x, f x = x + b) ∧
    (∀ f : R ≃ₗ[R] R, (∀ a x, f (a + x) = a + f x) ↔ ∀ x, f x = x) ∧
    (∃ f : R ≃ R, (∀ a x, f (a + x) = a + f x) ∧ f 0 ≠ 0) := by sorry

end OMA.S_mo_292654
