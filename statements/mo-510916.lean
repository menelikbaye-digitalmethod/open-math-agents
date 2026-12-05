import Mathlib

/-! Local branch-choice rigidity in Green R-classes of finite set-theoretic Yang–Baxter solutions.
https://mathoverflow.net/questions/510916 -/
namespace OMA.S_mo_510916

/-- The completed row of a retained supported pair stays in the full Green R-class. -/
theorem main : ∀ (X S : Type) [Finite X] [Monoid S] [Finite S]
    (r : X × X ≃ X × X) (τ : X → S),
    (∀ x y, τ x * τ y = τ (r (x,y)).1 * τ (r (x,y)).2) →
    ∀ (c s : S) (x y : X),
      (∃ p q : S, c * p = s ∧ s * q = c) →
      (∃ p q : S, c * p = (s * τ x) * τ y ∧ ((s * τ x) * τ y) * q = c) →
      ∃ p q : S, c * p = s * τ (r (x,y)).1 ∧ (s * τ (r (x,y)).1) * q = c := by sorry
end OMA.S_mo_510916
