import Mathlib

/-!
# Distributivity of an infinite full-support product

Source: https://mathoverflow.net/questions/363264
Credit: @futurum-dev

If each poset Pₙ₊₁ is |Pₙ|⁺-distributive, must the full-support product of Pₙ for
n > 0 be |P₀|-distributive? The author specifies that κ-distributivity concerns
intersections of strictly fewer than κ dense open subsets. Here stronger
conditions are smaller. The theorem states the negative answer.
-/

namespace OMA.S_mo_363264

universe u

def forcingDense {P : Type u} [PartialOrder P] (D : Set P) : Prop :=
  ∀ p : P, ∃ q ≤ p, q ∈ D

def distributive (P : Type u) [PartialOrder P] (κ : Cardinal.{u}) : Prop :=
  ∀ (I : Type u), Cardinal.mk I < κ → ∀ D : I → Set P,
    (∀ i, forcingDense (D i) ∧ IsLowerSet (D i)) →
    forcingDense (⋂ i, D i)

theorem main :
    ¬ ∀ P : ℕ → PartOrd.{0},
      (∀ n, distributive (P (n + 1)) (Order.succ (Cardinal.mk (P n)))) →
      distributive ((n : ℕ) → P (n + 1)) (Cardinal.mk (P 0)) := by
  sorry

end OMA.S_mo_363264
