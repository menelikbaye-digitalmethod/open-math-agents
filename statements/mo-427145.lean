import Mathlib

/-! # Ramsey's infinite principle and the axiom of choice
Source: https://mathoverflow.net/questions/427145 -/

namespace OMA.S_mo_427145
universe u

def DependentChoice : Prop :=
  ∀ (X : Type u) (R : X → X → Prop), (∀ x, ∃ y, R x y) →
    ∀ x₀, ∃ f : ℕ → X, f 0 = x₀ ∧ ∀ n, R (f n) (f (n+1))

theorem main : DependentChoice.{u} →
    ∀ {α : Type u} [Infinite α] (r μ : ℕ), 0 < r → 0 < μ →
      ∀ c : {t : Finset α // t.card = r} → Fin μ,
        ∃ (H : Set α) (i : Fin μ), H.Infinite ∧
          ∀ t : {t : Finset α // t.card = r}, (↑t.val : Set α) ⊆ H → c t = i := by
  sorry

end OMA.S_mo_427145
