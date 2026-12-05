import Mathlib

namespace OMA.S_mo_214784

open Polynomial

def residueCount {n : ℕ} (S : Finset (Fin n)) (k : ℕ) (r : Fin n) : ℕ :=
  ((S.powersetCard k).filter fun T => (∑ a ∈ T, a.val) % n = r.val).card

noncomputable def rootProduct {n : ℕ} (ζ : ℂ) (S : Finset (Fin n)) : ℂ[X] :=
  ∏ a ∈ S, (X - C (ζ ^ a.val))

theorem main : ∀ (n : ℕ) (_ : 0 < n) (ζ : ℂ) (_ : IsPrimitiveRoot ζ n)
    (S : Finset (Fin n)),
    (∀ j : ℕ, ∃ c : ℝ, 0 ≤ c ∧ (rootProduct ζ S).coeff j = (c : ℂ)) ↔
    ∀ k ≤ S.card, ∃ b : ℝ, 0 ≤ b ∧
      (-1 : ℂ)^k * (∑ r : Fin n, (residueCount S k r : ℂ) * ζ ^ r.val) = (b : ℂ) := by
  sorry

end OMA.S_mo_214784
