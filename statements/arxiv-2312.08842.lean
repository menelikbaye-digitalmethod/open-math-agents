import Mathlib

/-!
# A sum identity for the affine Gaudin Bethe roots

Davide Masoero, Evgeny Mukhin, and Andrea Raimondo,
*Q-functions for lambda opers*, Lemma 3.1.
https://arxiv.org/abs/2312.08842

The two families of distinct complex roots satisfy the Bethe Ansatz equations
(3.7a) and (3.7b). The level is k = 2m + 2l and the difference of the
two root counts is r. The conclusion is the weighted root sum in (3.8).
-/

namespace OMA.S_arxiv_2312_08842

open Finset

theorem main :
    ∀ (d₀ d₁ : ℕ) (m l : ℂ) (s : Fin d₀ → ℂ) (t : Fin d₁ → ℂ),
    Function.Injective s → Function.Injective t →
    (∀ i j, s i ≠ t j) → (∀ i, s i ≠ 0) → (∀ i, s i ≠ 1) → (∀ j, t j ≠ 0) →
    (∀ i, (1 / 2) / (s i - 1) + m / s i +
      (∑ j, 1 / (s i - t j)) - (∑ j ∈ univ.erase i, 1 / (s i - s j)) = 0) →
    (∀ j, l / t j +
      (∑ i, 1 / (t j - s i)) - (∑ i ∈ univ.erase j, 1 / (t j - t i)) = 0) →
    let k := 2 * m + 2 * l
    let r : ℂ := (d₀ : ℂ) - d₁
    (∑ i, s i / (s i - 1)) = -(d₀ : ℂ) * (k + 2) + r * (r + 1) + 2 * l * r := by
  sorry

end OMA.S_arxiv_2312_08842
