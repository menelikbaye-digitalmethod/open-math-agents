import Mathlib

/-!
# Rankin bound for a squarefree multiplicative function on smooth integers

Peter Koymans and Alexander Smith, *Tamagawa ratios and unbounded Selmer moments*,
Lemma 3.4.
https://arxiv.org/abs/2606.31649

The sum ranges over integers between the real cutoffs z and x whose prime factors
are at most the natural logarithm of x. A nonnegative squarefree-supported
multiplicative function with F(p) at most c₀/p satisfies the stated exponential bound.
-/

open Finset
open scoped BigOperators

namespace OMA.S_arxiv_2606_31649

noncomputable def smoothRange (x z : ℝ) : Finset ℕ := by
  classical
  exact (range (⌊x⌋₊ + 1)).filter fun n =>
    z ≤ (n : ℝ) ∧ (n : ℝ) ≤ x ∧
      ∀ p, Nat.Prime p → p ∣ n → (p : ℝ) ≤ Real.log x

theorem main :
    ∀ F : ArithmeticFunction ℝ, F.IsMultiplicative →
    (∀ n, 0 ≤ F n) → (∀ n, ¬ Squarefree n → F n = 0) →
    ∀ c₀ : ℝ, 0 < c₀ → (∀ p, Nat.Prime p → F p ≤ c₀ / p) →
    ∀ x z : ℝ, 2 ≤ x → 2 ≤ z →
    ∑ n ∈ smoothRange x z, F n ≤
      Real.exp (2 * c₀ * Real.sqrt (Real.log x)) / Real.sqrt z := by
  sorry

end OMA.S_arxiv_2606_31649
