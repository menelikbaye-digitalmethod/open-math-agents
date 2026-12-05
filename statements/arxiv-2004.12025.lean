import Mathlib

/-!
# Insertion bound for the regularized maximum multiplier

Mitia Duerinckx and Christopher Shirley, *A new spectral analysis of
stationary random Schrödinger operators*, Section 5.6, Lemma 5.10.
https://arxiv.org/abs/2004.12025

The regularized multiplier is evaluated from the minimum and maximum of
the input tuple, with value zero on the empty tuple. Inserting a real
entry changes the multiplier by at most twice the absolute value of
that entry.
-/

namespace OMA.S_arxiv_2004_12025

open scoped ContDiff

noncomputable def regularize (χ : ℝ → ℝ) (a b : ℝ) : ℝ :=
  (b + a) / 2 + (b - a) / 2 * χ ((b + a) / (b - a))

noncomputable def multiplier (χ : ℝ → ℝ) (xs : List ℝ) : ℝ :=
  match xs.min?, xs.max? with
  | some a, some b => regularize χ a b
  | _, _ => 0

theorem main : ∀ (χ : ℝ → ℝ),
    ContDiff ℝ ∞ χ → Function.Odd χ →
    (∀ s, χ s ∈ Set.Icc (-1) 1) →
    (∀ s ≤ -1, χ s = -1) →
    (∀ s ≥ 1, χ s = 1) →
    (∀ s, deriv χ s ∈ Set.Icc 0 2) →
    (∀ s ∈ Set.Icc (-1) 0, χ s ≤ s) →
    (∀ s ∈ Set.Icc 0 1, s ≤ χ s) →
    ∀ (z : ℝ) (xs : List ℝ),
      |multiplier χ (z :: xs) - multiplier χ xs| ≤ 2 * |z| := by
  sorry

end OMA.S_arxiv_2004_12025
