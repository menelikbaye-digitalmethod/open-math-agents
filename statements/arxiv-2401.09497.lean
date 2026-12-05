import Mathlib

/-!
# The one-inversion sequence 2, ..., p - 1, 1 is weakly consecutive

Source: https://arxiv.org/abs/2401.09497, Starting Sequence 2 (1-Inversion) (Thomas Garrison,
Chris Seiler and Andrew Knowles, "Weakly Consecutive Sequences")

Definition 1.1 of the paper: a permutation σ of [k] = {1, ..., k} is weakly consecutive if for
all i, j in [k] and all integers m, whenever m divides σ(i) and m divides i - j, m also
divides σ(j). Starting Sequence 2 says that for a prime p and k = p - 1, the sequence
2, 3, ..., k, 1, that is σ(i) = i + 1 for i < k and σ(k) = 1, is weakly consecutive.

Modelling notes: a permutation of [k] is a function ℕ → ℕ that is a bijection of
Finset.Icc 1 k onto itself (values outside [k] are irrelevant). The divisor m ranges over
all integers, as in the paper, and the divisibilities are stated in ℤ. Only this starting
sequence is formalized, not the paper's main theorems (Theorem 1.2 and Theorem 4.1).
-/

namespace OMA.S_arxiv_2401_09497

/-- Definition 1.1: `σ` restricts to a permutation of `[k] = {1, ..., k}`, and for all
`i, j ∈ [k]` and all integers `m`, if `m ∣ σ i` and `m ∣ i - j` then `m ∣ σ j`. -/
def WeaklyConsecutive (k : ℕ) (σ : ℕ → ℕ) : Prop :=
  Set.BijOn σ (Finset.Icc 1 k) (Finset.Icc 1 k) ∧
    ∀ i ∈ Finset.Icc 1 k, ∀ j ∈ Finset.Icc 1 k, ∀ m : ℤ,
      m ∣ (σ i : ℤ) → m ∣ (i : ℤ) - (j : ℤ) → m ∣ (σ j : ℤ)

/-- The one-inversion sequence `2, 3, ..., k, 1` on `[k]`: `σ k = 1` and `σ i = i + 1`
otherwise. -/
def oneInversion (k : ℕ) : ℕ → ℕ := fun i => if i = k then 1 else i + 1

theorem main : ∀ p : ℕ, p.Prime → WeaklyConsecutive (p - 1) (oneInversion (p - 1)) := by
  sorry

end OMA.S_arxiv_2401_09497
