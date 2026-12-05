import Mathlib

/-!
# A harmonic-number inequality from the upper bound for the one-sided transposition shuffle

Source: https://arxiv.org/abs/2012.05118 (Oliver Matheau-Raven, Random Walks on the Symmetric
Group: Cutoff for One-sided Transposition Shuffles, PhD thesis, chapter The One-sided
Transposition Shuffle, section Upper Bound for the One-sided Transposition Shuffle, Lemma
lem:smallbound)

> (n+1)(H_{2n} − H_{n+1}) > (n−1) log 2 for all integers n ≥ 1

What is stated: the lemma with its range corrected. At n = 1 both sides are 0
(H_2 − H_2 = 0 and (1 − 1) log 2 = 0), so the strict inequality fails there; the thesis proves
the bound analytically for n ≥ 8 and says the cases 1 ≤ n ≤ 7 can be checked directly, which is
true for 2 ≤ n ≤ 7 only. The statement below says that for every n ≥ 1 the strict inequality
holds if and only if n ≥ 2; in particular it holds for all n ≥ 2 (the range used in the thesis,
where n = n − k with k ≤ n − 2) and fails exactly at n = 1.

Conventions: H_k is Mathlib's `harmonic k = Σ_{i=1}^{k} 1/i` (a rational number, cast to ℝ);
log is the natural logarithm `Real.log`; n ranges over ℕ with n ≥ 1.
-/

namespace OMA.S_arxiv_2012_05118

theorem main :
    ∀ n : ℕ, 1 ≤ n →
      (((n : ℝ) + 1) * ((harmonic (2 * n) : ℝ) - (harmonic (n + 1) : ℝ)) >
          ((n : ℝ) - 1) * Real.log 2 ↔ 2 ≤ n) := by
  sorry

end OMA.S_arxiv_2012_05118
