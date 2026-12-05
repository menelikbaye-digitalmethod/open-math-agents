import Mathlib

/-!
# Maximal sets of strings with no prefix-suffix overlap

Source: https://mathoverflow.net/questions/508648
Credit: @max-otc

Claim: if A and B are sets of words of length n over a q-letter alphabet, and no nonempty
suffix of a word in A equals the prefix of the same length of a word in B, then
|A||B| ≤ q^(2n) / (e n).
Conventions: n ≥ 1 (the bound is meaningless for n = 0); words are lists over Fin q of length n;
suffixes and prefixes considered have length k with 1 ≤ k ≤ n (including k = n).
-/

namespace OMA.S_mo_508648

theorem main : ∀ (n q : ℕ), 1 ≤ n → ∀ (A B : Finset (List (Fin q))),
    (∀ a ∈ A, a.length = n) → (∀ b ∈ B, b.length = n) →
    (∀ a ∈ A, ∀ b ∈ B, ∀ k : ℕ, 1 ≤ k → k ≤ n → a.drop (n - k) ≠ b.take k) →
    ((A.card : ℝ) * (B.card : ℝ)) ≤ (q : ℝ) ^ (2 * n) / (Real.exp 1 * (n : ℝ)) := by
  sorry

end OMA.S_mo_508648
