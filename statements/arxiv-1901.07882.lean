import Mathlib

/-!
# Representation by a sum of an even number of terms of a prime-started progression

Source: https://arxiv.org/abs/1901.07882, abstract of Romeo Meštrović's paper.

The question indexed in the catalogue quantifies over all integers a > 1, uses odd
primes p < q and asks for the first 2n terms. The abstract defines the first term
as p and the common difference as q − p. Here the summation index starts at zero.

There is a discrepancy within the source. Numbered Conjecture 1.6 in the paper
restricts a to even integers greater than two. Conjecture 1.8 treats odd integers
using an odd number of terms. The proposition below transcribes the abstract's
indexed sentence with its stated domain and length.
-/

namespace OMA.S_arxiv_1901_07882

theorem main : ∀ a : ℕ, 1 < a →
    ∃ n p q : ℕ, 0 < n ∧ p.Prime ∧ Odd p ∧ q.Prime ∧ Odd q ∧ p < q ∧
      a = ∑ i ∈ Finset.range (2 * n), (p + i * (q - p)) := by sorry

end OMA.S_arxiv_1901_07882
