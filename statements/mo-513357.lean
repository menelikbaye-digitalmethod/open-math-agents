import Mathlib

/-!
# Partial harmonic-square sums modulo p^2

Source: https://mathoverflow.net/questions/513357
Credit: @LordMike

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.

Question (MathOverflow 513357): Let `H_i^{(2)} = ∑_{k=1}^{i} 1/k^2`. Does there exist a prime `p` and an
integer `1 ≤ i < p - 1` such that `∑_{k=1}^{i} 1/k^2 ≡ 0 (mod p^2)`? The asker already found `(p, i) = (7, 3)`
(`1 + 1/4 + 1/9 = 49/36`) and reported no further example for `p < 500000`; a later update (`p < 4 * 10^6`)
reports no new examples beyond the known ones.

Modelling choices:
* The pair `(7, 3)` is the asker's known example, so the question is about further pairs; the statement
  therefore asks for a prime `p > 7`. Without `7 < p` the question would be answered by `(7, 3)`.
* `∑ 1/k^2 ≡ 0 (mod p^2)` is read as: `p^2` divides the numerator of the rational number `∑ 1/k^2`
  (for `i < p - 1` every denominator `k^2` is prime to `p`, so this is the congruence in `ℤ/p^2`).
* The question has an affirmative answer via Wolstenholme primes (an answer links them to `i = (p-1)/2`),
  so the theorem states existence. No `answer(...)` is used.
-/

namespace OMA.S_mo_513357

theorem main : ∃ p i : ℕ, p.Prime ∧ 7 < p ∧ 1 ≤ i ∧ i < p - 1 ∧
    (p : ℤ) ^ 2 ∣ (∑ k ∈ Finset.Icc 1 i, (1 : ℚ) / (k : ℚ) ^ 2).num := by
  sorry

end OMA.S_mo_513357
