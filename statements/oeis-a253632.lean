import Mathlib

/-!
# A253632: Primes p such that p+d, p+2d, p+4d, p+8d, p+16d, p+32d and p+64d are also primes for d = 30

Source: https://oeis.org/A253632
Author of the entry and of the conjecture: K. D. Bajpai, Jan 06 2015.

Conjecture (from the entry): "Conjecture: In the expression p + d*2^k for k = 0...6;
1 < p < 10^6, d = 30 is the smallest value of d to yield such sequence."

Formalization notes.
* `good d p` says that p is prime and p + d*2^k is prime for k = 0, 1, ..., 6, i.e. p and
  p+d, p+2d, p+4d, p+8d, p+16d, p+32d, p+64d are all prime (the %N line with d general).
* "d yields such a sequence" is read as: some prime p with 1 < p < 10^6 is good for d.
  "d = 30 is the smallest value" is stated as: d = 30 yields one, and no positive d < 30
  yields one.
-/

namespace OMA.S_oeis_a253632

/-- p is prime and p + d*2^k is prime for every k = 0..6. -/
def good (d p : ℕ) : Prop := p.Prime ∧ ∀ k ≤ 6, (p + d * 2 ^ k).Prime

theorem main :
    (∃ p, 1 < p ∧ p < 10 ^ 6 ∧ good 30 p) ∧
      ∀ d, 0 < d → d < 30 → ¬ ∃ p, 1 < p ∧ p < 10 ^ 6 ∧ good d p := by
  sorry

end OMA.S_oeis_a253632
