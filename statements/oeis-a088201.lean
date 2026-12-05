import Mathlib

/-!
# A088201: Distance p_n - LQnR(p_n) where the difference sequence of LQnR(p_n) is <= 0

Source: https://oeis.org/A088201
Author of the entry: Ferenc Adorjan, Sep 23 2003.

Conjectures (from the entry):
"The terms are conjectured to be odd primes > 3."
"It is also conjectured that the i-th member of A088200 is -2 if and only if a(i) is 5."

Formalization notes.
* `lq p` is LQnR(p) (A088196), computed exactly as in the entry's PARI program: the
  largest m with 1 <= m <= p - 1 that is not of the form j^2 mod p for 2 <= j <= (p-1)/2.
  For an odd prime p this is the largest quadratic nonresidue mod p. The program starts
  with the previous value k = 1 before p = prime(2) = 3, and indeed `lq 2 = 1`.
* The program scans p = prime(i) for i >= 2 and, whenever LQnR(p) - LQnR(previous prime)
  <= 0, appends p - LQnR(p) to A088201 and LQnR(p) - LQnR(previous prime) to A088200.
  So the i-th terms of A088201 and A088200 come from the same consecutive prime pair
  (q, p), and indexing by i is the same as indexing by such pairs. A pair (q, p) of
  consecutive primes is written as: q, p prime, q < p, no prime strictly between, and
  3 <= p (so that q is prime(i-1) with i >= 2).
* The first conjunct is the first conjecture, the second conjunct the second one; the
  difference in A088200 is taken in the integers.
-/

namespace OMA.S_oeis_a088201

/-- LQnR(p) as computed by the entry's PARI program (A088196 for primes p). -/
def lq (p : ℕ) : ℕ :=
  Nat.findGreatest (fun m => 0 < m ∧ ∀ j ∈ Finset.Icc 2 ((p - 1) / 2), j ^ 2 % p ≠ m) (p - 1)

theorem main :
    (∀ q p : ℕ, q.Prime → p.Prime → 3 ≤ p → q < p → (∀ r, q < r → r < p → ¬ r.Prime) →
      lq p ≤ lq q → Odd (p - lq p) ∧ (p - lq p).Prime ∧ 3 < p - lq p) ∧
    (∀ q p : ℕ, q.Prime → p.Prime → 3 ≤ p → q < p → (∀ r, q < r → r < p → ¬ r.Prime) →
      lq p ≤ lq q → (((lq p : ℤ) - lq q = -2) ↔ p - lq p = 5)) := by
  sorry

end OMA.S_oeis_a088201
