import Mathlib

/-!
# A289411: a(n) = Sum_{k=0..n} sign(A007953(5*k) - A007953(k))

Source: https://oeis.org/A289411
Author of the entry: Rémy Sigrist, Jul 18 2017.

Conjecture (from the comments of the entry):
"We also have symmetries:
- for k = 1..6: let m_k = (10^k)/2-1: for i = 0..m_k, we have a(m_k - i) = a(m_k + i),
- this relation is conjectured to hold for any k > 0"

Formalization notes.
* Offset 0. A007953 is the sum of the decimal digits, `(Nat.digits 10 n).sum`.
* The sum is taken in the integers, with `Int.sign` as the sign function
  (sign(0) = 0, +1 for positive, -1 for negative), as in the entry's comment.
* `m_k = 10^k / 2 - 1`; for k > 0, 10^k is even, so the natural-number division and
  subtraction are exact.
* The entry's other remark ("Conjecturally, we have three kinds of behaviors" for the
  general functions F(b,i,j), with "similar fractal nature") is not a precise claim
  about this sequence and is not formalized here.
-/

namespace OMA.S_oeis_a289411

/-- A007953: sum of the decimal digits of n. -/
def A007953 (n : ℕ) : ℕ := (Nat.digits 10 n).sum

/-- A289411(n) = Sum_{k=0..n} sign(A007953(5k) - A007953(k)). -/
def a (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), Int.sign ((A007953 (5 * k) : ℤ) - (A007953 k : ℤ))

theorem main : ∀ k : ℕ, 0 < k → ∀ i : ℕ, i ≤ 10 ^ k / 2 - 1 →
    a (10 ^ k / 2 - 1 - i) = a (10 ^ k / 2 - 1 + i) := by
  sorry

end OMA.S_oeis_a289411
