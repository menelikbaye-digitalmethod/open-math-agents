import Mathlib

/-!
# A239622: Conjecturally, the irregular triangle of numbers k such that prime(n)^2 is the largest squared prime divisor of binomial(2k,k).

Source: https://oeis.org/A239622
-- Credit: @max-otc

Row n (n ≥ 0) lists the k ≥ 1 such that prime(n)^2 is the largest squared prime
dividing binomial(2k,k). Row 0 lists the k for which binomial(2k,k) is squarefree
(no squared prime divisor). The entry's conjecture is that the triangle is well
defined, i.e. every row is finite (A239623 and A239624 give the conjectured last
term and length of each row).

Formalization notes:
* `maxSqPrime k` is the largest prime q with q^2 ∣ binomial(2k,k), or 0 if there is none.
  Any such q is ≤ 2k, so the search range is exhaustive.
* `maxSqPrime k = prime(n)` iff `Nat.primeCounting (maxSqPrime k) = n`, with row 0
  matching `maxSqPrime k = 0`.
-/

namespace OMA.S_oeis_a239622

/-- The largest prime `q` with `q^2 ∣ binomial(2k,k)`, or `0` if there is none. -/
def maxSqPrime (k : ℕ) : ℕ :=
  ((Finset.range (2 * k + 1)).filter
    (fun q => q.Prime ∧ q ^ 2 ∣ Nat.centralBinom k)).sup id

/-- `k` lies in row `n` of the triangle: `k ≥ 1` and `prime(n)^2` is the largest squared
prime divisor of `binomial(2k,k)` (for `n = 0`: `binomial(2k,k)` is squarefree). -/
def InRow (n k : ℕ) : Prop :=
  0 < k ∧ Nat.primeCounting (maxSqPrime k) = n

/-- The conjecture: every row of the triangle is finite. -/
theorem main : ∀ n : ℕ, {k : ℕ | InRow n k}.Finite := by
  sorry

end OMA.S_oeis_a239622
