import Mathlib

/-!
# A342957: a(n) is the least k such that A342956(k) = n.

Source: https://oeis.org/A342957
Credit: @sobrien032

A342956 has offset 1 (OEIS offset pair 1,4). For k ≥ 1, sum the prime factors of k
with multiplicity, then count the prime factors of that sum with multiplicity.
At k = 1 the sum is empty and the count is 0, as in the entry. Mathlib also
assigns the count 0 to the empty factor list at 0, which is outside the input range.

A342957 has offset 0 (OEIS offset pair 0,2). Its value at n is the least positive k
with A342956(k) = n. The set is nonempty: k = 1 works for n = 0 and
k = 2^(2^(n-1)) works for n ≥ 1.

"If 2^n = p+q where p and q are primes, then A342956(p*q) = n so a(n) <= p*q <= 2^(2*n-2). Goldbach's conjecture implies such p and q exist for all n >= 2."

The first implication ranges over natural n and arbitrary primes p and q, allowing p = q.
Its premise forces n ≥ 2, so natural subtraction in the exponent has its usual value
on every admissible input. The second implication assumes the strong Goldbach conjecture
for even naturals greater than 2 and gives the stated representations for n ≥ 2.

The revision history separately discusses a(n) ≡ 7 (mod 8) for n ≥ 3 and the
possibility that the minimum is a product of two odd primes whose sum is divisible by 8.
-/

namespace OMA.S_oeis_a342957

/-- A342956(k) for k ≥ 1, counting prime factors with multiplicity in both operations. -/
def A342956 (k : ℕ) : ℕ :=
  ArithmeticFunction.cardFactors k.primeFactorsList.sum

/-- A342957(n), the least positive input of A342956 at which the value is n. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf { k : ℕ | 0 < k ∧ A342956 k = n }

/-- The strong Goldbach conjecture for even naturals greater than 2. -/
def Goldbach : Prop :=
  ∀ m : ℕ, 2 < m → Even m → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + q

/-- The statistic and the bounds for every prime pair, and the implication from Goldbach. -/
theorem main :
    (∀ n p q : ℕ, p.Prime → q.Prime → 2 ^ n = p + q →
      A342956 (p * q) = n ∧ a n ≤ p * q ∧ p * q ≤ 2 ^ (2 * n - 2)) ∧
    (Goldbach → ∀ n : ℕ, 2 ≤ n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 ^ n = p + q) := by
  sorry

end OMA.S_oeis_a342957
