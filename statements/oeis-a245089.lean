import Mathlib

/-!
# A245089: B_{p-2}(1/3) modulo p.

Source: https://oeis.org/A245089
Credit: @thatoneguy006

Name: The unique integer r with |r| < prime(n)/2 such that B_{prime(n)-2}(1/3) == r (mod prime(n)),
where B_m(x) denotes the Bernoulli polynomial of degree m (offset 3, so p = prime(n) >= 5).

The conjecture stated here, from the entry (Zhi-Wei Sun):

  Conjecture: a(n) = 0 infinitely often. In other words, there are infinitely many primes p > 3
  such that B_{p-2}(1/3) == 0 (mod p).

The second form is the one stated. The entry records that the first such prime is
p = prime(18392) = 205129; the conjecture is that there are infinitely many.

Definitions. B_m(x) is Mathlib's `Polynomial.bernoulli m` (the standard Bernoulli polynomials,
with B_1 = -1/2), evaluated at 1/3 in ℚ. For a prime p > 3 the denominator of B_{p-2}(1/3) is not
divisible by p (its prime factors are 3 and primes q with q - 1 <= p - 2), so
B_{p-2}(1/3) == 0 (mod p) means that p divides its numerator. With this reading the residues
r for p = 5, 7, 11, 13, ... are -2, -1, 4, -6, 8, ..., the data of the entry.
-/

namespace OMA.S_oeis_a245089

/-- `B_{p-2}(1/3)`, the Bernoulli polynomial of degree `p - 2` at `1/3`. -/
noncomputable def bern (p : ℕ) : ℚ := (Polynomial.bernoulli (p - 2)).eval (1 / 3 : ℚ)

/-- Sun's conjecture: infinitely many primes `p > 3` satisfy `B_{p-2}(1/3) ≡ 0 (mod p)`. -/
theorem main : Set.Infinite {p : ℕ | p.Prime ∧ 3 < p ∧ (p : ℤ) ∣ (bern p).num} := by
  sorry

end OMA.S_oeis_a245089
