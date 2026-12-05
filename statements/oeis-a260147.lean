import Mathlib

/-!
# OEIS A260147: values at powers of 2 and at primes

A260147: G.f. A(x) = Sum_{n=-oo..+oo} x^n * (1 + x^n)^(2*n), offset 0.
Source: https://oeis.org/A260147

Conjectures quoted from the formula section of the entry (Paul D. Hanna):
  "a(2^n) = 1 for n > 0 (conjecture)."
  "a(p) = p+1 for primes p > 3 (conjecture)."
The statement below is the conjunction of these two lines. (A later remark
in the entry, by Peter Bala, Mar 02 2025, gives a divisor-sum formula for
a(n) without proof and notes that both lines follow from it.)

Definition. The coefficient of x^m is read off from the bilateral sum term
by term, each term expanded as a power series in x:
* index 0 gives the constant 1, so a(0) = 1;
* index k >= 1 gives x^k * (1 + x^k)^(2k) = Sum_j C(2k, j) * x^(k*(j+1)),
  which contributes C(2k, m/k - 1) to x^m exactly when k divides m;
* index -k (k >= 1) gives x^(-k) * (1 + x^(-k))^(-2k)
  = x^(2k^2 - k) / (1 + x^k)^(2k)
  = Sum_i (-1)^i * C(2k - 1 + i, i) * x^(2k^2 - k + k*i),
  which for k dividing m (i = m/k - 2k + 1) contributes
  (-1)^(m/k + 1) * C(m/k, 2k - 1) to x^m, and nothing when m/k < 2k - 1
  (the binomial coefficient is then 0).
For m >= 1 only the divisors k of m contribute, so the sum is finite.
For k dividing m >= 1 we have m/k >= 1 and 2k >= 2, so the two natural
subtractions below never truncate.

Checked: `a` reproduces all 71 DATA terms a(0..70) of the entry
(1, 2, 1, 5, 1, 6, 8, 8, 1, 25, 12, 12, 29, 14, 36, 77, 1, 18, 151, ...).

Conventions: a(2^n) = 1 is claimed for n > 0 only (a(1) = 2), and
a(p) = p + 1 for primes p > 3 only (a(2) = 1, a(3) = 5).

Credit: @kristianstoyl
-/

namespace OMA.S_oeis_a260147

/-- A260147(m): the coefficient of x^m in Sum_{n in Z} x^n * (1 + x^n)^(2n). -/
def a (m : ℕ) : ℤ :=
  if m = 0 then 1
  else ∑ k ∈ m.divisors,
    ((Nat.choose (2 * k) (m / k - 1) : ℤ)
      + (-1) ^ (m / k + 1) * (Nat.choose (m / k) (2 * k - 1) : ℤ))

theorem main :
    (∀ n : ℕ, 0 < n → a (2 ^ n) = 1) ∧
    (∀ p : ℕ, p.Prime → 3 < p → a p = (p : ℤ) + 1) := by
  sorry

end OMA.S_oeis_a260147
