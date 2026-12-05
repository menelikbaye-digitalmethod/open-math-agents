import Mathlib

/-!
# A241922: when a(m^2) differs from 2 (the Goldbach comment)

Source: https://oeis.org/A241922 (Vladimir Shevelev, Smallest k^2>=0 such that n-k^2 is semiprime,
or a(n)=2 if there is no such k^2; first comment, on the Goldbach binary conjecture)

> If n = m^2, m>=2, then the condition {a(n) differs from 2} is equivalent to the Goldbach binary
> conjecture. Indeed, if m^2 - k^2 is semiprime, then (m-k)*(m+k) = p*q, where p<=q are primes.
> Here we consider two possible cases. 1) m-k=1, m+k=p*q and 2) m-k=p, m+k=q. But in the first
> case k=m-1>m-p, i.e., more than k in the second case. In view of the minimality k, we only have
> to consider case 2). In this case we have m−/+k both are primes p<=q (with equality in case k=0)
> and thus 2*m = p + q. Conversely, let the Goldbach conjecture be true. Then for a perfect square
> n>=4, we have 2*sqrt(n)=p+q (p<=q are both primes). Thus n=((p+q)/2)^2 and n-((p-q)/2)^2=p*q is
> semiprime. Hence a(n) is a square not exceeding ((p-q)/2)^2.

What is stated: for every m >= 2, (i) a(m^2) differs from 2 if and only if 2*m is the sum of two
primes or 2*m - 1 is semiprime, and (ii) whenever 2*m = p + q with primes p <= q, a(m^2) is at most
((q - p)/2)^2. This is a variant of the comment: (ii) is its converse part verbatim, and (i) is the
exact outcome of its two-case analysis, where case 2) gives 2*m = p + q and case 1) (m - k = 1)
says that m + k = 2*m - 1 is semiprime. The comment discards case 1) by the minimality of k, which
only applies when case 2) also occurs for that m, so the literal per-m equivalence of a(m^2) /= 2
with 2*m being a sum of two primes is not what the argument proves and is not stated here; (i)
reduces to it exactly when 2*m - 1 is not semiprime.

Conventions: `a n` is the square of the least natural number k with k < n and Omega(n - k^2) = 2,
and 2 if there is none (offset 1; only n = m^2 >= 4 is used). Omega is
`ArithmeticFunction.cardFactors`, the number of prime factors with multiplicity (PARI bigomega);
since Omega 0 = 0, Omega (n - k^2) = 2 says that n - k^2 is a semiprime (`Nat.IsSemiprime`, i.e.
nonzero with Omega = 2), and the bound k < n is no restriction (n - k^2 > 0 forces k < n). This is
the PARI program of the entry, which tries k = 0, 1, ... with k^2 < n. The source writes
((p-q)/2)^2 with p <= q; in natural numbers this is ((q - p)/2)^2, and q - p is even here.
-/

namespace OMA.S_oeis_a241922

/-- A241922: smallest k^2 such that n - k^2 is semiprime, or 2 if there is no such k^2. -/
def a (n : ℕ) : ℕ :=
  if h : ∃ k, k < n ∧ ArithmeticFunction.cardFactors (n - k ^ 2) = 2 then (Nat.find h) ^ 2 else 2

theorem main : ∀ m : ℕ, 2 ≤ m →
    ((a (m ^ 2) ≠ 2 ↔
        (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * m) ∨ Nat.IsSemiprime (2 * m - 1)) ∧
      ∀ p q : ℕ, p.Prime → q.Prime → p ≤ q → p + q = 2 * m → a (m ^ 2) ≤ ((q - p) / 2) ^ 2) := by
  sorry

end OMA.S_oeis_a241922
