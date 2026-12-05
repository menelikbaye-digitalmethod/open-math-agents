import Mathlib

/-!
# A271834: a(n) = 2^n - Sum_{m=0..n} binomial(n/gcd(n,m), m/gcd(n,m)) = 2^n - A082906.

Source: https://oeis.org/A271834
Credit: @xor2k

Stanislav Sykora (the author of the entry, Apr 19 2016), at the end of the comment of A271834:
  This insight suggests the following conjecture: there exists an average ratio r, defined as
  r = lim_{n->infinity} Sum_{m=1..n} r(m)/n. Its value appears to be approximately
  0.3915+-0.0010, which can be interpreted as the average drop in a binomial value upon the
  'reduction' of its arguments.
Here r(n) = a(n)/2^n is the ratio defined earlier in the same comment. Both sentences of the
conjecture are stated, as one conjunction: the limit exists, and it lies in the stated interval
0.3915 - 0.0010 ≤ r ≤ 0.3915 + 0.0010. The earlier sentences of the comment (a(n) = 0 exactly for
the primes, r(n) < 1, the extrema of r(n) for composite n up to 5000 and their distance on the
log_2 scale) are remarks and numerical observations; they are not part of the conjecture and are
not stated. The last clause (the interpretation as an average drop) is not a mathematical claim.

Conventions:
* `a n` is the sequence of the name, offset 1, as an integer: 2^n minus the sum over m = 0..n of
  binomial(n/gcd(n,m), m/gcd(n,m)); both divisions are exact (gcd(n,0) = n, so the term m = 0 is
  binomial(1,0) = 1).
* `r n` is the real number a(n)/2^n.
* The average ratio is the limit, as n tends to infinity, of (r(1) + ... + r(n))/n, a limit of a
  sequence of real numbers indexed by the natural numbers (the value of the expression at n = 0
  does not matter for the limit).
* The proof shows that the limit is 1 - 6/π^2 = 0.39207...; this closed form is not in the entry
  and is not part of the statement.

Numerical check: a Python copy of the definition gives 0, 0, 0, 4, 0, 42, 0, 116, 162, 730, 0,
2458, 0, 11494, 16890, 32628, 0, 180960, 0, 554994 for n = 1..20; compared with DATA: identical
for the first 20 terms. The averages (r(1) + ... + r(n))/n computed exactly are 0.37671 (n = 100),
0.38666 (n = 300), 0.38931 (n = 600), 0.39075 (n = 1200), slowly increasing towards 0.39207.
-/

namespace OMA.S_oeis_a271834

/-- A271834 (offset 1): a(n) = 2^n - Sum_{m=0..n} binomial(n/gcd(n,m), m/gcd(n,m)). -/
def a (n : ℕ) : ℤ :=
  2 ^ n - ∑ m ∈ Finset.range (n + 1), ((n / Nat.gcd n m).choose (m / Nat.gcd n m) : ℤ)

/-- The ratio r(n) = a(n)/2^n of the comment. -/
noncomputable def r (n : ℕ) : ℝ := (a n : ℝ) / 2 ^ n

/-- Sykora's conjecture: the average ratio r = lim_{n->infinity} Sum_{m=1..n} r(m)/n exists, and
its value is 0.3915+-0.0010. -/
theorem main : ∃ ρ : ℝ,
    Filter.Tendsto (fun n : ℕ => (∑ m ∈ Finset.Icc 1 n, r m) / (n : ℝ)) Filter.atTop (nhds ρ) ∧
    (0.3905 : ℝ) ≤ ρ ∧ ρ ≤ 0.3925 := by
  sorry

end OMA.S_oeis_a271834
