import Mathlib

/-!
# A190272: Numbers n such that n' = a -1, with n and a semiprimes and gcd(a,n) > 1, where n' is the arithmetic derivative of n.

Source: https://oeis.org/A190272
Credit: @sobrien032

Board text:
“This sequence is infinite, assuming Dickson's conjecture. In fact, the conjecture implies that there are infinitely many terms of this sequence divisible by any fixed prime p. · Related to the Rassias Conjecture ("for any odd prime p there are primes q < r such that p*q = q+r+1") setting n = q*r, a = q+r+1. The sequence includes the cases with p = q (or p = r). Generalization can be achieved by removing the semiprimality condition or accepting gcd(n,a)=1. The differential equation in its general form n' = a + 1 includes Primary Pseudoperfect numbers, i.e., n' = n-1 (A054377).”

Definition (Giorgio Balzarotti, 2011, OEIS revision #19, offset `1,1`). The terms are
the natural numbers `n` with a semiprime witness `a` as in the title, taken in
increasing order. A semiprime has two prime factors counted with multiplicity
(A001358), so squares of primes are allowed. Neither 0 nor 1 is a semiprime.
The arithmetic derivative (A003415) of `n` adds `n / r` for each occurrence of `r`
in its list of prime factors. Each quotient is exact. The empty sum gives 0 for
0 and 1. The witness relation is written `derivative n + 1 = a`. The first term
is `a(1) = 6`, so the first index and the index of the first term greater than 1
are both 1. The title and enumeration code give witness `a = 6` for that term,
since `6' = 5`. The worked example's calculation of 4 is a slip. All claims use
membership of distinct values, with no indexing of a possibly finite set.

Dickson's conjecture ranges over every nonempty finite family of integer affine
forms with positive leading coefficients. For each prime there must be an
integer input at which none of the forms is divisible by that prime. It predicts
infinitely many positive integer inputs at which all values are positive primes.
`Int.toNat` sends negative values to 0, which is excluded by primality. The
first two board clauses are a single implication with both conclusions, and
the fixed prime divisor ranges over all primes, including 2.

The Rassias conjecture is the separate existence conjecture quoted above (the
prime `p` is odd, equivalently `p > 2`). The statement gives the inclusion for
its witnesses when `p` equals `q` or `r`. Their existence is a separate conjecture.
The two suggested generalizations give inclusions of the original set. The
first drops both semiprimality conditions while keeping `gcd(a,n) > 1`. The
second keeps both semiprimality conditions and permits coprime pairs as well.
For those two inclusions the equation is still the title's `n' = a - 1`.

The final remark is about the equation `n' = a + 1` with a free natural parameter
`a` and without semiprimality or gcd restrictions. The derivative description
of A054377 uses `n > 1` and `n' + 1 = n`. It gives `a = n - 2`, including
`a = 0` for `n = 2`. This keeps the final remark's plus sign and the original
sequence's minus sign in their respective equations. The conjectures named in
the entry are Dickson's and Rassias's.
-/

namespace OMA.S_oeis_a190272

/-- The arithmetic derivative on natural numbers. -/
def derivative (n : ℕ) : ℕ :=
  (n.primeFactorsList.map (fun r => n / r)).sum

/-- Membership among the values of A190272. -/
def terms : Set ℕ :=
  {n | n.IsSemiprime ∧ ∃ a : ℕ, a.IsSemiprime ∧ derivative n + 1 = a ∧ 1 < a.gcd n}

/-- Dickson's conjecture for general integer affine forms. -/
def Dickson : Prop :=
  ∀ (k : ℕ) (slope intercept : Fin k → ℤ),
    0 < k →
    (∀ i, 0 < slope i) →
    (∀ p : ℕ, p.Prime → ∃ x : ℤ, ∀ i, ¬ ((p : ℤ) ∣ slope i * x + intercept i)) →
    {x : ℕ | 0 < x ∧ ∀ i, (slope i * (x : ℤ) + intercept i).toNat.Prime}.Infinite

/-- A pair `q < r` of prime witnesses for Rassias's equation at the odd prime `p`. -/
def IsRassiasWitness (p q r : ℕ) : Prop :=
  p.Prime ∧ 2 < p ∧ q.Prime ∧ r.Prime ∧ q < r ∧ p * q = q + r + 1

/-- The derivative characterization of primary pseudoperfect numbers. -/
def IsPrimaryPseudoperfect (n : ℕ) : Prop :=
  1 < n ∧ derivative n + 1 = n

theorem main :
    (Dickson → terms.Infinite ∧ ∀ p : ℕ, p.Prime → {n ∈ terms | p ∣ n}.Infinite) ∧
    (∀ p q r : ℕ, IsRassiasWitness p q r → p = q ∨ p = r → q * r ∈ terms) ∧
    (terms ⊆ {n | ∃ a : ℕ, derivative n + 1 = a ∧ 1 < a.gcd n}) ∧
    (terms ⊆ {n | n.IsSemiprime ∧ ∃ a : ℕ, a.IsSemiprime ∧ derivative n + 1 = a}) ∧
    (∀ n : ℕ, IsPrimaryPseudoperfect n → ∃ a : ℕ, derivative n = a + 1) := by
  sorry

end OMA.S_oeis_a190272
