import Mathlib

/-!
# A279862: a(n) = the smallest integer k where there are exactly n primes between 10k and 10k+100.

Source: https://oeis.org/A279862
Credit: @sobrien032

Robert Israel, Jan 18 2017:
"Dickson's conjecture implies that a(23) does exist. Let Q = 27926129625869590,
and R = 614889782588491410 the product of all primes < 50. Then for any k,
the 23 numbers Q+i+k*R for i = 1, 3, 7, 9, 13, 19, 21, 27, 31, 33, 37, 43, 49,
51, 57, 63, 69, 73, 79, 87, 91, 97, 99 have no prime divisors < 50.
Dickson's conjecture would indicate that there are infinitely many k for which
these numbers are all prime, and thus there are 23 primes between Q+k*R and Q+k*R+100."

The offset 0,1 in revision #29 starts the sequence at n = 0. The PARI
programs and the tabulated terms specify the search over nonnegative integer
indices k, starting at 0. Negative starts also cannot affect the term a(23):
the start at k = -1 gives 24 primes, and k ≤ -2 gives at most 22. The term is the least such index, with no value if
there is no qualifying window. Windows use the strict interior, as in the
second PARI program. At bounds that are multiples of 10, the endpoints are
never prime. Primes are positive integer primes.

The small-divisor assertion ranges over all integer progression parameters.
The infinitude assertion uses the nonnegative inputs of Dickson's conjecture.
For negative k, even Q+k*R+100 is negative, so those windows give no primes.
Dickson's conjecture concerns any nonempty finite family of integer linear
forms with positive leading coefficients. If for each prime there is an
integer input at which none of the forms is divisible by that prime, then
infinitely many nonnegative inputs make all the forms prime simultaneously.

The separate unconditional question of whether a(23) exists, and the
heuristic estimate of its size, are outside this excerpt.
-/

namespace OMA.S_oeis_a279862

def Q : ℕ := 27926129625869590

def R : ℕ := 614889782588491410

def offsets : List ℕ :=
  [1, 3, 7, 9, 13, 19, 21, 27, 31, 33, 37, 43, 49, 51, 57, 63, 69, 73, 79, 87, 91, 97, 99]

/-- The number of positive primes strictly between b and b+100. -/
def primeCount (b : ℤ) : ℕ :=
  ((Finset.Ioo (0 : ℕ) 100).filter fun i : ℕ => Nat.Prime (b + i).toNat).card

open Classical in
/-- The partial sequence, with `none` for an undefined term. -/
noncomputable def a (n : ℕ) : Option ℕ :=
  if h : ∃ k : ℕ, primeCount (10 * (k : ℤ)) = n then some (Nat.find h) else none

/-- Dickson's conjecture for finite families of linear forms over the integers. -/
def Dickson : Prop :=
  ∀ (m : ℕ) (leading constant : Fin m → ℤ), 0 < m →
    (∀ j, 0 < leading j) →
    (∀ p : ℕ, p.Prime → ∃ t : ℤ, ∀ j, ¬ (p : ℤ) ∣ (leading j * t + constant j)) →
    {t : ℕ | ∀ j, Nat.Prime (leading j * (t : ℤ) + constant j).toNat}.Infinite

def base (k : ℤ) : ℤ := (Q : ℤ) + k * (R : ℤ)

theorem main :
    R = (∏ p ∈ (Finset.range 50).filter Nat.Prime, p) ∧
    offsets.length = 23 ∧
    (∀ (k : ℤ) (i : ℕ), i ∈ offsets →
      ∀ p : ℕ, p.Prime → p < 50 → ¬ (p : ℤ) ∣ (base k + i)) ∧
    (Dickson → (∃ j, a 23 = some j) ∧
      {k : ℕ | (∀ i ∈ offsets, Nat.Prime (base (k : ℤ) + i).toNat) ∧
        primeCount (base (k : ℤ)) = 23}.Infinite) := by
  sorry

end OMA.S_oeis_a279862
