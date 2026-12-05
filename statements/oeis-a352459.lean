import Mathlib

/-!
# A352459: First of four consecutive primes p,q,r,s such that p+q+r+s is divisible by A001414(p+q).

Source: https://oeis.org/A352459
Credit: @sobrien032

Definition (J. M. Bergot and Robert Israel, 2022; offset 1,1): A352459 lists in increasing
order the first primes `p` of four consecutive primes `p < q < r < s` for which
A001414(p+q) divides `p+q+r+s`. A001414(n), indexed from 1 with A001414(1) = 0,
is the sum of the prime factors of `n` counted with multiplicity. Its argument here is
the positive integer `p+q`. Consecutive primes are adjacent in the increasing list of
all positive primes. The sequence starts at index 1 with a(1) = 7, and index 1 is also
the first index with a term of absolute value greater than 1. Since the conjecture
concerns membership and infinitude, `terms` is the set enumerated by the sequence.

The conjecture (Jon E. Schoenfield, OEIS comment):
"If x is a prime and 2*x-y, 2*x+y, 2*x+z and 2*x+32-z are consecutive primes where
0 < y < z < 16, then 2*x-y is a term. Thus Dickson's conjecture implies there are
infinitely many terms."

The equations `p + y = 2*x` and `s + z = 2*x+32` express the two subtractions
in the prime pattern without truncation. The prime condition already forces both
results to be positive. The bounds on `y` and `z` are strict integer bounds.
Dickson's conjecture is the simultaneous-prime conjecture for finite families of
integer affine forms with positive slopes. Admissibility means that for each positive
prime there is an input at which that prime divides none of the forms. Inputs may be
taken in the naturals starting from zero, since every residue class has a nonnegative
representative. An integer value is prime here exactly when its natural conversion
is prime, so values less than 2 never qualify.
-/

namespace OMA.S_oeis_a352459

/-- A001414 on positive arguments. -/
def sopfr (n : ℕ) : ℕ := n.primeFactorsList.sum

/-- The primes `p` and `q` are adjacent in increasing order. -/
def consecutive (p q : ℕ) : Prop :=
  p.Prime ∧ q.Prime ∧ p < q ∧ ∀ m : ℕ, p < m → m < q → ¬ m.Prime

/-- Four successive primes in increasing order. -/
def consecutiveFour (p q r s : ℕ) : Prop :=
  consecutive p q ∧ consecutive q r ∧ consecutive r s

/-- The set of terms of A352459. -/
def terms : Set ℕ :=
  {p | ∃ q r s : ℕ, consecutiveFour p q r s ∧ sopfr (p + q) ∣ p + q + r + s}

/-- Dickson's conjecture for admissible families of integer affine forms. -/
def DicksonConjecture : Prop :=
  ∀ (k : ℕ) (a b : Fin k → ℤ),
    (∀ i, 0 < a i) →
    (∀ p : ℕ, p.Prime → ∃ n : ℕ, ∀ i, ¬ (p : ℤ) ∣ a i * (n : ℤ) + b i) →
    Set.Infinite {n : ℕ | ∀ i, (a i * (n : ℤ) + b i).toNat.Prime}

theorem main :
    (∀ x y z p s : ℕ, x.Prime → 0 < y → y < z → z < 16 →
      p + y = 2 * x → s + z = 2 * x + 32 →
      consecutiveFour p (2 * x + y) (2 * x + z) s → p ∈ terms) ∧
    (DicksonConjecture → terms.Infinite) := by
  sorry

end OMA.S_oeis_a352459
