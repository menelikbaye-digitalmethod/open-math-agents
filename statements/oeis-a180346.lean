import Mathlib

/-!
# A180346: Primes that divide every circular permutation of the digits of at least one number of the form 123...(k-1)(k) (see A007908), where k is 3 digits long (that is, for some k in the range 99 < k < 1000).

Source: https://oeis.org/A180346
Credit: @sobrien032

Definition (Marco Ripà, 2011; offset 1): concatenate the ordinary decimal representations
of the integers from 1 through k. For each k from 100 through 999, rotate the resulting
digit string by moving its last i places to the front, for all i from 0 up to but excluding
the full width. A rotation uses the original width even when its numeric value has leading
zeros. A term is a prime that divides all rotations for at least one such k.

List the distinct qualifying primes in increasing order. The first has rank 1.
`IsTermAt n p` means that p is a term and exactly n qualifying primes are at most p.
`prime n` is the n-th prime among all primes, with `prime 1 = 2`.

"a(28) > prime(2.3316*10^9) if it exists. Conjecture: 18973 is the last term. · Conjecture verified: there are no other terms."

The conditional is stated for any term of rank 28, with the exact integer index
2,331,600,000. The last-term claim means that 18973 belongs to the sequence and is its
greatest term. The verification sentence asserts that every term is among the 27
values printed in the entry. The entry's older conditional bound
`a(28) ≥ prime(10^6)` is outside the quoted board text.
-/

namespace OMA.S_oeis_a180346

/-- Decimal width, given by one plus the base-ten floor logarithm for positive inputs. -/
def decimalWidth (n : ℕ) : ℕ := Nat.log 10 n + 1

/-- The decimal concatenation of 1 through k, starting with the empty prefix 0. -/
def concatenation : ℕ → ℕ
  | 0 => 0
  | k + 1 => concatenation k * 10 ^ decimalWidth (k + 1) + (k + 1)

/-- The numeric value after moving the final i places to the front of a width-d string. -/
def rotation (s d i : ℕ) : ℕ := (s % 10 ^ i) * 10 ^ (d - i) + s / 10 ^ i

/-- A prime belongs to A180346 if some admissible concatenation works for every rotation. -/
def IsTerm (p : ℕ) : Prop :=
  p.Prime ∧ ∃ k : ℕ, 99 < k ∧ k < 1000 ∧
    ∀ i < decimalWidth (concatenation k),
      p ∣ rotation (concatenation k) (decimalWidth (concatenation k)) i

/-- The term of rank n, when it exists, counted from rank 1. -/
def IsTermAt (n p : ℕ) : Prop :=
  IsTerm p ∧ ({q | IsTerm q ∧ q ≤ p} : Set ℕ).encard = n

/-- The n-th prime, counted from `prime 1 = 2`. -/
noncomputable def prime (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

/-- The values printed in the OEIS entry. -/
def listedTerms : Finset ℕ :=
  {3, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 53, 61, 67, 73, 83, 97,
   101, 107, 127, 163, 211, 271, 277, 1009, 18973}

/-- The conditional 28th-term bound, the last term, and completeness of the printed terms. -/
theorem main :
    (∀ p, IsTermAt 28 p → prime 2331600000 < p) ∧
    IsGreatest {p | IsTerm p} 18973 ∧
    (∀ p, IsTerm p → p ∈ listedTerms) := by
  sorry

end OMA.S_oeis_a180346
