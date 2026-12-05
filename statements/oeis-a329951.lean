import Mathlib

/-!
# A329951: a(n) is the least prime k such that 2*n-1+k = 2*p*q for odd primes p,q (not necessarily distinct).

Source: https://oeis.org/A329951
Credit: @sobrien032

Definition (Robert Israel, 2019, OEIS revision 12, offset 1): For each natural number
`n ≥ 1`, `oddInput n` is the integer `2*n-1`. The value `a n` is the least prime
`k` with `2*n-1+k = 2*p*q` for some odd primes `p` and `q`. The factors may
coincide, as in `a(3) = 13` with `p = q = 3`. The definition uses `some k` for a
defined value and `none` for an empty set of candidates or an index outside the offset.

Dickson's conjecture has its standard finite-family form. For finitely many
integer affine forms of positive slope, if for each prime there is an integer input
at which their product is indivisible by that prime, then infinitely many positive
integer inputs make all the forms prime. The predicate `z.toNat.Prime` recognizes
positive prime integers, since nonpositive integers map to zero.

The entry's conjecture:
"Dickson's conjecture implies that for every prime p that does not divide 2*n-1,
there exist infinitely many q such that q and 2*p*q-(2*n-1) are prime. Thus a(n)
always exists."

Both conclusions are conditional on Dickson's conjecture and hold at every sequence
index. The first clause ranges over all primes `p`, including 2, and uses integer
subtraction. The odd-factor restriction belongs to the definition of `a(n)`.
-/

namespace OMA.S_oeis_a329951

open scoped BigOperators

/-- The positive odd integer corresponding to an index at or above the offset. -/
def oddInput (n : ℕ) : ℤ := 2 * (n : ℤ) - 1

/-- Candidate values for the minimum at index `n`. -/
def IsCandidate (n k : ℕ) : Prop :=
  k.Prime ∧ ∃ p q : ℕ, p.Prime ∧ Odd p ∧ q.Prime ∧ Odd q ∧
    oddInput n + (k : ℤ) = 2 * (p : ℤ) * (q : ℤ)

open Classical in
/-- The least candidate at an index in range, when one exists. -/
noncomputable def a (n : ℕ) : Option ℕ :=
  if 1 ≤ n then
    if h : ∃ k, IsCandidate n k then some (Nat.find h) else none
  else none

/-- Dickson's conjecture for finite nonempty families of affine forms over the integers. -/
def DicksonConjecture : Prop :=
  ∀ (r : ℕ) (slope intercept : Fin r → ℤ), 0 < r →
    (∀ i, 0 < slope i) →
    (∀ ℓ : ℕ, ℓ.Prime → ∃ t : ℤ, ¬ (ℓ : ℤ) ∣
      ∏ i, (slope i * t + intercept i)) →
    Set.Infinite {t : ℕ | 0 < t ∧ ∀ i, (slope i * (t : ℤ) + intercept i).toNat.Prime}

theorem main : DicksonConjecture → ∀ n : ℕ, 1 ≤ n →
    (∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ oddInput n →
      Set.Infinite {q : ℕ | q.Prime ∧
        (2 * (p : ℤ) * (q : ℤ) - oddInput n).toNat.Prime}) ∧
    (∃ k : ℕ, a n = some k) := by
  sorry

end OMA.S_oeis_a329951
