import Mathlib

/-!
# A191626: Integers n such that both 6n and 36n fall between pairs of twin primes, that is, 6n-1, 6n+1, 36n-1, and 36n+1 are prime.

Source: https://oeis.org/A191626
Credit: @sobrien032

Definition (Andrea Raffetti, 2011, offset 1,1). A twin-prime pair consists of
two positive primes differing by 2. The sequence lists in increasing order
the integers `n` for which `6*n - 1`, `6*n + 1`, `36*n - 1`, and
`36*n + 1` are all positive primes. For an integer `z`, `z.toNat.Prime`
tests positive primality, since negative integers map to zero. The four
forms are evaluated over the integers, and the primality test on
`6*n - 1` forces `n > 0`.

The offset `1,1` means that indexing starts at 1 and the first term
whose absolute value exceeds 1 is at index 1. The sequence starts
`a(1) = 2, a(2) = 3, a(3) = 5`. Infinitude is expressed as a property
of the set of qualifying values, which the sequence lists without repetition.

Dickson's conjecture is the standard assertion for a finite nonempty
family of affine forms `a i * t + b i` with positive integer slopes
and integer intercepts. If for each prime `p` there is an integer
`t` at which none of the forms is divisible by `p`, then there are
infinitely many natural inputs at which every form is a positive prime.
The local condition is equivalent to the product having no fixed prime
divisor. Including 0 among the possible prime-producing inputs has no
effect on infinitude.

"Infinite under Dickson's conjecture. [Charles R Greathouse IV, Jul 24 2011]"
-/

namespace OMA.S_oeis_a191626

/-- The four positive prime tests for membership in A191626. -/
def IsTerm (n : ℤ) : Prop :=
  (6 * n - 1).toNat.Prime ∧ (6 * n + 1).toNat.Prime ∧
  (36 * n - 1).toNat.Prime ∧ (36 * n + 1).toNat.Prime

/-- Dickson's conjecture for arbitrary finite nonempty families of linear forms. -/
def DicksonConjecture : Prop :=
  ∀ (k : ℕ) (a b : Fin k → ℤ),
    0 < k →
    (∀ i, 0 < a i) →
    (∀ p : ℕ, p.Prime → ∃ t : ℤ, ∀ i, ¬ (p : ℤ) ∣ a i * t + b i) →
    {t : ℕ | ∀ i, (a i * (t : ℤ) + b i).toNat.Prime}.Infinite

/-- Under Dickson's conjecture, A191626 contains infinitely many integers. -/
theorem main : DicksonConjecture → {n : ℤ | IsTerm n}.Infinite := by
  sorry

end OMA.S_oeis_a191626
