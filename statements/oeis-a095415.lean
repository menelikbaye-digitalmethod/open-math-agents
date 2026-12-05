import Mathlib

/-!
# A095415: Length of repunits of which the prime factor-digit-excess computed by A095414 equals 0.

Source: https://oeis.org/A095415
Credit: @trnorga

The `n`-th repunit is `R n = 11...1` with `n` ones, i.e. `(10 ^ n - 1) / 9` (A002275).
A095414(`n`) is the excess of the total number of decimal digits of the distinct prime
factors of `R n` over `n`, the number of digits of `R n` itself (`a(1) = -1`; for `n >= 2`
the excess is the sum of the digit lengths of the distinct primes dividing `R n`, minus `n`).

A095415 lists the `n` with excess `0`:

2, 3, 5, 7, 9, 11, 13, 17, 19, 23, 27, 31, 47, 59, 67, 71, 83, 113, 127, 139, 163, 197,
211, 229, 251, 263, 311, 317, 347, 421, 457, 461, ...

Conjecture (Chai Wah Wu, Nov 03 2019), as stated in the entry: except for the prime powers
9 and 27, all terms are prime.

The entry states a second conjecture, not formalised here: except for the number 4, A046413
(the lengths `k` for which the repunit of length `k` has exactly two prime factors) is a
subsequence of A095415.
-/

namespace OMA.S_oeis_a095415

/-- The `n`-th repunit `11...1` with `n` ones: `(10 ^ n - 1) / 9` (A002275). -/
def repunit (n : ℕ) : ℕ := (10 ^ n - 1) / 9

/-- A095414 at `n`: the excess of the total number of decimal digits of the distinct prime
factors of the `n`-th repunit over `n`, the number of digits of that repunit. -/
def digitExcess (n : ℕ) : ℤ :=
  (((repunit n).primeFactors.sum (fun p => (Nat.digits 10 p).length) : ℕ) : ℤ) - (n : ℤ)

/-- `n` is a term of A095415: the prime factor digit excess of the `n`-th repunit is `0`. -/
def IsTerm (n : ℕ) : Prop := digitExcess n = 0

theorem main : ∀ n : ℕ, IsTerm n → n.Prime ∨ n = 9 ∨ n = 27 := by
  sorry

end OMA.S_oeis_a095415
