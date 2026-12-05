import Mathlib

/-!
# OEIS A322743: least composite with exactly n primes among its single-bit complements

Source: https://oeis.org/A322743
Credit: Sudharsan Rajendiran

A322743(n) is the least composite number such that complementing one bit of its binary
representation at a time produces exactly `n` primes (offset 0; data 8, 4, 6, 15, 21, 45, 111, 261,
1605, 1995, 4935, ...). Chai Wah Wu (Jan 2019) conjectures that `a(n) mod 10 = 5` for `n > 7`.

Conventions: a composite is `x > 1` that is not prime. The bits of `x` are the positions
`i < (Nat.digits 2 x).length` (binary representation without leading zeros), and complementing bit
`i` gives `x ^^^ 2 ^ i` (xor). `Good n x` says `x` is composite with exactly `n` primes among these.
Since `a(n)` is only defined when such numbers exist, the conjecture is stated as: for `n > 7`,
any least element of `{x | Good n x}` is congruent to 5 mod 10.
-/

namespace OMA.S_oeis_a322743

/-- The number of primes obtained by complementing one bit of `x` at a time. -/
def flipPrimes (x : ℕ) : ℕ :=
  ((Finset.range (Nat.digits 2 x).length).filter fun i => (x ^^^ 2 ^ i).Prime).card

/-- `x` is composite and exactly `n` of its single-bit complements are prime. -/
def Good (n x : ℕ) : Prop := 1 < x ∧ ¬ x.Prime ∧ flipPrimes x = n

theorem main : ∀ n : ℕ, 7 < n → ∀ m : ℕ, IsLeast {x : ℕ | Good n x} m → m % 10 = 5 := by
  sorry

end OMA.S_oeis_a322743
