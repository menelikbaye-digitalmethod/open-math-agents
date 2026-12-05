import Mathlib

/-!
# A366219: smallest positive integer whose smallest coprime divisor shift is n

Source: https://oeis.org/A366219
Credit: @jarrettbranch

A366219 is the smallest positive integer whose smallest coprime divisor shift is `n` (offset 0):
`1, 3, 91, 325, 2093, ...`. The entry defines: *A nonnegative number s is a coprime divisor shift
of n if GCD(d + s, n) = 1 for all divisors d of n. The coprime divisor shift of n is the infimum of
the set of all nonnegative coprime divisor shifts of n.* It records:
*Conjecture. Every positive integer s is the coprime divisor shift of a positive integer.*

Conventions:
* `sInf` on `ℕ` gives `0` for the empty set, where the entry's infimum is `∞` (this happens for
  every even `n ≥ 2`). The conjecture is about positive shifts `s`, so that value never produces a
  spurious witness, and it changes nothing when the set is nonempty.
-/

namespace OMA.S_oeis_a366219

/-- `s` is a coprime divisor shift of `n`: `gcd(d + s, n) = 1` for every divisor `d` of `n`. -/
def IsCoprimeDivisorShift (n s : ℕ) : Prop := ∀ d ∈ Nat.divisors n, Nat.gcd (d + s) n = 1

/-- The coprime divisor shift of `n`: the least nonnegative coprime divisor shift. -/
noncomputable def coprimeDivisorShift (n : ℕ) : ℕ := sInf {s | IsCoprimeDivisorShift n s}

/-- OEIS A366219 conjecture: every positive integer `s` is the coprime divisor shift of some
positive integer. -/
theorem main : ∀ s : ℕ, 1 ≤ s → ∃ n : ℕ, 1 ≤ n ∧ coprimeDivisorShift n = s := by
  sorry

end OMA.S_oeis_a366219
