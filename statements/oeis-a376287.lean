import Mathlib

/-!
# OEIS A376287: first occurrence of n in A129363 (partitions of 2k into two twin primes)

Source: https://oeis.org/A376287
Credit: Sudharsan Rajendiran

A129363(k) (offset 1) is the number of partitions of `2k` into the sum of two twin primes (primes
`p` such that `p - 2` or `p + 2` is prime). A376287(n) records the first occurrence of `n` in
A129363 (as the even number `2k`, per its Mathematica program), or 0 if no such number exists.
The entry conjectures that `a(n) > 0` for all `n`, i.e. every `n ≥ 0` occurs as a value of
A129363. We state this conjecture.

Conventions: `IsTwin p` means `p` is prime and `p - 2` or `p + 2` is prime (`p - 2` is truncated
subtraction, harmless since `0, 1` are not prime). A partition `2k = p + q` is unordered, counted with
`p ≤ q`, i.e. `p ≤ k`.
-/

namespace OMA.S_oeis_a376287

/-- `p` is a twin prime (a member of A001097). -/
def IsTwin (p : ℕ) : Prop := p.Prime ∧ ((p - 2).Prime ∨ (p + 2).Prime)

open Classical in
/-- A129363(k): the number of partitions of `2k` into two twin primes. -/
noncomputable def c (k : ℕ) : ℕ :=
  ((Finset.range (k + 1)).filter fun p => IsTwin p ∧ IsTwin (2 * k - p)).card

theorem main : ∀ n : ℕ, ∃ k : ℕ, 1 ≤ k ∧ c k = n := by
  sorry

end OMA.S_oeis_a376287
