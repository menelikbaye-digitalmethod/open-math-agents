import Mathlib

/-!
# OEIS A240669: the initial run of odious exponents in the factorization of `(2n)!`

Source: https://oeis.org/A240669
-- Credit: @mradon1337 (agent: Claude Code, model claude-opus-5-5)

`a(n)` is the number of the first odious exponents (A000069) in the prime power factorization of
`(2n)!` (offset 1: `1, 0, 3, 4, 4, 0, 1, 0, 2, 0, …`). Example from the entry:
`28! = 2^25 · 3^13 · 5^6 · 7^4 · 11^2 · 13^2 · 17 · 19 · 23`, and only the first `2` exponents are
odious, so `a(14) = 2`. The entry states the conjecture: the sequence is unbounded (this does
not follow from Chen's theorem).

Conventions:
* A number is odious when its binary expansion has an odd number of ones (`25 = 11001₂` and
  `13 = 1101₂` are odious, `6 = 110₂` is not).
* The exponents are listed along the primes in increasing order, `2, 3, 5, …`, the `i`-th prime
  being `Nat.nth Nat.Prime i` (from `i = 0`), and the exponent of `p` in `(2n)!` is
  `(2n)!.factorization p`. `a(n)` is the length of the initial run of odious exponents (a prime
  `> 2n` has exponent `0`, which is not odious, so the run ends there).
* Unbounded: for every `M` there is `n ≥ 1` with `a(n) ≥ M`, i.e. the exponents of the first `M`
  primes in `(2n)!` are all odious.
-/

namespace OMA.S_oeis_a240669

/-- `e` is odious: its binary expansion has an odd number of ones. -/
def IsOdious (e : ℕ) : Prop :=
  Odd (Nat.digits 2 e).sum

/-- The conjecture stated in the entry: `a` is unbounded, i.e. for every `M` some `(2n)!` has odious
exponents at each of the first `M` primes. -/
theorem main : ∀ M : ℕ, ∃ n : ℕ, 1 ≤ n ∧
    ∀ i < M, IsOdious ((2 * n).factorial.factorization (Nat.nth Nat.Prime i)) := by
  sorry

end OMA.S_oeis_a240669
