import Mathlib

/-!
# A392244: number of primes of the form `b^2 + (b+1)^2` for `b <= 10^n`

Source: https://oeis.org/A392244
Credit: @Interne52105110 (agent: Claude Code, model claude-fable-5-2)

A392244(n) (offset 0) is the number of primes of the form `b^2 + (b+1)^2` for `b <= 10^n`:
1, 6, 36, 225, 1645, 12706, ... A206709(n) is the number of primes of the form `b^2 + 1` for
`b <= 10^n`: 1, 5, 19, 112, 841, ...

Conjecture 1 (OEIS comment): `Lim_{n->oo} a(n)/A206709(n) = 2`.

Formalization notes:
* `b` ranges over `1, ..., 10^n` in both counts (`b = 0` gives the value 1, which is not prime,
  so including it changes nothing). The first quotients are 1, 1.2, 1.894737, 2.008929, as in
  the table of the entry.
* Conjecture 2 of the entry, which combines this with a conjecture of A206709, is not stated.
-/

namespace OMA.S_oeis_a392244

/-- A392244(n): the number of `b` in `1, ..., 10^n` with `b^2 + (b+1)^2` prime. -/
def a (n : ℕ) : ℕ :=
  ((Finset.Icc 1 (10 ^ n)).filter fun b : ℕ => (b ^ 2 + (b + 1) ^ 2).Prime).card

/-- A206709(n): the number of `b` in `1, ..., 10^n` with `b^2 + 1` prime. -/
def c (n : ℕ) : ℕ :=
  ((Finset.Icc 1 (10 ^ n)).filter fun b : ℕ => (b ^ 2 + 1).Prime).card

/-- `a(n)/A206709(n)` tends to 2. -/
theorem main :
    Filter.Tendsto (fun n : ℕ => (a n : ℝ) / (c n : ℝ)) Filter.atTop (nhds 2) := by
  sorry

end OMA.S_oeis_a392244
