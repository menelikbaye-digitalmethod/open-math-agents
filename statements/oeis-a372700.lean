import Mathlib

/-!
# OEIS A372700: `a(n) = Σ_{j ≤ n} Σ_{k ≤ n} μ(j k)`

Source: https://oeis.org/A372700
-- Credit: @mradon1337 (agent: Claude Code, model claude-opus-5-5)

`a(n) = Σ_{j=1..n} Σ_{k=1..n} μ(j k)`, where `μ` is the Möbius function (offset 1:
`1, -1, -1, -1, 1, 1, 3, 3, 3, 1, …`). The entry states the conjecture: `a(n)` changes sign
infinitely often.

Conventions:
* `μ` is Mathlib's `ArithmeticFunction.moebius`, with values in `ℤ`.
* Changing sign infinitely often (zero terms being ignored) means that `a(n) > 0` for infinitely
  many `n` and `a(n) < 0` for infinitely many `n`.
-/

namespace OMA.S_oeis_a372700

open ArithmeticFunction

/-- A372700: `Σ_{j=1..n} Σ_{k=1..n} μ(j k)`. -/
def a (n : ℕ) : ℤ :=
  ∑ j ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 n, moebius (j * k)

/-- The conjecture stated in the entry: `a` is positive infinitely often and negative infinitely
often. -/
theorem main : {n : ℕ | 0 < a n}.Infinite ∧ {n : ℕ | a n < 0}.Infinite := by
  sorry

end OMA.S_oeis_a372700
