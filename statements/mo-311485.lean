import Mathlib

/-!
# Irrationality of the sum of reciprocals of an irreducible polynomial

Source: https://mathoverflow.net/questions/311485

Question (MathOverflow 311485, 2018): let `f ∈ ℤ[x]` be an irreducible polynomial of degree at
least 2. Is `∑_{n=1}^∞ 1/f(n)` irrational, or is there an irreducible `f` for which this number
is rational? A second, more general part asks the same when `f(x)` and `f(x+n)` are coprime for
every `n ∈ ℕ`; we formalize only the first (main) question, which the second generalizes. The
question has no answers on MathOverflow; irrationality is known only in special cases.

Modelling choices:
* `main` states the affirmative alternative posed first (the sum is always irrational). No
  `answer(...)` is used.
* Irreducibility is Mathlib's `Irreducible` in `ℤ[X]`, as in the source. With degree at least 2
  this gives no rational (hence no integer) roots, so every term `1/f(n)` is defined, and the
  series converges absolutely, so `tsum` is the genuine sum.
* The sum over `n ≥ 1` is written as `∑' n : ℕ` of `1 / f(n + 1)`, computed in `ℝ`.
-/

namespace OMA.S_mo_311485

open Polynomial

theorem main : ∀ f : ℤ[X], Irreducible f → 2 ≤ f.natDegree →
    Irrational (∑' n : ℕ, 1 / ((f.eval ((n : ℤ) + 1) : ℤ) : ℝ)) := by
  sorry

end OMA.S_mo_311485
