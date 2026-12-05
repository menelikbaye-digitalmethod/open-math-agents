import Mathlib

/-!
# A329390: solution sequence a(n) of the complementary equation a(n) = 6 b(n+1) - 2 b(n)

Source: https://oeis.org/A329390 (OEIS Foundation, CC BY-SA 4.0).

Entry A329390 (Clark Kimberling, offset 0): Solution sequence (a(n)) of the complementary equation
a(n) = 6 b(n+1) - 2 b(n), with b(0) = 1.
Data: 10, 14, 18, 22, 26, 30, 34, 38, 48, 50, 54, 64, 66, 70, 80, 82, 86, ...

Comments: The conditions that (a(n)) and (b(n)) be increasing and complementary force the
equation a(n) = 6 b(n+1) - 2 b(n), with initial value b(0) = 1, to have a unique solution; that
is, a pair of complementary sequences (a(n)) = (10, 14, 18, 22, 26, 30, 34, ...) and (b(n)) = (1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, ...).
Conjecture: {a(n) - 5 n} is unbounded below and above.

Formalization notes:
* `leastNew s` is the least positive integer not in the finite set `s` of numbers already placed
  (the minimal excludant over positive integers).
* Starting from `b(0) = 1` (placed in `{1}`), step `n` places `b(n+1)` as `leastNew` of the
  numbers placed so far, and then sets `a(n) = 6 * b(n+1) - 2 * b(n)` and places `a(n)` as well
  (matching the Mathematica program in the OEIS entry). Because
  `a(n) = 6 * b(n+1) - 2 * b(n) > b(n+1)` and `a` has gaps >= 2, this greedy construction
  produces the unique strictly increasing complementary solution `(a, b)` of
  `a(n) = 6 * b(n+1) - 2 * b(n)` with `b(0) = 1`.
* `state n` stores `(b(n+1), a(n), U_n)`, where `U_n` is the set of numbers placed through step `n`.
* `main` states Kimberling's conjecture directly in `ℤ`: `{(a n : ℤ) - 5 * n}` is unbounded
  below and unbounded above. (Note that shifting `n` by 1 only shifts `a(n) - 5 n` by a
  constant and does not affect unboundedness.)
-/

namespace OMA.S_oeis_a329390

/-- The least positive integer that is not yet placed. -/
noncomputable def leastNew (s : Finset ℕ) : ℕ := sInf {k : ℕ | 0 < k ∧ k ∉ s}

/-- The state after step `n`: `(b(n+1), a(n), set of numbers placed so far)`. -/
noncomputable def state : ℕ → ℕ × ℕ × Finset ℕ
  | 0 =>
    let b0 := 1
    let U0 : Finset ℕ := {b0}
    let b1 := leastNew U0
    let a0 := 6 * b1 - 2 * b0
    (b1, a0, insert a0 (insert b1 U0))
  | n + 1 =>
    let bPrev := (state n).1
    let U := (state n).2.2
    let bNext := leastNew U
    let aVal := 6 * bNext - 2 * bPrev
    (bNext, aVal, insert aVal (insert bNext U))

/-- The complementary sequence `b(n)`, with `b(0) = 1` and `b(n+1) = (state n).1`. -/
noncomputable def b : ℕ → ℕ
  | 0 => 1
  | n + 1 => (state n).1

/-- A329390: the solution sequence `a(n) = 6 * b(n+1) - 2 * b(n)`. -/
noncomputable def a (n : ℕ) : ℕ := (state n).2.1

/-- Conjecture of Kimberling: `{a(n) - 5 * n}` is unbounded below and above. -/
theorem main :
    (∀ M : ℤ, ∃ n : ℕ, (a n : ℤ) - 5 * (n : ℤ) < M) ∧
    (∀ M : ℤ, ∃ n : ℕ, M < (a n : ℤ) - 5 * (n : ℤ)) := by
  sorry

end OMA.S_oeis_a329390
