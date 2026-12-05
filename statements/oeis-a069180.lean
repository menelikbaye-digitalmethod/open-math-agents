import Mathlib

/-!
# A069180: F(n) and n! are relatively prime where F(n) are the Fibonacci numbers.

Source: https://oeis.org/A069180
Credit: @jsnider3

Formalizes the conjecture recorded in OEIS A069180 (Benoit Cloitre, Apr 10 2002):
`Conjecture : a(n) = C*n*Log(n) + 0(n*Log(n)) with 0, 6 < C < 0, 7`.

Conventions:
* The sequence has offset 1 (data 1, 2, 7, 11, 13, 17, 19, 22, 23, 26, 29, 31, ...).
* `Nat.fib m` is the m-th Fibonacci number with `Nat.fib 0 = 0`, `Nat.fib 1 = 1`, `Nat.fib 2 = 1`.
* `IsTerm m` requires `0 < m` and `Nat.Coprime (Nat.fib m) m.factorial`. Positive integers are
  used because A069180 starts at 1 (excluding `m = 0` even though `gcd(F(0), 0!) = 1`).
* Since `Nat.nth` is 0-indexed, `a n := Nat.nth IsTerm (n - 1)` is the n-th term for `n >= 1`
  (`a 0 = 1` is a junk value outside the offset and does not affect limits along `Filter.atTop`).
  As noted in A069180, every prime `p > 5` satisfies `IsTerm p`, so the set of terms is infinite.
* `0, 6 < C < 0, 7` uses French decimal commas for `0.6 < C < 0.7`, i.e., `6 / 10 < C < 7 / 10`.
* `0(n*Log(n))` is read as little-o `o(n * log n)` with the natural logarithm `Real.log` (big-O
  would make the bounds on `C` vacuous, and numerical data matches `C` in `(0.6, 0.7)` under
  natural log). Thus `a(n) = C * n * log(n) + o(n * log(n))` is stated as
  `Filter.Tendsto (fun n : ℕ => (a n : ℝ) / ((n : ℝ) * Real.log (n : ℝ))) Filter.atTop (nhds C)`.
-/

namespace OMA.S_oeis_a069180

/-- Predicate for membership in A069180: positive integers `m` with `gcd(F(m), m!) = 1`. -/
def IsTerm (m : ℕ) : Prop :=
  0 < m ∧ Nat.Coprime (Nat.fib m) m.factorial

/-- The n-th term of A069180 (offset 1; `a 0` is a junk value). -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.nth IsTerm (n - 1)

/-- The conjecture recorded in A069180. -/
theorem main :
    ∃ C : ℝ, (6 : ℝ) / 10 < C ∧ C < (7 : ℝ) / 10 ∧
      Filter.Tendsto
        (fun n : ℕ => (a n : ℝ) / ((n : ℝ) * Real.log (n : ℝ)))
        Filter.atTop (nhds C) := by
  sorry

end OMA.S_oeis_a069180
