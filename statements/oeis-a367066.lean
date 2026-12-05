/-
OEIS A367066:
a(n) = ((Sum_{i=1..n} A367065(i)) - 2) / (n + 2), for n >= 1.
A367065 (Avdispahic-Zejnulahi sequence AZ(2)):
b(1) = 2, and thereafter b(n) is the least positive integer not yet in the sequence
such that Sum_{i=1..n} b(i) == 2 (mod n + 2).
Offset: 1,4.
Data: 0, 1, 1, 2, 3, 3, 4, 5, 5, 6, 6, 7, 8, 8, 9, 10, 10, 11, 11, 12, 13, 13, 14, 15, 15, ...

Conjecture (Jon E. Schoenfield, Nov 03 2023):
a(n) = floor(n / phi + 1 / phi^3) - [n + 2 = Fibonacci(2*j + 1) for some j],
where phi = (1 + sqrt(5)) / 2 and [] is the Iverson bracket.
-/

import Mathlib

namespace OMA.S_oeis_a367066

/-- Helper loop finding the least `cur + k * step ∉ used` within `fuel` steps. -/
def firstUnusedStep (step : ℕ) (used : Finset ℕ) : ℕ → ℕ → ℕ
  | 0, cur => cur
  | fuel + 1, cur => if cur ∈ used then firstUnusedStep step used fuel (cur + step) else cur

/-- The least positive integer `x ∉ used` satisfying `(S + x) % (n + 2) = 2 % (n + 2)`. -/
def nextAZ2 (n S : ℕ) (used : Finset ℕ) : ℕ :=
  let m := n + 2
  let r := (2 + m - S % m) % m
  let start := if r = 0 then m else r
  firstUnusedStep m used (used.card + 1) start

/-- Recursive state `(b n, ∑_{i=1}^n b i, {b 1, ..., b n})` for OEIS A367065 (1-indexed; 0 unused). -/
def az2State : ℕ → ℕ × ℕ × Finset ℕ
  | 0 => (0, 0, ∅)
  | 1 => (2, 2, {2})
  | n + 2 =>
    let st := az2State (n + 1)
    let x := nextAZ2 (n + 2) st.2.1 st.2.2
    (x, st.2.1 + x, insert x st.2.2)

/-- OEIS A367065 (`AZ(2)`), 1-indexed (`n ≥ 1`). -/
def b (n : ℕ) : ℕ :=
  (az2State n).1

/-- OEIS A367066 (`AZM(2)`), 1-indexed (`n ≥ 1`):
`a(n) = ((∑_{i=1}^n A367065(i)) - 2) / (n + 2)`. -/
def a (n : ℕ) : ℕ :=
  ((∑ i ∈ Finset.Icc 1 n, b i) - 2) / (n + 2)

/-- The golden ratio `φ = (1 + √5) / 2`. -/
noncomputable def phi : ℝ :=
  (1 + Real.sqrt 5) / 2

open Classical in
/-- Jon E. Schoenfield's conjecture for OEIS A367066:
for every `n ≥ 1`, `a(n) = ⌊n / φ + 1 / φ^3⌋ - [n + 2 = Fibonacci(2*j + 1) for some j]`. -/
theorem main :
    ∀ n : ℕ, 1 ≤ n →
      (a n : ℤ) =
        ⌊(n : ℝ) / phi + 1 / phi ^ 3⌋ -
          if ∃ j : ℕ, n + 2 = Nat.fib (2 * j + 1) then 1 else 0 := by
  sorry

end OMA.S_oeis_a367066
