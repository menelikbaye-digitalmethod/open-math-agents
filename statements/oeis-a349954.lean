import Mathlib

/-!
# A349954: number of extrema that result from iterating the reduced Collatz function R(k) = A139391(k) on 2n-1 to yield 1

Source: https://oeis.org/A349954

Claim (from the entry, comment section): "The trajectory starts with a minimum for odd n and
with a maximum (see A351974) for even n (>=2). Since the trajectory always stops at 1 (a
minimum) assuming the Collatz conjecture holds, a(n) is odd if n is odd and vice versa."

Formalization notes.
* Offset 1. `R k` is A139391(k) on odd k: the odd part of 3k+1. `oddPart c` divides c by 2
  while it is even and nonzero (the fuel c is more than enough), matching c//(c&-c) in the
  entry's Python program for c > 0.
* `loop f m d ct` is the while loop of that program: while m > 1, if (R(m) - m)*d < 0 then
  ct is increased and d negated, and m becomes R(m). It runs on at most f values of m.
* a(n) is only defined when the trajectory of 2n-1 under R reaches 1 (`Reaches n`), as the
  entry says ("assuming the Collatz conjecture holds"). Then a(1) = 0 and for n >= 2,
  a(n) = loop k (R(2n-1)) (R(2n-1) - (2n-1)) 1, where k is the least number of steps from
  2n-1 to 1; this many runs of the loop are enough. When the trajectory does not reach 1 we
  put a(n) = 0, a value the statement never uses.
* The parity claim fails at n = 1 (a(1) = 0); the entry's sentence speaks of trajectories
  that start with a minimum or a maximum, which is the case n >= 2, so the claim is stated
  for n >= 2 with the hypothesis that the trajectory of 2n-1 reaches 1.
-/

namespace OMA.S_oeis_a349954

/-- Divide by 2 while even and nonzero, at most f times. -/
def halve : ℕ → ℕ → ℕ
  | 0, c => c
  | f + 1, c => if c % 2 = 0 ∧ c ≠ 0 then halve f (c / 2) else c

/-- The odd part of c > 0 (A000265). -/
def oddPart (c : ℕ) : ℕ := halve c c

/-- The reduced Collatz function on odd k: the odd part of 3k+1 (A139391). -/
def R (k : ℕ) : ℕ := oddPart (3 * k + 1)

/-- The while loop of the entry's program, run on at most f values of m. -/
def loop : ℕ → ℕ → ℤ → ℕ → ℕ
  | 0, _, _, ct => ct
  | f + 1, m, d, ct =>
    if m ≤ 1 then ct
    else if ((R m : ℤ) - m) * d < 0 then loop f (R m) (-d) (ct + 1)
    else loop f (R m) d ct

/-- The trajectory of 2n-1 under R reaches 1. -/
def Reaches (n : ℕ) : Prop := ∃ k : ℕ, R^[k] (2 * n - 1) = 1

open Classical in
/-- A349954(n), defined when the trajectory of 2n-1 reaches 1. -/
noncomputable def a (n : ℕ) : ℕ :=
  if h : Reaches n then
    (if n = 1 then 0
     else loop (Nat.find h) (R (2 * n - 1)) ((R (2 * n - 1) : ℤ) - (2 * n - 1)) 1)
  else 0

theorem main : ∀ n : ℕ, 2 ≤ n → Reaches n → a n % 2 = n % 2 := by
  sorry

end OMA.S_oeis_a349954
