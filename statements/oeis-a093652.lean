import Mathlib

/-!
# A093652: identifying its denominator sequence with A082630
Sources: https://oeis.org/A093652 and https://oeis.org/A082630
Credit: @rgoldman73-dev (Codex).

The conjecture is b(n) = A082630(n) for every n >= 1. The auxiliary
sequence b has initial values 1, 2, 5, 8 and recurrence
b(n) = 4*b(n-2) - b(n-4) for n >= 5.

A082630 is specified by Zhuorui He's published sequential algorithm
(July 16, 2025), which starts at (X,Y)=(1,1), emits X, repeatedly
replaces Y by X+Y while 7*(X+Y) <= 11*X, and then replaces X by X+Y.
The inner loop runs at most once for positive X,Y: after one update,
7*(X+(X+Y)) > 11*X. Thus the conditional below implements that loop.
All reachable coordinates are positive. Neither definition uses the
conjectured recurrence for A082630.

This formulation uses the published sequential algorithm as the
specification of A082630. Its equivalence to the original simultaneous
finite-row insertion limit is not formalized here. Integer values retain
ordinary subtraction in the recurrence; both definitions use index n-1
because the source starts at n=1.
-/

namespace OMA.S_oeis_a093652

def step (p : ℤ × ℤ) : ℤ × ℤ :=
  if 7 * (p.1 + p.2) ≤ 11 * p.1 then
    (2 * p.1 + p.2, p.1 + p.2)
  else (p.1 + p.2, p.2)

def state : ℕ → ℤ × ℤ
  | 0 => (1, 1)
  | n + 1 => step (state n)

def bZero : ℕ → ℤ
  | 0 => 1
  | 1 => 2
  | 2 => 5
  | 3 => 8
  | n + 4 => 4 * bZero (n + 2) - bZero n

def b (n : ℕ) : ℤ := bZero (n - 1)

def a082630 (n : ℕ) : ℤ := (state (n - 1)).1

theorem main : ∀ n : ℕ, 1 ≤ n → b n = a082630 n := by
  sorry

end OMA.S_oeis_a093652
