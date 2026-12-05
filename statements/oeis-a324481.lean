import Mathlib

/-!
# A324481: first occurrence of n in the greedy spiral of A274641

Source: https://oeis.org/A324481

Credit: @max-otc

Claim: a(n) = c(n)*n^2 with 0.32 <= c(n) <= 1 for all n. This is stated as: for all n, 0.32*n^2 <= a(n) <= n^2.
Conventions: offset 0. The spiral starts at (0,0), goes east 1, north 1, west 2, south 2, east 3, and so on (counterclockwise).
Each cell gets the least nonnegative integer not already used in its row, column, diagonal or antidiagonal.
Not stated here: the heuristic 'maybe lim c(n) ~ 0.4'.
-/

namespace OMA.S_oeis_a324481

/-- Spiral walker state: (x, y, direction, remaining steps in segment, segment length). -/
abbrev St := ℤ × ℤ × ℕ × ℕ × ℕ

/-- Unit vector for direction d: 0 east, 1 north, 2 west, 3 south. -/
def dirVec (d : ℕ) : ℤ × ℤ :=
  if d % 4 = 0 then (1, 0) else if d % 4 = 1 then (0, 1)
  else if d % 4 = 2 then (-1, 0) else (0, -1)

/-- One step of the spiral walker. -/
def step (s : St) : St :=
  let x := s.1 + (dirVec s.2.2.1).1
  let y := s.2.1 + (dirVec s.2.2.1).2
  if s.2.2.2.1 = 1 then
    let d' := (s.2.2.1 + 1) % 4
    let len' := if d' % 2 = 0 then s.2.2.2.2 + 1 else s.2.2.2.2
    (x, y, d', len', len')
  else
    (x, y, s.2.2.1, s.2.2.2.1 - 1, s.2.2.2.2)

/-- Initial state at the origin heading east, first segment of length 1. -/
def init : St := (0, 0, 0, 1, 1)

/-- Position of the n-th cell of the spiral (n = 0 is the origin). -/
def pos (n : ℕ) : ℤ × ℤ :=
  let s := step^[n] init
  (s.1, s.2.1)

/-- Two cells share a row, column, diagonal or antidiagonal. -/
def conflict (p q : ℤ × ℤ) : Prop :=
  p.1 = q.1 ∨ p.2 = q.2 ∨ p.1 + p.2 = q.1 + q.2 ∨ p.1 - p.2 = q.1 - q.2

/-- The list of the first n values of the greedy spiral. -/
noncomputable def L : ℕ → List ℕ
  | 0 => []
  | n + 1 => L n ++ [sInf {m : ℕ | ∀ k < n, conflict (pos k) (pos n) → (L n).getD k 0 ≠ m}]

/-- Value at cell n of the spiral (A274641). -/
noncomputable def val (n : ℕ) : ℕ := (L (n + 1)).getD n 0

/-- A324481: index of first occurrence of n in the spiral. -/
noncomputable def a (n : ℕ) : ℕ := sInf {k : ℕ | val k = n}

theorem main : ∀ n : ℕ, (32 / 100 : ℝ) * (n : ℝ) ^ 2 ≤ (a n : ℝ) ∧ (a n : ℝ) ≤ (n : ℝ) ^ 2 := by
  sorry

end OMA.S_oeis_a324481
