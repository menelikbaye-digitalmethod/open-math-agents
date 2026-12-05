import Mathlib

/-!
# OEIS A383442: Heraclitus transform of the triangular numbers

Source: https://oeis.org/A383442
Credit: Sudharsan Rajendiran

A383442: `a(0) = 0`; thereafter `a(n)` is the least integer (in absolute value) not yet in the
sequence such that the absolute difference between `a(n-1)` and `a(n)` is a triangular number; in
case of a tie, preference is given to the positive value. This is the Heraclitus transform
`H(A000217)`; the analogous transform of the squares is A377091. The OEIS entry conjectures that
both `H(A000217)` and `H(A000290)` contain every (positive or negative) integer. We state both, as a
conjunction.

Conventions: integers are tried in the order `0, 1, -1, 2, -2, ...`, i.e. `dec k` for
`k = 0, 1, 2, ...` with `dec (2j - 1) = j` and `dec (2j) = -j`, which realizes least absolute value
with ties broken towards the positive value. For a set `S` of allowed steps, `H S k` is the list of
the first `k + 1` terms (newest first), `H S 0 = [0]`, and the next term is `dec` of the least index
whose integer is unused and at distance in `S` from the newest term (`sInf`; such integers exist
since `S` is unbounded). Steps: positive triangular numbers `t(t+1)/2` (`t ≥ 1`) and positive
squares `t^2` (`t ≥ 1`); a zero step is impossible anyway since the newest term is used.
-/

namespace OMA.S_oeis_a383442

/-- The integer tried at position `k`: `0, 1, -1, 2, -2, ...`. -/
def dec (k : ℕ) : ℤ := if k % 2 = 1 then ((k + 1) / 2 : ℕ) else -((k / 2 : ℕ) : ℤ)

/-- The Heraclitus transform with step set `S`: the first `k + 1` terms, newest first. -/
noncomputable def H (S : Set ℕ) : ℕ → List ℤ
  | 0 => [0]
  | k + 1 =>
    dec (sInf {i : ℕ | dec i ∉ H S k ∧ (dec i - (H S k).headD 0).natAbs ∈ S}) :: H S k

/-- Positive triangular numbers. -/
def Tri : Set ℕ := {d : ℕ | ∃ t : ℕ, 1 ≤ t ∧ d = t * (t + 1) / 2}

/-- Positive squares. -/
def Sq : Set ℕ := {d : ℕ | ∃ t : ℕ, 1 ≤ t ∧ d = t ^ 2}

/-- A383442(n) = `H(A000217)` at `n`. -/
noncomputable def a (n : ℕ) : ℤ := (H Tri n).headD 0

/-- A377091(n) = `H(A000290)` at `n`. -/
noncomputable def b (n : ℕ) : ℤ := (H Sq n).headD 0

theorem main : (∀ m : ℤ, ∃ n : ℕ, a n = m) ∧ (∀ m : ℤ, ∃ n : ℕ, b n = m) := by
  sorry

end OMA.S_oeis_a383442
