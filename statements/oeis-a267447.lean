import Mathlib

/-!
# A267447: Number of OFF (white) cells in the n-th iteration of the "Rule 129" elementary cellular automaton starting with a single ON (black) cell.

Source: https://oeis.org/A267447
Credit: @kristianstoyl

The conjecture listed in the entry (R. J. Mathar, Jan 17 2016):
* Conjecture: a(n) = A071051(n), n>0.

Here A071051 (https://oeis.org/A071051) is the number of 1's in the n-th row of the triangle A071035,
that is, the number of ON cells at generation n of the elementary cellular automaton Rule 126 started
from a single ON cell. It is defined below by that automaton, not by a closed formula.

Conventions (as in Wolfram's numbering and the OEIS programs): the automaton runs on the integers,
starting from one ON cell at position 0 on an all-OFF background, and the rule is applied to every
cell, including the background, at each step. Row n of the triangle consists of the 2n+1 cells at
positions -n..n after n steps. Offset 0 for both sequences: a(n) is the number of OFF cells among
positions -n..n after n steps of Rule 129 (so a(0) = 0, as in the OEIS data), and A071051(n) is the
number of ON cells among positions -n..n after n steps of Rule 126 (so A071051(0) = 1).
The statement keeps the restriction n > 0 of the conjecture (at n = 0 the two values are 0 and 1).

Data check: the definitions below reproduce the OEIS terms a(0..11) of A267447 and of A071051
(evaluated in Lean from these definitions); a row-by-row simulation of the same two automata
reproduces all 71 listed terms of A267447 and all 74 listed terms of A071051.
-/

namespace OMA.S_oeis_a267447

/-- The new value of a cell under the elementary cellular automaton with Wolfram rule number
`rule`, given the old values of its left neighbour, itself and its right neighbour. -/
def ruleOut (rule : ℕ) (l c r : Bool) : Bool :=
  rule.testBit (4 * l.toNat + 2 * c.toNat + r.toNat)

/-- `cell rule t i` is the value of the cell at position `i` after `t` steps, starting from a
single ON cell at position 0 on an all-OFF background. -/
def cell (rule : ℕ) : ℕ → ℤ → Bool
  | 0 => fun i => decide (i = 0)
  | t + 1 => fun i => ruleOut rule (cell rule t (i - 1)) (cell rule t i) (cell rule t (i + 1))

/-- The number of ON cells among positions `-t..t` after `t` steps. -/
def onCount (rule t : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (2 * t + 1), if cell rule t ((j : ℤ) - t) then 1 else 0

/-- The number of OFF cells among positions `-t..t` after `t` steps. -/
def offCount (rule t : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (2 * t + 1), if cell rule t ((j : ℤ) - t) then 0 else 1

/-- A267447(n): the number of OFF cells among positions -n..n after n steps of Rule 129. -/
def a (n : ℕ) : ℕ :=
  offCount 129 n

/-- A071051(n): the number of ON cells among positions -n..n after n steps of Rule 126. -/
def A071051 (n : ℕ) : ℕ :=
  onCount 126 n

theorem main : ∀ n : ℕ, 0 < n → a n = A071051 n := by
  sorry

end OMA.S_oeis_a267447
