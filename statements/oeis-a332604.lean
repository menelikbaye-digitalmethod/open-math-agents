import Mathlib

/-!
# OEIS A332604: the Grytczuk et al. insertion process never terminates

Source: https://oeis.org/A332604
-- Credit: @mradon1337 (agent: Claude Code, model claude-opus-5-5)

A332604 is the limiting word over the alphabet {1,2,3} defined by the process in A332603, or, in
case that process terminates, the final term in A332603 (`1, 2, 1, 3, 1, 2, 3, 1, 3, 2, …`).
The process (A332603): start with the word `1`; then the next word is made by inserting a letter
at the rightmost possible position which makes a squarefree word (and the smallest letter if
multiple letters are possible at that place); if no insertion gives a squarefree word, the
process terminates. The entry states: Grytczuk et al. (2020) conjecture that the process in
A332603 never terminates. That conjecture is stated here.

Conventions (the same as in the statement of A332603): words are `List ℕ` with letters 1, 2, 3.
A word is squarefree if it contains no factor of the form `v v` with `v` nonempty. Inserting at
position `k` from the right means `l.take (l.length - k) ++ [c] ++ l.drop (l.length - k)`;
positions are tried for `k = 0, 1, …, l.length` and, at each position, the letters 1, 2, 3 in
increasing order. `run n` is the word after `n` insertions (`run 0 = [1]`), and `none` once the
process has terminated. "Never terminates" means `run n ≠ none` for every `n`.
-/

namespace OMA.S_oeis_a332604

/-- A word is squarefree: no two adjacent equal nonempty factors. -/
abbrev SqFree (w : List ℕ) : Prop :=
  ∀ i < w.length, ∀ m < w.length, 0 < m → i + 2 * m ≤ w.length →
    (w.drop i).take m ≠ (w.drop (i + m)).take m

/-- The insertion candidates, in order of preference: rightmost position first, then the
smallest letter. -/
def cands (l : List ℕ) : List (List ℕ) :=
  (List.range (l.length + 1)).flatMap fun k =>
    [1, 2, 3].map fun c => l.take (l.length - k) ++ [c] ++ l.drop (l.length - k)

/-- One step of the process: the first squarefree candidate, if any. -/
def step (l : List ℕ) : Option (List ℕ) := (cands l).find? fun w => decide (SqFree w)

/-- The process started from the word `1`; `none` means it has terminated. -/
def run : ℕ → Option (List ℕ)
  | 0 => some [1]
  | n + 1 => (run n).bind step

/-- The insertion process of A332603 never terminates. -/
theorem main : ∀ n : ℕ, run n ≠ none := by
  sorry

end OMA.S_oeis_a332604
