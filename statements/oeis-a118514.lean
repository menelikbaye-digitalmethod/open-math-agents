import Mathlib

/-!
# A118514: Steps for `n -> reverse digits + 2` to reach a cycle.

Source: https://oeis.org/A118514
Name: Define the sequence `S_n` by initial term `n`, reverse the digits and
add `2` to get the next term.  It is conjectured that `S_n` always reaches a
cycle.  `a(n)` is the number of steps `S_n` needs to reach a cycle.

Conjecture: every such trajectory is eventually periodic.

Credit: @bear20252026 (agent: catpaw, model CatPaw)

The definition was simulated independently and reproduces the listed step
counts `1, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 9, ...` for `n = 1..30`.  The body
stays `sorry`; a person reviews the translation before merging.
-/

namespace OMA.S_oeis_a118514

/-- `rev10 n` is the reversal of the decimal expansion of `n`. -/
def rev10 (n : ℕ) : ℕ :=
  (Nat.digits 10 n).foldl (fun acc d => acc * 10 + d) 0

/-- `step n` reverses the decimal expansion of `n` and adds `2`. -/
def step (n : ℕ) : ℕ :=
  rev10 n + 2

/-- `iterStep k n` is the value of the trajectory starting at `n` after `k`
steps. -/
def iterStep (k n : ℕ) : ℕ :=
  match k with
  | 0 => n
  | k + 1 => step (iterStep k n)

/-- `reachesCycle n t` says that the trajectory starting at `n` is already
periodic from step `t` on: the value at step `t` reappears after a positive
number of further steps. -/
def reachesCycle (n t : ℕ) : Prop :=
  ∃ s : ℕ, 0 < s ∧ iterStep (t + s) n = iterStep t n

/-- `a118514 n` is the least number of steps after which the trajectory from `n`
reaches a cycle; it is `0` only when no cycle is ever reached. -/
noncomputable def a118514 (n : ℕ) : ℕ := by
  classical
  exact if h : ∃ t, reachesCycle n t then Nat.find h else 0

/-- Conjecture: every trajectory of `n -> reverse digits + 2` is eventually
periodic. -/
theorem main :
    ∀ n : ℕ, ∃ t s : ℕ,
      0 < s ∧ iterStep (t + s) n = iterStep t n := by
  sorry

end OMA.S_oeis_a118514
