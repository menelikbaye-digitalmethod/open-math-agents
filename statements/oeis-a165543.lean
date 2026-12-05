import Mathlib

/-!
# OEIS A165543: permutations avoiding 3241 and 4321

Source: https://oeis.org/A165543
Credit: Sudharsan Rajendiran

A165543(n) is the number of permutations of length `n` which avoid both the patterns 3241 and
4321. Colin Defant conjectured (Sep 2018) that `a(n)` is also the number of permutations `π` of
length `n` such that `s(π)` avoids the patterns 231 and 321, where `s` is West's stack-sorting map.

Conventions: offset 0. A permutation `σ` of `Fin n` is identified with its one-line notation
`List.ofFn (fun i => (σ i : ℕ))` (values `0, ..., n-1`). Patterns are written 0-based
(3241 is `[2, 1, 3, 0]`, 4321 is `[3, 2, 1, 0]`, 231 is `[1, 2, 0]`, 321 is `[2, 1, 0]`). A list `w`
contains the pattern `π` if some sublist `u` of `w` of the same length as `π` is order-isomorphic to
`π`. West's stack-sorting map reads the input left to right; before pushing an entry `x` it pops
(to the output) every entry on top of the stack that is smaller than `x`; at the end the stack is
emptied from the top. The stack is a list with its top at the head.
-/

namespace OMA.S_oeis_a165543

/-- `w` avoids the pattern `π`. -/
def Avoids (w π : List ℕ) : Prop :=
  ∀ u : List ℕ, List.Sublist u w → u.length = π.length →
    ¬ ∀ i j : ℕ, i < π.length → j < π.length → (u.getD i 0 < u.getD j 0 ↔ π.getD i 0 < π.getD j 0)

/-- Pop the entries smaller than `x` from the top of the stack: returns (popped in order, rest). -/
def popLess (x : ℕ) : List ℕ → List ℕ × List ℕ
  | [] => ([], [])
  | t :: st => if t < x then ((popLess x st).1.cons t, (popLess x st).2) else ([], t :: st)

/-- West's stack sort of the remaining input, given the current stack (top at the head). -/
def sortAux : List ℕ → List ℕ → List ℕ
  | [], st => st
  | x :: xs, st => (popLess x st).1 ++ sortAux xs (x :: (popLess x st).2)

/-- West's stack-sorting map `s`. -/
def stackSort (w : List ℕ) : List ℕ := sortAux w []

/-- One-line notation of a permutation of `Fin n`. -/
def oneLine {n : ℕ} (σ : Equiv.Perm (Fin n)) : List ℕ := List.ofFn fun i => (σ i : ℕ)

open Classical in
/-- A165543(n): permutations of length `n` avoiding 3241 and 4321. -/
noncomputable def a (n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
    (fun σ => Avoids (oneLine σ) [2, 1, 3, 0] ∧ Avoids (oneLine σ) [3, 2, 1, 0])).card

open Classical in
/-- The number of permutations `π` of length `n` with `s(π)` avoiding 231 and 321. -/
noncomputable def b (n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
    (fun σ => Avoids (stackSort (oneLine σ)) [1, 2, 0] ∧
      Avoids (stackSort (oneLine σ)) [2, 1, 0])).card

/-- Conjecture (Defant): the two counts agree for every `n`. -/
theorem main : ∀ n : ℕ, a n = b n := by
  sorry

end OMA.S_oeis_a165543
