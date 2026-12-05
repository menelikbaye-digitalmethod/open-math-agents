import OMAStatements.S_oeis_a004000

/-!
# Reduction oeis-a004000.R2: RATS splits into a finite part and a residual

The target is the RATS conjecture for `rats = sortDigits (n + rev n)`: the orbit of every
`m >= 1` meets the orbit of `1` or is eventually periodic (OEIS A004000).

This reduction cuts off the finite part and keeps the open difficulty in the large range:

* `H1` : the target conclusion for every `m` with `1 <= m <= 1000` (a finite, computable claim).
* `H2` : the target conclusion for every `m > 1000` (the open core, now stated for large `m`).

`main` is the elementary case split on `m <= 1000`, so the two hypotheses really are the two
halves of the problem; neither is a restatement of the other. `H2` inherits the whole
difficulty: an unbounded orbit that avoids the orbit of `1` would refute it.

## How to discharge `H1` (important implementation detail)

`H1` is finite, but `rats` cannot be evaluated by the kernel as it stands: `sortDigits` is
defined with `List.mergeSort`, which is well-founded recursive, so its reduction gets stuck
(verified: `#eval rats 977` prints `1567`, but `by decide : rats 977 = 1567` fails and
`by rfl` fails too; `Nat.digits`, `Nat.ofDigits`, `rev` and `+` *are* kernel-computable;
`List.mergeSort` is the only obstruction).

The fix is the bridge below: Mathlib's `List.mergeSort_eq_insertionSort` rewrites the merge
sort to the structurally recursive `List.insertionSort`, which the kernel does evaluate.
The lemma `rats_eq_insertionSort` below states `rats n` in the kernel-computable
insertion-sort form for all `n`. After `simp only [← rats_eq_insertionSort]`, concrete
instances become `decide`-checkable (tested: `rats 977 = 1567` and `rats^[5] 977 = rats^[23] 977`
in the rewritten form are both closed by `decide`; very long iterates may need
`set_option maxRecDepth 100000 in`).

Exact data for `H1` (independent Python reimplementation of the Lean definitions, which
reproduces the A004000 orbit of `1`: 1, 2, 4, 8, 16, 77, 145, 668, 1345, 6677, 13444,
55778, 133345, ...). For every `1 <= m <= 1000` the orbit either meets the orbit of `1` at
`i <= 30`, or repeats with preperiod `<= 11` and period 2 (the A066711 cycle 117 <-> 288),
8 (the A066710 cycle 111, 222, 444, 888, 1677, 3489, 12333, 44556) or 18. Concretely, for
`m <= 1000`: 484 values meet the orbit of `1` and 516 enter one of those three cycles.
So `H1` can be closed by a 1000-row witness table of pairs `(i, j)` with
`rats^[i] m = rats^[j] 1`, or `(i, p)` with `rats^[i+p] m = rats^[i] m`.

What would close the problem: `H2` (or, via the merged reduction R1, the statement that no
orbit is unbounded while avoiding the orbit of `1`). No bounded-state or finite-computation
argument can prove it: the digit count of an orbit can grow (`1` itself reaches
12333334444, 55666667777, 123333334444, ... one digit per two steps), so unboundedness is
not excluded by any finite invariant.
-/

namespace OMA.R_oeis_a004000_R2

/-- `rats` written with `List.insertionSort` instead of `List.mergeSort`. This form is
kernel-computable, while `rats` itself is not (`List.mergeSort` is well-founded recursive).
Use `simp only [← rats_eq_insertionSort]` to evaluate concrete RATS values by `decide`. -/
theorem rats_eq_insertionSort (n : ℕ) :
    Nat.ofDigits 10 (((Nat.digits 10 (n + OMA.S_oeis_a004000.rev n)).insertionSort
      (· ≤ ·))).reverse = OMA.S_oeis_a004000.rats n := by
  unfold OMA.S_oeis_a004000.rats OMA.S_oeis_a004000.sortDigits
  rw [List.mergeSort_eq_insertionSort]

/-- The target conclusion for `1 <= m <= 1000`. -/
def H1 : Prop :=
  ∀ m : ℕ, 1 ≤ m → m ≤ 1000 →
    (∃ i j : ℕ, (OMA.S_oeis_a004000.rats)^[i] m = (OMA.S_oeis_a004000.rats)^[j] 1) ∨
      (∃ i p : ℕ, 0 < p ∧ (OMA.S_oeis_a004000.rats)^[i + p] m = (OMA.S_oeis_a004000.rats)^[i] m)

/-- The target conclusion for `m > 1000`: the open core of RATS. -/
def H2 : Prop :=
  ∀ m : ℕ, 1000 < m →
    (∃ i j : ℕ, (OMA.S_oeis_a004000.rats)^[i] m = (OMA.S_oeis_a004000.rats)^[j] 1) ∨
      (∃ i p : ℕ, 0 < p ∧ (OMA.S_oeis_a004000.rats)^[i + p] m = (OMA.S_oeis_a004000.rats)^[i] m)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a004000.main := by
  intro h1 h2 m hm
  by_cases h : m ≤ 1000
  · exact h1 m hm h
  · exact h2 m (by omega)

end OMA.R_oeis_a004000_R2
