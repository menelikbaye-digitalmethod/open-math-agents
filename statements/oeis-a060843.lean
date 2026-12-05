import Mathlib

/-!
# OEIS A060843: Busy Beaver maximum shifts function at n = 5

Source: https://oeis.org/A060843
Reference: Scott Aaronson, The Busy Beaver Frontier (Conjecture 10).

A060843(n), commonly denoted S(n) or BB(n), is the maximal number of steps
(transitions) that an n-state, 2-symbol deterministic Turing machine with a
separate halting state can execute starting from an all-blank doubly infinite
tape before halting.

The conjecture recorded in OEIS A060843 states that a(5) = 47176870.

Modelling choices:
* A Turing machine with `n` non-halting states (`Fin n`), a separate halting
  state (`none : Option (Fin n)`), and binary tape alphabet (`Bool`, with
  `false` representing the blank symbol `0`) is given by its transition table
  `Fin n → Bool → Bool × Dir × Option (Fin n)`.
* At each step from a non-halting state `some q`, the machine reads the symbol
  at `head : ℤ`, writes a new symbol, shifts the head one cell left or right,
  and enters the next state (which may be `none` for halt). The halting
  transition itself counts as one step (matching `a(1) = 1`, `a(2) = 6`,
  `a(3) = 21`, `a(4) = 107`, `a(5) = 47176870`).
* Starting from state `0` (for `n > 0`) on the all-blank tape at position `0`,
  `HaltsIn M k` asserts that `M` reaches the halting state at step `k` and not
  earlier. Since `TM n` is finite and each machine halts in at most one step
  count, the set of halting step counts is finite and nonempty, so its `sSup`
  in `ℕ` is its exact maximum.
-/

namespace OMA.S_oeis_a060843

/-- Head movement direction on a doubly infinite tape. -/
inductive Dir : Type
  | left
  | right

/-- An `n`-state, 2-symbol Turing machine with a separate halting state `none`. -/
abbrev TM (n : ℕ) : Type :=
  Fin n → Bool → Bool × Dir × Option (Fin n)

/-- A configuration of an `n`-state Turing machine on a doubly infinite binary tape. -/
structure Config (n : ℕ) where
  state : Option (Fin n)
  head : ℤ
  tape : ℤ → Bool

/-- Move the tape head one cell left or right. -/
def move (d : Dir) (p : ℤ) : ℤ :=
  match d with
  | Dir.left => p - 1
  | Dir.right => p + 1

/-- Initial configuration: all-blank tape, head at `0`, in initial state `0` (or halted if `n = 0`). -/
def initConfig (n : ℕ) : Config n where
  state := if h : 0 < n then some ⟨0, h⟩ else none
  head := 0
  tape := fun _ => false

/-- Execute a single transition step of `M` (leaving halted configurations unchanged). -/
def step {n : ℕ} (M : TM n) (c : Config n) : Config n :=
  match c.state with
  | none => c
  | some q =>
      let (w, d, q') := M q (c.tape c.head)
      { state := q'
        head := move d c.head
        tape := Function.update c.tape c.head w }

/-- `M` halts in exactly `k` steps starting from the initially blank tape. -/
def HaltsIn {n : ℕ} (M : TM n) (k : ℕ) : Prop :=
  ((step M)^[k] (initConfig n)).state = none ∧
  ∀ j < k, ((step M)^[j] (initConfig n)).state ≠ none

/-- OEIS A060843: the maximum number of steps taken by a halting `n`-state, 2-symbol
Turing machine starting on an initially blank tape. -/
noncomputable def busyBeaverSteps (n : ℕ) : ℕ :=
  sSup { k : ℕ | ∃ M : TM n, HaltsIn M k }

/-- OEIS A060843 conjecture (Aaronson, Conjecture 10): `BB(5) = 47176870`. -/
theorem main : busyBeaverSteps 5 = 47176870 := by
  sorry

end OMA.S_oeis_a060843
