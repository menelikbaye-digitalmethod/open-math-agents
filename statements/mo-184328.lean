import Mathlib
import Mathlib.Computability.TuringMachine.Tape

/-!
# Enumerating simultaneous conjugacy classes of permutation tuples

Source: https://mathoverflow.net/questions/184328 (Jesko Hüttenhain, CC BY-SA).
Credit: @Cameron-Lyons

The author's edit asks for a uniform algorithm with delay polynomial in both
the degree and the number of permutations. The input is two unary integers.
An output record gives the permutation matrices in tuple order, row by row.
This encoding has polynomial length and admits polynomial-time conversion
to and from lists of images. The delimiter marks the completion of a record.

We count ordinary deterministic multitape Turing steps, including the initial
delay and the time from the last record to halting.
-/

namespace OMA.S_mo_184328
open Turing

abbrev PermTuple (n d : ℕ) := Fin d → Equiv.Perm (Fin n)

def SimConj {n d : ℕ} (s t : PermTuple n d) : Prop :=
  ∃ p : Equiv.Perm (Fin n), ∀ i, t i = p * s i * p⁻¹

inductive Out where
  | bit (value : Bool)
  | delimiter
  deriving DecidableEq

def record {n d : ℕ} (s : PermTuple n d) : List Out :=
  ((List.finRange d).flatMap fun i =>
    (List.finRange n).flatMap fun x =>
      (List.finRange n).map fun y => Out.bit (decide (s i x = y))) ++ [.delimiter]

/-- The work alphabet has a blank, a tally, and a separator. The number of
tapes and the size of the finite control are fixed before either input is given. -/
abbrev Symbol := Fin 3

structure Action (tracks states : ℕ) where
  state : Fin (states + 1)
  write : Fin (tracks + 1) → Symbol
  move : Fin (tracks + 1) → Option Dir
  output : Option Out

structure Machine where
  tracks : ℕ
  states : ℕ
  instruction : Fin (states + 1) → (Fin (tracks + 1) → Symbol) →
    Option (Action tracks states)

structure Config (M : Machine) where
  state : Fin (M.states + 1)
  tape : Fin (M.tracks + 1) → Tape Symbol

def initial (M : Machine) (n d : ℕ) : Config M :=
  ⟨0, fun i => Tape.mk₁ (if i = 0 then List.replicate n 1 ++ [2] ++ List.replicate d 1 else [])⟩

def step (M : Machine) (c : Config M) : Option (Config M × Option Out) := do
  let a ← M.instruction c.state (fun i => (c.tape i).head)
  let tape i :=
    let t := (c.tape i).write (a.write i)
    match a.move i with
    | none => t
    | some dir => t.move dir
  return (⟨a.state, tape⟩, a.output)

/-- Run exactly this many steps, collecting the stream of output symbols. -/
def run (M : Machine) : ℕ → Config M → Option (Config M × List Out)
  | 0, c => some (c, [])
  | k + 1, c => do
    let (c', symbol) ← step M c
    let (last, rest) ← run M k c'
    return (last, symbol.toList ++ rest)

/-- Each record is completed within the budget measured from the preceding
delimiter (or startup); after the final delimiter the machine halts within it. -/
def enumerates (M : Machine) (budget : ℕ) {n d : ℕ} :
    List (PermTuple n d) → Config M → Prop
  | [], c => ∃ k ≤ budget, ∃ last, run M k c = some (last, []) ∧ step M last = none
  | s :: rest, c => ∃ k ≤ budget, ∃ next,
      run M k c = some (next, record s) ∧ enumerates M budget rest next

theorem main : ∃ (M : Machine) (C k : ℕ), ∀ n d : ℕ,
    ∃ reps : List (PermTuple n d),
      (∀ s : PermTuple n d, ∃ t ∈ reps, SimConj s t) ∧
      reps.Pairwise (fun s t => ¬ SimConj s t) ∧
      enumerates M (C * (n + d + 1) ^ k) reps (initial M n d) := by
  sorry

end OMA.S_mo_184328
