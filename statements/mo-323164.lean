import Mathlib

/-!
# The separated-block oscillator in Langton's Ant

Source: https://mathoverflow.net/questions/323164
Credit: @harryxo

The post asks for proofs of any of its listed claims. This statement concerns the
claim that a gap of two cells between consecutive blocks gives disjoint visited
areas and a constant period of 44 steps.

Formalization notes:
* The board is the integer lattice. A finite set records the black cells, and all
  other cells are white. The source program starts with all cells white.
* We translate the first ant to the origin and write positions as column, row.
  The two ants of a block begin at (0, 0) and (1, 2), both facing decreasing row.
  The source program uses three columns between corresponding ants at gap one.
  Adding another empty column makes this displacement four at gap two.
* All ants turn and move simultaneously using the old colours. Each occupied cell
  changes colour once, as in the source program. The headings go east, south,
  west, north, so adding one is a right turn.
* The colony is nonempty. A return is equality of the black cells and of the set
  of occupied position and heading pairs, just as in the source's grid check.
  The theorem also states that the visited sets of distinct blocks are disjoint.
-/

namespace OMA.S_mo_323164

abbrev Cell := ℤ × ℤ

structure Ant where
  cell : Cell
  heading : Fin 4
  deriving DecidableEq

structure State (ι : Type) where
  ants : ι → Ant
  black : Finset Cell

def direction (h : Fin 4) : Cell :=
  match h.val with
  | 0 => (1, 0)
  | 1 => (0, 1)
  | 2 => (-1, 0)
  | _ => (0, -1)

def advance (black : Bool) (a : Ant) : Ant :=
  let heading := a.heading + (if black then 3 else 1)
  let d := direction heading
  ⟨(a.cell.1 + d.1, a.cell.2 + d.2), heading⟩

def occupied {ι : Type} [Fintype ι] (s : State ι) : Finset Cell :=
  Finset.univ.image fun i => (s.ants i).cell

open scoped symmDiff

def step {ι : Type} [Fintype ι] (s : State ι) : State ι :=
  ⟨fun i => advance (decide ((s.ants i).cell ∈ s.black)) (s.ants i),
    s.black ∆ occupied s⟩

def run {ι : Type} [Fintype ι] (t : ℕ) (s : State ι) : State ι :=
  (step^[t]) s

def translate (i : ℕ) (p : Cell) : Cell :=
  (p.1 + 4 * (i : ℤ), p.2)

def translateAnt (i : ℕ) (a : Ant) : Ant :=
  ⟨translate i a.cell, a.heading⟩

def blockAnt (b : Bool) : Ant :=
  if b then ⟨(1, 2), 3⟩ else ⟨(0, 0), 3⟩

def initial (n : ℕ) : State (Fin n × Bool) :=
  ⟨fun i => translateAnt i.1.val (blockAnt i.2), ∅⟩

def sameConfiguration {ι : Type} [Fintype ι] (s r : State ι) : Prop :=
  s.black = r.black ∧ Finset.univ.image s.ants = Finset.univ.image r.ants

theorem main : ∀ n : ℕ, 0 < n →
    IsLeast {t : ℕ | 0 < t ∧ sameConfiguration (run t (initial n)) (initial n)} 44 ∧
    ∀ (i j : Fin n), i ≠ j → ∀ (a b : Bool) (t u : ℕ),
      ((run t (initial n)).ants (i, a)).cell ≠
        ((run u (initial n)).ants (j, b)).cell := by
  sorry

end OMA.S_mo_323164
