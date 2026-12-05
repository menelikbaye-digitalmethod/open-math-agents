import Mathlib.Data.Nat.Nth
import Mathlib.Data.Int.Basic

/-!
# OEIS A326169: mating times in Fröhlich's two-sex Langton ant

Source: https://oeis.org/A326169
The ant and egg rules and initial condition are those of A326166's
illustrations and reference implementation. Coordinates increase east
and north, and headings are numbered north, east, south, west.
An iteration is recorded once if at least one pair mates, independently
of the number of eggs laid in that iteration.
-/

namespace OMA.S_oeis_a326169

abbrev Cell := ℤ × ℤ
instance : Ord Cell := lexOrd

structure Ant where
  cell : Cell
  heading : Fin 4
  male : Bool
deriving DecidableEq, BEq

structure Colony where
  ants : List Ant
  black : List Cell
  eggs : List (Cell × ℕ)
deriving DecidableEq

def initial : Colony := ⟨[⟨(0, 0), 0, true⟩, ⟨(2, 0), 2, false⟩], [], []⟩

def direction (heading : Fin 4) : Cell :=
  match heading.val with
  | 0 => (0, 1)
  | 1 => (1, 0)
  | 2 => (0, -1)
  | _ => (-1, 0)

/-- All ants turn using the colors before any cell is flipped. -/
def advanceFrom (isBlack : Cell → Bool) (ant : Ant) : Ant :=
  let h := ant.heading + (if isBlack ant.cell then 3 else 1)
  let d := direction h
  ⟨(ant.cell.1 + d.1, ant.cell.2 + d.2), h, ant.male⟩

def advance (black : List Cell) : Ant → Ant := advanceFrom black.contains

/-- An occupied cell flips once even if several ants depart from it. -/
def flipOccupied (black : List Cell) (ants : List Ant) : List Cell :=
  let occupied := Std.TreeSet.ofList (ants.map Ant.cell)
  let board := Std.TreeSet.ofList black
  black.filter (fun c => !occupied.contains c) ++
    occupied.toList.filter (fun c => !board.contains c)

/-- Group arrivals by cell and sex. -/
def arrivals (ants : List Ant) : Std.TreeMap Cell (ℕ × ℕ) :=
  ants.foldl (fun groups a =>
    let (m, f) := groups.getD a.cell (0, 0)
    groups.insert a.cell (if a.male then (m + 1, f) else (m, f + 1))) ∅

/-- Move simultaneously, hatch at most one existing egg per empty cell,
then add one egg per disjoint opposite-sex pair at the new positions. -/
def step (s : Colony) : Colony :=
  let board := Std.TreeSet.ofList s.black
  let moved := s.ants.map (advanceFrom board.contains)
  let black := flipOccupied s.black s.ants
  let newBoard := Std.TreeSet.ofList black
  let occupied := arrivals moved
  let oldEggs := Std.TreeMap.ofList s.eggs
  let hatched := s.eggs.filterMap fun (c, e) =>
    if decide (0 < e) && !occupied.contains c then some ⟨c, 0, !newBoard.contains c⟩ else none
  let remaining := s.eggs.filterMap fun (c, e) =>
    if !occupied.contains c && decide (1 < e) then some (c, e - 1) else none
  let newEggs := occupied.toList.filterMap fun (c, m, f) =>
    let count := min m f + oldEggs.getD c 0
    if 0 < count then some (c, count) else none
  ⟨moved ++ hatched, black, remaining ++ newEggs⟩

def colony : ℕ → Colony
  | 0 => initial
  | t + 1 => step (colony t)

def hasMating (s : Colony) : Bool :=
  s.ants.any fun a => a.male && s.ants.any fun b => !b.male && a.cell == b.cell

def matesAt (t : ℕ) : Prop := hasMating (colony t) = true

/-- With offset one, the n-th iteration with mating is n + 128 for n ≥ 28. -/
theorem main : ∀ n : ℕ, 28 ≤ n → Nat.nth matesAt (n - 1) = n + 128 := by
  sorry

end OMA.S_oeis_a326169
