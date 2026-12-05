import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Nodup
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Data.Finset.Max

/-!
# Counting a snake puzzle with prescribed straight runs
Source: https://mathoverflow.net/questions/171643 (CC BY-SA). Credit: @davidNbreslauer.

A configuration is an ordered, axis-aligned chain of distinct unit lattice cubes. A run
length counts edges. Coordinates are rooted at the starting cube to remove translations.
Proper rotations and reflections are identified by fixing the first direction to +x, the
next to +y and the first out-of-plane direction, if present, to +z. A planar configuration
has exactly one representative under this convention as well. For the cube extremizers
the source asks which initial Hamilton paths give the largest or smallest number of shapes.
The finite algorithm returns all tying ordered run signatures. An initial path is an
extremizer precisely when its run signature belongs to that returned set.
-/

namespace OMA.S_mo_171643

abbrev SnakePoint := Fin 3 → ℤ
abbrev SnakeDir := Fin 6

def snakeAxis (d : SnakeDir) : ℕ := d.val / 2

def advance (p : SnakePoint) (d : SnakeDir) (k : ℕ) : SnakePoint := fun i =>
  if i.val = snakeAxis d then if d.val % 2 = 0 then p i+k else p i-k else p i

/-- All newly occupied unit cubes, excluding the starting cube. -/
def segmentCells (p : SnakePoint) (d : SnakeDir) (k : ℕ) : List SnakePoint :=
  (List.range k).map (fun j => advance p d (j+1))

def latticeTrace (p : SnakePoint) : List ℕ → List SnakeDir → List SnakePoint
  | k::ks, d::ds => segmentCells p d k ++ latticeTrace (advance p d k) ks ds
  | _, _ => []

def turnAllowed (past : List SnakeDir) (d : SnakeDir) : Bool :=
  match past with
  | [] => true
  | e::_ => decide (snakeAxis d ≠ snakeAxis e)

/-- Reverse chronological direction history. Fix +x, then +y, then the sign of
the first departure from their plane, to represent signed coordinate symmetries. -/
def normalizedTurn (past : List SnakeDir) (d : SnakeDir) : Bool :=
  match past with
  | [] => d == 0
  | [_] => d == 2
  | _ => turnAllowed past d && (d != 5 || past.any (fun e => snakeAxis e == 2))

abbrev TurnRule := List SnakeDir → SnakeDir → Bool

def permitted (rule : TurnRule) (past : List SnakeDir) : List SnakeDir → Bool
  | [] => true
  | d::ds => rule past d && permitted rule (d::past) ds

def directionWords : ℕ → List (List SnakeDir)
  | 0 => [[]]
  | n+1 => (List.finRange 6).flatMap (fun d => (directionWords n).map (List.cons d))

def admissibleWord (rule : TurnRule) (p : SnakePoint) (seen : List SnakePoint)
    (past : List SnakeDir) (runs : List ℕ) (ds : List SnakeDir) : Bool :=
  permitted rule past ds && decide ((seen ++ latticeTrace p runs ds).Nodup)

/-- Count by extending only embeddings with disjoint newly occupied unit cubes. -/
def latticeCount (rule : TurnRule) (p : SnakePoint) (seen : List SnakePoint)
    (past : List SnakeDir) : List ℕ → ℕ
  | [] => 1
  | k::ks => ((List.finRange 6).map (fun d =>
      if rule past d && decide ((seen ++ segmentCells p d k).Nodup) then
        latticeCount rule (advance p d k) (seen ++ segmentCells p d k) (d::past) ks
      else 0)).sum

def rootedLatticeCount (rule : TurnRule) (runs : List ℕ) := latticeCount rule 0 [0] [] runs

/-- A symmetry of the six signed coordinate directions, preserving their three opposite pairs. -/
def IsFrame (f : SnakeDir → SnakeDir) : Prop :=
  (∀ i j, f i = f j → i = j) ∧
  ∀ i j, snakeAxis (f i) = snakeAxis (f j) ↔ snakeAxis i = snakeAxis j

abbrev CubeStart := Fin 3 → Fin 3
def cubeStart (s : CubeStart) : SnakePoint := fun i => (s i).val

def inCube (p : SnakePoint) : Bool :=
  decide (∀ i, 0 ≤ p i ∧ p i < 3)

/-- A unit-edge path stays in the cube and never visits an occupied site again. -/
def cubeWalk (p : SnakePoint) (seen : Finset SnakePoint) : List SnakeDir → Prop
  | [] => True
  | d::ds => inCube (advance p d 1) ∧ advance p d 1 ∉ seen ∧
      cubeWalk (advance p d 1) (insert (advance p d 1) seen) ds

/-- Candidate unit paths, built one free nearest neighbor at a time. -/
def cubeDFS (p : SnakePoint) (seen : Finset SnakePoint) : ℕ → Finset (List SnakeDir)
  | 0 => {[]}
  | n+1 => Finset.univ.biUnion fun d =>
      let q := advance p d 1
      if inCube q ∧ q ∉ seen then (cubeDFS q (insert q seen) n).image (List.cons d) else ∅

/-- Ordered lengths of the successive maximal straight runs. -/
def runSignature (w : List SnakeDir) := (w.splitBy (· == ·)).map List.length

def cubeSignatures : Finset (List ℕ) :=
  Finset.univ.biUnion fun s : CubeStart =>
    ((cubeDFS (cubeStart s) {cubeStart s} 26).image runSignature)

/-- The 3×3×3 cube has 27 sites, so 26 legal unit moves visit every site exactly once. -/
def physicalSignature (r : List ℕ) : Prop :=
  ∃ (s : CubeStart) (w : List SnakeDir), w.length=26 ∧
    cubeWalk (cubeStart s) {cubeStart s} w ∧ runSignature w=r

def signatureScore (r : List ℕ) : ℕ := rootedLatticeCount normalizedTurn r

def optBy {α : Type*} [DecidableEq α] (choices : Finset α) (cost : α → ℕ) (maximize : Bool) : Finset α :=
  let S := choices.image cost
  if h : S.Nonempty then
    choices.filter fun r => cost r = if maximize then S.max' h else S.min' h
  else ∅

def optimalSignatures := optBy cubeSignatures signatureScore

theorem main :
    (∀ runs : List ℕ, (∀ k ∈ runs, 0 < k) →
      rootedLatticeCount normalizedTurn runs =
        (((directionWords runs.length).filter (admissibleWord normalizedTurn 0 [0] [] runs)).toFinset).card) ∧
    (∀ (a b : SnakeDir) (ds : List SnakeDir), permitted turnAllowed [] (a::b::ds) = true →
      ∃ f, IsFrame f ∧ permitted normalizedTurn [] ((a::b::ds).map f) = true) ∧
    (∀ (f : SnakeDir → SnakeDir), IsFrame f → ∀ (a b : SnakeDir) (ds : List SnakeDir),
      permitted normalizedTurn [] (a::b::ds) = true →
      permitted normalizedTurn [] ((a::b::ds).map f) = true → (a::b::ds).map f = a::b::ds) ∧
    ∀ (r : List ℕ) (maximize : Bool), r ∈ optimalSignatures maximize ↔ physicalSignature r ∧
      ∀ s, physicalSignature s → (if maximize then signatureScore s ≤ signatureScore r
        else signatureScore r ≤ signatureScore s) := by
  sorry

end OMA.S_mo_171643
