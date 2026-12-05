import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.BigOperators

/-!
# Reassembling the painted 6 × 6 × 6 cube
Source: https://mathoverflow.net/questions/311875 (CC BY-SA). Credit: @davidNbreslauer.

The 36 congruent bricks have side lengths 1, 2 and 3. They were painted in the regular
6 × 3 × 2 packing. The outer cube has fixed coordinates, so the count distinguishes
whole-cube rotations. A pattern records just the positions of the bricks and admits an
assignment of the actual stock by individual proper rotations. Interchanging identical
bricks preserves the pattern.

The integer model follows from the original geometry. Conservation of painted area forces
all red faces to the exterior. Every brick has a painted 1 × 2 end, so every brick
participates in a boundary-face rectangular tiling. Adjacent rectangles along a
positive-length edge have parallel axes. A generic line across the square avoids the
vertices of the tiling and adds integer widths, proving that face coordinates are integral.
A visible 1 × 2 end then determines the brick, including its depth of 3.

The recurrence chooses a free unit cell and sums over individually feasible remaining
bricks that cover it. A completed pattern contributes one exactly when it admits a
bijection with the original paint stock. The second identity permits any free pivot.
-/

namespace OMA.S_mo_311875

abbrev Axis := Fin 3
abbrev Cell := Axis → Fin 6
/-- Lower corner and the intrinsic axis of lengths 1, 2, 3 assigned to each world axis. -/
abbrev Placement := Cell × (Axis → Axis)

def extent (p : Placement) (i : Axis) : ℕ := (p.2 i).val + 1

def fits (p : Placement) : Prop :=
  Function.Injective p.2 ∧ ∀ i, (p.1 i).val + extent p i ≤ 6

instance (p : Placement) : Decidable (fits p) :=
  inferInstanceAs (Decidable (Function.Injective p.2 ∧ ∀ _i, _))

def occupied (p : Placement) : Finset Cell :=
  Finset.univ.filter fun c => ∀ i, (p.1 i).val ≤ (c i).val ∧ (c i).val < (p.1 i).val + extent p i

/-- False selects the lower face and true the upper face in the world coordinates. -/
def outside (p : Placement) (i : Axis) (upper : Bool) : Bool :=
  if upper then decide ((p.1 i).val + extent p i = 6) else decide ((p.1 i).val = 0)

/-- The original 6 by 3 by 2 array, oriented with increasing side lengths. -/
def original : Finset Placement :=
  Finset.univ.filter fun p => fits p ∧ p.2 = id ∧ ∀ i, (p.1 i).val % extent p i = 0

/-- A permutation of axes and reversals of an even combined parity give a proper rotation. -/
def proper (axes : Axis → Axis) (flip : Axis → Bool) : Prop :=
  ((Finset.univ.filter (fun ij : Axis × Axis => ij.1 < ij.2 ∧ axes ij.2 < axes ij.1)).card +
    (Finset.univ.filter fun i => flip i = true).card) % 2 = 0

instance (axes : Axis → Axis) (flip : Axis → Bool) : Decidable (proper axes flip) :=
  by unfold proper; infer_instance

/-- All red and black faces match the requested outer/inner status after one proper rotation. -/
def paintMatches (src dst : Placement) : Prop :=
  ∃ flip : Axis → Bool, proper dst.2 flip ∧
    ∀ i b, outside dst i b = outside src (dst.2 i) (Bool.xor b (flip i))

instance (src dst : Placement) : Decidable (paintMatches src dst) :=
  inferInstanceAs (Decidable (∃ _f : Axis → Bool, _))

def candidates : Finset Placement :=
  Finset.univ.filter fun p => fits p ∧ ∃ s ∈ original, paintMatches s p

/-- The chosen crack pattern admits an assignment of the actual stock of 36 painted bricks. -/
def paintStock (S : Finset Placement) : Prop :=
  ∃ f : S → original, Function.Bijective f ∧ ∀ p, paintMatches (f p).val p.val

instance (S : Finset Placement) : Decidable (paintStock S) :=
  inferInstanceAs (Decidable (∃ _f : S → original, _))

end OMA.S_mo_311875

namespace OMA.S_mo_311875

section Cover

variable {T C : Type*} [DecidableEq T] [DecidableEq C] [Fintype C]

/-- Exactly the listed cells are covered, each once. -/
def partitions (cells : T → Finset C) (R : Finset C) (S : Finset T) : Prop :=
  ∀ c, (S.filter fun a => c ∈ cells a).card = if c ∈ R then 1 else 0

instance (cells : T → Finset C) (R : Finset C) (S : Finset T) :
    Decidable (partitions cells R S) := inferInstanceAs (Decidable (∀ _c : C, _))

end Cover

end OMA.S_mo_311875

namespace OMA.S_mo_311875
section
variable {T C : Type*} [DecidableEq T] [DecidableEq C] [Fintype C]

def completions (cells : T → Finset C) (paint : Finset T → Bool)
    (U : Finset T) (R : Finset C) (used : Finset T) : Finset (Finset T) :=
  U.powerset.filter fun S => partitions cells R S ∧ paint (used ∪ S)

def choices (cells : T → Finset C) (U : Finset T) (R : Finset C) (c : C) : Finset T :=
  U.filter fun a => c ∈ cells a ∧ cells a ⊆ R

end

end OMA.S_mo_311875

namespace OMA.S_mo_311875
section
variable {T C : Type*} [DecidableEq T] [DecidableEq C] [Fintype C]

/-- Branch only on feasible placements that cover a chosen free cell. -/
def pivotCount (cells : T → Finset C) (paint : Finset T → Bool) (pick : Finset C → C) :
    ℕ → Finset T → Finset C → Finset T → ℕ
  | 0, _, R, used => if R = ∅ ∧ paint used then 1 else 0
  | h+1, U, R, used =>
      if R = ∅ then (if paint used then 1 else 0)
      else ∑ a ∈ choices cells U R (pick R),
        pivotCount cells paint pick h (U.erase a) (R \ cells a) (insert a used)

end

end OMA.S_mo_311875

namespace OMA.S_mo_311875

/-- The finite physical layouts are unlabelled crack patterns, with no order on the boxes. -/
def crackPatterns : Finset (Finset Placement) :=
  candidates.powerset.filter fun S => partitions occupied Finset.univ S ∧ paintStock S

def allowedPaint (S : Finset Placement) : Bool := decide (paintStock S)


end OMA.S_mo_311875

namespace OMA.S_mo_311875

def allCells : List Cell :=
  (List.finRange 6).flatMap fun x =>
    (List.finRange 6).flatMap fun y =>
      (List.finRange 6).map fun z => ![x,y,z]

def firstFree (R : Finset Cell) : Cell :=
  (allCells.find? (fun c => decide (c ∈ R))).getD (fun _ => 0)


end OMA.S_mo_311875

namespace OMA.S_mo_311875
theorem main :
    original.card = 36 ∧ original ∈ crackPatterns ∧
    pivotCount occupied allowedPaint firstFree 216 candidates Finset.univ ∅ = crackPatterns.card ∧
    ∀ (U : Finset Placement) (R : Finset Cell) (used : Finset Placement) (c : Cell),
      c ∈ R → (completions occupied allowedPaint U R used).card =
        ∑ a ∈ choices occupied U R c,
          (completions occupied allowedPaint (U.erase a) (R \ occupied a) (insert a used)).card := by
  sorry

end OMA.S_mo_311875
