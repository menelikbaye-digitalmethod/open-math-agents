import Mathlib

/-!
# OEIS A319926: predicted isomer counts of compound perfect squared squares

Source: https://oeis.org/A319926
Reference: Stuart E. Anderson, https://arxiv.org/abs/1303.0599, §1.2 and §3.10.
Credit: @shingokmg

The entry predicts additional isomer counts 14, 21, 22, 33, 42, 44, 66, and 99.
Use the integer-coordinate tilings of the reference. A tile contains a unit cell
when it contains its lower-left index in the half-open coordinate convention.
Isomers are obtained by successive rotations and reflections of proper tiled
subrectangles, allowing subrectangles that occur after a move. Whole-square
rotations and reflections identify arrangements when counting isomers.
-/

namespace OMA.S_oeis_a319926

structure Rectangle where
  x : ℕ
  y : ℕ
  width : ℕ
  height : ℕ
  deriving DecidableEq

abbrev Arrangement := Finset Rectangle

def Contains (r s : Rectangle) : Prop :=
  r.x ≤ s.x ∧ r.y ≤ s.y ∧
    s.x + s.width ≤ r.x + r.width ∧ s.y + s.height ≤ r.y + r.height

def CoversCell (r : Rectangle) (x y : ℕ) : Prop :=
  r.x ≤ x ∧ x < r.x + r.width ∧ r.y ≤ y ∧ y < r.y + r.height

def Tiles (r : Rectangle) (t : Arrangement) : Prop :=
  0 < r.width ∧ 0 < r.height ∧
    (∀ s ∈ t, Contains r s ∧ 0 < s.width ∧ s.width = s.height) ∧
    (∀ x y, CoversCell r x y → ∃! s, s ∈ t ∧ CoversCell s x y)

def board (side : ℕ) : Rectangle := ⟨0, 0, side, side⟩

def Perfect (t : Arrangement) : Prop :=
  ∀ s ∈ t, ∀ s' ∈ t, s.width = s'.width → s = s'

noncomputable def inside (r : Rectangle) (t : Arrangement) : Arrangement := by
  classical
  exact t.filter (Contains r)

/-- A proper subrectangle is itself tiled by at least two constituent squares. -/
def IsSquaredSubrectangle (side : ℕ) (t : Arrangement) (r : Rectangle) : Prop :=
  Contains (board side) r ∧ r ≠ board side ∧
    Tiles r (inside r t) ∧ 2 ≤ (inside r t).card

/-- Reflect the coordinates relative to `r`, then optionally swap the two axes. -/
def reorient (r : Rectangle) (flipX flipY swapAxes : Bool) (s : Rectangle) : Rectangle :=
  let x := if flipX then r.x + r.width - (s.x + s.width) else s.x - r.x
  let y := if flipY then r.y + r.height - (s.y + s.height) else s.y - r.y
  if swapAxes then ⟨r.x + y, r.y + x, s.height, s.width⟩
  else ⟨r.x + x, r.y + y, s.width, s.height⟩

def Reorients (r : Rectangle) (t u : Arrangement) : Prop :=
  ∃ flipX flipY swapAxes : Bool,
    (swapAxes = true → r.width = r.height) ∧
      u = t.image (reorient r flipX flipY swapAxes)

def IsomerMove (side : ℕ) (t u : Arrangement) : Prop :=
  ∃ r, IsSquaredSubrectangle side t r ∧
    ∃ inner : Arrangement, Reorients r (inside r t) inner ∧
      u = (t \ inside r t) ∪ inner

/-- One class under the symmetries of the whole outer square. -/
def symmetryClass (side : ℕ) (t : Arrangement) : Set Arrangement :=
  {u | Reorients (board side) t u}

noncomputable def isomerCount (side : ℕ) (t : Arrangement) : ℕ :=
  (symmetryClass side '' {u | Relation.EqvGen (IsomerMove side) t u}).ncard

theorem main :
    ∀ k ∈ ({14, 21, 22, 33, 42, 44, 66, 99} : Finset ℕ),
      ∃ (side : ℕ) (t : Arrangement),
        Tiles (board side) t ∧ Perfect t ∧
          (∃ r, IsSquaredSubrectangle side t r) ∧ isomerCount side t = k := by
  sorry

end OMA.S_oeis_a319926
