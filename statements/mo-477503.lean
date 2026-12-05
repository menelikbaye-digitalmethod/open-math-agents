import Mathlib

/-!
# Maximum coverage of an orthogonal polygon by k inscribed rectangles

Source: https://mathoverflow.net/questions/477503, CC BY-SA.
The author explicitly requires all rectangles to be inscribed and axis-aligned.
The polygon is supplied as the union of its closed rectangular grid pieces.
In the row-band representation each occupied horizontal strip is one rectangle.
Coordinate gaps can be arbitrary real lengths. Overlap counts once.

The finite algorithm returns winning subfamilies and their areas. It tests
containment on edge coordinates and midpoints and evaluates union area by
inclusion-exclusion. The second algorithm for a row-band decomposition uses
at most the square of the number of rows as candidate rectangles, independently
of the coordinate magnitudes. Cuts, search, and scoring are all finite.

Formalization by @brownjasonlee.
-/
namespace OMA.S_mo_477503
open Set MeasureTheory
open scoped ENNReal
noncomputable section
abbrev Pt := ℝ × ℝ
structure Box where
  left : ℝ
  right : ℝ
  bottom : ℝ
  top : ℝ
deriving DecidableEq
def region (b : Box) : Set Pt := Icc b.left b.right ×ˢ Icc b.bottom b.top
def shape (P : Finset Box) : Set Pt := ⋃ b ∈ P, region b
def valid (b : Box) := b.left≤b.right ∧ b.bottom≤b.top
def aligned (P : Finset Box) (b : Box) : Prop :=
  b.left ∈ P.image Box.left ∧ b.right ∈ P.image Box.right ∧
  b.bottom ∈ P.image Box.bottom ∧ b.top ∈ P.image Box.top

def common (F : Finset Box) (h : F.Nonempty) : Box :=
  ⟨F.sup' h Box.left,F.inf' h Box.right,F.sup' h Box.bottom,F.inf' h Box.top⟩
def boxArea (b : Box) := max (b.right-b.left) 0 * max (b.top-b.bottom) 0
def areaScore (F : Finset Box) : ℝ := ∑ G ∈ F.powerset,
  if h : G.Nonempty then (-1:ℝ)^(G.card+1)*boxArea (common G h) else 0

def samples (C : Finset ℝ) := C ∪ (C ×ˢ C).image (fun z => (z.1+z.2)/2)
def xcoords (P : Finset Box) := P.image Box.left ∪ P.image Box.right
def ycoords (P : Finset Box) := P.image Box.bottom ∪ P.image Box.top
def test (P : Finset Box) (b : Box) := ∀ x ∈ samples (xcoords P), ∀ y ∈ samples (ycoords P),
  (x,y) ∈ region b → ∃ w∈P, (x,y)∈region w
def frames (P : Finset Box) : Finset Box :=
  (((P.image Box.left ×ˢ P.image Box.right) ×ˢ (P.image Box.bottom ×ˢ P.image Box.top))).image
    (fun z => ⟨z.1.1,z.1.2,z.2.1,z.2.2⟩)
def pool (P : Finset Box) : Finset Box := by
  classical exact (frames P).filter fun b => valid b ∧ test P b
def menus (P : Finset Box) (k : ℕ) : Finset (Finset Box) :=
  (pool P).powerset.filter fun G => G.card ≤ k
def winning (P : Finset Box) (k : ℕ) : Finset (Finset Box) := by
  classical exact (menus P k).filter fun G => ∀ H∈menus P k, areaScore H ≤ areaScore G

def rowLayout (P : Finset Box) := (∀ w ∈ P, w.bottom < w.top) ∧
  ∀ u∈P, ∀ v∈P, u ≠ v → u.top ≤ v.bottom ∨ v.top ≤ u.bottom
def touching (P : Finset Box) (l h : ℝ) := P.filter (fun w => w.bottom<h ∧ l<w.top)
def wide (P : Finset Box) (l h : ℝ) : Box :=
  let A := touching P l h
  if n : A.Nonempty then ⟨A.sup' n Box.left,A.inf' n Box.right,l,h⟩ else ⟨0,-1,l,h⟩
def rowFrames (P : Finset Box) : Finset Box :=
  (P.image Box.bottom ×ˢ P.image Box.top).image fun z => wide P z.1 z.2

def rowOptions (P : Finset Box) : Finset Box := by
  classical exact (rowFrames P).filter fun b => aligned P b ∧ valid b ∧ test P b

def rowMenus (P : Finset Box) (k : ℕ) :=
  (rowOptions P).powerset.filter fun G => G.card ≤ k

def rowWinning (P : Finset Box) (k : ℕ) : Finset (Finset Box) := by
  classical exact (rowMenus P k).filter fun G => ∀ H∈rowMenus P k, areaScore H ≤ areaScore G


theorem main : ∀ (P : Finset Box) (k : ℕ),
    ((winning P k).Nonempty ∧ ∀ F ∈ winning P k,
      F.card ≤ k ∧ (∀ b∈F, valid b ∧ region b ⊆ shape P) ∧
      areaScore F = volume.real (shape F) ∧
      ∀ G : Finset Box, G.card ≤ k → (∀ b∈G, valid b ∧ region b ⊆ shape P) →
        volume.real (shape G) ≤ areaScore F) ∧
    (rowLayout P → (rowOptions P).card ≤ P.card^2 ∧ (rowWinning P k).Nonempty ∧
    ∀ F ∈ rowWinning P k, F.card ≤ k ∧ (∀ b∈F, valid b ∧ region b ⊆ shape P) ∧
      areaScore F = volume.real (shape F) ∧ ∀ G : Finset Box, G.card ≤ k →
      (∀ b∈G, valid b ∧ b.bottom<b.top ∧ region b ⊆ shape P) →
      volume.real (shape G) ≤ areaScore F) := by
  sorry
end
end OMA.S_mo_477503
