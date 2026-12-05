import Mathlib

/-!
# Random polyominoes containing two-by-two squares

Source: https://mathoverflow.net/questions/244593/random-polyominoes-containing-2-times2-squares
Credit: @Venkat-RJ

A shape consists of edge-connected cells of the square lattice. The uniform
sample uses translations as equivalences and retains separate orientations.
The lexicographically least occupied cell is placed at the origin. The area
parameter k for fixed, sample, frequency and mean represents k+1 cells.
A hole is a bounded four-neighbor component of vacant cells.

This exact finite interpretation supplies the mean and positive frequencies
for every area, both with and without holes. Grow starts at a filled square
and adds one adjacent cell per step. Frequency counts shapes with exactly t
full two-by-two squares. Its support is identical in the two samples.
Comparing their limiting means is a separate asymptotic question.
-/

open Finset

namespace OMA.S_mo_244593

abbrev Cell := ℤ × ℤ

abbrev Shape := Finset Cell

def steps : Shape := {(1,0),(-1,0),(0,1),(0,-1)}

def neighbors (p : Cell) : Shape := steps.image (fun d => d+p)

def frontier (A : Shape) : Shape := (A.biUnion neighbors) \ A

def grow : ℕ → Shape → Finset Shape
  | 0, S => {S}
  | k+1, S => (frontier S).biUnion (fun q => grow k (insert q S))

def shift (d : Cell) (A : Shape) := A.image (fun p => p+d)

def rooted (k : ℕ) : Finset Shape := grow k {0}

def Canonical (A : Shape) : Prop := 0 ∈ A ∧ ∀ p ∈ A, (0 : ℤ ×ₗ ℤ) ≤ toLex p

instance (A : Shape) : Decidable (Canonical A) := inferInstanceAs (Decidable (_ ∧ _))

def fixed (k : ℕ) := (rooted k).filter Canonical

def anchors (P A : Shape) := A.filter (fun p => shift p P ⊆ A)

def square : Shape := {(1,1),(1,0),(0,1),(0,0)}

def radius (A : Shape) := A.sup (fun p => p.1.natAbs+p.2.natAbs)

def axisRange (r : ℕ) : Finset ℤ := (range (2*r+1)).image (fun k : ℕ => (k:ℤ)-r)

def box (A : Shape) := axisRange (radius A) ×ˢ axisRange (radius A)

def peel (A T : Shape) := T.filter (fun p => neighbors p ⊆ T∪A)

def interior (A T : Shape) : Shape :=
  if _h : peel A T = T then T else interior A (peel A T)
termination_by T.card
decreasing_by
  exact card_lt_card ((filter_subset _ _).ssubset_of_ne _h)

def holeFree (A : Shape) : Bool := interior A (box A \ A) == ∅

def frequency (k t : ℕ) (withoutHoles : Bool) :=
  ((fixed k).filter (fun A => (anchors square A).card = t ∧ (!withoutHoles || holeFree A))).card

def sample (k : ℕ) (withoutHoles : Bool) :=
  (fixed k).filter (fun A => (!withoutHoles || holeFree A) = true)

def squareSeed (k : ℕ) (withoutHoles : Bool) :=
  (grow k square).filter (fun A => (!withoutHoles || holeFree A) = true)

def mean (k : ℕ) (withoutHoles : Bool) : ℚ :=
  (∑ A ∈ sample k withoutHoles, ((anchors square A).card : ℚ)) / (sample k withoutHoles).card

theorem main :
    (∀ k b, k < 3 → mean k b = 0) ∧
    (∀ k b, mean (k+3) b = (squareSeed k b).card / ((sample (k+3) b).card : ℚ)) ∧
    (∀ k t b, frequency (k+3) t b * t =
      ((squareSeed k b).filter (fun A => (anchors square A).card=t)).card) ∧
    (∀ k t b, 0 < frequency k t b ↔ t < k+1 ∧ 4*(k+1) ≤ (k+2-t)^2) := by
  sorry

end OMA.S_mo_244593
