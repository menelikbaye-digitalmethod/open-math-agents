import Mathlib

/-! Families of triangulations of polygons in the plane, MathOverflow 119023
(Matt Brin). A finite family is recognized by an interval counting table
and positive orientations for its own faces. Trees are rooted at the boundary
edge from the last vertex to vertex zero. For a simple counterclockwise
boundary, orientation of every face is equivalent to geometric realizability
by Lipman's bijective mesh theorem. The orientation criterion was pointed out
by davidNbreslauer on the project board. -/

namespace OMA.S_mo_119023

abbrev Point := ℝ × ℝ

def orient (a b c : Point) : ℝ :=
  (b.1-a.1)*(c.2-a.2) - (b.2-a.2)*(c.1-a.1)

def side (a b : Point) : Set Point :=
  {p | ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ p = ((1-t)*a.1+t*b.1,(1-t)*a.2+t*b.2)}

def SimpleCCW (n : ℕ) (p : ℕ → Point) : Prop :=
  3 ≤ n ∧ (∀ i < n, ∀ j < n, p i = p j → i = j) ∧
  0 < ∑ i ∈ Finset.range n, orient (0,0) (p i) (p ((i+1)%n)) ∧
  ∀ i < n, ∀ j < n, i ≠ j →
    ∀ x ∈ side (p i) (p ((i+1)%n)), x ∈ side (p j) (p ((j+1)%n)) →
      (((i+1)%n = j ∧ x = p j) ∨ ((j+1)%n = i ∧ x = p i))

inductive Tri where
  | edge
  | split (k : ℕ) (left right : Tri)
deriving DecidableEq

def Fits (p : ℕ → Point) (i j : ℕ) : Tri → Prop
  | .edge => j = i+1
  | .split k a b => i < k ∧ k < j ∧ 0 < orient (p i) (p k) (p j) ∧
      Fits p i k a ∧ Fits p k j b

def Realizable (n : ℕ) (F : Finset Tri) : Prop :=
  ∃ p : ℕ → Point, SimpleCCW n p ∧ ∀ t, t ∈ F ↔ Fits p 0 (n-1) t

def Counts (n : ℕ) (p : ℕ → Point) (C : ℕ → ℕ → ℕ) : Prop :=
  (∀ i, i+1 < n → C i (i+1) = 1) ∧
  ∀ i j, i+1 < j → j < n →
    C i j = ∑ k ∈ Finset.Ioo i j,
      if 0 < orient (p i) (p k) (p j) then C i k * C k j else 0

theorem main : ∀ (n : ℕ) (F : Finset Tri), Realizable n F ↔
    ∃ (p : ℕ → Point) (C : ℕ → ℕ → ℕ), SimpleCCW n p ∧ Counts n p C ∧
      (∀ t ∈ F, Fits p 0 (n-1) t) ∧ C 0 (n-1) = F.card := by
  sorry

end OMA.S_mo_119023
