import Mathlib

/-!
# A397059: Exponential growth of free tree polyplets

Source: https://oeis.org/A397059
Comparison sequence: https://oeis.org/A030222
Original paper and enumeration: https://github.com/pexley-math/oeis-A397059
Credit: Peter Exley (conjecture). Formal translation by NOELOO6.

A polyplet is a finite set of lattice cells connected by king moves. Free
shapes identify translations and all rotations and reflections of the square.
The induced graph of a tree polyplet is a tree. Exley conjectures that the
tree restriction preserves the exponential growth rate. The statement below
asks whether the two sequences of nth roots have the same finite limit.
-/

namespace OMA.S_oeis_a397059
open Finset Filter
open scoped Topology
noncomputable section
open Classical

abbrev Cell := ℤ × ℤ

abbrev Shape := Finset Cell

abbrev Shapes := Finset Shape

/-- King adjacency on the integer lattice, excluding the central cell. -/
def Adj (u v : Cell) : Prop := u ≠ v ∧ u.1-1 ≤ v.1 ∧ v.1 ≤ u.1+1 ∧ u.2-1 ≤ v.2 ∧ v.2 ≤ u.2+1

def box (u : Cell) : Shape := (Icc (u.1-1) (u.1+1)) ×ˢ (Icc (u.2-1) (u.2+1))

def fringe (s : Shape) : Shape := s.biUnion box

/-- All one-site extensions. In tree mode the new site must touch exactly one old site. -/
def child (tree : Bool) (s : Shape) : Shapes :=
  ((fringe s).filter fun v => v ∉ s ∧ (∃ u ∈ s, Adj u v) ∧
    (tree = true → ∀ u ∈ s, ∀ w ∈ s, Adj u v → Adj w v → u = w)).image fun v => insert v s

/-- The rooted n-cell shapes, grown from the origin one adjacent site at a time. A finite tree can be grown from any root by reversing deletions of nonroot leaves. -/
def grown (tree : Bool) : ℕ → Shapes
  | 0 => ∅
  | 1 => {{(0,0)}}
  | n+2 => (grown tree (n+1)).biUnion (child tree)

/-- The eight symmetries of the square, formed by swapping and signing coordinates. -/
def orient (i : Fin 8) (v : Cell) : Cell :=
  let (a,b) := if i.val < 4 then v else v.swap
  (if i.val % 2 = 0 then a else -a, if i.val / 2 % 2 = 0 then b else -b)

/-- All rooted representatives of the same free shape under translation, rotation and reflection. -/
def orbit (s : Shape) : Shapes := s.biUnion fun u =>
  (univ : Finset (Fin 8)).image fun i => s.image fun v => orient i (v-u)

/-- The number of distinct free n-cell shapes, restricting to trees when t is true. -/
def count (t : Bool) (n : ℕ) : ℕ := ((grown t n).image orbit).card

/-- The nth root of a counting sequence. Its value at zero does not affect its limit. -/
noncomputable def rate (f : ℕ → ℕ) (n : ℕ) : ℝ := (f n : ℝ) ^ (n⁻¹ : ℝ)

theorem main : ∃ L : ℝ, Tendsto (rate (count true)) atTop (𝓝 L) ∧
    Tendsto (rate (count false)) atTop (𝓝 L) := by
  sorry

end
end OMA.S_oeis_a397059
