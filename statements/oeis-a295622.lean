import Mathlib

/-!
The number of rotation classes of two noncrossing diagonals in a convex polygon with a distinguished cell. In the three-cell adjacency path, the mark is the middle cell or the end cell cut off by the chosen diagonal.

Source: https://oeis.org/A295622 (CC BY-SA 4.0).
-/

namespace OMA.S_oeis_a295622

open Filter Topology
open scoped Classical

abbrev Diag := ℕ × ℕ
abbrev Config := Finset Diag × Option Diag

def diagonals (n : ℕ) : Finset Diag :=
  ((Finset.range n ×ˢ Finset.range n).filter fun d =>
      d.1+1 < d.2 ∧ d.2+1 < n+d.1)

def crosses (a b : Diag) : Prop :=
  (a.1 < b.1 ∧ b.1 < a.2 ∧ a.2 < b.2) ∨ (b.1 < a.1 ∧ a.1 < b.2 ∧ b.2 < a.2)

noncomputable def configs (n : ℕ) : Finset Config :=
  ((diagonals n).powersetCard 2).biUnion fun ds =>
    if ∀ a ∈ ds, ∀ b ∈ ds, ¬crosses a b then
      insert (ds,none) (ds.image fun d => (ds,some d)) else ∅

def rotate (n j : ℕ) (d : Diag) : Diag :=
  let a := (d.1+j)%n
  let b := (d.2+j)%n
  (min a b, max a b)

noncomputable def count (n : ℕ) : ℤ :=
  ((configs n).image (fun c => (Finset.range n).image (fun j =>
    (c.1.image (rotate n j), c.2.map (rotate n j))))).card

theorem main : ∀ n : ℕ, 4 < n → 8*count n =
    ((n:ℤ)-4)*(2*(n:ℤ)^2 - 4*n - 5 + (-1:ℤ)^n) := by sorry

end OMA.S_oeis_a295622
