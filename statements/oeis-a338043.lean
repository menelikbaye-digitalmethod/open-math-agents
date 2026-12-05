import Mathlib

/-!
# Edges of two evenly spaced fans (OEIS A338043)

Source: https://oeis.org/A338043
Lars Blomberg and Stefano Spezia, 2020. Sela Fried proved the formulas in
Proofs of Ten Conjectures From the OEIS, JIS 29 (2026), Section 2.10.
https://cs.uwaterloo.ca/journals/JIS/VOL29/Fried/fried21.html

Place the centers at (-1,0) and (1,0) with a horizontal outward ray from each.
The upper rays have angles pi-2*pi*s/n and 2*pi*t/n, for positive indices
strictly less than n/2. The lower rays are the reflections of the upper ones.
Intersections are required to lie on the actual straight rays at nonnegative
distance. All finite edges and unbounded terminal edges count. A crossing
splits the corresponding ray into an additional segment. If n is even,
the two inward horizontal rays terminate at the other center and form one edge.
The sequence begins at index one; the ordinary series has zero constant term.
-/

namespace OMA.S_oeis_a338043
open Finset

abbrev Point := ℝ × ℝ

def indices (n : ℕ) := Icc 1 ((n-1)/2)

noncomputable def angle (n s : ℕ) : ℝ := 2*Real.pi*s/n

def OnRay (x₀ α : ℝ) (p : Point) : Prop :=
  ∃ r : ℝ,0 ≤ r ∧ p.1=x₀+r*Real.cos α ∧ p.2=r*Real.sin α

def UpperCrossing (n : ℕ) (p : Point) : Prop :=
  0 < p.2 ∧ (∃ s∈indices n,OnRay (-1) (Real.pi-angle n s) p) ∧
    ∃ t∈indices n,OnRay 1 (angle n t) p

open PowerSeries

abbrev S := PowerSeries ℤ

noncomputable def series (a : ℕ → ℕ) : S := PowerSeries.mk fun n => (a n:ℤ)

noncomputable def commonDen : S := (1-X)^3*(1+X)^2

def geometricCuts (n : ℕ) (left : Bool) (s : ℕ) : Set Point := {p |
  UpperCrossing n p ∧ (if left then OnRay (-1) (Real.pi-angle n s) p else OnRay 1 (angle n s) p)}

noncomputable def graphE (n : ℕ) := if n=0 then 0 else
  2+(if n%2=0 then 1 else 0)+
  2*(∑ s∈indices n,(((geometricCuts n true s).ncard+1)+((geometricCuts n false s).ncard+1)))

theorem main : (∀ (n : ℕ) (hn : 0 < n), 2*(graphE n:ℤ)=if n%2=1 then (n:ℤ)^2+4*n-1 else (n:ℤ)^2-2*n+6) ∧
    (∀ (n : ℕ) (hn : 5 < n), (graphE n:ℤ)=graphE (n-1)+2*(graphE (n-2):ℤ)-2*(graphE (n-3):ℤ)-graphE (n-4)+graphE (n-5)) ∧
    (series graphE*commonDen=X*(2+X+3*X^2-5*X^3+3*X^4)) := by
  sorry

end OMA.S_oeis_a338043
