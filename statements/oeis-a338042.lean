import Mathlib

/-!
# Vertices of two evenly spaced fans (OEIS A338042)

Source: https://oeis.org/A338042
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

namespace OMA.S_oeis_a338042
open Finset

abbrev Point := ℝ × ℝ

def indices (n : ℕ) := Icc 1 ((n-1)/2)

noncomputable def angle (n s : ℕ) : ℝ := 2*Real.pi*s/n

def OnRay (x₀ α : ℝ) (p : Point) : Prop :=
  ∃ r : ℝ,0 ≤ r ∧ p.1=x₀+r*Real.cos α ∧ p.2=r*Real.sin α

def UpperCrossing (n : ℕ) (p : Point) : Prop :=
  0 < p.2 ∧ (∃ s∈indices n,OnRay (-1) (Real.pi-angle n s) p) ∧
    ∃ t∈indices n,OnRay 1 (angle n t) p

def reflect (p : Point) : Point := (p.1,-p.2)

open PowerSeries

abbrev S := PowerSeries ℤ

noncomputable def series (a : ℕ → ℕ) : S := PowerSeries.mk fun n => (a n:ℤ)

noncomputable def commonDen : S := (1-X)^3*(1+X)^2

def geometricVertices (n : ℕ) : Set Point := {p | p=(-1,0) ∨ p=(1,0) ∨
  UpperCrossing n p ∨ UpperCrossing n (reflect p)}

noncomputable def graphV (n : ℕ) := if n=0 then 0 else (geometricVertices n).ncard

theorem main : (∀ (n : ℕ) (hn : 0 < n), 4*(graphV n:ℤ)=if n%2=1 then (n:ℤ)^2+7 else (n:ℤ)^2-6*n+16) ∧
    (∀ (n : ℕ) (hn : 5 < n), (graphV n:ℤ)=graphV (n-1)+2*(graphV (n-2):ℤ)-2*(graphV (n-3):ℤ)-graphV (n-4)+graphV (n-5)) ∧
    (series graphV*commonDen=2*X*(1-X^2-X^3+2*X^4)) := by
  sorry

end OMA.S_oeis_a338042
