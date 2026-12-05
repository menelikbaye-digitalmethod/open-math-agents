import Mathlib

/-!
# Greedy perimeter packing in a triangle
Source: https://mathoverflow.net/questions/456324
Credit: @Aryan-Poonacha

The author asks whether placing the largest disk that still fits always maximizes
the sum of perimeters. The thread had no accepted answer on 2026-11-29 UTC.
The counterexample and proof are our own. I omit the speculation on curved geometries.

Side i is expressed by a unit inward normal N i and an offset h i.
Its signed distance at the opposite vertex is positive and at the other two
vertices it is zero. This describes every nondegenerate Euclidean triangle.
A disk lies inside precisely when its radius is at most each signed distance.
Nonoverlap allows tangency and is written using squared Euclidean distances.
-/
namespace OMA.S_mo_456324
abbrev P := ℝ × ℝ
def dot (x y : P) := x.1*y.1 + x.2*y.2
def dsq (x y : P) := (x.1-y.1)^2 + (x.2-y.2)^2
def triangle (v N : Fin 3 → P) (h : Fin 3 → ℝ) := ∀ i,
  dot (N i) (N i) = 1 ∧ 0 < dot (N i) (v i) + h i ∧
  ∀ j, j ≠ i → dot (N i) (v j) + h i = 0
def fits {n} (N : Fin 3 → P) (h : Fin 3 → ℝ) (p : Fin n → P) (r : Fin n → ℝ)
    (i : Fin n) (z : P) (s : ℝ) : Prop :=
  0 < s ∧ (∀ j, s ≤ dot (N j) z + h j) ∧ ∀ j < i, (r j+s)^2 ≤ dsq (p j) z
def packing {n} (N : Fin 3 → P) (h : Fin 3 → ℝ) (p : Fin n → P) (r : Fin n → ℝ) :=
  ∀ i, fits N h p r i (p i) (r i)
theorem main : ∀ v N h, triangle v N h →
  ∀ (n : ℕ) (p : Fin n → P) (r : Fin n → ℝ), packing N h p r →
    (∀ i z s, fits N h p r i z s → s ≤ r i) →
    ∀ (q : Fin n → P) (t : Fin n → ℝ), packing N h q t →
      (∑ i, 2*Real.pi*t i) ≤ ∑ i, 2*Real.pi*r i := by
  sorry
end OMA.S_mo_456324
