import Mathlib

/-! # What does ample implies very ample tell you?
https://mathoverflow.net/questions/489339

Fan/polytope formulation for the complete fan of P(1,1,2). Its rays in cyclic
order are (1,0),(0,1),(-1,-2); take the cones between consecutive rays.
The determinant test at the last cone detects singularity. Modulo translation
by a character, the first two facet constants of any invariant Cartier divisor
can be set to zero. The third inequality then reads x+2y ≤ d; integrality
of the vertex (0,d/2) gives d=2k, and strict convexity means k>0.
This parametrizes all ample classes by the toric Cartier divisor dictionary.
Very ampleness is the affine chart criterion: at each vertex, differences of
polytope lattice points from that vertex generate the whole tangent semigroup.
-/
namespace OMA.S_mo_489339
abbrev M := ℤ × ℤ
def r : M := (-1,-2)
def s : M := (1,0)
def poly (k : ℤ) (p : M) : Prop := 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + 2*p.2 ≤ 2*k
def verts (k : ℤ) : Set M := {(0,0), (2*k,0), (0,k)}
def tangent (k : ℤ) (v u : M) : Prop := (v.1 = 0 → 0 ≤ u.1) ∧ (v.2 = 0 → 0 ≤ u.2) ∧ (v.1 + 2*v.2 = 2*k → u.1 + 2*u.2 ≤ 0)
def generated (k : ℤ) (v : M) := AddSubmonoid.closure {u : M | poly k (v+u)}
theorem main : ¬ IsUnit (r.1*s.2-r.2*s.1) ∧ ∀ k : ℤ, 0 < k → ∀ v ∈ verts k, ∀ u : M, tangent k v u → u ∈ generated k v := by sorry
end OMA.S_mo_489339
