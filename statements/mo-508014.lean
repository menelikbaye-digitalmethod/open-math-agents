import Mathlib

/-! # Local conjugacy class of measure preserving transformations
https://mathoverflow.net/questions/508014

We work in greater generality with the weak automorphism group replaced by any
Hausdorff topological group. The dense full conjugacy class hypothesis is the
Halmos theorem given in the question. Even excluding a whole neighborhood
from the allowed conjugators need not shrink the orbit at all.
-/
namespace OMA.S_mo_508014
open Set

def localClass {G : Type*} [Group G] (t : G) (V : Set G) : Set G :=
  (fun h => h * t * h⁻¹) '' V

theorem main : ∀ {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] (t : G), (∀ n : ℕ, 0 < n → t ^ n ≠ 1) →
    Dense (localClass t univ) → ∃ V : Set G, IsOpen V ∧ (1 : G) ∈ V ∧
      t ∈ interior Vᶜ ∧ localClass t V = localClass t univ ∧ closure (localClass t V) = univ := by sorry
end OMA.S_mo_508014
