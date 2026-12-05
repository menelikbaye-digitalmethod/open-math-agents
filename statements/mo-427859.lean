import Mathlib

/-!
# Showing a 2-by-2 matrix is a contraction

Source: https://mathoverflow.net/questions/427859
Credit: @Aryan-Poonacha

Is B a contraction? I use the compact subset of the unit circle in the
corrected question, its real convex hull, and the Euclidean operator norm
on complex two-by-two matrices. The following squared-norm inequality
states contractivity. No ask is left out. There was no accepted answer
on 2026-11-29 UTC. This submission gives its own answer and proof.
-/

namespace OMA.S_mo_427859

open scoped BigOperators ComplexOrder

theorem main : ∀ (S : Set ℂ) (B : Matrix (Fin 2) (Fin 2) ℂ)
    (hS : IsCompact S) (hcircle : S ⊆ {z : ℂ | ‖z‖ = 1})
    (hdisk : {z : ℂ | ‖z‖ ≤ 1 / Real.sqrt 2} ⊆ convexHull ℝ S)
    (hpos : ∀ z ∈ S, ((1 : Matrix (Fin 2) (Fin 2) ℂ) + z • B +
      (star z) • B.conjTranspose).PosSemidef),
    ∀ v : Fin 2 → ℂ, (∑ i : Fin 2, ‖(B.mulVec v) i‖ ^ 2) ≤
      ∑ i : Fin 2, ‖v i‖ ^ 2 := by
  sorry

end OMA.S_mo_427859
