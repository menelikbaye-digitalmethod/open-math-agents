import Mathlib

/-!
# Symmetry groups of ruler constructions on four points

Source: https://mathoverflow.net/questions/470509
Credit: @t1c1

A construction on n points in the plane has a symmetry group H in S_n. The asker does not
know whether a construction can always be made less symmetric: if H is the symmetry group of
a construction and H' is a subgroup of H, is H' the symmetry group of a construction?
`main` states this for n = 4 over the complex numbers.
Conventions: for P_0, ..., P_3 in general position choose lifts v_0, ..., v_3 with
v_0 + v_1 + v_2 + v_3 = 0 (unique up to a common scalar). As the asker remarks, a construction
on four points is a point of the plane in this frame: Q = [y 0 v_0 + ... + y 3 v_3] with
y : Fin 4 → ℂ not constant, and y, c * y + t (c ≠ 0) give the same Q. In the asker's
coordinates P_0 = (1:0:0), P_1 = (0:1:0), P_2 = (0:0:1), P_3 = (1:1:1), the point (x_0:x_1:x_2)
is y = (x_0, x_1, x_2, 0). Applying the construction to P_σ(0), ..., P_σ(3) gives y ∘ σ⁻¹.
-/

namespace OMA.S_mo_470509

open Equiv

/-- The permutation `σ` of the four points fixes the constructed point
`Q = [y 0 • v 0 + y 1 • v 1 + y 2 • v 2 + y 3 • v 3]`: relabelling the points by `σ` gives the
coefficient vector `y ∘ σ⁻¹`, and that must define the same point, i.e. equal `c * y + t`. -/
def IsSymmetry (y : Fin 4 → ℂ) (σ : Perm (Fin 4)) : Prop :=
  ∃ c t : ℂ, c ≠ 0 ∧ ∀ i, y (σ.symm i) = c * y i + t

/-- `H` is the symmetry group of some construction on four points. -/
def IsSymmetryGroup (H : Subgroup (Perm (Fin 4))) : Prop :=
  ∃ y : Fin 4 → ℂ, (∃ i j, y i ≠ y j) ∧ ∀ σ, σ ∈ H ↔ IsSymmetry y σ

theorem main : ∀ H H' : Subgroup (Perm (Fin 4)), H' ≤ H →
    IsSymmetryGroup H → IsSymmetryGroup H' := by
  sorry

end OMA.S_mo_470509
