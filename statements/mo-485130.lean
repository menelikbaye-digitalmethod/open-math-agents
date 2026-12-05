import Mathlib

/-!
# Duality between periodic cyclic homology and cohomology
Source: https://mathoverflow.net/questions/485130

A sufficient condition on the periodic cyclic complexes of a locally convex
unital complex algebra: in both parities the cochains, by evaluation, must be
the full continuous duals of the chains, with the transposed differential;
the chain spaces must have separating continuous duals (as in Hausdorff
locally convex spaces); and each chain differential `u` must admit a
continuous linear generalized inverse `v` (`u v u = u`). This splitting
condition is stronger than merely closed image but avoids an open mapping
assumption. We state the criterion at an arbitrary parity of *any* such
periodic complex, hence it applies with no requirement on how the cyclic
complex was presented. `X` is the chain space at that parity, `Y` at the
other. Nondegeneracy on the two quotients is expressed on representatives:
each cycle not a boundary is detected by some cocycle and vice versa.
-/
namespace OMA.S_mo_485130

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [AddCommGroup X] [AddCommGroup Y] [IsTopologicalAddGroup X] [IsTopologicalAddGroup Y]
  [Module ℂ X] [Module ℂ Y] [SeparatingDual ℂ X]

theorem main : ∀ (d : Y →L[ℂ] X) (e : X →L[ℂ] Y),
    (∀ y, e (d y) = 0) → (∀ x, d (e x) = 0) →
    (∃ s : X →L[ℂ] Y, ∀ y, d (s (d y)) = d y) →
    (∃ t : Y →L[ℂ] X, ∀ x, e (t (e x)) = e x) →
    (∀ x : X, e x = 0 → (¬ ∃ y, d y = x) →
      ∃ f : X →L[ℂ] ℂ, (∀ y, f (d y) = 0) ∧ f x ≠ 0) ∧
    (∀ f : X →L[ℂ] ℂ, (∀ y, f (d y) = 0) →
      (¬ ∃ g : Y →L[ℂ] ℂ, ∀ x, f x = g (e x)) →
      ∃ x : X, e x = 0 ∧ f x ≠ 0) := by sorry

end OMA.S_mo_485130
