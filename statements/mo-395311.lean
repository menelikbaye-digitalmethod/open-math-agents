import Mathlib

/-!
# Non commutative Teichmuller theory

Source: https://mathoverflow.net/questions/395311 (Ali Taghavi, 14 June 2021)
Credit: @sobrien032

Question. “Are these two complex Banach algebeas isomorphic algebras?”

`main` states the affirmative answer for every pair of real radii `1 < r < R`.

* `annulus r` is the open annulus of inner radius 1 and outer radius `r`.
  `AnnulusAlg r` is the complex subalgebra of continuous complex-valued maps on its
  closure whose restrictions to the interior of that closure are holomorphic,
  expressed by complex differentiability on the interior. The extension by zero
  supplies an ambient function for the differentiability test and has no effect
  on that test.
* The operations are pointwise. “Isomorphic algebras” means a complex algebra
  isomorphism, with scalar multiplication and the unit preserved. The Banach
  algebra structure comes from the supremum norm on the closed annulus.
* The opening proposition on biholomorphisms is background. The closing note asks
  for literature and is omitted since it does not assert a mathematical claim.
-/

namespace OMA.S_mo_395311

open Set

/-- The open annulus with inner radius 1. -/
def annulus (r : ℝ) : Set ℂ := {z | 1 < ‖z‖ ∧ ‖z‖ < r}

open Classical in
/-- View a map on the closed annulus as an ambient function. -/
noncomputable def ambient (r : ℝ) (f : C(closure (annulus r), ℂ)) (z : ℂ) : ℂ :=
  if hz : z ∈ closure (annulus r) then f ⟨z, hz⟩ else 0

/-- Continuous functions on the closed annulus, holomorphic in its interior. -/
noncomputable def AnnulusAlg (r : ℝ) : Subalgebra ℂ C(closure (annulus r), ℂ) where
  carrier := {f | DifferentiableOn ℂ (ambient r f) (interior (closure (annulus r)))}
  mul_mem' {f g} hf hg := by
    apply (hf.mul hg).congr
    intro z hz
    simp [ambient, interior_subset hz]
  add_mem' {f g} hf hg := by
    apply (hf.add hg).congr
    intro z hz
    simp [ambient, interior_subset hz]
  algebraMap_mem' c := by
    apply (differentiableOn_const (c := c)).congr
    intro z hz
    simp [ambient, interior_subset hz, algebraMap_apply, smul_eq_mul]

/-- The annulus algebras for strictly ordered radii are isomorphic as complex algebras. -/
theorem main : ∀ r R : ℝ, 1 < r → r < R → Nonempty (AnnulusAlg r ≃ₐ[ℂ] AnnulusAlg R) := by
  sorry

end OMA.S_mo_395311
