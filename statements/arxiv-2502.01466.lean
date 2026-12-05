import Mathlib

/-!
# On the transmission eigenvalues for scattering by a clamped planar region

Source: https://arxiv.org/abs/2502.01466
Credit: @marcusbuffett

The proposed monotonicity of the first positive real transmission eigenvalue
under strict comparisons of scatterer area, as discussed in Sections 1 and 6.

We use the sign of the quadratic form in Eq. (16) at a positive wave number
`k`. Joining the interior field to the negative of the exterior field gives
one function in H¹ of the plane, since Eq. (15) matches their traces. On the
joined function the form is the gradient energy plus `k²` times the exterior
mass minus the interior mass. Real compactly supported C¹ test functions
suffice by density and by splitting complex functions into real and imaginary
parts.

For a fixed positive `k`, the supremum of twice `k²` times the interior mass
over unit vectors in the norm given by gradient energy plus `k²` times total
mass is attained by compactness of restriction to a bounded region. It is
continuous and strictly increasing in `k`: the norms are uniformly equivalent
locally in `k`, and each nonzero maximizer has positive gradient energy. It
starts below one by the strip estimate and exceeds one for large `k` by
testing on a function supported inside the region. At its first crossing of
one the maximizer satisfies Eq. (16) by the variational equation. Below the
crossing the quadratic form is positive on nonzero vectors, so there is no
positive transmission eigenvalue there. Thus `IsSubcritical D k` expresses
that `k` is at most the first positive real transmission eigenvalue.
-/

open MeasureTheory Set Function
open scoped ENNReal

namespace OMA.S_arxiv_2502_01466

abbrev Plane := ℝ × ℝ

def AnalyticRegion (D : Set Plane) : Prop :=
  IsOpen D ∧ Bornology.IsBounded D ∧ IsConnected D ∧
    ∀ p ∈ frontier D, ∃ U : Set Plane, IsOpen U ∧ p ∈ U ∧
      ∃ g : Plane → ℝ, AnalyticOnNhd ℝ g U ∧ fderiv ℝ g p ≠ 0 ∧
        D ∩ U = {p | g p < 0} ∩ U

noncomputable def energyDensity (f : Plane → ℝ) (p : Plane) : ℝ :=
  (fderiv ℝ f p (1, 0)) ^ 2 + (fderiv ℝ f p (0, 1)) ^ 2

noncomputable def quadraticForm (D : Set Plane) (k : ℝ) (f : Plane → ℝ) : ℝ :=
  (∫ p, energyDensity f p) + k ^ 2 * ((∫ p, f p ^ 2) - 2 * (∫ p in D, f p ^ 2))

def IsSubcritical (D : Set Plane) (k : ℝ) : Prop :=
  ∀ f : Plane → ℝ, ContDiff ℝ 1 f → HasCompactSupport f → 0 ≤ quadraticForm D k f

theorem main :
    ∀ (D₁ D₂ : Set Plane), AnalyticRegion D₁ → AnalyticRegion D₂ →
      volume D₁ < volume D₂ → ∀ k > 0, IsSubcritical D₂ k → IsSubcritical D₁ k := by
  sorry

end OMA.S_arxiv_2502_01466
