import Mathlib

/-!
# A one-sided weak inequality does not force w to be nonnegative

Source: https://mathoverflow.net/questions/497345
Credit: @t1c1

The asker has w in L^2, xi in (L^2)^N with int w phi + int xi . grad phi >= 0 for every
nonnegative phi in H^1(Omega), and asks how to prove that w >= 0 a.e. `main` states this claim
for N = 1 and Omega = (0,1). H^1(0,1) is encoded as the functions absolutely continuous on [0,1]
whose derivative `deriv phi` (it exists a.e.) is in L^2(0,1); a nonnegative phi is one that is
nonnegative on [0,1], and grad phi is `deriv phi`.
-/

namespace OMA.S_mo_497345

open MeasureTheory Set

theorem main :
    ∀ w ξ : ℝ → ℝ,
      MemLp w 2 (volume.restrict (Ioo (0:ℝ) 1)) →
      MemLp ξ 2 (volume.restrict (Ioo (0:ℝ) 1)) →
      (∀ φ : ℝ → ℝ, AbsolutelyContinuousOnInterval φ 0 1 →
        MemLp (deriv φ) 2 (volume.restrict (Ioo (0:ℝ) 1)) →
        (∀ x ∈ Icc (0:ℝ) 1, 0 ≤ φ x) →
        0 ≤ (∫ x in (0:ℝ)..1, w x * φ x) + ∫ x in (0:ℝ)..1, ξ x * deriv φ x) →
      ∀ᵐ x ∂(volume.restrict (Ioo (0:ℝ) 1)), 0 ≤ w x := by
  sorry

end OMA.S_mo_497345
