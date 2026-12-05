import Mathlib

/-!
# Optimal constant for the embedding of H^1 into L^infinity on an interval

Source: https://mathoverflow.net/questions/259897
Credit: @t1c1

The asker asks for the optimal C with sup |u| <= C ||u||_{W^{1,p}(I)} on an interval I, and for
the optimizers. main answers the case of the title, p = 2 with the norm
||u||_{H^1}^2 = ||u||_2^2 + ||u'||_2^2, on a bounded interval, taken as [0, L] with L > 0: the
optimal constant is sqrt (cosh L / sinh L). Other p, unbounded I and the optimizers are not stated.
Conventions: H^1(0, L) is encoded as the functions absolutely continuous on [0, L] whose
derivative `deriv u` (it exists a.e.) is in L^2(0, L); such u is continuous, and its sup norm is
the sup of |u x| over x in [0, L].
-/

namespace OMA.S_mo_259897

open MeasureTheory Set

theorem main : ∀ L : ℝ, 0 < L →
    IsLeast {C : ℝ | ∀ u : ℝ → ℝ, AbsolutelyContinuousOnInterval u 0 L →
        MemLp (deriv u) 2 (volume.restrict (Ioo (0:ℝ) L)) →
        ∀ x ∈ Icc (0:ℝ) L,
          |u x| ≤ C * Real.sqrt ((∫ t in (0:ℝ)..L, u t ^ 2) + ∫ t in (0:ℝ)..L, deriv u t ^ 2)}
      (Real.sqrt (Real.cosh L / Real.sinh L)) := by
  sorry

end OMA.S_mo_259897
