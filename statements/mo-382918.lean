import Mathlib

/-!
# Green potential and Hölder continuity

Source: https://mathoverflow.net/questions/382918
Credit: @Vera

Let $U$ be the open unit disk in $\mathbb{C}$ and $g \in L^{3/2}(U)$. Define
$$f(z) = \int_U \log \left| \frac{z - w}{1 - z \bar{w}} \right| g(w) \frac{du \, dv}{\pi},
\qquad w = u + iv.$$
Prove that $f$ is $2/3$-Hölder continuous on $U$.
-/

namespace OMA.S_mo_382918

open MeasureTheory Metric
open scoped ENNReal NNReal

noncomputable def unitDisk : Set ℂ := ball (0 : ℂ) 1

noncomputable def greenPotential (g : ℂ → ℝ) (z : ℂ) : ℝ :=
  Real.pi⁻¹ * ∫ w in unitDisk, Real.log (‖z - w‖ / ‖1 - z * star w‖) * g w

theorem main :
    ∀ (g : ℂ → ℝ),
      MemLp g ((3 : ℝ≥0∞) / 2) (volume.restrict unitDisk) →
        ∃ C : ℝ≥0, HolderOnWith C ((2 : ℝ≥0) / 3) (greenPotential g) unitDisk := by
  sorry

end OMA.S_mo_382918
