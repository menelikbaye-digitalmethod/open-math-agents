import Mathlib

open MeasureTheory
open scoped ContDiff

namespace OMA.S_arxiv_2305_12269

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

noncomputable def combinedRadius {d : ℕ} (w : Space d × Space d) : ℝ :=
  Real.sqrt (‖w.1‖ ^ 2 + ‖w.2‖ ^ 2)

noncomputable def bilinearAverage {d : ℕ} (f g : Space d → ℂ) (t : ℝ) (x : Space d) : ℂ :=
  let ball : Set (Space d × Space d) := {w | combinedRadius w ≤ 1}
  ((volume ball).toReal)⁻¹ •
    ∫ w in ball,
      f (x - (t / combinedRadius w) • w.1) *
        g (x - (t / combinedRadius w) • w.2)

noncomputable def lacunaryMaximal {d : ℕ} (f g : Space d → ℂ) (x : Space d) : ℝ :=
  sSup (Set.range fun l : ℤ => ‖bilinearAverage f g ((2 : ℝ) ^ (-l)) x‖)

/-- The strong p = 1 boundary estimate proposed in Remark 2. -/
theorem main :
    ∀ d : ℕ, 2 ≤ d → ∀ q : ℝ, 1 < q →
      ∃ C : ℝ, 0 < C ∧ ∀ f g : Space d → ℂ,
        ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
          HasCompactSupport f → HasCompactSupport g →
            eLpNorm (lacunaryMaximal f g) (ENNReal.ofReal (q / (q + 1))) volume ≤
              ENNReal.ofReal C * eLpNorm f 1 volume * eLpNorm g (ENNReal.ofReal q) volume := by
  sorry

end OMA.S_arxiv_2305_12269
