import Mathlib

/-!
# Energy decay for the linear pseudo-backstepping target

Türker Özsarı and Ahmet Batal, *Pseudo-backstepping and its application to the
control of Korteweg-de Vries equation from the right endpoint on a finite
domain*, the estimates (2.19) and (2.20) from the first inequality in (2.18).
https://arxiv.org/abs/1801.07206

The input is the target system’s energy inequality with the boundary trace
and the L² inner product against the kernel derivative. Completing the square
and applying Cauchy–Schwarz gives the corrected differential rate; integrating
it gives the exponential estimate for the squared L² norm.
-/

namespace OMA.S_arxiv_1801_07206

open MeasureTheory
open scoped ENNReal

noncomputable abbrev State (L : ℝ) := Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) L))

theorem main : ∀ (L : ℝ), 0 < L → ∀ (lam : ℝ) (k : State L)
    (w : ℝ → State L) (q D : ℝ → ℝ),
    let E := fun t => ‖w t‖ ^ 2
    let α := lam - ‖k‖ ^ 2 / 2
    ContinuousOn E (Set.Ici 0) →
    (∀ t > 0, HasDerivAt E (D t) t) →
    (∀ t > 0, D t / 2 + lam * E t ≤
      -(q t) ^ 2 / 2 + q t * inner ℝ k (w t)) →
    (∀ t > 0, D t / 2 + α * E t ≤ 0) ∧
      ∀ t ≥ 0, E t ≤ E 0 * Real.exp (-2 * α * t) := by
  sorry

end OMA.S_arxiv_1801_07206
