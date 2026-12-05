import Mathlib
/-! # Coercivity for functional and complete orthonormal system
https://mathoverflow.net/questions/164141 -/
namespace OMA.S_mo_164141
open MeasureTheory Set Real
noncomputable section
-- Absolutely continuous representatives, paired with their L² derivatives.
structure W where
  u : ℝ → ℝ
  v : ℝ → ℝ
  cont : ContinuousOn u (Icc 0 π)
  intv : IntervalIntegrable v volume 0 π
  sq : IntervalIntegrable (fun x => v x ^ 2) volume 0 π
  ftc : ∀ x ∈ Icc 0 π, u x = u 0 + ∫ y in (0:ℝ)..x, v y

def J (w : W) := (∫ x in (0:ℝ)..π, w.u x ^ 2) / 2
def N (w : W) := 2 * J w + ∫ x in (0:ℝ)..π, w.v x ^ 2
def I (w : W) := ∫ x in (0:ℝ)..π, sqrt (w.v x ^ 2 + w.u x ^ 2)
def Coercive (F : W → ℝ) := ∀ B : ℝ, ∃ R : ℝ, ∀ w, R ≤ N w → B ≤ F w
-- Scalar multiples on a fixed line have squared norm a² N and energies a² J, |a| I.
theorem main : (∀ w : W, (∃ x ∈ Icc 0 π, w.u x ≠ 0) → ∀ B : ℝ, ∃ R : ℝ, ∀ a : ℝ, R ≤ a^2 * N w → B ≤ a^2 * J w ∧ B ≤ |a| * I w) ∧ ¬ Coercive J ∧ ¬ Coercive I := by sorry
end
end OMA.S_mo_164141
