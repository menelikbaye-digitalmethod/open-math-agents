import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Gradient-like systems and limit sets

Source: https://mathoverflow.net/questions/159109

The author's clarification gives a Lyapunov function whose derivative along the vector
field is strictly negative away from equilibria. The continuous forward flow is defined
for all nonnegative times, and the limit set means the omega-limit set. The two real vectors
in `IsUnstableEquilibrium` are the real and imaginary parts of a complex eigenvector.
-/

namespace OMA.S_mo_159109

open MeasureTheory

abbrev State (n : ℕ) := Fin n → ℝ

def IsUnstableEquilibrium {n : ℕ} (f : State n → State n) (p : State n) : Prop :=
  f p = 0 ∧
    ∃ (D : State n →L[ℝ] State n) (a b : ℝ) (v w : State n),
      HasFDerivAt f D p ∧ 0 < a ∧ (v ≠ 0 ∨ w ≠ 0) ∧
      D v = a • v - b • w ∧ D w = b • v + a • w

def IsOmegaLimitPoint {n : ℕ} (trajectory : ℝ → State n) (p : State n) : Prop :=
  ∀ (T : ℝ) (ε : ℝ), 0 < ε → ∃ t : ℝ, max 0 T ≤ t ∧ dist (trajectory t) p < ε

theorem main : ∀ (n : ℕ) (f : State n → State n) (flow : State n → ℝ → State n),
    ContinuousOn (Function.uncurry flow) (Set.univ ×ˢ Set.Ici (0 : ℝ)) →
    (∀ x, flow x 0 = x) →
    (∀ (x : State n) (s t : ℝ), 0 ≤ s → 0 ≤ t → flow (flow x s) t = flow x (s + t)) →
    (∀ (x : State n) (t : ℝ), 0 ≤ t →
      HasDerivWithinAt (flow x) (f (flow x t)) (Set.Ici 0) t) →
    (∃ V : State n → ℝ, ∀ x : State n,
      ∃ dV : State n →L[ℝ] ℝ, HasFDerivAt V dV x ∧ (f x ≠ 0 → dV (f x) < 0)) →
    volume {x : State n | ∃ p : State n, IsUnstableEquilibrium f p ∧
      IsOmegaLimitPoint (flow x) p} = 0 := by
  sorry

end OMA.S_mo_159109
