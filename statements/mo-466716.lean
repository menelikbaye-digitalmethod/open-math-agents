import Mathlib

/-! # Sufficient initial conditions for a non-local PDE
https://mathoverflow.net/questions/466716

Necessary scalar special case of unconditional local classical existence: on the Hilbert space ℂ take L=0 and let U(s) be multiplication by k(s) (order zero). We use the lag variable s=t-r in the memory integral.
-/
namespace OMA.S_mo_466716
open MeasureTheory Set

theorem main : ∀ (k : ℝ → ℂ) (z : ℂ), ∃ (T : ℝ) (ψ : ℝ → ℂ), 0 < T ∧ ψ 0 = z ∧ ContinuousOn ψ (Icc 0 T) ∧ ∀ t ∈ Ioo 0 T, IntervalIntegrable (fun s => k s * ψ (t-s)) volume 0 t ∧ ∃ v : ℂ, HasDerivAt ψ v t ∧ Complex.I * v = ∫ s in (0 : ℝ)..t, k s * ψ (t-s) := by sorry
end OMA.S_mo_466716
