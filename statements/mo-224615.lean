import Mathlib

/-! # Traces of fractional Sobolev spaces below one half
https://mathoverflow.net/questions/224615

Fourier model on smooth test fields: restrict real cosine wave packets to y ≥ 0.
A continuous trace must preserve convergence to zero whenever full-plane extension
energies tend to zero (the restriction norm is no larger). `readout` need only
distinguish a particular nonzero smooth boundary profile from zero. The integrals
use one frequency quadrant; reflection contributes only fixed normalization constants.
-/
namespace OMA.S_mo_224615
open MeasureTheory Set Filter
open scoped Topology
noncomputable def wave (a b : ℝ) (f : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  ∫ k in Icc 0 a, ∫ l in Icc 0 b, f k l * Real.cos (k*x) * Real.cos (l*y)
noncomputable def energy (s a b : ℝ) (f : ℝ → ℝ → ℝ) : ℝ :=
  ∫ k in Icc 0 a, ∫ l in Icc 0 b, (1+k^2+l^2)^s * (f k l)^2

theorem main : ∀ s : ℝ, 0 < s → s < 1/2 → ∀ (D : Type) [TopologicalSpace D] [T2Space D]
    (readout : (ℝ → ℝ) → D), readout (fun x => ∫ k in Icc (0:ℝ) 1, Real.cos (k*x)) ≠ readout (fun _ => 0) →
    ¬ ∃ T : (ℝ → Set.Ici (0:ℝ) → ℝ) → D,
      (∀ (a b : ℝ) (f : ℝ → ℝ → ℝ), 0 < a → 0 < b → Continuous (Function.uncurry f) →
        T (fun x y => wave a b f x y) = readout (fun x => wave a b f x 0)) ∧
      (∀ (a b : ℕ → ℝ) (f : ℕ → ℝ → ℝ → ℝ), (∀ n, 0 < a n ∧ 0 < b n ∧ Continuous (Function.uncurry (f n))) →
        Tendsto (fun n => energy s (a n) (b n) (f n)) atTop (𝓝 0) →
        Tendsto (fun n => T (fun x y => wave (a n) (b n) (f n) x y)) atTop (𝓝 (readout (fun _ => 0)))) := by sorry
end OMA.S_mo_224615
