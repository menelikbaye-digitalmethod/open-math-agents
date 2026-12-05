import Mathlib
/-! # Reflected Brownian Motion with random barrier?
https://mathoverflow.net/questions/206583
-/
namespace OMA.S_mo_206583
open MeasureTheory Set ProbabilityTheory
structure DriftBM {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (d : ℝ) where
  W : ℝ → Ω → ℝ
  start : ∀ ω, W 0 ω = 0
  meas : ∀ t, Measurable (W t)
  cont : ∀ ω, ContinuousOn (fun t => W t ω) (Ici 0)
  law : ∀ s t : ℝ, 0 ≤ s → s ≤ t → P.map (fun ω => W t ω - W s ω) = gaussianReal (d * (t-s)) (t-s).toNNReal
  indep : ∀ (k : ℕ) (u : Fin k → ℝ) (s t : ℝ), 0 ≤ s → s ≤ t → (∀ i, 0 ≤ u i ∧ u i ≤ s) → IndepFun (fun ω i => W (u i) ω) (fun ω => W t ω - W s ω) P
noncomputable def pathMax {Ω : Type*} (W : ℝ → Ω → ℝ) (n : ℝ) (ω : Ω) : ℝ :=
  sSup ((fun t => W t ω) '' Icc 0 n)
theorem main : ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (d : ℝ) (B : DriftBM P d) (m n x a : ℝ), 0 ≤ m → m < n → 0 ≤ a →
    gaussianReal (d*n) n.toNNReal (Ioi x) ≤ P {ω | x < B.W n ω + |B.W m ω|} ∧
    P {ω | x < B.W n ω + |B.W m ω|} ≤ P {ω | x < pathMax B.W n ω + |B.W m ω|} ∧
    P {ω | x < pathMax B.W n ω + |B.W m ω|} ≤ P {ω | x-a < pathMax B.W n ω} + gaussianReal (d*m) m.toNNReal {y | a < |y|} := by sorry
end OMA.S_mo_206583
