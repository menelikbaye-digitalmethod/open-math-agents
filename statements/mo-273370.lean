import Mathlib

/-! # Convergence of stochastic integrals with respect to Poisson random measure
https://mathoverflow.net/questions/273370

Counterexample in the jump-*weighted* convention of the question. Start with a single
standard rate-one Poisson counting process N, and use the clocks t/(n+1) on this same
probability space. The path conditions describe simple counting paths (monotonicity,
right continuity and unit jumps); the increments on disjoint successive intervals are
independent Poisson variables. We include their familiar first moment explicitly.
With H=0 and smooth bounded f=1, the integral is exactly the total jump
size up to t minus its expectation. The limiting process is identically zero.
-/
namespace OMA.S_mo_273370
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable def driver {Ω : Type*} (N : ℝ → Ω → ℕ) (n : ℕ) (t : ℝ) (ω : Ω) : ℝ :=
  (n + 1 : ℝ) * N (t / (n + 1)) ω

noncomputable def integralOne {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (N : ℝ → Ω → ℕ) (n : ℕ) (t : ℝ) (ω : Ω) : ℝ :=
  driver N n t ω - ∫ v, driver N n t v ∂P

/-- A time-dilated, jump-rescaled Poisson counterexample, on any realization of the
unit rate Poisson clock. We prove the stronger eventual equality on each compact
interval, yet the compensated integrals fail even a fixed tolerance test at t=1. -/
theorem main : ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : ℝ → Ω → ℕ),
    (∀ t, 0 ≤ t → Measurable (N t)) →
    (∀ᵐ ω ∂P, N 0 ω = 0 ∧ MonotoneOn (fun t => N t ω) (Set.Ici 0) ∧
      (∀ t ≥ 0, ContinuousWithinAt (fun u => N u ω) (Set.Ici t) t) ∧
      (∀ t > 0, ∃ s, 0 ≤ s ∧ s < t ∧ N t ω ≤ N s ω + 1 ∧
        ∀ u ∈ Set.Ico s t, N u ω = N s ω)) →
    (∀ (k : ℕ) (a : ℕ → ℝ), Monotone a → 0 ≤ a 0 →
      iIndepFun (fun i : Fin k => fun ω => N (a (i.val+1)) ω - N (a i.val) ω) P) →
    (∀ s t : ℝ, 0 ≤ s → s ≤ t → ∀ j : ℕ,
      P.real {ω | N t ω - N s ω = j} = Real.exp (-(t-s)) * (t-s)^j / j.factorial) →
    (∀ t ≥ 0, (∫ ω, (N t ω : ℝ) ∂P) = t) →
    (∀ᵐ ω ∂P, ∀ T ≥ (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ t ∈ Set.Icc 0 T, driver N n t ω = 0) ∧
    ¬ Tendsto (fun n => P.real {ω | (1/2 : ℝ) < |integralOne P N n 1 ω|}) atTop (𝓝 0) := by sorry
end OMA.S_mo_273370
