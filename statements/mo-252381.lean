import Mathlib
/-! # Left endpoint sums need not converge to the Itō integral
Source: https://mathoverflow.net/questions/252381

Counterexample on [0,1] for uniform partitions. `J` denotes the terminal
integral on deterministic integrands. We use only its necessary property
that an integrand in the zero product-L² class has integral zero almost surely.
The counterexample is progressive for every filtration, in particular for
any right-continuous Brownian filtration. The conclusion gives failure of
mean-square convergence along uniform partitions of vanishing mesh.
-/
namespace OMA.S_mo_252381
open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal NNReal
noncomputable def grid (n i : ℕ) : ℝ := (i : ℝ) / (n + 1)
noncomputable def sums {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (f : ℝ → ℝ) (n : ℕ) (w : Ω) : ℝ :=
  ∑ i ∈ Finset.range (n+1), f (grid n i) * (B (grid n (i+1)).toNNReal w - B (grid n i).toNNReal w)

theorem main : ∀ {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℝ≥0 → Ω → ℝ), IsBrownianReal B P →
    ∀ J : (ℝ → ℝ) → Ω → ℝ,
    (∀ f, (fun p : ℝ × Ω => f p.1) =ᵐ[(volume.restrict (Set.Icc (0:ℝ) 1)).prod P] 0 → J f =ᵐ[P] 0) →
    ∃ f : ℝ → ℝ, Measurable f ∧
      (∀ F : Filtration ℝ m, IsProgressive F (fun t _ => f t)) ∧
      MemLp (fun p : ℝ × Ω => f p.1) 2 ((volume.restrict (Set.Icc (0:ℝ) 1)).prod P) ∧
      (fun p : ℝ × Ω => f p.1) =ᵐ[(volume.restrict (Set.Icc (0:ℝ) 1)).prod P] 0 ∧
      Tendsto (fun n => grid n 1 - grid n 0) atTop (𝓝 0) ∧
      ¬ Tendsto (fun n => ∫ w, (sums B f n w - J f w)^2 ∂P) atTop (𝓝 0) := by sorry
end OMA.S_mo_252381
