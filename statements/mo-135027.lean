import Mathlib
/-!
# Prohorov's theorem for random elements of Hilbert space: weak convergence
Source: https://mathoverflow.net/questions/135027
Are conditions $a)$ and $b)$ enough to conclude that for all bounded continuous functionals $f : L^{2}[a,b] \to \mathbb{R}$, one has the weak convergence

$$\mathbb{E}(f(X_{N})) \to \mathbb{E}(f(X)), \qquad N \to \infty.$$
I omit the closing request for examples of other function spaces.
No answer had been accepted on 2026-11-29 UTC. The answer and proof here are my own.
Credit: @Aryan-Poonacha
Point evaluations use the given sample paths. Their measurable L² classes use Lebesgue measure restricted to the interval.
Finite-dimensional convergence in law is expressed by bounded continuous tests.
-/

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace OMA.S_mo_135027

theorem main :
    ¬ (∀ (Ω : Type) [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (a b : ℝ),
        let μ : Measure ℝ := volume.restrict (Set.Icc a b)
        let E := Lp ℝ 2 μ
        ∀ (xN : PNat → Ω → ℝ → ℝ) (x : Ω → ℝ → ℝ)
          (YN : PNat → Ω → E) (Y : Ω → E),
          (∀ n, @Measurable Ω E mΩ (borel E) (YN n)) →
          @Measurable Ω E mΩ (borel E) Y →
          (∀ n t, t ∈ Set.Icc a b → Measurable (fun ω => xN n ω t)) →
          (∀ t, t ∈ Set.Icc a b → Measurable (fun ω => x ω t)) →
          (∀ n ω, (fun t => (YN n ω) t) =ᵐ[μ] xN n ω) →
          (∀ ω, (fun t => (Y ω) t) =ᵐ[μ] x ω) →
          (∀ (k : ℕ) (t : Fin k → Set.Icc a b)
              (g : BoundedContinuousFunction (Fin k → ℝ) ℝ),
            Tendsto (fun n => ∫ ω, g (fun i => xN n ω (t i : ℝ)) ∂P)
              atTop (𝓝 (∫ ω, g (fun i => x ω (t i : ℝ)) ∂P))) →
          (∀ ε : ℝ, 0 < ε → ∃ K : Set E, IsCompact K ∧
            ∀ n, 1 - ε < (P ((YN n) ⁻¹' K)).toReal) →
          ∀ f : BoundedContinuousFunction E ℝ,
            Tendsto (fun n => ∫ ω, f (YN n ω) ∂P) atTop
              (𝓝 (∫ ω, f (Y ω) ∂P))) := by
  sorry

end OMA.S_mo_135027
