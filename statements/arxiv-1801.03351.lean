import Mathlib

/-!
# Expected wealth of the Russo-Vallois and Ayed-Kuo insiders

Source: https://arxiv.org/abs/1801.03351 (Joan C. Bastons, Carlos Escudero, *A triple
comparison between anticipating stochastic integrals in financial modeling*, Theorem 4.2 and
Corollary 4.3 (Russo-Vallois), Theorem 5.3 and Corollary 5.4 (Ayed-Kuo), and the string of
relations in Section 7, Conclusions)

> The expected value of the total wealth of the insider at time t=T is
> E[S^(RV)(T)] = M { σ²/(4(μ−ρ)) e^{ρT} + [1 + σ²/(4(μ−ρ))] e^{μT} } [...]
> E[S^(AK)(T)] = M { σ²/(4(μ−ρ)) e^{ρT} + [1 − σ²/(4(μ−ρ))] e^{μT} } [...]
> E[S^(AK)(T)] < E[S^(I)(T)] < E[S^(RV)(T)].

What is stated: the expectation computation of these results, taking as given the explicit
terminal values that the paper derives in the proofs (from the calculus rules of the
Russo-Vallois and Ayed-Kuo integrals):
S₀(T) = M (σ²T/2 − σB_T)/(2(μ−ρ)T) e^{ρT} (the bond),
S₁^(RV)(T) = M [1 + (σB_T − σ²T/2)/(2(μ−ρ)T)] exp((μ − σ²/2)T + σB_T),
S₁^(AK)(T) = M [1 + (σB_T − σ²T − σ²T/2)/(2(μ−ρ)T)] exp((μ − σ²/2)T + σB_T)
(formula (explicitak) at t = T). Only the law of B_T enters: B_T is a real random variable on a
probability space with law N(0, T). The conclusions are the two closed formulas for
E[S₀(T) + S₁(T)] and the strict inequalities E[S^(AK)(T)] < M e^{μT} < E[S^(RV)(T)], where
M e^{μT} = E[S^(I)(T)] is the honest trader's maximal expected wealth (equation (average) of the
paper). The stochastic differential equations themselves and the Hitsuda-Skorokhod case (which
uses a Wick product) are not formalized here.

Conventions: hypotheses as in the paper: M, σ, ρ > 0 (M is the total initial wealth),
μ > ρ, T > 0. `gaussianReal 0 T.toNNReal` is the normal law with mean 0 and variance T;
`P.map B_T = gaussianReal 0 T.toNNReal` says that B_T has this law under P; E is the Bochner
integral `∫ ω, _ ∂P`.
-/

open MeasureTheory ProbabilityTheory

namespace OMA.S_arxiv_1801_03351

theorem main :
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (B_T : Ω → ℝ)
      (M μ ρ σ T : ℝ), 0 < M → 0 < σ → 0 < ρ → ρ < μ → 0 < T →
      P.map B_T = gaussianReal 0 T.toNNReal →
      let S₀ : Ω → ℝ := fun ω =>
        M * (σ ^ 2 * T / 2 - σ * B_T ω) / (2 * (μ - ρ) * T) * Real.exp (ρ * T)
      let S₁RV : Ω → ℝ := fun ω =>
        M * (1 + (σ * B_T ω - σ ^ 2 * T / 2) / (2 * (μ - ρ) * T)) *
          Real.exp ((μ - σ ^ 2 / 2) * T + σ * B_T ω)
      let S₁AK : Ω → ℝ := fun ω =>
        M * (1 + (σ * B_T ω - σ ^ 2 * T - σ ^ 2 * T / 2) / (2 * (μ - ρ) * T)) *
          Real.exp ((μ - σ ^ 2 / 2) * T + σ * B_T ω)
      (∫ ω, S₀ ω + S₁RV ω ∂P = M * (σ ^ 2 / (4 * (μ - ρ)) * Real.exp (ρ * T) +
          (1 + σ ^ 2 / (4 * (μ - ρ))) * Real.exp (μ * T))) ∧
      (∫ ω, S₀ ω + S₁AK ω ∂P = M * (σ ^ 2 / (4 * (μ - ρ)) * Real.exp (ρ * T) +
          (1 - σ ^ 2 / (4 * (μ - ρ))) * Real.exp (μ * T))) ∧
      ∫ ω, S₀ ω + S₁AK ω ∂P < M * Real.exp (μ * T) ∧
      M * Real.exp (μ * T) < ∫ ω, S₀ ω + S₁RV ω ∂P := by
  sorry

end OMA.S_arxiv_1801_03351
