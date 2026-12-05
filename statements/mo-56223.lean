import Mathlib

/-!
# Distributional derivatives and finite Taylor expansions of translated functionals

Source: https://mathoverflow.net/questions/56223/
There are several theories answering this general question. This statement gives one
construction on a real normed space after choosing a Borel measure and Schwartz tests.
Translate the finite signed measure with density f, where f is only assumed integrable.
Its pairings are smooth along each line and satisfy an exact finite Taylor formula.
This is a weak expansion after testing, without a claim of pointwise or infinite series
convergence for f. The derivative of a distribution in the usual sign convention is
minus the transpose of the test derivative.
-/

namespace OMA.S_mo_56223

open MeasureTheory Set SchwartzMap LineDeriv
open scoped ContDiff

theorem main :
    ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) (f : E → ℝ)
    (_hf : Integrable f μ) (h : E),
    ∃ T : ℝ → (𝓢(E, ℝ) →L[ℝ] ℝ),
      (∀ t φ, T t φ = ∫ x, f x * φ (x + t • h) ∂μ) ∧
      (∀ φ, ContDiff ℝ ∞ (fun t ↦ T t φ)) ∧
      (∀ φ (k : ℕ) t, iteratedDeriv k (fun s ↦ T s φ) t =
        T t ((fun ψ : 𝓢(E, ℝ) ↦ ∂_{h} ψ)^[k] φ)) ∧
      (∀ φ (n : ℕ) (a b : ℝ), a ≠ b →
        T b φ - ∑ k ∈ Finset.range (n + 1), ((k.factorial : ℝ)⁻¹ * (b - a)^k) •
          T a ((fun ψ : 𝓢(E, ℝ) ↦ ∂_{h} ψ)^[k] φ) =
          ∫ t in a..b, ((b - t)^n / n.factorial) •
            T t ((fun ψ : 𝓢(E, ℝ) ↦ ∂_{h} ψ)^[n+1] φ)) := by
  sorry

end OMA.S_mo_56223
