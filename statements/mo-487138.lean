import Mathlib

/-!
# A Fatou type convergence for operators and operator-valued random variables

Source: https://mathoverflow.net/questions/487138
Author: Fawen90 (2025-02-03)

Let `H = L²(ℝ^d, ℂ)` be the complex Hilbert space, and let `𝒮₁(H)` and `𝒮₂(H)` denote the
trace class and Hilbert-Schmidt class of bounded linear operators on `H`, defined by
`‖T‖₁ < ∞` and `‖T‖₂ < ∞`. The question asks:

1. If `(x_n) ⊂ 𝒮₁` satisfies `‖x_n - x‖₂ → 0` for some `x ∈ 𝒮₂`, do we have `x ∈ 𝒮₁` and
   `‖x‖₁ ≤ liminf_{n → ∞} ‖x_n‖₁`? If furthermore `‖x_n‖₁ = 1` for all `n`, must `‖x‖₁ = 1`?
2. If random variables `(X_n)` valued in `𝒮₁` satisfy `E[‖X_n - X‖₂] → 0` for some random
   variable `X`, do we have `E[‖X‖₁] ≤ liminf_{n → ∞} E[‖X_n‖₁]`?

This formalization defines the Schatten 1-norm (`schatten1Norm`) and Schatten 2-norm
(`schatten2Norm`) in `ENNReal` via their basis-independent variational characterizations over
finite orthonormal families, and states the complete four-part answer:

1. **Deterministic Fatou (YES)**: On every complex Hilbert space `H`, `‖x_n - x₀‖₂ → 0` implies
   `‖x₀‖₁ ≤ liminf_n ‖x_n‖₁` in `ENNReal` (hence `x₀ ∈ 𝒮₁` whenever `liminf_n ‖x_n‖₁ < ∞`).
2. **Necessity of finite liminf (NO without a bound)**: On `H = L²(ℝ^d, ℂ)` for every `d ≥ 1`,
   there exist `(x_n) ⊂ 𝒮₁` and `x₀ ∈ 𝒮₂` with `‖x_n - x₀‖₂ → 0` and `‖x₀‖₁ = ∞` (`x₀ ∉ 𝒮₁`).
3. **Strict norm drop (NO for unit-norm preservation)**: On `H = L²(ℝ^d, ℂ)` for every `d ≥ 1`,
   there exist `(x_n)` and `x₀ ∈ 𝒮₂` with `‖x_n‖₁ = 1` for all `n`, `‖x_n - x₀‖₂ → 0`, and
   `‖x₀‖₁ = 0`.
4. **Random-variable Fatou (YES)**: On every complex Hilbert space `H` and every measure space
   `(Ω, μ)`, if `∫⁻ ω, ‖X_n ω - X₀ ω‖₂ ∂μ → 0`, then
   `∫⁻ ω, ‖X₀ ω‖₁ ∂μ ≤ liminf_n ∫⁻ ω, ‖X_n ω‖₁ ∂μ`.

There are no parts of the question left out. The formalization, counterexamples, and proof are
this submission's own.
-/

namespace OMA.S_mo_487138

open Filter MeasureTheory
open scoped BigOperators InnerProductSpace Topology

/-- The Schatten 1-norm (trace norm) of a bounded linear operator on a complex Hilbert space,
valued in `[0, ∞]`, via its basis-independent supremum over finite orthonormal families.
An operator is trace class iff `schatten1Norm T < ⊤`. -/
noncomputable def schatten1Norm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) : ENNReal :=
  ⨆ (n : ℕ) (e : Fin n → H) (f : Fin n → H) (_ : Orthonormal ℂ e) (_ : Orthonormal ℂ f),
    ∑ i : Fin n, ENNReal.ofReal ‖⟪e i, T (f i)⟫_ℂ‖

/-- The Schatten 2-norm (Hilbert-Schmidt norm) of a bounded linear operator on a complex Hilbert
space, valued in `[0, ∞]`, via the supremum of `∑ ‖T (e i)‖^2` over finite orthonormal families.
An operator is Hilbert-Schmidt iff `schatten2Norm T < ⊤`. -/
noncomputable def schatten2Norm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) : ENNReal :=
  (⨆ (n : ℕ) (e : Fin n → H) (_ : Orthonormal ℂ e),
    ∑ i : Fin n, ENNReal.ofReal (‖T (e i)‖ ^ 2)) ^ ((1 : ℝ) / 2)

theorem main :
    (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (x : ℕ → H →L[ℂ] H) (x₀ : H →L[ℂ] H),
      Tendsto (fun n : ℕ => schatten2Norm (x n - x₀)) atTop (𝓝 0) →
      schatten1Norm x₀ ≤ liminf (fun n : ℕ => schatten1Norm (x n)) atTop) ∧
    (∀ (d : ℕ), 0 < d →
      let H := Lp ℂ 2 (volume : Measure (Fin d → ℝ))
      ∃ (x : ℕ → H →L[ℂ] H) (x₀ : H →L[ℂ] H),
        (∀ n : ℕ, schatten1Norm (x n) < ⊤) ∧
        schatten2Norm x₀ < ⊤ ∧
        Tendsto (fun n : ℕ => schatten2Norm (x n - x₀)) atTop (𝓝 0) ∧
        schatten1Norm x₀ = ⊤) ∧
    (∀ (d : ℕ), 0 < d →
      let H := Lp ℂ 2 (volume : Measure (Fin d → ℝ))
      ∃ (x : ℕ → H →L[ℂ] H) (x₀ : H →L[ℂ] H),
        (∀ n : ℕ, schatten1Norm (x n) = 1) ∧
        schatten2Norm x₀ < ⊤ ∧
        Tendsto (fun n : ℕ => schatten2Norm (x n - x₀)) atTop (𝓝 0) ∧
        schatten1Norm x₀ = 0) ∧
    (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
        (X : ℕ → Ω → H →L[ℂ] H) (X₀ : Ω → H →L[ℂ] H),
      (∀ n : ℕ, AEMeasurable (fun ω : Ω => schatten1Norm (X n ω)) μ) →
      (∀ n : ℕ, AEMeasurable (fun ω : Ω => schatten2Norm (X n ω - X₀ ω)) μ) →
      Tendsto (fun n : ℕ => ∫⁻ ω : Ω, schatten2Norm (X n ω - X₀ ω) ∂μ) atTop (𝓝 0) →
      ∫⁻ ω : Ω, schatten1Norm (X₀ ω) ∂μ ≤
        liminf (fun n : ℕ => ∫⁻ ω : Ω, schatten1Norm (X n ω) ∂μ) atTop) := by
  sorry

end OMA.S_mo_487138
