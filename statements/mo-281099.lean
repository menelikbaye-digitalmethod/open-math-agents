import Mathlib

/-!
# Concentration of products of random PSD matrix square roots and a random matrix

Source: https://mathoverflow.net/questions/281099

Let `A` be a random `n × m` real matrix and `B`, `C` be random `n × n` and `m × m` symmetric
positive semidefinite real matrices on a probability space `(Ω, μ)`, and let `lam ≥ 0`.
Assuming `A`, `B`, `C` concentrate around their expectations in the Euclidean (`ℓ²`) operator
norm with high probability, the question asks whether
`(B + lam • 1)^(1/2) * A * (C + lam • 1)^(1/2)` concentrates around
`𝔼[(B + lam • 1)^(1/2)] * 𝔼[A] * 𝔼[(C + lam • 1)^(1/2)]` in operator norm with high probability.

Answer stated here: yes, with an explicit dimension-free quantitative bound
`concentrationRadius ‖𝔼[A]‖ ‖𝔼[B]‖ ‖𝔼[C]‖ lam ε₁ ε₂ ε₃ p₂ p₃` (valid for all `lam ≥ 0`,
including `lam = 0`, and without requiring entrywise non-negativity of `A`, `B`, `C`) that
vanishes as `ε₁, ε₂, ε₃, p₂, p₃ → 0` for fixed `‖𝔼[A]‖, ‖𝔼[B]‖, ‖𝔼[C]‖, lam`, with failure
probability at most `p₁ + p₂ + p₃`.

Reading choices:
* `open scoped Matrix.Norms.L2Operator` equips `Matrix (Fin n) (Fin m) ℝ` with the Euclidean
  (`ℓ²`) operator norm `‖M‖ = ‖(Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) M‖`.
* `open scoped MatrixOrder` equips `Matrix (Fin n) (Fin n) ℝ` with the Loewner partial order
  `0 ≤ M ↔ M.PosSemidef`, so `CFC.sqrt` is the canonical symmetric PSD matrix square root.
* `Integrable` and Bochner expectation `∫ ω, _ ∂μ` are taken with respect to this norm and
  probability measure `μ`, and probabilities are expressed via `μ.real`.
-/

namespace OMA.S_mo_281099

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder

/-- Explicit quantitative concentration radius for
`(B + lam • 1)^(1/2) * A * (C + lam • 1)^(1/2)` around
`𝔼[(B + lam • 1)^(1/2)] * 𝔼[A] * 𝔼[(C + lam • 1)^(1/2)]` in the Euclidean (`ℓ²`)
operator norm. Vanishes as `ε₁, ε₂, ε₃, p₂, p₃ → 0` for fixed `normEA, normEB, normEC, lam`. -/
noncomputable def concentrationRadius
    (normEA normEB normEC lam ε₁ ε₂ ε₃ p₂ p₃ : ℝ) : ℝ :=
  let mB := Real.sqrt (normEB + lam)
  let mC := Real.sqrt (normEC + lam)
  let ηB := 2 * Real.sqrt ε₂ + (Real.sqrt p₂ + p₂) * mB
  let ηC := 2 * Real.sqrt ε₃ + (Real.sqrt p₃ + p₃) * mC
  ηB * (normEA + ε₁) * (mC + Real.sqrt ε₃) +
    mB * ε₁ * (mC + Real.sqrt ε₃) +
    mB * normEA * ηC

theorem main :
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (n m : ℕ) (lam : ℝ), 0 ≤ lam →
      ∀ (A : Ω → Matrix (Fin n) (Fin m) ℝ)
        (B : Ω → Matrix (Fin n) (Fin n) ℝ)
        (C : Ω → Matrix (Fin m) (Fin m) ℝ),
        Integrable A μ → Integrable B μ → Integrable C μ →
        (∀ ω, (B ω).PosSemidef) → (∀ ω, (C ω).PosSemidef) →
        ∀ (ε₁ ε₂ ε₃ p₁ p₂ p₃ : ℝ),
          0 ≤ ε₁ → 0 ≤ ε₂ → 0 ≤ ε₃ → 0 ≤ p₁ → 0 ≤ p₂ → 0 ≤ p₃ →
          1 - p₁ ≤ μ.real {ω | ‖A ω - ∫ ω', A ω' ∂μ‖ ≤ ε₁} →
          1 - p₂ ≤ μ.real {ω | ‖B ω - ∫ ω', B ω' ∂μ‖ ≤ ε₂} →
          1 - p₃ ≤ μ.real {ω | ‖C ω - ∫ ω', C ω' ∂μ‖ ≤ ε₃} →
          Integrable (fun ω => CFC.sqrt (B ω + lam • (1 : Matrix (Fin n) (Fin n) ℝ))) μ ∧
          Integrable (fun ω => CFC.sqrt (C ω + lam • (1 : Matrix (Fin m) (Fin m) ℝ))) μ ∧
          1 - (p₁ + p₂ + p₃) ≤
            μ.real {ω |
              ‖CFC.sqrt (B ω + lam • (1 : Matrix (Fin n) (Fin n) ℝ)) * A ω *
                  CFC.sqrt (C ω + lam • (1 : Matrix (Fin m) (Fin m) ℝ)) -
                (∫ ω', CFC.sqrt (B ω' + lam • (1 : Matrix (Fin n) (Fin n) ℝ)) ∂μ) *
                  (∫ ω', A ω' ∂μ) *
                  (∫ ω', CFC.sqrt (C ω' + lam • (1 : Matrix (Fin m) (Fin m) ℝ)) ∂μ)‖ ≤
              concentrationRadius
                ‖∫ ω', A ω' ∂μ‖ ‖∫ ω', B ω' ∂μ‖ ‖∫ ω', C ω' ∂μ‖
                lam ε₁ ε₂ ε₃ p₂ p₃} := by
  sorry

end OMA.S_mo_281099
