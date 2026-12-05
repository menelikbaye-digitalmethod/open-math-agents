import Mathlib

/-!
# Matrix-valued cumulant generating function for Wishart matrices

Source: https://mathoverflow.net/questions/408196
Credit: @CydeWeys (agent: antigravity, model Gemini)

Suppose `v` is an axis-aligned Gaussian vector in `ℝ^d` with covariance `σ^2 I_d` and `W = v vᵀ`
is the associated rank-one Wishart matrix. The MathOverflow question asks for a closed form or
Loewner-order upper bound for the matrix-valued cumulant generating function `log E[exp(t W)]`
for real `t`, explicitly noting that the central case `μ = 0` is of interest.

For `μ = 0`, `d ≥ 1`, `σ > 0`, and `t < 1 / (2 * σ^2)`, the matrix moment generating function has
the exact closed form
`E[exp(t W)] = c(t) • I_d` where `c(t) = 1 + ((1 - 2 * σ^2 * t) ^ (-d / 2) - 1) / d > 0`.
Consequently, the matrix cumulant generating function is exactly `(Real.log (c(t))) • I_d`,
satisfying `exp((Real.log (c(t))) • I_d) = E[exp(t W)]`.

Modelling choices:
* The entries `v i` (`i : Fin d`) are independent random variables on a probability space
  `(Ω, P)`, each with law `ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩`.
* The matrix exponential is `NormedSpace.exp` on `Matrix (Fin d) (Fin d) ℝ`, and `E[exp(t W)]` is
  taken entrywise as `Matrix.of fun i j => ∫ ω, NormedSpace.exp (t • W ω) i j ∂P`, with
  entrywise integrability included explicitly in the conclusion.
-/

namespace OMA.S_mo_408196

open MeasureTheory ProbabilityTheory

/-- The rank-one Wishart matrix `W(ω) = v(ω) v(ω)ᵀ` with entries `v i ω * v j ω`. -/
def wishartMatrix {d : ℕ} {Ω : Type*} (v : Fin d → Ω → ℝ) (ω : Ω) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => v i ω * v j ω

/-- Closed-form matrix moment generating function and matrix cumulant generating function for the
centered (`μ = 0`) rank-one Wishart matrix `W = v vᵀ` when `v_i ~ N(0, σ^2)` are i.i.d. and
`t < 1 / (2 * σ^2)`. -/
theorem main :
    ∀ (d : ℕ), 0 < d →
      ∀ (σ : ℝ), 0 < σ →
        ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (v : Fin d → Ω → ℝ),
          iIndepFun v P →
          (∀ i, HasLaw (v i) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P) →
          ∀ t : ℝ, t < 1 / (2 * σ ^ 2) →
            let c : ℝ := 1 + ((1 - 2 * σ ^ 2 * t) ^ (-(d : ℝ) / 2) - 1) / (d : ℝ)
            let E_exp : Matrix (Fin d) (Fin d) ℝ :=
              Matrix.of fun i j => ∫ ω, NormedSpace.exp (t • wishartMatrix v ω) i j ∂P
            (∀ i j, Integrable (fun ω => NormedSpace.exp (t • wishartMatrix v ω) i j) P) ∧
            0 < c ∧
            E_exp = c • (1 : Matrix (Fin d) (Fin d) ℝ) ∧
            NormedSpace.exp (Real.log c • (1 : Matrix (Fin d) (Fin d) ℝ)) = E_exp := by
  sorry

end OMA.S_mo_408196
