import Mathlib

/-!
# MathOverflow 269402: Bound for expectation of function of 3 normal distributions

Let `X, Y, Z` be jointly standard normal random variables on a probability space `(Ω, P)` with
pairwise correlations `ρ_{XY} = cov[X, Y; P]`, `ρ_{YZ} = cov[Y, Z; P]`, and
`ρ_{XZ} = cov[X, Z; P]`, and let `f : ℝ → ℝ` be monotone, odd, differentiable, and bounded by `c`.
Decomposing `Z` into its linear regression on `(X, Y)` plus an independent Gaussian residual
yields an explicit upper bound on `|E[f(X) * f'(Y) * Z]|` in terms of the pairwise correlations,
showing in particular that `E[f(X) * f'(Y) * Z] → 0` uniformly as `ρ_{XY}, ρ_{YZ}, ρ_{XZ} → 0`.
-/

namespace OMA.S_mo_269402

open MeasureTheory ProbabilityTheory

theorem main :
    (∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (X Y Z : Ω → ℝ),
      HasGaussianLaw (fun ω => (X ω, Y ω, Z ω)) P →
      P[X] = 0 → P[Y] = 0 → P[Z] = 0 →
      Var[X; P] = 1 → Var[Y; P] = 1 → Var[Z; P] = 1 →
      |cov[X, Y; P]| < 1 →
      ∀ (f : ℝ → ℝ) (c : ℝ),
        Differentiable ℝ f → Monotone f → (∀ x, f (-x) = -f x) → (∀ x, |f x| ≤ c) →
        |P[fun ω => f (X ω) * deriv f (Y ω) * Z ω]| ≤
          ((4 * |cov[X, Z; P] - cov[X, Y; P] * cov[Y, Z; P]| +
            2 * |cov[Y, Z; P] - cov[X, Y; P] * cov[X, Z; P]|) /
            (1 - cov[X, Y; P] ^ 2)) * c ^ 2) ∧
    (∀ (f : ℝ → ℝ) (c : ℝ),
      Differentiable ℝ f → Monotone f → (∀ x, f (-x) = -f x) → (∀ x, |f x| ≤ c) →
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (X Y Z : Ω → ℝ),
          HasGaussianLaw (fun ω => (X ω, Y ω, Z ω)) P →
          P[X] = 0 → P[Y] = 0 → P[Z] = 0 →
          Var[X; P] = 1 → Var[Y; P] = 1 → Var[Z; P] = 1 →
          |cov[X, Y; P]| < δ → |cov[Y, Z; P]| < δ → |cov[X, Z; P]| < δ →
          |P[fun ω => f (X ω) * deriv f (Y ω) * Z ω]| < ε) := by sorry

end OMA.S_mo_269402
