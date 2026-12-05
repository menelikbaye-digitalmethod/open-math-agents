import Mathlib

/-!
# Maximal correlation Gaussian design from a noisy observation

Source: https://mathoverflow.net/questions/381493
Problem by Jing Zhou (MathOverflow; CC BY-SA 4.0).

Given a centered Gaussian random variable `Y ~ N(0, vy)` and a noisy measurement `Z = Y + V`
with independent additive white Gaussian noise `V ~ N(0, vv)` (`vy, vv > 0`), we design a
random variable `X_opt = √(vx / (vy + vv)) * Z` depending on `Z` and the variances `vx, vy, vv`.
Then `X_opt ~ N(0, vx)`, its covariance with `Y` is `√(vx / (vy + vv)) * vy`, its correlation
with `Y` is `√(vy / (vy + vv))`, and every measurable square-integrable function `g(Z)` with
positive variance satisfies `|Corr(g(Z), Y)| ≤ Corr(X_opt, Y)`.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace OMA.S_mo_381493

/-- Scaling factor mapping `Z = Y + V` to variance `vx`. -/
noncomputable def optimalScale (vx vy vv : ℝ) : ℝ :=
  Real.sqrt (vx / (vy + vv))

/-- Optimal measurable design `g_opt(z) = √(vx / (vy + vv)) * z`. -/
noncomputable def optimalDesign (vx vy vv : ℝ) (z : ℝ) : ℝ :=
  optimalScale vx vy vv * z

/-- Pearson correlation coefficient of two real-valued random variables. -/
noncomputable def corr {Ω : Type*} [MeasurableSpace Ω]
    (X Y : Ω → ℝ) (P : Measure Ω) : ℝ :=
  cov[X, Y; P] / (Real.sqrt Var[X; P] * Real.sqrt Var[Y; P])

/-- For `Y ~ N(0, vy)` and independent `V ~ N(0, vv)` with `Z = Y + V`, the linear design
`X_opt = √(vx / (vy + vv)) * Z` has distribution `N(0, vx)`, explicit covariance and
correlation with `Y`, and maximizes `|Corr(g(Z), Y)|` among all measurable `L^2` functions
`g(Z)` with positive variance. -/
theorem main :
    ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (Y V : Ω → ℝ) (vy vv vx : ℝ≥0),
      0 < vy → 0 < vv → 0 < vx →
      HasLaw Y (gaussianReal 0 vy) P →
      HasLaw V (gaussianReal 0 vv) P →
      IndepFun Y V P →
      let Z : Ω → ℝ := fun ω => Y ω + V ω
      let X_opt : Ω → ℝ := fun ω => optimalDesign vx vy vv (Z ω)
      HasLaw X_opt (gaussianReal 0 vx) P ∧
      cov[X_opt, Y; P] = optimalScale vx vy vv * (vy : ℝ) ∧
      corr X_opt Y P = Real.sqrt ((vy : ℝ) / ((vy : ℝ) + (vv : ℝ))) ∧
      ∀ (g : ℝ → ℝ), Measurable g → MemLp (fun ω => g (Z ω)) 2 P →
        0 < Var[fun ω => g (Z ω); P] →
        |corr (fun ω => g (Z ω)) Y P| ≤ corr X_opt Y P := by
  sorry

end OMA.S_mo_381493
