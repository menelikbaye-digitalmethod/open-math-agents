import Mathlib

/-!
# Lower bound estimation by moment generating function

Source: https://mathoverflow.net/questions/489985
Credit: @CydeWeys

Question (Ruibo, MathOverflow 489985, 2025; CC BY-SA 4.0):
Suppose `Z_n` is a sequence of random variables (`Z_n ≥ 0`) with `Z_n → 0` almost surely whose
moment generating functions `M_n(λ) = E[exp(λ * Z_n)]` satisfy
  `log(M_n(λ)) = ∫_0^{1/n} ds ∫_0^∞ exp(-x^2 / (2 * s)) * (exp(λ * f(x)) - 1) / (π * √(s * (1 - s))) dx`,
where `f` is continuous with `f(0) = 0`. Can one find such a function `f` making
`n * P(Z_n > M) → +∞` for some `M > 0`?

Answer stated: No. No such continuous function `f`, sequence `Z_n ≥ 0`, and `M > 0` exist.
Because `Z_n ≥ 0`, the MGF bound for `λ ≤ 0` forces `f(x) ≥ 0` for all `x > 0`, which bounds the
exponent below by `-γ_n` where `γ_n = ∫_0^{1/n} ds ∫_0^∞ exp(-x^2 / (2 * s)) / (π * √(s * (1 - s))) dx < 1 / n`
for `n ≥ 2`. Sending `λ → -∞` then yields `P(Z_n > M) ≤ 1 - exp(-γ_n) ≤ γ_n < 1 / n`, so
`n * P(Z_n > M) ≤ 1` for all `n ≥ 2`.

Left out: the open-ended request for general lower-bound tail estimation methods.

Translation choices:
- `M_n(λ)` is `∫ ω, Real.exp (λ * Z n ω) ∂P`, with explicit integrability hypotheses for `λ ≤ 0`
  and `n ≥ 2` so neither the MGF nor the double integral defaults to `0` via `integral_undef`.
-/

namespace OMA.S_mo_489985

open MeasureTheory Filter
open scoped Topology

/-- No continuous `f` with `f 0 = 0`, nonnegative `Z_n → 0` a.s., and `M > 0` can satisfy the
given log-MGF formula while having `n * P(Z_n > M) → +∞`. -/
theorem main :
    ¬ ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (Z : ℕ → Ω → ℝ) (f : ℝ → ℝ) (M : ℝ),
      Continuous f ∧
      f 0 = 0 ∧
      0 < M ∧
      (∀ n, Measurable (Z n)) ∧
      (∀ n ω, 0 ≤ Z n ω) ∧
      (∀ᵐ ω ∂P, Tendsto (fun n => Z n ω) atTop (𝓝 0)) ∧
      (∀ n ≥ 2, ∀ lam ≤ (0 : ℝ),
        Integrable (fun ω => Real.exp (lam * Z n ω)) P ∧
        (∀ s ∈ Set.Ioo (0 : ℝ) (1 / (n : ℝ)),
          IntegrableOn (fun x => Real.exp (-x ^ 2 / (2 * s)) * (Real.exp (lam * f x) - 1) /
            (Real.pi * Real.sqrt (s * (1 - s)))) (Set.Ioi 0)) ∧
        IntervalIntegrable (fun s => ∫ x in Set.Ioi 0,
          Real.exp (-x ^ 2 / (2 * s)) * (Real.exp (lam * f x) - 1) /
            (Real.pi * Real.sqrt (s * (1 - s)))) volume 0 (1 / (n : ℝ)) ∧
        Real.log (∫ ω, Real.exp (lam * Z n ω) ∂P) =
          ∫ s in (0 : ℝ)..(1 / (n : ℝ)), ∫ x in Set.Ioi 0,
            Real.exp (-x ^ 2 / (2 * s)) * (Real.exp (lam * f x) - 1) /
              (Real.pi * Real.sqrt (s * (1 - s)))) ∧
      Tendsto (fun n : ℕ => (n : ℝ) * P.real {ω | M < Z n ω}) atTop atTop := by
  sorry

end OMA.S_mo_489985
