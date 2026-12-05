import Mathlib

/-!
# Summary of sufficient conditions for convergence of Fourier series

Source: https://mathoverflow.net/questions/410709

The question asks for a summary of sufficient conditions for convergence of Fourier series
on the circle `𝕋 = ℝ/ℤ` across the hierarchy of convergence modes: `L²` convergence,
pointwise convergence, uniform convergence, and absolute (hence uniform) convergence.

We formalize 1-periodic complex-valued functions `f : ℝ → ℂ` with Fourier coefficients
`f̂(n) = ∫₀¹ e^{-2π i n t} f(t) dt` and symmetric partial sums
`S_N f(x) = ∑_{n = -N}^{N} f̂(n) e^{2π i n x}`, and establish the classical hierarchy:

1. **Dirichlet kernel representation**: for every 1-periodic `L¹` function `f`,
   `S_N f(x) - f(x) = ∫_{-1/2}^{1/2} (f(x + t) - f(x)) D_N(t) dt`, where
   `D_N(t) = sin((2N + 1)π t) / sin(π t)` (with `D_N(t) = 2N + 1` at `sin(π t) = 0`).
2. **Riemann–Lebesgue lemma**: `f̂(n) → 0` as `|n| → ∞` for every `L¹` function `f`.
3. **Dini's pointwise convergence criterion**: if `t ↦ (f(x + t) - f(x)) / t` is integrable
   on `[-1/2, 1/2]`, then `S_N f(x) → f(x)`.
4. **Dini–Lipschitz uniform convergence theorem**: if `f` is continuous and 1-periodic with
   modulus of continuity `ω_f` satisfying `ω_f(1 / (N + 1)) log (N + 1) → 0`, then
   `S_N f → f` uniformly on `ℝ`.
5. **Hölder uniform convergence**: every 1-periodic `α`-Hölder function (`α > 0`) has
   `S_N f → f` uniformly on `ℝ`.
6. **Sobolev / `C¹` (`f' ∈ L²`) absolute and uniform convergence**: if `f` is 1-periodic,
   continuous on `[0, 1]`, and differentiable on `(0, 1)` with `f' ∈ L²(0, 1)`, then
   `f̂(n) = f̂'(n) / (2π i n)` (`n ≠ 0`), `∑_{n ∈ ℤ} ‖f̂(n)‖ ≤ ‖f̂(0)‖ + (2√3)⁻¹ ‖f'‖_{L²}`,
   and `S_N f → f` uniformly on `ℝ`.
7. **Bernstein's theorem**: if `f` is 1-periodic and `α`-Hölder with `α > 1/2`, then
   `∑_{n ∈ ℤ} ‖f̂(n)‖ ≤ ‖f̂(0)‖ + C · 2^{-2α} / (1 - 2^{1/2 - α})` and `S_N f → f` uniformly.
8. **Zygmund's theorem**: if `f` is 1-periodic, of bounded variation on `[0, 1]` with total
   variation `V`, and `α`-Hölder for any `α > 0`, then
   `∑_{n ∈ ℤ} ‖f̂(n)‖ ≤ ‖f̂(0)‖ + √(C V) · 2^{-(1 + α)} / (1 - 2^{-α/2})` and `S_N f → f` uniformly.
9. **`L²` Parseval identity and `L²` convergence**: for every 1-periodic `f ∈ L²(0, 1)`,
   `∑_{n ∈ ℤ} ‖f̂(n)‖² = ∫₀¹ ‖f(t)‖² dt` and `∫₀¹ ‖S_N f(t) - f(t)‖² dt → 0`.
10. **Bounded-variation Fourier coefficient decay**: if `f` is 1-periodic and of bounded
    variation on `[0, 1]`, then `‖f̂(n)‖ ≤ V / (2π |n|)` for every `n ≠ 0`.
-/

namespace OMA.S_mo_410709

open MeasureTheory Set Filter Topology
open scoped BigOperators Real

/-- The `n`-th Fourier coefficient of a `1`-periodic function `f : ℝ → ℂ`:
`f̂(n) = ∫₀¹ e^{-2π i n t} f(t) dt`. -/
noncomputable def fourierCoeff1 (f : ℝ → ℂ) (n : ℤ) : ℂ :=
  ∫ t in (0 : ℝ)..1, Complex.exp (-2 * Real.pi * Complex.I * n * t) * f t

/-- The `N`-th symmetric Fourier partial sum of `f`:
`S_N f(x) = ∑_{n = -N}^{N} f̂(n) e^{2π i n x}`. -/
noncomputable def fourierPartialSum (f : ℝ → ℂ) (N : ℕ) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
    fourierCoeff1 f n * Complex.exp (2 * Real.pi * Complex.I * n * x)

/-- The `N`-th Dirichlet kernel on `ℝ/ℤ`:
`D_N(t) = sin((2N + 1)π t) / sin(π t)` when `sin(π t) ≠ 0`, and `2N + 1` otherwise. -/
noncomputable def dirichletKernel (N : ℕ) (t : ℝ) : ℝ :=
  if Real.sin (Real.pi * t) = 0 then (2 * N + 1 : ℝ)
  else Real.sin ((2 * N + 1 : ℝ) * Real.pi * t) / Real.sin (Real.pi * t)

/-- The global modulus of continuity `ω_f(δ) = sup {‖f(x + h) - f(x)‖ : x ∈ ℝ, |h| ≤ δ}`. -/
noncomputable def modulusOfContinuity (f : ℝ → ℂ) (δ : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ x h : ℝ, |h| ≤ δ ∧ r = ‖f (x + h) - f x‖}

theorem main :
    (∀ f : ℝ → ℂ, Function.Periodic f 1 → IntervalIntegrable f volume 0 1 →
      ∀ (N : ℕ) (x : ℝ),
        fourierPartialSum f N x - f x =
          ∫ t in (-1 / 2 : ℝ)..(1 / 2), (f (x + t) - f x) * (dirichletKernel N t : ℂ)) ∧
    (∀ f : ℝ → ℂ, IntervalIntegrable f volume 0 1 →
      Tendsto (fourierCoeff1 f) (cocompact ℤ) (𝓝 0)) ∧
    (∀ f : ℝ → ℂ, Function.Periodic f 1 → IntervalIntegrable f volume 0 1 →
      ∀ x : ℝ,
        IntervalIntegrable (fun t : ℝ => (f (x + t) - f x) / (t : ℂ)) volume (-1 / 2) (1 / 2) →
        Tendsto (fun N : ℕ => fourierPartialSum f N x) atTop (𝓝 (f x))) ∧
    (∀ f : ℝ → ℂ, Function.Periodic f 1 → Continuous f →
      Tendsto (fun N : ℕ => modulusOfContinuity f (1 / (N + 1 : ℝ)) * Real.log (N + 1 : ℝ))
        atTop (𝓝 0) →
      TendstoUniformly (fourierPartialSum f) f atTop) ∧
    (∀ f : ℝ → ℂ, Function.Periodic f 1 →
      ∀ α C : ℝ, 0 < α → 0 ≤ C →
      (∀ x y : ℝ, ‖f x - f y‖ ≤ C * |x - y| ^ α) →
      TendstoUniformly (fourierPartialSum f) f atTop) ∧
    (∀ f f' : ℝ → ℂ, Function.Periodic f 1 →
      ContinuousOn f (Icc 0 1) →
      (∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt f (f' x) x) →
      MemLp f' 2 (volume.restrict (Ioc 0 1)) →
      (∀ n : ℤ, n ≠ 0 → fourierCoeff1 f n = fourierCoeff1 f' n / (2 * Real.pi * Complex.I * n)) ∧
      Summable (fun n : ℤ => ‖fourierCoeff1 f n‖) ∧
      (∑' n : ℤ, ‖fourierCoeff1 f n‖) ≤
        ‖fourierCoeff1 f 0‖ + (1 / (2 * Real.sqrt 3)) * Real.sqrt (∫ t in (0 : ℝ)..1, ‖f' t‖ ^ 2) ∧
      TendstoUniformly (fourierPartialSum f) f atTop) ∧
    (∀ f : ℝ → ℂ, Function.Periodic f 1 →
      ∀ α C : ℝ, (1 / 2 : ℝ) < α → 0 ≤ C →
      (∀ x y : ℝ, ‖f x - f y‖ ≤ C * |x - y| ^ α) →
      Summable (fun n : ℤ => ‖fourierCoeff1 f n‖) ∧
      (∑' n : ℤ, ‖fourierCoeff1 f n‖) ≤
        ‖fourierCoeff1 f 0‖ + C * (2 : ℝ) ^ (-2 * α) / (1 - (2 : ℝ) ^ (1 / 2 - α)) ∧
      TendstoUniformly (fourierPartialSum f) f atTop) ∧
    (∀ f : ℝ → ℂ, Function.Periodic f 1 →
      BoundedVariationOn f (Icc 0 1) →
      ∀ α C : ℝ, 0 < α → 0 ≤ C →
      (∀ x y : ℝ, ‖f x - f y‖ ≤ C * |x - y| ^ α) →
      Summable (fun n : ℤ => ‖fourierCoeff1 f n‖) ∧
      (∑' n : ℤ, ‖fourierCoeff1 f n‖) ≤
        ‖fourierCoeff1 f 0‖ +
          Real.sqrt (C * (eVariationOn f (Icc 0 1)).toReal) *
            (2 : ℝ) ^ (-(1 + α)) / (1 - (2 : ℝ) ^ (-α / 2)) ∧
      TendstoUniformly (fourierPartialSum f) f atTop) ∧
    (∀ f : ℝ → ℂ, Function.Periodic f 1 → MemLp f 2 (volume.restrict (Ioc 0 1)) →
      HasSum (fun n : ℤ => ‖fourierCoeff1 f n‖ ^ 2) (∫ t in (0 : ℝ)..1, ‖f t‖ ^ 2) ∧
      Tendsto (fun N : ℕ => ∫ t in (0 : ℝ)..1, ‖fourierPartialSum f N t - f t‖ ^ 2)
        atTop (𝓝 0)) ∧
    (∀ f : ℝ → ℂ, Function.Periodic f 1 → BoundedVariationOn f (Icc 0 1) →
      ∀ n : ℤ, n ≠ 0 →
        ‖fourierCoeff1 f n‖ ≤ (eVariationOn f (Icc 0 1)).toReal / (2 * Real.pi * |(n : ℝ)|)) := by
  sorry

end OMA.S_mo_410709
