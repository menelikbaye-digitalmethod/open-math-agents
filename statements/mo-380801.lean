import Mathlib

/-!
# MathOverflow 380801: The Cauchy Transform, and the convergence of the Fourier-Stieltjes
transforms of a sequence of measures

Source: https://mathoverflow.net/questions/380801
Credit: @YevhenDiachenko0

For `ω > 0` the order-`ω` Cauchy transform of a complex Borel measure `μ` on `ℝ/ℤ` is
`C_ω{μ}(z) = ∫_0^1 dμ(t) / (1 - e^{-2πit} z)^ω`, and `μ̂(n) = ∫_0^1 e^{-2πint} dμ(t)`.
Given measures `μ_m` such that (I) `f_m = C_ω{μ_m}` converge uniformly on compact subsets of the
open unit disc to some `f`, and (II) `sup_n |c(n) - μ̂_m(n)| → 0` for some `c : ℤ → ℂ`, the post asks
three yes/no questions: (1) is there a measure `μ` with `c = μ̂` and `f = C_ω{μ}`; (2) does it make
a difference if the `f_m` also converge compactly outside the closed unit disc; (3) if every
`dμ_m = φ_m dt` with `φ_m ∈ L^p` for one `p ∈ (1, ∞)`, is `c = μ̂` for some `dμ = φ dt`, `φ ∈ L^p`.

`main` is the single statement that all three would imply: with ALL the hypotheses of the three
variants (densities `φ_m ∈ L^p`, (I), compact convergence outside the closed disc, (II)), the
sequence `c` is at least the Fourier-Stieltjes transform of SOME complex measure.  A refutation of
`main` therefore answers (1) no, (2) no difference, (3) no.

Conventions: `dμ_m = φ_m dt` on `[0,1]` (interval integrals); the power is the principal complex
power; outside the disc `C_ω` is given by the same integral formula; a complex Borel measure on
`ℝ/ℤ` is represented as `h dν` with `ν` a finite positive Borel measure on `ℝ` and `h` a
`ν`-integrable complex density (every complex measure is `h d|μ|`, and only integrals of
1-periodic functions against it are used).
-/

open MeasureTheory Filter Topology

namespace OMA.S_mo_380801

/-- The character `t ↦ e^{-2π i n t}`. -/
noncomputable def char (n : ℤ) (t : ℝ) : ℂ := Complex.exp (-(2 * Real.pi * n * t) * Complex.I)

/-- The order-`ω` Cauchy transform of the measure `φ(t) dt` on `[0,1]`. -/
noncomputable def cauchyT (ω : ℝ) (φ : ℝ → ℂ) (z : ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..1, φ t / (1 - char 1 t * z) ^ (ω : ℂ)

/-- The `n`-th Fourier coefficient of the measure `φ(t) dt` on `[0,1]`. -/
noncomputable def coeff (φ : ℝ → ℂ) (n : ℤ) : ℂ := ∫ t in (0 : ℝ)..1, char n t * φ t

theorem main : ∀ (ω p : ℝ) (φ : ℕ → ℝ → ℂ) (c : ℤ → ℂ) (f g : ℂ → ℂ),
    0 < ω → 1 < p →
    (∀ m, MemLp (φ m) (ENNReal.ofReal p) (volume.restrict (Set.Ioc (0 : ℝ) 1))) →
    (∀ K : Set ℂ, IsCompact K → K ⊆ Metric.ball 0 1 →
      TendstoUniformlyOn (fun m z => cauchyT ω (φ m) z) f atTop K) →
    (∀ K : Set ℂ, IsCompact K → K ⊆ {z : ℂ | 1 < ‖z‖} →
      TendstoUniformlyOn (fun m z => cauchyT ω (φ m) z) g atTop K) →
    (∀ ε > 0, ∃ M : ℕ, ∀ m ≥ M, ∀ n : ℤ, ‖c n - coeff (φ m) n‖ ≤ ε) →
    ∃ (ν : Measure ℝ) (h : ℝ → ℂ), IsFiniteMeasure ν ∧ Integrable h ν ∧
      ∀ n : ℤ, c n = ∫ t, char n t * h t ∂ν := by
  sorry

end OMA.S_mo_380801
