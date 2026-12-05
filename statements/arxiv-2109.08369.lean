import Mathlib

/-!
# Sharp L^p estimates of powers of the complex Riesz transform

Source: https://arxiv.org/abs/2109.08369 (v3, 2022), Andrea Carbonaro, Oliver Dragičević,
Vjekoslav Kovač, *Sharp L^p estimates of powers of the complex Riesz transform*.
Credit: @lightsmite

Setting (Section 1 of the paper): `R = R₂ + iR₁` on `ℝ² ≡ ℂ` is the Fourier multiplier with
symbol `ζ ↦ ζ / |ζ|` (`ζ ∈ ℂ \ {0}`), so `R^k` has symbol `(ζ / |ζ|)^k`; `‖R^k‖_p` is its norm
as an operator on `L^p(ℂ)`, `1 < p < ∞`, and `q = p / (p - 1)` is the conjugate exponent.

Conjecture 1.5 (quoted): "For all k ∈ ℕ and p ⩾ 2 we have
  ‖R^k‖_p = Γ(1/p) Γ(1/q + k/2) / (Γ(1/q) Γ(1/p + k/2))
where 1/p + 1/q = 1. When 1 < p < 2, the identity above should still hold, but with the roles
of p, q reversed." For `k = 2` this is the Iwaniec conjecture `‖R²‖_p = p* - 1`; the authors
prove the inequality `⩾` and the order of growth `k^(1 - 2/p*) (p* - 1)`, the identity is open.

Formalization notes.
* `ℂ` carries Mathlib's real inner product `⟪z, w⟫ = re z re w + im z im w`, i.e. it is `ℝ²`,
  and `𝓕`, `𝓕⁻` are Mathlib's Fourier transform and inverse Fourier transform
  (`𝓕 f (ζ) = ∫ e^{-2πi⟪x, ζ⟫} f x dx`), which are mutually inverse on Schwartz functions.
  `rieszPow k f = 𝓕⁻ ((ζ / |ζ|)^k · 𝓕 f)` is `R^k f`. At `ζ = 0` the symbol is `0` in Lean
  (a null set, irrelevant). The norm does not depend on the Fourier normalization: the symbol
  is homogeneous of degree `0`, and replacing it by its conjugate (another sign convention)
  does not change the `L^p` operator norm.
* `‖R^k‖_p` (`rieszPowNorm`) is the supremum of `‖R^k f‖_p / ‖f‖_p` over nonzero Schwartz
  functions `f : ℂ → ℂ`, computed in `ℝ≥0∞` with `eLpNorm` for Lebesgue measure (a constant
  rescaling of the measure would not change the ratio). Schwartz functions are dense in
  `L^p`, so this is the norm of the bounded extension of `R^k` to `L^p(ℂ)`, as in the paper.
* `k ∈ ℕ` is read as `k ≥ 1` (the paper's `ℕ`, e.g. Theorem 1.1 with `k^(1 - 2/p*)`); the
  formula also gives `1 = ‖R^0‖_p` at `k = 0`. Both cases of the conjecture are stated: the
  formula for `p ≥ 2`, and the formula with `p, q` swapped for `1 < p < 2`. The right side is
  a positive real number, so `ENNReal.ofReal` loses nothing (the statement includes that the
  norm is finite).
* Numerical sanity check of the formula: it equals `p* - 1` at `k = 2`, `1` at `p = 2`, the
  two cases agree under `p ↔ q`, and its growth in `k` matches `k^(1 - 2/p*) (p* - 1)`.
-/

namespace OMA.S_arxiv_2109_08369

open MeasureTheory FourierTransform

/-- The `k`-th power of the complex Riesz transform `R = R₂ + iR₁` on `ℂ ≡ ℝ²`: the Fourier
multiplier with symbol `(ζ / |ζ|)^k`. -/
noncomputable def rieszPow (k : ℕ) (f : ℂ → ℂ) : ℂ → ℂ :=
  𝓕⁻ (fun ζ : ℂ => (ζ / (‖ζ‖ : ℂ)) ^ k * 𝓕 f ζ)

/-- `‖R^k‖_p`: the `L^p(ℂ)` operator norm of `R^k`, as the supremum of `‖R^k f‖_p / ‖f‖_p` over
nonzero Schwartz functions `f`. -/
noncomputable def rieszPowNorm (k : ℕ) (p : ℝ) : ENNReal :=
  ⨆ (f : SchwartzMap ℂ ℂ) (_ : eLpNorm (⇑f) (ENNReal.ofReal p) volume ≠ 0),
    eLpNorm (rieszPow k ⇑f) (ENNReal.ofReal p) volume / eLpNorm (⇑f) (ENNReal.ofReal p) volume

/-- The conjectured value `Γ(1/a) Γ(1/b + k/2) / (Γ(1/b) Γ(1/a + k/2))`. -/
noncomputable def gammaRatio (k : ℕ) (a b : ℝ) : ℝ :=
  Real.Gamma (1 / a) * Real.Gamma (1 / b + k / 2) / (Real.Gamma (1 / b) * Real.Gamma (1 / a + k / 2))

/-- Conjecture 1.5 of Carbonaro, Dragičević and Kovač: for every `k ≥ 1`, with
`q = p / (p - 1)`, `‖R^k‖_p = Γ(1/p) Γ(1/q + k/2) / (Γ(1/q) Γ(1/p + k/2))` for `p ≥ 2`, and the
same with `p` and `q` swapped for `1 < p < 2`. -/
theorem main :
    ∀ k : ℕ, 1 ≤ k →
      (∀ p : ℝ, 2 ≤ p →
        rieszPowNorm k p = ENNReal.ofReal (gammaRatio k p (p / (p - 1)))) ∧
      (∀ p : ℝ, 1 < p → p < 2 →
        rieszPowNorm k p = ENNReal.ofReal (gammaRatio k (p / (p - 1)) p)) := by
  sorry

end OMA.S_arxiv_2109_08369
