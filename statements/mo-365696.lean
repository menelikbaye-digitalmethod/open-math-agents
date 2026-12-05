import Mathlib

/-!
Source: https://mathoverflow.net/questions/365696

The question asks whether the Riesz–Thorin interpolation inequality survives for operators that
are only real-linear, i.e. for real `L^p` spaces. We state it for real `ℓ^p` spaces on finite index
sets (counting measure), with Mathlib's `PiLp` norms, all exponents in `[1, ∞]`, `0 < θ < 1`, and
the interpolated exponents given by `1/p = (1-θ)/p₀ + θ/p₁` and `1/q = (1-θ)/q₀ + θ/q₁` in `ℝ≥0∞`.
Operator norms are expressed through arbitrary admissible bounds `C₀`, `C₁`.
-/

open scoped ENNReal

namespace OMA.S_mo_365696

/-- The `ℓ^p` norm of a real vector indexed by `Fin n` (Mathlib's `PiLp` norm). -/
noncomputable def lpNorm {n : ℕ} (p : ℝ≥0∞) (x : Fin n → ℝ) : ℝ :=
  ‖(WithLp.toLp p x : PiLp p (fun _ : Fin n => ℝ))‖

theorem main :
    ∀ (n m : ℕ) (T : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ)) (p₀ q₀ p₁ q₁ p q : ℝ≥0∞) (θ : ℝ),
      1 ≤ p₀ → 1 ≤ q₀ → 1 ≤ p₁ → 1 ≤ q₁ → 0 < θ → θ < 1 →
      p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹ →
      q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹ →
      ∀ C₀ C₁ : ℝ, 0 ≤ C₀ → 0 ≤ C₁ →
        (∀ x, lpNorm q₀ (T x) ≤ C₀ * lpNorm p₀ x) →
        (∀ x, lpNorm q₁ (T x) ≤ C₁ * lpNorm p₁ x) →
        ∀ x, lpNorm q (T x) ≤ C₀ ^ (1 - θ) * C₁ ^ θ * lpNorm p x := by sorry

end OMA.S_mo_365696
