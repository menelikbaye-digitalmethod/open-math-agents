import Mathlib

/-!
# MathOverflow 293820: Can the STFT decrease arbitrarily quickly near the origin?

Source: https://mathoverflow.net/questions/293820
Credit: @YevhenDiachenko0

For `f, g ∈ L²(ℝ^d)` the short time Fourier transform is
`V_g f (x, ω) = ∫ f(t) conj(g(t - x)) exp(-2πi t·ω) dt`. The question: given `f ≠ 0` in
`L²(ℝ^d)`, `K ∈ ℕ` and a radius `R`, is there `g ∈ L²(ℝ^d)` with
`|V_g f| < |⟨f, g⟩| / K` outside the ball of radius `R` around the origin (of the
time-frequency space `ℝ^{2d}`)?

Conventions. `ℝ^d` is `EuclideanSpace ℝ (Fin d)` with Lebesgue measure, `f` and `g` are
functions with `MemLp · 2`, `f ≠ 0` means not almost everywhere zero, `K ≥ 1` and `R > 0`
(for `K = 0` or `R ≤ 0` the requirement is contradictory), `⟨f, g⟩ = ∫ f conj(g)`, and
`(x, ω)` is outside the ball when `‖x‖² + ‖ω‖² > R²` (Euclidean norm on `ℝ^{2d}`; points on
the sphere itself are not constrained).
-/

namespace OMA.S_mo_293820

open MeasureTheory

/-- The short time Fourier transform `V_g f (x, ω)`. -/
noncomputable def stft {d : ℕ} (f g : EuclideanSpace ℝ (Fin d) → ℂ)
    (x ω : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∫ t, f t * (starRingEnd ℂ) (g (t - x)) *
    Complex.exp (((-(2 * Real.pi * inner ℝ t ω) : ℝ) : ℂ) * Complex.I)

theorem main : ∀ (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℂ), MemLp f 2 volume →
    ¬ (f =ᵐ[volume] 0) → ∀ K : ℕ, 0 < K → ∀ R : ℝ, 0 < R →
    ∃ g : EuclideanSpace ℝ (Fin d) → ℂ, MemLp g 2 volume ∧
      ∀ x ω : EuclideanSpace ℝ (Fin d), R ^ 2 < ‖x‖ ^ 2 + ‖ω‖ ^ 2 →
        ‖stft f g x ω‖ < ‖∫ t, f t * (starRingEnd ℂ) (g t)‖ / K := by
  sorry

end OMA.S_mo_293820
