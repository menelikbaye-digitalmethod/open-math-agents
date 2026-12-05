import Mathlib

/-!
# Removable poles of symmetric Selberg-like integrals

Source: https://mathoverflow.net/questions/423992
Credit: Sudharsan Rajendiran

For a polynomial `p` in `N` variables, consider the Selberg-like integral
`S_N(α, β, γ) = ∫_{Δ_N} p(x) ∏ₙ xₙ^α (1 - xₙ)^β ∏_{m < n} (xₙ - xₘ)^{2γ} dx`
over the ordered simplex `Δ_N = {0 < x₁ < ⋯ < x_N < 1}`, defined wherever the integrand is
absolutely integrable. By Aomoto and Kanie-Tsuchiya, `S_N` times a product of sine factors
extends to an entire function of `(α, β, γ)`. The asker observes (examples: the Selberg integral
itself, `p = x² + y²`) and asks to prove that for every SYMMETRIC polynomial `p` this sharpens to
`S_N(α, β, γ) = J̃_N(α, β, γ) / ∏_{j=0}^{N-1} s(α + jγ) s(β + jγ) s((j+1)γ)`, `s(t) = sin(π t)`,
for some entire function `J̃_N` on `ℂ³`. We state this conjectured sharpening.

Conventions:
* Complex powers of the positive reals `xₙ`, `1 - xₙ`, `xₙ - xₘ` (for `m < n`) are `Complex.cpow`.
* `p` symmetric is `MvPolynomial.IsSymmetric`; the integral is the Lebesgue (Bochner) integral on
  `Fin N → ℝ` restricted to `Δ_N`.
* The identity is required at every `(α, β, γ)` where the integrand is integrable on `Δ_N`;
  entire means complex differentiable on all of `ℂ × ℂ × ℂ`.
-/

namespace OMA.S_mo_423992

open MeasureTheory

/-- The ordered simplex `0 < x₀ < x₁ < ⋯ < x_{N-1} < 1`. -/
def simplex (N : ℕ) : Set (Fin N → ℝ) :=
  {x | (∀ i, 0 < x i ∧ x i < 1) ∧ StrictMono x}

/-- The Selberg-like integrand with polynomial weight `p`. -/
noncomputable def integrand (N : ℕ) (p : MvPolynomial (Fin N) ℂ) (α β γ : ℂ)
    (x : Fin N → ℝ) : ℂ :=
  MvPolynomial.eval (fun i => (x i : ℂ)) p *
    (∏ n : Fin N, ((x n : ℂ) ^ α * (((1 - x n : ℝ) : ℂ)) ^ β)) *
    ∏ m : Fin N, ∏ n ∈ Finset.Ioi m, (((x n - x m : ℝ) : ℂ)) ^ (2 * γ)

/-- The Selberg-like integral `S_N(α, β, γ)`. -/
noncomputable def selbergLike (N : ℕ) (p : MvPolynomial (Fin N) ℂ) (α β γ : ℂ) : ℂ :=
  ∫ x in simplex N, integrand N p α β γ x

/-- `s(t) = sin(π t)`. -/
noncomputable def s (t : ℂ) : ℂ := Complex.sin (Real.pi * t)

/-- The product `∏_{j=0}^{N-1} s(α + jγ) s(β + jγ) s((j+1)γ)`. -/
noncomputable def sineProd (N : ℕ) (α β γ : ℂ) : ℂ :=
  ∏ j ∈ Finset.range N, s (α + j * γ) * s (β + j * γ) * s ((j + 1) * γ)

theorem main :
    ∀ (N : ℕ) (p : MvPolynomial (Fin N) ℂ), p.IsSymmetric →
      ∃ J : ℂ × ℂ × ℂ → ℂ, Differentiable ℂ J ∧
        ∀ α β γ : ℂ, IntegrableOn (integrand N p α β γ) (simplex N) →
          selbergLike N p α β γ * sineProd N α β γ = J (α, β, γ) := by
  sorry

end OMA.S_mo_423992
