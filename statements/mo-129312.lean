import Mathlib

open Matrix

namespace OMA.S_mo_129312

/-- The system matrix `Ω + λ I`, where the `N × N` matrix `Ω` is given by its entries `Ω i j`. -/
noncomputable def sysMat {N : ℕ} (lam : ℝ) (Ω : Fin N → Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of Ω + lam • (1 : Matrix (Fin N) (Fin N) ℝ)

/-- The right-hand side of the dynamics `ṙ = w - (Ω + λ I) r`. -/
noncomputable def flow {N : ℕ} (lam : ℝ) (w : Fin N → ℝ) (Ω : Fin N → Fin N → ℝ)
    (r : Fin N → ℝ) : Fin N → ℝ :=
  w - sysMat lam Ω *ᵥ r

/-- The candidate fixed point `r = (Ω + λ I)⁻¹ w` of the dynamics. -/
noncomputable def fixedPt {N : ℕ} (lam : ℝ) (w : Fin N → ℝ) (Ω : Fin N → Fin N → ℝ) :
    Fin N → ℝ :=
  (sysMat lam Ω)⁻¹ *ᵥ w

/-- The objective `q(Ω) = rᵀ r - wᵀ r`, where `r` is the fixed point of the dynamics. -/
noncomputable def q {N : ℕ} (lam : ℝ) (w : Fin N → ℝ) (Ω : Fin N → Fin N → ℝ) : ℝ :=
  fixedPt lam w Ω ⬝ᵥ fixedPt lam w Ω - w ⬝ᵥ fixedPt lam w Ω

/-- The answer: the gradient `∇q(Ω) = -(Ω + λ I)⁻ᵀ (2 r - w) rᵀ`, entry `(i, j)`. -/
noncomputable def gradQ {N : ℕ} (lam : ℝ) (w : Fin N → ℝ) (Ω : Fin N → Fin N → ℝ) :
    Fin N → Fin N → ℝ :=
  fun i j => -(((sysMat lam Ω)⁻¹)ᵀ *ᵥ ((2 : ℝ) • fixedPt lam w Ω - w)) i * fixedPt lam w Ω j

/-- MathOverflow 129312. For `q(Ω) = rᵀ r - wᵀ r`, where `r` is the fixed point of
`ṙ = w - (Ω + λ I) r`, the gradient of `q` with respect to `Ω` (at any `Ω` with `Ω + λ I`
invertible) is `-(Ω + λ I)⁻ᵀ (2 r - w) rᵀ`: the vector `r = (Ω + λ I)⁻¹ w` is the fixed point,
`q` is (Fréchet) differentiable at `Ω`, and its derivative in every direction `H` is the
Frobenius pairing `∑ i j, (∇q)ᵢⱼ Hᵢⱼ`. -/
theorem main :
    ∀ {N : ℕ} (lam : ℝ) (w : Fin N → ℝ) (Ω : Fin N → Fin N → ℝ),
    (sysMat lam Ω).det ≠ 0 →
    flow lam w Ω (fixedPt lam w Ω) = 0 ∧
    DifferentiableAt ℝ (q lam w) Ω ∧
    ∀ H : Fin N → Fin N → ℝ,
      fderiv ℝ (q lam w) Ω H = ∑ i, ∑ j, gradQ lam w Ω i j * H i j := by
  sorry

end OMA.S_mo_129312
