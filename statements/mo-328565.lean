import Mathlib

/-! # How we can do the derivative for this equation w.r.t. to time t>0
https://mathoverflow.net/questions/328565

Fields are real and written with time first. The second kinetic term repeats φ_t as in the question. The factor 1/2 is moved inside the integral. -/
namespace OMA.S_mo_328565
abbrev Field := ℝ → ℝ → ℝ
noncomputable def Dt (f : Field) (t x : ℝ) := deriv (fun s => f s x) t
noncomputable def Dx (f : Field) (t x : ℝ) := deriv (f t) x
noncomputable def density (ρ₁ ρ₂ b k k₀ l θ₁ θ₂ : ℝ) (φ ψ ω : Field) (t x : ℝ) : ℝ :=
  (ρ₁ * Dt φ t x ^ 2 + ρ₂ * Dt φ t x ^ 2 + ρ₁ * Dt ω t x ^ 2 + b * Dx ψ t x ^ 2 + k * (Dx φ t x + ψ t x + l * ω t x)^2 + k₀ * (Dx ω t x - l * φ t x)^2 + θ₁^2 + θ₂^2) / 2
noncomputable def rate (ρ₁ ρ₂ b k k₀ l : ℝ) (φ ψ ω : Field) (t x : ℝ) : ℝ :=
  ρ₁ * Dt φ t x * Dt (Dt φ) t x + ρ₂ * Dt φ t x * Dt (Dt φ) t x + ρ₁ * Dt ω t x * Dt (Dt ω) t x + b * Dx ψ t x * Dt (Dx ψ) t x + k * (Dx φ t x + ψ t x + l * ω t x) * (Dt (Dx φ) t x + Dt ψ t x + l * Dt ω t x) + k₀ * (Dx ω t x - l * φ t x) * (Dt (Dx ω) t x - l * Dt φ t x)
def Regular (f : Field) : Prop := ∀ t x : ℝ, DifferentiableAt ℝ (f t) x ∧ DifferentiableAt ℝ (fun s => f s x) t ∧ DifferentiableAt ℝ (fun s => Dt f s x) t ∧ DifferentiableAt ℝ (fun s => Dx f s x) t

theorem main : ∀ (L R ρ₁ ρ₂ b k k₀ θ₁ θ₂ : ℝ) (φ ψ ω : Field),
  0 < L → 0 < R → 0 < ρ₁ → 0 < ρ₂ → 0 < b → 0 < k → 0 < k₀ → Regular φ → Regular ψ → Regular ω →
  (∀ s, Continuous (density ρ₁ ρ₂ b k k₀ (1/R) θ₁ θ₂ φ ψ ω s)) →
  Continuous (Function.uncurry (rate ρ₁ ρ₂ b k k₀ (1/R) φ ψ ω)) →
  ∀ t > 0, HasDerivAt (fun s => ∫ x in 0..L, density ρ₁ ρ₂ b k k₀ (1/R) θ₁ θ₂ φ ψ ω s x)
    (∫ x in 0..L, rate ρ₁ ρ₂ b k k₀ (1/R) φ ψ ω t x) t := by sorry
end OMA.S_mo_328565
