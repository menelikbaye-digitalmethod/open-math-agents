import Mathlib
/-! # Laplace Transform in the context of Gelfand/Pontryagin
Source: https://mathoverflow.net/questions/157293

An affirmative construction on locally compact abelian groups: integrate
compactly supported continuous inputs against continuous complex
quasi-characters. Negative arguments in the kernel match the conjugation
convention on the unitary dual. Exponential quasi-characters give the
multivariate bilateral Laplace transform and its usual one-dimensional form.
-/
namespace OMA.S_mo_157293
open MeasureTheory
noncomputable def laplace {G : Type*} [Neg G] [MeasurableSpace G]
    (μ : Measure G) (q f : G → ℂ) : ℂ := ∫ x, f x * q (-x) ∂μ
noncomputable def weight {n : ℕ} (z : Fin n → ℂ) (x : Fin n → ℝ) : ℂ :=
  Complex.exp (∑ i, z i * (x i : ℂ))
theorem main :
    (∀ (G : Type) [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
      [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
      (μ : Measure G) [μ.IsAddHaarMeasure]
      (q : G → ℂ), Continuous q → q 0 = 1 →
      (∀ x y, q (x + y) = q x * q y) →
      (∀ x, q x ≠ 0) ∧
      (∀ f : G → ℂ, Continuous f → HasCompactSupport f →
        Integrable (fun x => f x * q (-x)) μ) ∧
      (∀ (f g : G → ℂ), Continuous f → HasCompactSupport f →
        Continuous g → HasCompactSupport g → ∀ a b : ℂ,
        laplace μ q (fun x => a * f x + b * g x) =
          a * laplace μ q f + b * laplace μ q g) ∧
      ((∀ x, ‖q x‖ = 1) → ∀ f,
        laplace μ q f = ∫ x, f x * star (q x) ∂μ)) ∧
    (∀ (n : ℕ) (z : Fin n → ℂ),
      Continuous (weight z) ∧ weight z 0 = 1 ∧
      (∀ x y, weight z (x + y) = weight z x * weight z y) ∧
      (∀ (f : (Fin n → ℝ) → ℂ), laplace volume (weight z) f =
       ∫ x, f x * Complex.exp (-∑ i, z i * (x i : ℂ)))) ∧
    (∀ (s : ℂ) (f : ℝ → ℂ), laplace volume (fun x : ℝ => Complex.exp (s * x)) f =
      ∫ x : ℝ, f x * Complex.exp (-(s * x))) := by sorry
end OMA.S_mo_157293
