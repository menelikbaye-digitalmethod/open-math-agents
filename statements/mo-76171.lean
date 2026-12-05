import Mathlib

/-! # Stochastic Green-Gauss Theorem for random boxes
Source: https://mathoverflow.net/questions/76171
-/

namespace OMA.S_mo_76171
open MeasureTheory Set

abbrev Space (n : ℕ) := Fin (n+1) → ℝ

noncomputable def divAt {n : ℕ} (f : Space n → Space n) (x : Space n) : ℝ :=
  ∑ i, fderiv ℝ f x (Pi.single i 1) i

noncomputable def divVolume {n : ℕ} (a b : Space n) (f : Space n → Space n) : ℝ :=
  ∫ x in Icc a b, divAt f x

noncomputable def flux {n : ℕ} (a b : Space n) (f : Space n → Space n) : ℝ :=
  ∑ i : Fin (n+1), ((∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), f (i.insertNth (b i) x) i) - ∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), f (i.insertNth (a i) x) i)

/-- The outward flux of a random box agrees almost surely with its integrated
divergence, and all existing raw moments agree, without independence. -/
theorem main : ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n : ℕ) (a b : Ω → Space n) (F : Ω → Space n → Space n),
    Measurable a → Measurable b → Measurable (Function.uncurry F) →
    (∀ᵐ ω ∂μ, a ω ≤ b ω ∧ Differentiable ℝ (F ω) ∧ IntegrableOn (divAt (F ω)) (Icc (a ω) (b ω))) →
    (∀ᵐ ω ∂μ, flux (a ω) (b ω) (F ω) = divVolume (a ω) (b ω) (F ω)) ∧
    ∀ p : ℕ, Integrable (fun ω => flux (a ω) (b ω) (F ω) ^ p) μ →
      (∫ ω, flux (a ω) (b ω) (F ω) ^ p ∂μ) = ∫ ω, divVolume (a ω) (b ω) (F ω) ^ p ∂μ := by sorry

end OMA.S_mo_76171
