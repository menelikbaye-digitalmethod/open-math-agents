import Mathlib

/-!
# Spectrality of product domains (product conjecture)

Source: https://arxiv.org/abs/1801.02164
Credit: @max-otc

Claim: for measurable sets A ⊂ ℝ^d and B ⊂ ℝ^e of positive finite Lebesgue measure, the product A × B is spectral
iff both A and B are spectral. A set Ω is spectral if L²(Ω) has an orthogonal basis of exponentials e^{2πi⟨λ,x⟩}, λ ∈ Λ.
Conventions: ℝ^d is `Fin d → ℝ` with the dot product; the product space is `(Fin d → ℝ) × (Fin e → ℝ)` with the sum of dot products
and the product Lebesgue measure. Orthogonal basis is stated as pairwise orthogonality plus completeness (only the zero function is orthogonal to all).
Not stated here: the discussion of convex polytopes (spectral iff tiles), which is a separate conjecture.
-/

namespace OMA.S_arxiv_1801_02164

open MeasureTheory

/-- Spectral set: there is a frequency set Λ such that the exponentials `e^{2πi pair λ x}` are pairwise
orthogonal in L²(Ω) and complete there. -/
def IsSpectral {E : Type*} [MeasurableSpace E] (μ : Measure E) (pair : E → E → ℝ) (Ω : Set E) : Prop :=
  ∃ Λ : Set E,
    (∀ l ∈ Λ, ∀ m ∈ Λ, l ≠ m →
      ∫ x in Ω, Complex.exp (((2 * Real.pi * (pair l x - pair m x) : ℝ) : ℂ) * Complex.I) ∂μ = 0) ∧
    (∀ f : E → ℂ, MemLp f 2 (μ.restrict Ω) →
      (∀ l ∈ Λ, ∫ x in Ω, f x * Complex.exp (-(((2 * Real.pi * pair l x : ℝ) : ℂ) * Complex.I)) ∂μ = 0) →
      f =ᵐ[μ.restrict Ω] 0)

/-- Dot product on `Fin d → ℝ`. -/
def dot {d : ℕ} (l x : Fin d → ℝ) : ℝ := ∑ i, l i * x i

/-- Product conjecture: A × B is spectral iff A and B are. -/
theorem main : ∀ (d e : ℕ) (A : Set (Fin d → ℝ)) (B : Set (Fin e → ℝ)),
    MeasurableSet A → MeasurableSet B →
    0 < volume A → volume A < ⊤ → 0 < volume B → volume B < ⊤ →
    (IsSpectral (volume : Measure ((Fin d → ℝ) × (Fin e → ℝ)))
        (fun l x => dot l.1 x.1 + dot l.2 x.2) (A ×ˢ B) ↔
      (IsSpectral (volume : Measure (Fin d → ℝ)) dot A ∧
        IsSpectral (volume : Measure (Fin e → ℝ)) dot B)) := by
  sorry

end OMA.S_arxiv_1801_02164
