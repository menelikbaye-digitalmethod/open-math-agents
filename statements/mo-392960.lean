import Mathlib
/-! # Dense property of intersection of Sobolev space
https://mathoverflow.net/questions/392960

Fourier-side realization: F is the Fourier transform of the distribution, and
`mass` is its squared Sobolev norm. The standard smooth dyadic difference
of low-pass cutoffs telescopes to the low-pass multiplier. -/
namespace OMA.S_mo_392960
open MeasureTheory
noncomputable section
def mass {E : Type*} [NormedAddCommGroup E] [MeasureSpace E] (s : ℝ) (F : E → ℂ) : ENNReal := ∫⁻ x, ENNReal.ofReal ((1 + ‖x‖^2)^s) * ‖F x‖ₑ^2
def DensityClaim := ∀ (d : ℕ) (_ : 0 < d) (s : ℝ) (F : EuclideanSpace ℝ (Fin d) → ℂ), AEStronglyMeasurable F volume → mass s F < ⊤ → ∀ ε : ENNReal, 0 < ε → ∃ G, AEStronglyMeasurable G volume ∧ (∀ t, mass t G < ⊤) ∧ mass s (F-G) < ε
def low (φ : ContDiffBump (0 : ℝ)) (k : ℤ) (x : ℝ) : ℝ := φ (x / (2:ℝ)^k)
def band (φ : ContDiffBump (0 : ℝ)) (k : ℤ) (F : ℝ → ℂ) (x : ℝ) : ℂ := ((low φ k x - low φ (k-1) x : ℝ) : ℂ) * F x
def Estimate := ∀ (φ : ContDiffBump (0 : ℝ)), φ.rIn = 1 → φ.rOut ≤ 2 → ∀ s : ℝ, ∃ c : ℝ, 0 < c ∧ ∀ (k : ℤ) (F : ℝ → ℂ), AEStronglyMeasurable F volume → mass s F < ⊤ → let R := mass s (fun x => (1 - (low φ k x : ℂ)) * F x); let T := ∑' n : ℕ, ENNReal.ofReal ((2:ℝ)^(2*((k+n:ℤ):ℝ)*s)) * mass 0 (band φ (k+n) F); R / ENNReal.ofReal c ≤ T ∧ T ≤ ENNReal.ofReal c * R
theorem main : DensityClaim ∧ ¬ Estimate := by sorry
end
end OMA.S_mo_392960
