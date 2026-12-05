import Mathlib

/-!
# An extremal problem for functions annihilated by a Toeplitz operator

Source: https://arxiv.org/abs/1812.06586, Theorem 1.4
Credit: @Ico-NLE

We use the boundary-value model of the Hardy spaces on the unit circle.
`AddCircle 1` is identified with the unit circle by its first Fourier character,
and its normalized Haar measure corresponds to normalized arc length.

The paper uses the equivalent description of the Toeplitz kernel by the
companion function: the nonnegative Fourier coefficients of `φ * f` vanish
exactly when the negative Fourier coefficients of `conj (z * φ * f)` vanish.
Since the symbol is essentially bounded, its product with an L² function is in L².

An inner factor has unimodular boundary values and belongs to the boundary
Hardy space. Its boundary modulus makes it essentially bounded, so this is
the usual H∞ inner-function condition. Nonconstancy and all identities on
the boundary are understood up to Haar null sets.
-/

open MeasureTheory AddCircle
open scoped ENNReal

namespace OMA.S_arxiv_1812_06586

noncomputable section

abbrev Circle := AddCircle (1 : ℝ)

instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

abbrev circleMeasure : Measure Circle := AddCircle.haarAddCircle

/-- Boundary values of the analytic Hardy space H². -/
def InHardyTwo (f : Circle → ℂ) : Prop :=
  MemLp f 2 circleMeasure ∧ ∀ n : ℤ, n < 0 → fourierCoeff f n = 0

/-- The companion boundary function used in the characterization of the kernel. -/
def companion (φ f : Circle → ℂ) : Circle → ℂ :=
  fun t => star (fourier (1 : ℤ) t * φ t * f t)

/-- The kernel of the Toeplitz operator on H² with symbol φ. -/
def InToeplitzKernel (φ f : Circle → ℂ) : Prop :=
  InHardyTwo f ∧ InHardyTwo (companion φ f)

/-- An H² function has a factorization with a nonconstant inner factor and an H² quotient. -/
def HasNonconstantInnerFactor (f : Circle → ℂ) : Prop :=
  ∃ u a : Circle → ℂ, InHardyTwo u ∧ (∀ᵐ t ∂circleMeasure, ‖u t‖ = 1) ∧
    (¬ ∃ c : ℂ, ∀ᵐ t ∂circleMeasure, u t = c) ∧
    InHardyTwo a ∧ (∀ᵐ t ∂circleMeasure, f t = u t * a t)

/-- The decomposition in Theorem 1.4 exists exactly under its inner-factor criterion. -/
theorem main :
    ∀ φ f : Circle → ℂ, MemLp φ ∞ circleMeasure →
    ¬ (∀ᵐ t ∂circleMeasure, φ t = 0) →
    InToeplitzKernel φ f → eLpNorm f 2 circleMeasure = 1 →
    ((∃ f₁ f₂ : Circle → ℂ,
        InToeplitzKernel φ f₁ ∧ InToeplitzKernel φ f₂ ∧
        eLpNorm f₁ 2 circleMeasure = 1 ∧ eLpNorm f₂ 2 circleMeasure = 1 ∧
        (∀ᵐ t ∂circleMeasure, ‖f t‖ ^ 2 = (‖f₁ t‖ ^ 2 + ‖f₂ t‖ ^ 2) / 2) ∧
        ¬ (∀ᵐ t ∂circleMeasure, ‖f₁ t‖ = ‖f₂ t‖)) ↔
      HasNonconstantInnerFactor f ∨ HasNonconstantInnerFactor (companion φ f)) := by
  sorry

end

end OMA.S_arxiv_1812_06586
