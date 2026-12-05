import Mathlib

/-!
# Simplicity of the discrete sine process

Jeffrey C. Lagarias and Brad Rodgers, *Higher Correlations and the Alternative Hypothesis*,
Proposition 4.4. https://arxiv.org/abs/1905.12123

Index the sites of the lattice aℤ by integers and describe a locally finite
configuration by its site multiplicities. The second joint intensity in equation
(9) implies that almost surely no site has multiplicity greater than one.
-/

namespace OMA.S_arxiv_1905_12123

open MeasureTheory
open scoped ENNReal

def jointCount {Ω : Type*} (m : Ω → ℤ → ℕ)
    (x y : ℤ) (ω : Ω) : ℝ≥0∞ :=
  ((m ω x * (if x = y then m ω y - 1 else m ω y) : ℕ) : ℝ≥0∞)

noncomputable def sineKernel (a : ℝ) (x y : ℤ) : ℝ :=
  Real.sinc (Real.pi * (a * ((x : ℝ) - (y : ℝ))))

theorem main :
    ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (a : ℝ) (ha : 0 < a) (ha' : a ≤ 1) (m : Ω → ℤ → ℕ)
    (hm : ∀ x, Measurable fun ω => m ω x)
    (hpair : ∀ x y : ℤ, (∫⁻ ω, jointCount m x y ω ∂μ) =
      ENNReal.ofReal (a ^ 2 *
        Matrix.det !![sineKernel a x x, sineKernel a x y;
                      sineKernel a y x, sineKernel a y y])),
    ∀ᵐ ω ∂μ, ∀ x, m ω x ≤ 1 := by
  sorry

end OMA.S_arxiv_1905_12123
