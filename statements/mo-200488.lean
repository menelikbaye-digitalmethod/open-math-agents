import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan

/-!
# Is Wiener's Tauberian theorem true in Wiener space?

Source: https://mathoverflow.net/questions/200488
Credit: @priit2000

The measure space is the countable product of standard real Gaussian
probability spaces. We use finite real signed measures, with their
total-variation norm. The Fourier transform takes complex values.
-/

namespace OMA.S_mo_200488

open MeasureTheory ProbabilityTheory Filter

abbrev X := ℕ → ℝ
abbrev H := {a : ℕ → ℝ // Summable (fun n ↦ (a n) ^ 2)}

noncomputable def hNorm (h : H) : ℝ := Real.sqrt (∑' n, (h.val n) ^ 2)

noncomputable def gamma : Measure X :=
  Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)

/-- The usual a.s. Gaussian pairing. On its full-measure set of convergence
this is the limit of the coordinate partial sums in their natural order.
Any values on the exceptional null set give the same integrals against
measures absolutely continuous with respect to the product Gaussian. -/
noncomputable def pairing (x : X) (ξ : H) : ℝ :=
  limUnder atTop (fun N : ℕ ↦ ∑ n ∈ Finset.range N, x n * ξ.val n)

noncomputable def character (ξ : H) (x : X) : ℂ :=
  Complex.exp (Complex.I * (pairing x ξ : ℂ))

/-- Integration of the character against the positive and negative parts
of the signed measure. -/
noncomputable def fourier (μ : SignedMeasure X) (ξ : H) : ℂ :=
  (∫ x, character ξ x ∂μ.toJordanDecomposition.posPart) -
    (∫ x, character ξ x ∂μ.toJordanDecomposition.negPart)

noncomputable def translate (h : H) (μ : SignedMeasure X) : SignedMeasure X :=
  μ.map (fun x ↦ x + h.val)

noncomputable def tv (μ : SignedMeasure X) : ℝ := μ.totalVariation.real Set.univ

noncomputable def shiftedSpan (μ : SignedMeasure X) : Submodule ℝ (SignedMeasure X) :=
  Submodule.span ℝ (Set.range fun h : H ↦ translate h μ)

def DenseShifts (μ : SignedMeasure X) : Prop :=
  ∀ ν : SignedMeasure X, ν.totalVariation ≪ gamma →
    ∀ ε : ℝ, 0 < ε → ∃ ρ ∈ shiftedSpan μ, tv (ν - ρ) < ε

/-- On each norm ball the modulus has a strictly positive lower bound. -/
def UniformNonvanishing (μ : SignedMeasure X) : Prop :=
  ∀ c : ℝ, 0 < c → ∃ δ : ℝ, 0 < δ ∧
    ∀ ξ : H, hNorm ξ ≤ c → δ ≤ ‖fourier μ ξ‖

theorem main : ∀ μ : SignedMeasure X, μ.totalVariation ≪ gamma →
    (DenseShifts μ ↔ UniformNonvanishing μ) := by
  sorry

end OMA.S_mo_200488
