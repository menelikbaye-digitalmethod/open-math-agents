import Mathlib

/-!
# Fourier transform of an integrable Riesz transform

Mizar asked this question on MathOverflow at https://mathoverflow.net/questions/264284.
Formalization credit goes to @evnsnclr.

The first question asks whether the Fourier transform of the singular-integral Riesz transform
of an integrable function, when that Riesz transform is also integrable, is given by multiplying
the Fourier transform of the input by the usual Riesz symbol.

The opening sentence uses Euclidean space with Lebesgue measure. Here `Fin n` indexes its
coordinates, with index `j` representing coordinate `j.val + 1` in the question. Functions are
complex-valued and integrability is with respect to volume. The displayed defining convolution
uses the Euclidean norm, the complement of the open ball, and a cutoff tending to zero through
positive radii. The dimensional constant in the next sentence is fixed to the usual positive
normalization Γ((n + 1) / 2) / π^((n + 1) / 2) for the symbol in the first question.
The opening paragraph specifies weak L¹ convergence. We express it by the quasi-norm
supremum of threshold times the measure of the strict superlevel set of the absolute value.
An integrable representative `g` of the Riesz transform is specified by being the weak L¹
limit of those convolutions, so the statement applies to every such representative.

For the hatted functions in the first question, we use Mathlib's negative exponential
Fourier convention with 2π in the exponent. The displayed quotient in that question is
evaluated at nonzero frequencies, its natural domain.

Not stated here: the subsequent equivalence involving the inverse Fourier transform in
tempered distributions, which is the second question.

The numerically evaluated constants in dimensions one and two matched 1/π and 1/(2π).
In dimension two, the two kernel coordinates before normalization at (3, 4) were
0.024 and 0.032. In dimension one, for the difference of the indicators of (0, 1) and
(1, 2), direct evaluation at six points with radii 0.2 and 0.02 agreed with the log formula
for the Hilbert transform to within 4e-16. Midpoint quadrature for that log formula on
[-99, 101] with step 0.001 at frequencies -0.75, 0.25 and 0.75 agreed with the multiplier
times the analytic Fourier transform of the input to within 4.5e-4.
-/

namespace OMA.S_mo_264284

open MeasureTheory Filter
open scoped NNReal ENNReal Topology FourierTransform Convolution

abbrev Euclidean (n : ℕ) := EuclideanSpace ℝ (Fin n)

noncomputable def dimensionalConstant (n : ℕ) : ℝ :=
  Real.Gamma (((n : ℝ) + 1) / 2) / Real.pi ^ (((n : ℝ) + 1) / 2)

noncomputable def truncatedKernel {n : ℕ} (j : Fin n) (ε : ℝ) (x : Euclidean n) : ℝ :=
  if ε ≤ ‖x‖ then dimensionalConstant n * (x.ofLp j / ‖x‖ ^ (n + 1)) else 0

noncomputable def truncatedRiesz {n : ℕ} (j : Fin n) (ε : ℝ)
    (f : Euclidean n → ℂ) : Euclidean n → ℂ :=
  truncatedKernel j ε ⋆[ContinuousLinearMap.lsmul ℝ ℝ] f

noncomputable def weakL1QuasiNorm {n : ℕ} (h : Euclidean n → ℂ) : ℝ≥0∞ :=
  ⨆ t : ℝ≥0, (t : ℝ≥0∞) * volume {x | (t : ℝ) < ‖h x‖}

def IsRieszTransform {n : ℕ} (j : Fin n) (f g : Euclidean n → ℂ) : Prop :=
  Tendsto (fun ε : ℝ => weakL1QuasiNorm (fun x => truncatedRiesz j ε f x - g x))
    (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 0)

theorem main :
    ∀ (n : ℕ) (j : Fin n) (f g : Euclidean n → ℂ),
    Integrable f → Integrable g → IsRieszTransform j f g →
    ∀ ξ : Euclidean n, ξ ≠ 0 →
      𝓕 g ξ = -Complex.I * ((ξ.ofLp j / ‖ξ‖ : ℝ) : ℂ) * 𝓕 f ξ := by
  sorry

end OMA.S_mo_264284

