import Mathlib

/-!
# A subset of the real line with three prescribed dimensions

Source: https://mathoverflow.net/questions/371960 (Thomas Yang, 2020-09-17; CC BY-SA).
Credit: @Toolbloxindex

The question asks for a real set whose Fourier, Hausdorff and Minkowski dimensions all
equal the prescribed real number s. The asking sentence is “for an arbitrary $0\leq s\le1$, can we find a subset of $\mathbb R$ so that all three dimensions are equal?”

Conventions: The witness is a subset of the usual metric real line, with its Borel
measurable structure. The Fourier dimension of a Borel set is the real least upper
bound of the exponents t in [0, 1] attained by Borel probability measures with
topological support contained in the set. Decay is a big-O bound by |ξ|^(-t/2) as
|ξ| tends to infinity over real frequencies. Mathlib's characteristic function
uses the positive phase and angular frequencies, which give the same decay
exponents as the negative phase and ordinary frequencies. Hausdorff dimension is
Mathlib's dimH, with the prescribed real dimension embedded in the extended
nonnegative reals. Minkowski dimension is the common lower and upper dimension
of a nonempty bounded set, expressed by the limit of one minus the ratio of
the logarithm of the Lebesgue length of its open r-thickening to log r as
r tends to zero through (0, 1).

Not stated here: The two background pairwise existence facts and the assertions in
the answer's Baire category and random construction argument.
-/

namespace OMA.S_mo_371960

open Filter MeasureTheory Set
open scoped Topology

/-- The Fourier dimension of a Borel set is the supremum of its probability
measures' Fourier decay exponents in the ambient dimension range. -/
def HasFourierDimension (A : Set ℝ) (s : ℝ) : Prop :=
  MeasurableSet A ∧ IsLUB
    {t : ℝ | t ∈ Icc (0 : ℝ) 1 ∧
      ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ μ.support ⊆ A ∧
        Asymptotics.IsBigO (cocompact ℝ) (charFun μ)
          (fun ξ : ℝ => |ξ| ^ (-t / 2))}
    s

/-- The ordinary Minkowski dimension is defined when the logarithmic
thickening-volume ratio has a limit. -/
def HasMinkowskiDimension (A : Set ℝ) (s : ℝ) : Prop :=
  A.Nonempty ∧ Bornology.IsBounded A ∧
    Tendsto
      (fun r : ℝ => 1 - Real.log ((volume (Metric.thickening r A)).toReal) / Real.log r)
      (nhdsWithin (0 : ℝ) (Ioo 0 1)) (𝓝 s)

theorem main : ∀ s : ℝ, ((0 ≤ s ∧ s ≤ 1) →
    ∃ A : Set ℝ, HasFourierDimension A s ∧ dimH A = ENNReal.ofReal s ∧
      HasMinkowskiDimension A s) := by
  sorry

end OMA.S_mo_371960
