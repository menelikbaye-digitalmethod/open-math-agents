import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# A finite-measure set whose indicator fails to be an Lᵖ multiplier

Source: PhoemueX, https://mathoverflow.net/questions/284613 (CC BY-SA 3.0).
Use the complex Fourier transform and Lebesgue measure on real Euclidean
space. Boundedness of convolution is tested on compactly supported
continuous functions, a dense class for every finite p in the question.
The bound is uniform in the test function. Its output may have infinite
extended Lᵖ norm.
-/

namespace OMA.S_mo_284613

open MeasureTheory
open scoped FourierTransform

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

noncomputable def kernel {n : ℕ} (A : Set (Space n)) : Space n → ℂ :=
  𝓕 (A.indicator (fun _ => (1 : ℂ)))

noncomputable def convolve {n : ℕ} (K g : Space n → ℂ) (x : Space n) : ℂ :=
  ∫ y, g y * K (x - y)

theorem main : ∃ n : ℕ, 0 < n ∧ ∃ A : Set (Space n),
    MeasurableSet A ∧ volume A < ⊤ ∧
    (∀ q : ℝ, 1 < q → MemLp (kernel A) (ENNReal.ofReal q)) ∧
    ∃ p : ℝ, 1 < p ∧ ∀ C : NNReal, ∃ g : Space n → ℂ,
      Continuous g ∧ HasCompactSupport g ∧
      (C : ENNReal) * eLpNorm g (ENNReal.ofReal p) <
        eLpNorm (convolve (kernel A) g) (ENNReal.ofReal p) := by
  sorry

end OMA.S_mo_284613
