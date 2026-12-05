import Mathlib

open MeasureTheory Set

noncomputable section

namespace OMA.S_arxiv_1905_07032

/-!
Iosevich, Lai, Liu, and Wyman, *Fourier frames for surface-carried measures*,
arXiv:1905.07032, Section 1.3, Question 3.

On the flat circle of period 2π, the ambient Laplace–Beltrami eigenspace
of frequency n is spanned by cos(nx) and sin(nx), with the constants at
frequency zero. The interval (-t,t] is an arc for 0 < t < π.
-/

def cosN (n : ℕ) (x : ℝ) : ℂ := Complex.cos ((n : ℂ) * x)
def sinN (n : ℕ) (x : ℝ) : ℂ := Complex.sin ((n : ℂ) * x)

def trig (n : ℕ) (A B : ℂ) (x : ℝ) : ℂ := A * cosN n x + B * sinN n x

noncomputable def arcMeasure (t : ℝ) : Measure ℝ := volume.restrict (Ioc (-t) t)

abbrev Arc (t : ℝ) := Lp ℂ 2 (arcMeasure t)

def HasRestrictedEigenbasis (t : ℝ) : Prop :=
  ∃ (ι : Type) (b : HilbertBasis ι ℂ (Arc t)),
    ∀ i, ∃ n : ℕ, ∃ A B : ℂ, b i =ᵐ[arcMeasure t] trig n A B

/-- Universal existence fails for positive-measure arcs of the flat circle. -/
theorem main : ∃ t : ℝ, 0 < t ∧ t < Real.pi ∧ ¬ HasRestrictedEigenbasis t := by sorry

end OMA.S_arxiv_1905_07032
