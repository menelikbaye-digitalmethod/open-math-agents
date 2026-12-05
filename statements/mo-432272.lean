import Mathlib

/-!
# Least total variation of the Fourier transform of an interval majorant

Harald Helfgott asks for the minimum total variation of the Fourier transform of
an even nonnegative majorant of the unit interval centered at zero. Both the
majorant and its Fourier transform must belong to L¹ and L². The transform
uses the character exp(−2πixξ).

Source: https://mathoverflow.net/questions/432272
-/

namespace OMA.S_mo_432272

open MeasureTheory Set Finset FourierTransform
noncomputable section

def spectrum (f : ℝ → ℝ) (s : ℝ) : ℂ := 𝓕 (fun x => (f x : ℂ)) s

/-- Every finite increasing partition has variation at most B. Allowing repeated points
adds zero increments and permits constant extensions of finite partitions. -/
def VariationAtMost (g : ℝ → ℂ) (B : ℝ) : Prop :=
  ∀ u : ℕ → ℝ, Monotone u → ∀ n : ℕ, ∑ j ∈ range n, ‖g (u (j+1)) - g (u j)‖ ≤ B

/-- The physical and frequency conditions from the question. -/
def Admissible (f : ℝ → ℝ) : Prop :=
  (∀ x, f (-x) = f x) ∧ (∀ x, 0 ≤ f x) ∧
  (∀ x ∈ Icc (-(1/2:ℝ)) (1/2), 1 ≤ f x) ∧
  Integrable f ∧ MemLp f 2 ∧ Integrable (spectrum f) ∧ MemLp (spectrum f) 2

/-- Four is the minimum total variation, both generally and for majorants normalized to one at zero. -/
theorem main :
    (IsLeast {B : ℝ | ∃ f : ℝ → ℝ, Admissible f ∧ VariationAtMost (spectrum f) B} 4) ∧
    (∃ f : ℝ → ℝ, Continuous f ∧ Admissible f ∧ f 0 = 1 ∧ VariationAtMost (spectrum f) 4) := by sorry

end
end OMA.S_mo_432272
