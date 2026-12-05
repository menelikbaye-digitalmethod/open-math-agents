import Mathlib

/-!
# A local input-error bound need not control the global ODE error

Source: MathOverflow question 298936 (https://mathoverflow.net/questions/298936).
Use the stable matrix with diagonal entries −ε and upper off-diagonal entry 1,
with input direction (0,1). The comparison system has matrix −I and zero input
direction, so its response is zero. For every ε > 0 the same error constant 1
works on [0,1]. There is no common global constant, even for a single input of
unit L¹ norm. The convolution below is the variation-of-constants solution.
-/

namespace OMA.S_mo_298936

open MeasureTheory

noncomputable def kernel (ε t : ℝ) : ℝ × ℝ :=
  (t * Real.exp (-ε*t), Real.exp (-ε*t))

noncomputable def response (ε : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ × ℝ :=
  (∫ s in 0..t, f s * (kernel ε (t-s)).1, ∫ s in 0..t, f s * (kernel ε (t-s)).2)

noncomputable def input : ℝ → ℝ := Set.indicator (Set.Ioc 0 1) (fun _ ↦ 1)

theorem main :
    (∀ ε : ℝ, 0 < ε →
      kernel ε 0 = (0,1) ∧
      (∀ t, HasDerivAt (kernel ε)
        (-ε * (kernel ε t).1 + (kernel ε t).2, -ε * (kernel ε t).2) t) ∧
      (∀ f : ℝ → ℝ, Integrable f → ∀ t ∈ Set.Icc (0:ℝ) 1,
        ‖response ε f t‖ ≤ ∫ s in 0..t, |f s|)) ∧
    Integrable input ∧ (∫ s in Set.Ioi (0:ℝ), |input s|) = 1 ∧
    (∀ K : ℝ, ∃ ε t : ℝ, 0 < ε ∧ 1 < t ∧ K < ‖response ε input t‖) := by
  sorry

end OMA.S_mo_298936
