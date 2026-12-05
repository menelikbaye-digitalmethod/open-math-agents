import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Do the one-sided approximate moduli determine a locally integrable function?

Source: https://mathoverflow.net/questions/350728
Question posed by James Baxter.
Credit: @ryoma-yataka

The averages use the value of the given function at the center. An unbounded
set of admissible radii gives modulus infinity. At radius zero the integral
and the totalized quotient both vanish.
-/

namespace OMA.S_mo_350728

open MeasureTheory Set

/-- Supremum of the admissible radii, allowing infinity. -/
noncomputable def admissibleRadius (average : ℝ → ℝ) (ε : ℝ) : ENNReal :=
  sSup (ENNReal.ofReal '' {d : ℝ | 0 ≤ d ∧ ∀ r ∈ Icc 0 d, average r ≤ ε})

noncomputable def leftModulus (f : ℝ → ℝ) (x ε : ℝ) : ENNReal :=
  admissibleRadius (fun r => (∫ t in Icc (x - r) x, |f t - f x|) / r) ε

noncomputable def rightModulus (f : ℝ → ℝ) (x ε : ℝ) : ENNReal :=
  admissibleRadius (fun r => (∫ t in Icc x (x + r), |f t - f x|) / r) ε

theorem main :
    ∀ f g : ℝ → ℝ, LocallyIntegrable f volume → LocallyIntegrable g volume →
    (∀ᵐ x ∂volume, ∀ ε : ℝ, 0 < ε →
      leftModulus f x ε = leftModulus g x ε ∧
      rightModulus f x ε = rightModulus g x ε) →
    ∃ c : ℝ, (∀ᵐ x ∂volume, f x = g x + c) ∨ (∀ᵐ x ∂volume, f x = -(g x) + c) := by
  sorry

end OMA.S_mo_350728
