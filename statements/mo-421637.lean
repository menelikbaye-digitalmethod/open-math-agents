import Mathlib

/-!
# Does rescaling the potential preserve a logarithmic Sobolev inequality?

Source: https://mathoverflow.net/questions/421637
Credit: @CBaquero

The two Gibbs densities are normalized with respect to Lebesgue measure. We use
the entropy form of the logarithmic Sobolev inequality on smooth compactly
supported functions. For a test density proportional to g² relative to the
reference law, the Fisher information has Dirichlet energy factor four.
Thus the rate below uses the convention in the question.
-/

namespace OMA.S_mo_421637

open MeasureTheory
open scoped ContDiff

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

noncomputable def gibbs {n : ℕ} (V : Space n → ℝ) (a : ℝ) : Measure (Space n) :=
  let w := fun x => Real.exp (-a * V x)
  let Z := ∫ x, w x ∂volume
  volume.withDensity (fun x => ENNReal.ofReal (w x / Z))

def logSobolev {n : ℕ} (μ : Measure (Space n)) (rate : ℝ) : Prop :=
  ∀ g : Space n → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
    let m := ∫ x, (g x)^2 ∂μ
    (∫ x, (g x)^2 * Real.log ((g x)^2) ∂μ) - m * Real.log m ≤
      (2 / rate) * ∫ x, ‖fderiv ℝ g x‖^2 ∂μ

theorem main : ∀ (n : ℕ), 0 < n → ∀ (V : Space n → ℝ) (a rate : ℝ),
    Measurable V → 0 < a → 0 < rate →
    Integrable (fun x => Real.exp (-V x)) volume →
    Integrable (fun x => Real.exp (-a * V x)) volume →
    logSobolev (gibbs V 1) rate → ∃ newRate : ℝ, 0 < newRate ∧ logSobolev (gibbs V a) newRate := by
  sorry

end OMA.S_mo_421637
