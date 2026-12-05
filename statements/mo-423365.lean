import Mathlib

/-!
# Subleading terms for exponential-weight recurrence coefficients

Source: https://mathoverflow.net/questions/423365
Credit: @shingokmg

The source asks for the asymptotic correction to the leading term πn/4
for the weight |x|^ρ exp(-2|x|). This statement asks whether that correction
has a finite limit along each parity. It allows distinct constants for the
even and odd subsequences.
-/

namespace OMA.S_mo_423365

open Filter MeasureTheory

noncomputable def weight (ρ x : ℝ) : ℝ := Real.rpow |x| ρ * Real.exp (-2 * |x|)

def IsNormalizedFamily (ρ : ℝ) (p : ℕ → Polynomial ℝ) : Prop :=
  (∀ n, (p n).natDegree = n ∧ 0 < (p n).leadingCoeff) ∧
  ∀ n m, (∫ x : ℝ, (p n).eval x * (p m).eval x * weight ρ x) =
    if n = m then 1 else 0

noncomputable def recurrenceCoefficient (p : ℕ → Polynomial ℝ) (n : ℕ) : ℝ :=
  (p (n - 1)).leadingCoeff / (p n).leadingCoeff

noncomputable def correction (p : ℕ → Polynomial ℝ) (n : ℕ) : ℝ :=
  recurrenceCoefficient p n - Real.pi / 4 * (n : ℝ)

theorem main : ∀ (ρ : ℝ), -1 < ρ → ∀ (p : ℕ → Polynomial ℝ),
    IsNormalizedFamily ρ p →
    ∃ cEven cOdd : ℝ,
      Tendsto (fun n : ℕ => correction p (2 * n)) atTop (nhds cEven) ∧
      Tendsto (fun n : ℕ => correction p (2 * n + 1)) atTop (nhds cOdd) := by
  sorry

end OMA.S_mo_423365
