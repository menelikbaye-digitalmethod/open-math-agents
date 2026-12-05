import Mathlib

/-!
# Continued fraction growth and irrationality exponent two

Source: https://mathoverflow.net/questions/455686
Credit: @yintangyang123

The first clause characterizes the requested asymptotic by the next partial
quotient. The second says that the exceptional set has Lebesgue measure zero
in ℝ. We use the convergent-denominator characterization of exponent two
stated in the question.
-/

namespace OMA.S_mo_455686

open Filter MeasureTheory
open scoped Topology

noncomputable def q (x : ℝ) (n : ℕ) : ℝ := (GenContFract.of x).dens n

/-- With a₀ the integer part, index `n` in `partDens` gives aₙ₊₁. -/
noncomputable def nextDigit (x : ℝ) (n : ℕ) : ℝ :=
  ((GenContFract.of x).partDens.get? n).getD 0

def exponentTwo (x : ℝ) : Prop :=
  Tendsto (fun n : ℕ => Real.log (q x (n + 1)) / Real.log (q x n)) atTop (𝓝 1)

def asymptotic (x : ℝ) : Prop :=
  Tendsto (fun n : ℕ => (q x (n + 1)) ^ (Real.log n / Real.log (q x n)) / n) atTop (𝓝 1)

theorem main :
    (∀ x : ℝ, Irrational x → exponentTwo x →
      (asymptotic x ↔ Tendsto (fun n : ℕ =>
        Real.log n * Real.log (nextDigit x n) / Real.log (q x n)) atTop (𝓝 0))) ∧
    (∀ᵐ x : ℝ ∂volume, Irrational x ∧ exponentTwo x ∧ asymptotic x) := by
  sorry

end OMA.S_mo_455686
