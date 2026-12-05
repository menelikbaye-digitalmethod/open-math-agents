import Mathlib

/-! # Asymptotic dominance of the origin singularity vs. arithmetic variance in heat-kernel traces
Source: https://mathoverflow.net/questions/507714

The gap does not suppress the global squared norm: both the arithmetic
convolution and the full fluctuation have a positive polynomial lower bound.
The extended nonnegative integral allows for a possibly infinite norm; no
unjustified global square-integrability assumption is made.
-/
namespace OMA.S_mo_507714
open MeasureTheory
noncomputable def arithmetic (ε u : ℝ) : ℝ :=
  ∑' n : ℕ, ArithmeticFunction.vonMangoldt n *
    Real.exp (-((u - Real.log (n : ℝ)) ^ 2) / (4 * ε))
noncomputable def fluctuation (ε u : ℝ) : ℝ :=
  arithmetic ε u - Real.exp u * (Real.sqrt (4 * Real.pi * ε) * Real.exp ε)
theorem main :
    (∀ ε > 0, ∀ u : ℝ, Summable (fun n : ℕ => ArithmeticFunction.vonMangoldt n *
      Real.exp (-((u - Real.log (n : ℝ)) ^ 2) / (4 * ε)))) ∧
    (∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ →
      ENNReal.ofReal (c * Real.sqrt ε) ≤ ∫⁻ u : ℝ, ENNReal.ofReal (arithmetic ε u ^ 2)) ∧
    (∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ →
      ENNReal.ofReal (c * Real.sqrt ε) ≤ ∫⁻ u : ℝ, ENNReal.ofReal (fluctuation ε u ^ 2)) := by sorry
end OMA.S_mo_507714
