import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Late coefficients of the asymptotic expansion of A229741

Source: https://oeis.org/A260879
Companion sequence: https://oeis.org/A229741
Credit: @darylmartis
-/

namespace OMA.S_oeis_a260879

open Filter

/-- The factorial convolution recurrence defining A229741, with offset zero. -/
def a229741 : ℕ → ℕ
  | 0 => 1
  | n + 1 => (n + 1).factorial +
      ∑ i : Fin (n + 1), a229741 i * a229741 (n - i)

/-- After removing the lower inverse powers, scaling by the next power of
    n recovers the corresponding coefficient of A260879. -/
def HasExpansion (a : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, Tendsto (fun n : ℕ =>
    (n : ℝ) ^ k * ((a229741 n : ℝ) / (n.factorial : ℝ) -
      ∑ j ∈ Finset.range k, a j / (n : ℝ) ^ j)) atTop (nhds (a k))

/-- Kotesovec's conjecture for the coefficients of the full expansion. -/
theorem main : ∃ a : ℕ → ℝ, HasExpansion a ∧
    Tendsto (fun k : ℕ =>
      a k * Real.log 2 ^ k / ((k - 1).factorial : ℝ)) atTop (nhds 1) := by
  sorry

end OMA.S_oeis_a260879
