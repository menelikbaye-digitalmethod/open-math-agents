import Mathlib

open Filter
open scoped BigOperators Topology

namespace OMA.S_oeis_a364855

/-- The initial decimal digit of `3^(3^n)`, starting at `n = 0`. -/
def initialDigit (n : ℕ) : ℕ :=
  (Nat.digits 10 (3 ^ (3 ^ n))).getLast?.getD 0

/-- Limiting empirical frequency of the digit `d`. -/
def HasFrequency (d : ℕ) (r : ℝ) : Prop :=
  Tendsto (fun N : ℕ => (((Finset.range N).filter (fun n => initialDigit n = d)).card : ℝ) / N)
    atTop (𝓝 r)

/-- Marco Ripà's conjecture that the digit frequencies are Benford or Zipf.
In the Zipf alternative the digits are ordered by decreasing frequency. -/
theorem main :
    (∀ d : Fin 9, HasFrequency (d.val + 1)
      (Real.log (((d.val : ℝ) + 2) / ((d.val : ℝ) + 1)) / Real.log 10)) ∨
    (∃ rankOrder : Equiv.Perm (Fin 9), ∀ r : Fin 9,
      HasFrequency ((rankOrder r).val + 1)
        ((1 / (r.val + 1 : ℝ)) / ∑ j : Fin 9, (1 / (j.val + 1 : ℝ)))) := by
  sorry

end OMA.S_oeis_a364855
