import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Logic.Function.Iterate
import Mathlib.Order.Interval.Finset.Nat

/-!
# OEIS A399325: growth of the odd preimages of 1 under the 7x+1 map

Sources: https://oeis.org/A399325 and https://oeis.org/A267703
Conjecture: Karan Sharma.

Count the odd positive integers up to X that eventually reach 1.
Write the conjectural growth X^(c+o(1)) as convergence of
log(count X) / log(X) to c. The exponent is the root in (0,1) of
1 + 7^(c-1) = 2^c, so the endpoint root 1 is excluded.
-/

namespace OMA.S_oeis_a399325

def step (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else 7 * n + 1

def ReachesOne (n : ℕ) : Prop := ∃ k : ℕ, step^[k] n = 1

noncomputable def count (X : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 X).filter fun n => n % 2 = 1 ∧ ReachesOne n).card

theorem main :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧
      1 + (7 : ℝ) ^ (c - 1) = (2 : ℝ) ^ c ∧
      Filter.Tendsto (fun X : ℕ => Real.log (count X : ℝ) / Real.log (X : ℝ))
        Filter.atTop (nhds c) := by
  sorry

end OMA.S_oeis_a399325
