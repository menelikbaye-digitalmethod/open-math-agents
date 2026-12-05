import Mathlib.Data.Finset.Image
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Defs
import Mathlib.Topology.Basic
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# A350606: a(n) is the number of elements in row n of A350605.

Source: https://oeis.org/A350606
Credit: @stoyanov-x

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
-/

namespace OMA.S_oeis_a350606

-- Row `n` starts from `{1}` at `n = 0` and applies all three maps at each
-- iteration, as in the PARI/Python definition on the OEIS page.
def row : ℕ → Finset ℕ
  | 0 => {1}
  | n + 1 =>
      (row n).image (fun x => x) ∪
        (row n).image (fun x => 2 * x + 1) ∪
        (row n).image (fun x => 3 * x + 1)

def a (n : ℕ) : ℕ := (row (n + 1)).card

/-- The source's "approximately `k * 2^(n-5)`" is formalized as asymptotic
equivalence to a positive exponential `k * 2^n`. -/
theorem main :
    ∃ k : ℝ, 0 < k ∧
      Filter.Tendsto (fun n : ℕ => (a n : ℝ) / (k * (2 : ℝ) ^ n))
        Filter.atTop (nhds 1) := by
  sorry

end OMA.S_oeis_a350606

