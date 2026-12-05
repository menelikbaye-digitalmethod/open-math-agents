import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Defs

/-!
# Exact Value of a Constant Related to the Quickhull Algorithm

Source: https://mathoverflow.net/questions/259569
Credit: @yhay81

The question asks for the exact value of
`∑_{n ≥ 1} n 2^n sin(π/2^n) (1 - cos(π/2^n))`, a constant arising from the Quickhull
algorithm on points filling a disc. A comment (T. Amdeberhan) notes that without the factor
`n` the sum is exact:

  `∑_{n ≥ 1} 2^n sin(π/2^n) (1 - cos(π/2^n)) = π`.

Stated here is that identity, as a `HasSum` over the reals (the index `n : ℕ` stands for the
term `n + 1` of the source sum, which starts at `1`).

Not stated here: the value of the question's sum with the factor `n`.
-/

namespace OMA.S_mo_259569

open Real

theorem main :
    HasSum (fun n : ℕ => (2 : ℝ) ^ (n + 1) * sin (π / 2 ^ (n + 1)) *
      (1 - cos (π / 2 ^ (n + 1)))) π := by
  sorry

end OMA.S_mo_259569
