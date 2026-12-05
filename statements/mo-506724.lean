import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Topology.Algebra.InfiniteSum.Defs

/-!
# A vanishing 5-adic hypergeometric value

Source: https://mathoverflow.net/questions/506724.
State the displayed identity as convergence of partial sums to zero, not as
a totalized infinite sum that could return zero on divergence.
Credit: @OriRune
-/

namespace OMA.S_mo_506724

open Filter
open scoped BigOperators Topology

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Finite rising factorial over the 5-adic field. -/
noncomputable def pochhammer5 (x : ℚ_[5]) (n : ℕ) : ℚ_[5] :=
  ∏ j ∈ Finset.range n, (x + (j : ℚ_[5]))

noncomputable def term (n : ℕ) : ℚ_[5] :=
  pochhammer5 (1 / 6) n * pochhammer5 (2 / 3) n /
    (pochhammer5 (5 / 6) n * (n.factorial : ℚ_[5])) * (80 / 81) ^ n

theorem main : HasSum term 0 := by
  sorry

end OMA.S_mo_506724
