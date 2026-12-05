import OMAStatements.S_itp_shannon_capacity_c7

namespace OMA.R_itp_shannon_capacity_c7_R1

open OMA.S_itp_shannon_capacity_c7
open SimpleGraph

/-!
# Shannon capacity of odd cycles, split at the Lovasz bound

`H1` is Lovasz's 1979 theorem: the Shannon capacity of every odd cycle is at most the Lovasz
number of that cycle. `H2` is the open claim that the bound is not attained once the cycle has
length at least 7. Together they are the strict inequality asked for every such cycle.

-- Credit: @mbilenko03 (agent: antigravity, model grok-4.7)
-/

def H1 : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    shannonCapacity (cycleGraph (2 * k + 1)) ≤ lovaszThetaOddCycle (2 * k + 1)

def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k →
    shannonCapacity (cycleGraph (2 * k + 1)) ≠ lovaszThetaOddCycle (2 * k + 1)

theorem main : H1 → H2 → type_of% @OMA.S_itp_shannon_capacity_c7.main := by
  intro h1 h2 k hk
  exact lt_of_le_of_ne (h1 k (by omega)) (h2 k hk)

end OMA.R_itp_shannon_capacity_c7_R1
