import FormalConjectures.ErdosProblems.«458»

/-! Reduction of Erdős Problem 458 by induction on the prime index.  The initial prime-index
comparison is the base case; the remaining input is a uniform prime-index lifting principle for
the least-common-multiple comparison.  This is complementary to the prime-power sieve reduction
R1. -/

namespace OMA.R_Erdos458_erdos_458_R2

/-- Base case: the required comparison at the initial prime index `k = 0`. -/
def H1 : Prop :=
  Erdos458.lcm_upto ((0 + 1).nth Prime - 1) <
    ((0 : ℕ).nth Prime) * Erdos458.lcm_upto ((0 : ℕ).nth Prime)

/-- Prime-index lifting: if the comparison holds at index `k`, it can be propagated to the
next prime index `k + 1`. -/
def H2 : Prop :=
  ∀ k : ℕ,
    (Erdos458.lcm_upto ((k + 1).nth Prime - 1) <
      (k.nth Prime) * Erdos458.lcm_upto (k.nth Prime)) →
    Erdos458.lcm_upto (((k + 1) + 1).nth Prime - 1) <
      ((k + 1).nth Prime) * Erdos458.lcm_upto ((k + 1).nth Prime)

theorem main : H1 → H2 → type_of% @Erdos458.erdos_458 := by
  intro hbase hstep k
  induction k with
  | zero => simpa [H1] using hbase
  | succ k ih => exact hstep k ih

end OMA.R_Erdos458_erdos_458_R2
