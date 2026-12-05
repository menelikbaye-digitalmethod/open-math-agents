import FormalConjectures.ErdosProblems.«382»

/-! Reduction of Erdős Problem 382(ii) by induction on the prescribed interval gap.  The
zero-gap base is the initial input; the remaining input is a uniform interval-lengthening
construction preserving the repeated-largest-prime property.  This is complementary to the
explicit small-gap split R1 and the smooth-interval sieve R2. -/

namespace OMA.R_Erdos382_erdos_382_parts_ii_R3

/-- Base case: some admissible pair witnesses gap at least `0`. -/
def H1 : Prop :=
  ∃ u v : ℕ, Erdos382.LargestPrimeRepeated u v ∧ 0 ≤ v - u

/-- Interval-lengthening lifting: from a witness whose gap is at least `k`, one can construct
an admissible pair whose gap is at least `k + 1`. -/
def H2 : Prop :=
  ∀ k : ℕ,
    (∃ u v : ℕ, Erdos382.LargestPrimeRepeated u v ∧ k ≤ v - u) →
    ∃ u v : ℕ, Erdos382.LargestPrimeRepeated u v ∧ k + 1 ≤ v - u

theorem main : H1 → H2 → type_of% @Erdos382.erdos_382.parts.ii := by
  intro hbase hstep k
  induction k with
  | zero => simpa [H1] using hbase
  | succ k ih => exact hstep k ih

end OMA.R_Erdos382_erdos_382_parts_ii_R3
