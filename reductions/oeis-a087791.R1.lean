import OMAStatements.S_oeis_a087791
import Mathlib

namespace OMA.R_oeis_a087791_R1

open OMA.S_oeis_a087791

/-- The number of indices below N with S^k(1) an integer is N/2 + O(sqrt N). -/
def H1 : Prop :=
  haveI := Classical.decPred P
  (fun N : ℕ => ((Nat.count P N : ℝ) - (N : ℝ) / 2)) =O[Filter.atTop]
    (fun N : ℕ => Real.sqrt (N : ℝ))

/-- For any decidable predicate, counting asymptotics N/2 + O(sqrt N) give nth asymptotics 2n + O(sqrt n). -/
def H2 : Prop :=
  ∀ (Q : ℕ → Prop) [DecidablePred Q],
    (fun N : ℕ => ((Nat.count Q N : ℝ) - (N : ℝ) / 2)) =O[Filter.atTop]
      (fun N : ℕ => Real.sqrt (N : ℝ)) →
    (fun n : ℕ => ((Nat.nth Q n : ℝ) - 2 * (n : ℝ))) =O[Filter.atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a087791.main := by
  intro h1 h2
  classical
  exact @h2 P (Classical.decPred P) h1

end OMA.R_oeis_a087791_R1
