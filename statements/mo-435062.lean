import Mathlib

/-!
# Bounding number of solutions of a congruence

Source: https://mathoverflow.net/questions/435062
Credit: @Abomination81

The author's clarification interprets almost all positive integers as a set
of natural density one. The implied constant in the bound is uniform in `d`.
-/

namespace OMA.S_mo_435062

open Filter
open scoped BigOperators

/-- The number of solutions to `x ^ a ≡ 1` modulo `d` in `[1, d]`. -/
def solutionCount (d a : ℕ) : ℕ :=
  ((Finset.Icc 1 d).filter fun x => Nat.ModEq d (x ^ a) 1).card

/-- The sum of the solution counts divided by their respective exponents. -/
noncomputable def weightedCount (d : ℕ) : ℝ :=
  ∑ i ∈ (ArithmeticFunction.carmichael d).divisors, (solutionCount d i : ℝ) / (i : ℝ)

/-- The proportion of positive integers up to `N` satisfying `P`. -/
noncomputable def proportion (P : ℕ → Prop) (N : ℕ) : ℝ := by
  classical
  exact (((Finset.Icc 1 N).filter P).card : ℝ) / (N : ℝ)

theorem main :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∃ C : ℝ, 0 < C ∧
      Tendsto (proportion fun d =>
        weightedCount d ≤ C * (ArithmeticFunction.carmichael d : ℝ) ^ ε)
        atTop (nhds 1) := by
  sorry

end OMA.S_mo_435062
