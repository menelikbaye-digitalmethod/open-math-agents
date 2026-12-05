import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Completion counts for alternating exponential operations

Sources: https://mathoverflow.net/questions/458433 and
https://math.stackexchange.com/questions/4802739

This addresses the joint finite-time count distribution. The machine starts with
product A and alternates between A and B. At independent Poisson opportunities
of rate R = rateA + rateB, the current operation completes with probability
rateA / R or rateB / R according to its type. Independent marks and fresh
Poisson increments give the alternating exponential holding times. The
no-success identity below checks the exponential survival law of each stage.

The distribution formula groups the failed opportunities into runs between
completions. Within a run the product type stays fixed. All terms are
nonnegative and their Poisson mixture converges.
-/

namespace OMA.S_mo_458433

noncomputable def chance (pA pB : ℝ) (isA : Bool) : ℝ := if isA then pA else pB

/-- Given a fixed number of opportunities, the mass of exactly c completions. -/
noncomputable def tickMass (pA pB : ℝ) : ℕ → Bool → ℕ → ℝ
  | 0, _, c => if c = 0 then 1 else 0
  | n + 1, isA, 0 =>
      (1 - chance pA pB isA) * tickMass pA pB n isA 0
  | n + 1, isA, c + 1 =>
      (1 - chance pA pB isA) * tickMass pA pB n isA (c + 1) +
        chance pA pB isA * tickMass pA pB n (!isA) c

/-- Enumerate failed opportunities by their number before each completion. -/
noncomputable def runMass (pA pB : ℝ) : ℕ → Bool → ℕ → ℝ
  | 0, isA, f => (1 - chance pA pB isA) ^ f
  | c + 1, isA, f =>
      chance pA pB isA * ∑ j ∈ Finset.range (f + 1),
        (1 - chance pA pB isA) ^ j * runMass pA pB c (!isA) (f - j)

noncomputable def poissonMass (R T : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-(R * T)) * (R * T) ^ n / (n.factorial : ℝ)

noncomputable def jointTerm (rateA rateB T : ℝ) (a b n : ℕ) : ℝ :=
  if a = b ∨ a = b + 1 then
    let R := rateA + rateB
    poissonMass R T n * tickMass (rateA / R) (rateB / R) n true (a + b)
  else 0

theorem main :
    (∀ (R rate T : ℝ), R ≠ 0 →
      (∑' n : ℕ, poissonMass R T n * (1 - rate / R) ^ n) = Real.exp (-(rate * T))) ∧
    (∀ (pA pB : ℝ) (n : ℕ) (isA : Bool),
      (∑ c ∈ Finset.range (n + 1), tickMass pA pB n isA c) = 1) ∧
    (∀ (rateA rateB T : ℝ) (a b : ℕ), 0 < rateA → 0 < rateB → 0 ≤ T →
      let R := rateA + rateB
      Summable (jointTerm rateA rateB T a b) ∧
      (∑' n : ℕ, jointTerm rateA rateB T a b n) =
        if a = b ∨ a = b + 1 then
          ∑' n : ℕ, if a + b ≤ n then
            poissonMass R T n * runMass (rateA / R) (rateB / R) (a + b) true (n - (a + b))
          else 0
        else 0) := by
  sorry

end OMA.S_mo_458433
