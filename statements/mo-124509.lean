import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.Moments.Variance
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Nonattainment of bounded undiscounted negative total cost

Source: https://mathoverflow.net/questions/124509

A decision state has the compact action interval [0, 1/2]. Action a moves to a
one-time reward state with probability a, to the zero-reward absorbing state with
probability a², and otherwise waits. The reward state has reward 1 and then moves
to the absorbing state. Negating the reward gives a nonpositive state cost. This
is a finite-state model with continuous transition probabilities and state cost.

The quantities p and q are the conditional probabilities of entering the reward
and absorbing states on the next step, given that the process is still waiting.
Under a randomized action they are E[a] and E[a²], and nonnegative variance gives
p² ≤ q. Conditional probabilities after a history of zero probability can be set
to zero. The theorem bounds all such hazard sequences, including those of
history-dependent policies.

The supremum success probability is 1, and positive constant actions have
success probability 1/(1+a). Every policy has success probability strictly
less than 1. At the supremum value, the unique action maximizing the one-step
Bellman expression is a = 0, whose actual success probability is zero. This
answers the exact-optimality part with a counterexample and exhibits stationary
ε-optimal policies for this model.
-/

namespace OMA.S_mo_124509

open MeasureTheory
open scoped BigOperators

def Admissible (p q : ℕ → ℝ) : Prop :=
  ∀ n, 0 ≤ p n ∧ 0 ≤ q n ∧ p n + q n ≤ 1 ∧ p n ^ 2 ≤ q n

def alive (p q : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => alive p q n * (1 - p n - q n)

def goodMass (p q : ℕ → ℝ) (n : ℕ) : ℝ := alive p q n * p n

def badMass (p q : ℕ → ℝ) (n : ℕ) : ℝ := alive p q n * q n

noncomputable def success (p q : ℕ → ℝ) : ℝ := ∑' n, goodMass p q n

noncomputable def stationarySuccess (a : ℝ) : ℝ :=
  success (fun _ => a) (fun _ => a ^ 2)

def bellmanAtOptimum (a : ℝ) : ℝ := a + (1 - a - a ^ 2) * 1

theorem main :
    (∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (A : Ω → ℝ), AEMeasurable A μ → (∀ᵐ ω ∂μ, A ω ∈ Set.Icc 0 (1 / 2)) →
      Admissible (fun _ => ∫ ω, A ω ∂μ) (fun _ => ∫ ω, A ω ^ 2 ∂μ)) ∧
    (∀ p q : ℕ → ℝ, Admissible p q → Summable (goodMass p q) ∧ success p q < 1) ∧
    (∀ a : ℝ, 0 ≤ a → a ≤ 1 / 2 → Admissible (fun _ => a) (fun _ => a ^ 2)) ∧
    (∀ a : ℝ, 0 < a → a ≤ 1 / 2 → stationarySuccess a = 1 / (1 + a)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ a : ℝ, 0 < a ∧ a ≤ 1 / 2 ∧ 1 - ε < stationarySuccess a) ∧
    IsLUB {s : ℝ | ∃ p q : ℕ → ℝ, Admissible p q ∧ success p q = s} 1 ∧
    stationarySuccess 0 = 0 ∧
    (∀ a : ℝ, bellmanAtOptimum a ≤ 1 ∧ (bellmanAtOptimum a = 1 ↔ a = 0)) := by
  sorry

end OMA.S_mo_124509
