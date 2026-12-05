import Mathlib

/-!
# Births occurring just after a death in a marked Poisson process

Source: https://mathoverflow.net/questions/509579

The source gives two equivalent descriptions of the process. In its
interarrival description, each point of the stream records the gap before
a birth and its lifetime. All gaps and lifetimes are independent exponential
variables of mean one. Their arrival-time/lifetime pairs form the marked
Poisson process with intensity dt exp(-r) dr on nonnegative times and positive
lifetimes.

The proposed stronger threshold is n / log(1/ε). The outer limit is from
positive ε, and the extended-real logarithm sends zero probability to
negative infinity.
-/

namespace OMA.S_mo_509579

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

/-- Law of the independent pairs (interarrival time, lifetime), starting at time zero. -/
noncomputable def streamLaw : Measure (ℕ → ℝ × ℝ) := by
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  exact Measure.infinitePi (fun _ : ℕ => (expMeasure 1).prod (expMeasure 1))

/-- The first birth has index zero and occurs after the first waiting time. -/
def birthTime (x : ℕ → ℝ × ℝ) (i : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (i + 1), (x j).1

/-- Eligible births among the first l arrivals, observed through time n. -/
noncomputable def prefixCount (x : ℕ → ℝ × ℝ) (n : ℕ) (ε : ℝ) (l : ℕ) : ℕ := by
  classical
  exact ((Finset.range l).filter (fun i => birthTime x i ≤ n ∧ ∃ j : ℕ, j < i ∧
    birthTime x i - ε < birthTime x j + (x j).2 ∧
    birthTime x j + (x j).2 ≤ birthTime x i)).card

/-- The total count exceeds a exactly when the threshold is exceeded in a finite prefix. -/
noncomputable def tailProbability (n : ℕ) (ε a : ℝ) : ℝ≥0∞ :=
  streamLaw {x | ∃ l : ℕ, a < (prefixCount x n ε l : ℝ)}

theorem main :
    limsup (fun ε : ℝ => limsup (fun n : ℕ =>
      ENNReal.log (tailProbability n ε ((n : ℝ) / Real.log (1 / ε))) / (n : EReal))
      atTop) (𝓝[>] (0 : ℝ)) = (⊥ : EReal) := by
  sorry

end OMA.S_mo_509579
