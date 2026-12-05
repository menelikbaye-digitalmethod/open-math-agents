import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Relative vulnerabilities in SIS epidemic model

Source: https://mathoverflow.net/questions/154538

A state is the set of currently infected vertices. The initial set records
the given nonempty set of infected seeds. The ordered link rates may
differ between the two directions of an edge. Recovery and infection change one
vertex at a time. The chain is uniformized with a constant Poisson clock of rate
`clockRate`; unused clock ticks leave the state unchanged. Holding times between
ticks are independent of the state transitions and have mean `1 / clockRate`.

The epidemic dies out almost surely from the specified initial set exactly when
every configuration reachable from that set has a positive-probability path to
the empty configuration. This finite-state condition also allows zero recovery
rates at vertices that cannot become infected. The kernels used for the scores
stop at extinction and, for a first infection, also stop once the given vertex
is infected. Unreachable states are omitted by giving them zero outgoing rows.

The question asks for ways to rank all vertices. The theorem gives three finite
linear systems with unique solutions. They compute the expected total infected
time, the probability of ever being infected, and the first-infection time
weighted by the event that infection occurs. The ordinary first-infection
expectation is infinite if that event has probability less than one. On a
positive-probability event of infection, its conditional mean is the weighted
time divided by the infection probability. Comparing the resulting scores
gives the corresponding rankings, with ties allowed.
-/

namespace OMA.S_mo_154538

open scoped BigOperators NNReal ENNReal

structure Model (V : Type*) where
  graph : SimpleGraph V
  infection : V → V → ℝ≥0
  recovery : V → ℝ≥0

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The rate of actual changes from one infection configuration to another. -/
noncomputable def changeRate (M : Model V) (s t : Finset V) : ℝ := by
  classical
  exact
    (∑ i ∈ s, if t = s.erase i then (M.recovery i : ℝ) else 0) +
    ∑ j ∈ Finset.univ \ s, if t = insert j s then
      ∑ i ∈ s, if M.graph.Adj i j then (M.infection i j : ℝ) else 0
    else 0

noncomputable def exitRate (M : Model V) (s : Finset V) : ℝ :=
  ∑ t, changeRate M s t

noncomputable def clockRate (M : Model V) : ℝ :=
  1 + ∑ s, exitRate M s

/-- One Poisson clock tick, with a self-loop for the unused rate. -/
noncomputable def transition (M : Model V) (s t : Finset V) : ℝ :=
  (changeRate M s t + (if s = t then clockRate M - exitRate M s else 0)) /
    clockRate M

def Reach {S : Type*} (P : S → S → ℝ) : S → S → Prop :=
  Relation.ReflTransGen (fun s t => 0 < P s t)

def Extinction (M : Model V) (initial : Finset V) : Prop :=
  ∀ s, Reach (transition M) initial s → Reach (transition M) s ∅

def live (M : Model V) (initial s : Finset V) : Prop :=
  Reach (transition M) initial s ∧ s ≠ ∅

noncomputable def stopped {S : Type*} (P : S → S → ℝ) (active : S → Prop) :
    S → S → ℝ := by
  classical
  exact fun s t => if active s then P s t else 0

noncomputable def step {S : Type*} [Fintype S] (P : S → S → ℝ)
    (f : S → ℝ) (s : S) : ℝ :=
  ∑ t, P s t * f t

/-- Expected reward at tick `n` for the specified kernel and state reward. -/
noncomputable def tickReward {S : Type*} [Fintype S] (P : S → S → ℝ)
    (reward : S → ℝ) : ℕ → S → ℝ
  | 0 => reward
  | n + 1 => step P (tickReward P reward n)

def infected (i : V) (s : Finset V) : ℝ :=
  if i ∈ s then 1 else 0

noncomputable def occupationKernel (M : Model V) (initial : Finset V) :
    Finset V → Finset V → ℝ :=
  stopped (transition M) (live M initial)

noncomputable def hittingKernel (M : Model V) (initial : Finset V) (i : V) :
    Finset V → Finset V → ℝ :=
  stopped (transition M) (fun s => live M initial s ∧ i ∉ s)

noncomputable def occupationReward (M : Model V) (i : V) (s : Finset V) : ℝ :=
  (clockRate M)⁻¹ * infected i s

/-- The probability of a first infection at exactly tick `n`. -/
noncomputable def firstHitAt (M : Model V) (initial : Finset V) (i : V)
    (n : ℕ) (s : Finset V) : ℝ :=
  tickReward (hittingKernel M initial i) (infected i) n s

noncomputable def totalInfectedTime (M : Model V) (initial : Finset V) (i : V) : ℝ :=
  ∑' n, tickReward (occupationKernel M initial) (occupationReward M i) n initial

noncomputable def everInfected (M : Model V) (initial : Finset V) (i : V) : ℝ :=
  ∑' n, firstHitAt M initial i n initial

noncomputable def firstHitMoment (M : Model V) (initial : Finset V) (i : V) : ℝ :=
  ∑' n : ℕ, (n : ℝ) * (clockRate M)⁻¹ * firstHitAt M initial i n initial

noncomputable def expectedFirstHit (M : Model V) (initial : Finset V) (i : V) : ℝ≥0∞ :=
  if everInfected M initial i = 1 then ENNReal.ofReal (firstHitMoment M initial i)
  else ⊤

/-- The three systems for occupation time, hitting probability and hitting-time moment. -/
def ScoreEquations (M : Model V) (initial : Finset V) (i : V)
    (scores : (Finset V → ℝ) × (Finset V → ℝ) × (Finset V → ℝ)) : Prop :=
  let (u, h, m) := scores
  (∀ s, u s = occupationReward M i s + step (occupationKernel M initial) u s) ∧
  (∀ s, h s = infected i s + step (hittingKernel M initial i) h s) ∧
  (∀ s, m s = (clockRate M)⁻¹ * step (hittingKernel M initial i) h s +
    step (hittingKernel M initial i) m s)

/-- The SIS rankings can be determined exactly by solving finite linear systems. -/
theorem main :
    ∀ {V : Type*} [Fintype V] [DecidableEq V] (M : Model V) (initial : Finset V),
      initial.Nonempty → Extinction M initial →
      ∀ i : V,
        ∃ scores : (Finset V → ℝ) × (Finset V → ℝ) × (Finset V → ℝ),
          ScoreEquations M initial i scores ∧
          (∀ other, ScoreEquations M initial i other → other = scores) ∧
          Summable (fun n => tickReward (occupationKernel M initial)
            (occupationReward M i) n initial) ∧
          Summable (fun n => firstHitAt M initial i n initial) ∧
          Summable (fun n : ℕ => (n : ℝ) * (clockRate M)⁻¹ * firstHitAt M initial i n initial) ∧
          0 ≤ scores.2.1 initial ∧ scores.2.1 initial ≤ 1 ∧
          scores.1 initial = totalInfectedTime M initial i ∧
          scores.2.1 initial = everInfected M initial i ∧
          scores.2.2 initial = firstHitMoment M initial i ∧
          expectedFirstHit M initial i =
            (if scores.2.1 initial = 1 then ENNReal.ofReal (scores.2.2 initial) else ⊤) := by
  sorry

end OMA.S_mo_154538
