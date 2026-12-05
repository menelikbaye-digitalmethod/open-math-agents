import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Budget competition for hidden tower boosts

Source: https://mathoverflow.net/questions/514842

The theorem gives a bound in terms of the number of boost epochs. Each
phase ends at a fixed cumulative score determined by the instance. All
boosts at the same score are collected in one vector. With n phases,
water filling uses at most n times the cost of any feasible offline
plan for the same score. The arbitrary-epoch constant in the original
question remains open here.

An approximate phase only needs every tower it lowers to finish at
height at least rho times the largest final height. Its bound is
(n/\rho^2). Lowering a tallest tower to rho times its height or to the
next event, whichever comes first, meets this condition.
-/

namespace OMA.S_mo_514842

open Finset
open scoped BigOperators

structure Schedule (ι : Type) where
  initial : ι → ℝ
  boost : ℕ → ι → ℝ
  remaining : ℕ → ℝ

def phaseStart {ι : Type} (s : Schedule ι) (plan : ℕ → ι → ℝ) : ℕ → ι → ℝ
  | 0 => s.initial
  | k+1 => plan k + s.boost k

def freeHeight {ι : Type} (s : Schedule ι) : ℕ → ι → ℝ
  | 0 => s.initial
  | k+1 => freeHeight s k + s.boost k

noncomputable def potential {ι : Type} [Fintype ι] (h : ι → ℝ) : ℝ :=
  ∑ i, (h i)⁻¹

noncomputable def spend {ι : Type} [Fintype ι] (s : Schedule ι)
    (plan : ℕ → ι → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ range n, (potential (plan k) - potential (phaseStart s plan k))

def Feasible {ι : Type} [Fintype ι] (s : Schedule ι) (plan : ℕ → ι → ℝ)
    (n : ℕ) : Prop :=
  ∀ k < n, (∀ i, 0 < plan k i ∧ plan k i ≤ phaseStart s plan k i) ∧
    (∑ i, plan k i) = s.remaining k

def NearWaterFill {ι : Type} (cap endpoint : ι → ℝ) (rho : ℝ) : Prop :=
  ∃ level > 0, (∀ i, endpoint i ≤ level) ∧
    ∀ i, endpoint i < cap i → rho * level ≤ endpoint i

noncomputable def waterLevel {ι : Type} [Fintype ι]
    (cap : ι → ℝ) (remaining : ℝ) : ℝ := by
  classical
  exact if h : ∃ level > 0, (∑ i, min (cap i) level) = remaining then
    Classical.choose h
  else 1

noncomputable def onlinePlan {ι : Type} [Fintype ι] (s : Schedule ι) : ℕ → ι → ℝ
  | 0 => fun i => min (s.initial i) (waterLevel s.initial (s.remaining 0))
  | k+1 => fun i =>
    let cap := onlinePlan s k + s.boost k
    min (cap i) (waterLevel cap (s.remaining (k+1)))

theorem main :
    ∀ {ι : Type} [Fintype ι] [Nonempty ι] (s : Schedule ι) (offline : ℕ → ι → ℝ) (n : ℕ),
    (∀ i, 0 < s.initial i) → (∀ k i, 0 ≤ s.boost k i) → Feasible s offline n →
    (Feasible s (onlinePlan s) n ∧ spend s (onlinePlan s) n ≤ n * spend s offline n) ∧
    (∀ (plan : ℕ → ι → ℝ) (rho : ℝ), 0 < rho → rho ≤ 1 → Feasible s plan n →
      (∀ k < n, NearWaterFill (phaseStart s plan k) (plan k) rho) →
        spend s plan n ≤ (n : ℝ) / rho ^ 2 * spend s offline n) := by
  sorry

end OMA.S_mo_514842
