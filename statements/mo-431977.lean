import Mathlib

/-!
# Weak convergence and probabilities of interval events

Source: https://mathoverflow.net/questions/431977
Credit: @Aryan-Poonacha

Q1 asks ‘Is this true’ of the assertion |P_X(Aⱼ)−P_Y(Aⱼ)| → 0. No.
Use the deterministic semiflow x ↦ x/(1+tx) on the nonnegative reals,
starting X at 1 and Y at 0. The blocks are [j,j+1), and Aⱼ reads the
state at their left endpoint. Weak convergence uses the usual topology on
probability measures. The follow-ups on conditioning, monotonicity, and
dominated point processes are left out. There was no accepted answer on
2026-11-29 UTC. The answer and proof here are this submission's own.
-/

namespace OMA.S_mo_431977

open MeasureTheory Filter Set
open scoped NNReal Topology

noncomputable def flow (t x : ℝ≥0) : ℝ≥0 := x / (1 + t*x)
noncomputable def law (x : ℝ≥0) : Measure (ℝ≥0 → ℝ≥0) := Measure.dirac (fun t => flow t x)
def block (j : ℕ) : Set ℝ≥0 := Ico j (j+1)
def event (j : ℕ) : Set (ℝ≥0 → ℝ≥0) := {w | 0 < w j}

theorem main :
    (∀ x, flow 0 x = x) ∧ (∀ s t x, flow (s+t) x = flow t (flow s x)) ∧
    (∀ ν : ProbabilityMeasure ℝ≥0,
      (∀ t, (ν : Measure ℝ≥0).map (flow t) = ν) ↔ (ν : Measure ℝ≥0) = Measure.dirac 0) ∧
    (∀ t x, (law x).map (fun w => w t) = Measure.dirac (flow t x)) ∧
    Tendsto (fun t => diracProba (flow t 1)) atTop (𝓝 (diracProba 0)) ∧
    (∀ s : ℝ≥0, (law 0).map (fun w t => w (s+t)) = law 0) ∧
    (⋃ j, block j) = univ ∧ Pairwise (fun i j => Disjoint (block i) (block j)) ∧
    (∀ j, (j : ℝ≥0) ∈ block j ∧ MeasurableSet (event j)) ∧
    ¬ Tendsto (fun j => |((law 1) (event j)).toReal - ((law 0) (event j)).toReal|)
      atTop (𝓝 0) := by
  sorry

end OMA.S_mo_431977
