import Mathlib

/-!
# Optimizing finite-length approximations to space-filling loops

Source: Robin Saunders, https://mathoverflow.net/questions/22016 (CC BY-SA).
Formalization credit: @brownjasonlee.

In the source comments the author fixes the length and optimizes over closed
loops. We use the closed Euclidean unit disk, closed test disks, and total
variation counting traversal with multiplicity. For every real length L ≥ 0,
the formula below gives the exact optimum and a finite-dimensional enclosure
of width L/(2n) for every n ≥ 1. Each mesh test quantifies over a finite tuple
of planar coordinates and a single planar test center. In real coordinates
its feasibility is semialgebraic. For 0 ≤ L ≤ 2π/3 there is also a closed form.
-/

namespace OMA.S_mo_22016
noncomputable section
section
open Set Metric Real

def hits (A : Set ℂ) (r : ℝ) : Prop := ∀ x : ℂ,
  closedBall x r ⊆ closedBall 0 1 → ∃ y∈A, dist x y ≤ r
end

section
open Set Metric
open scoped unitInterval ENNReal NNReal

abbrev disk := closedBall (0:ℂ) 1
end

section
open Set Metric BoundedContinuousFunction
open scoped unitInterval ENNReal NNReal

def feasible (L r : ℝ) : Prop := ∃ f : unitInterval → ℂ, Continuous f ∧ f 0=f 1 ∧
    range f ⊆ disk ∧ eVariationOn f univ = ENNReal.ofReal L ∧ hits (range f) r
end

section
open Set Metric BoundedContinuousFunction
open scoped unitInterval ENNReal NNReal

def meshFeasible (L : ℝ) (n : ℕ) (r : ℝ) : Prop := r ∈ Icc 0 1 ∧
  ∃ v : Fin (n+1) → ℂ, v 0 = v (Fin.last n) ∧ (∀ i, v i ∈ disk) ∧
    (∀ j : Fin n, dist (v j.castSucc) (v j.succ) ≤ L/n) ∧
    ∀ x : ℂ, ‖x‖ + r ≤ 1 → ∃ i, dist x (v i) ≤ r
end

section
open Set Metric BoundedContinuousFunction
open scoped unitInterval ENNReal NNReal

def meshRadius (L : ℝ) (n : ℕ) := sInf {r | meshFeasible L n r}

def answer (L : ℝ) := sInf {r | ∃ n : ℕ, 0<n ∧ meshFeasible L n r}
end

open Set Real
theorem main : ∀ L : ℝ, 0 ≤ L →
    answer L ∈ Icc (0:ℝ) 1 ∧ IsLeast {r | 0 ≤ r ∧ feasible L r} (answer L) ∧
    (∀ n : ℕ, 0<n → answer L ≤ meshRadius L n ∧ meshRadius L n ≤ answer L+L/(2*n)) ∧
    (L ≤ 2*π/3 → answer L = (1-L/(2*π))/2) := by
  sorry

end
end OMA.S_mo_22016
