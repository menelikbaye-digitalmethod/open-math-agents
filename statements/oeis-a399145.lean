import Mathlib

namespace OMA.S_oeis_a399145
open Finset

/-- On the unit circle, parameter 1 aligns vertices at 1. Parameter 2 places the
two endpoints of a side at angles ±π/r, so its midpoint lies on the positive real axis. -/
noncomputable def root (L : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / L)

def marker (h i : ℕ) := if h=2 then 2*i+1 else i

def nextV (r i : ℕ) := if i+1 < r then i+1 else 0

noncomputable def vertex (h r j : ℕ) : ℂ := (root (h*r))^(marker h j)

noncomputable def side (h r j : ℕ) (p : ℂ) : Prop :=
  p∈openSegment ℝ (vertex h r j) (vertex h r (nextV r j))

def orderPairs (N : ℕ) : Finset (ℕ×ℕ) :=
  ((range (N+1)) ×ˢ (range (N+1))).filter (fun t => 3 ≤ t.1 ∧ t.1 < t.2)

def crossingSet (h N : ℕ) : Set ℂ := {p | ∃ m k i j, 3 ≤ m ∧ m < k ∧ k ≤ N ∧
    i < m ∧ j < k ∧ side h m i p ∧ side h k j p}

def noTriple (h : ℕ) : Prop := ∀ m k l i j t, 3 ≤ m → m < k → k < l → i < m → j < k → t < l →
  ∀ p : ℂ, side h m i p → side h k j p → side h l t p → False

/-- Eddie Lin Rui's distinct proper side-crossing and counting conjectures. -/
def Statement : Prop := noTriple 1 ∧ ∀ N : ℕ, 3≤N →
  (crossingSet 1 N).ncard = 2*∑ mk ∈ orderPairs N, (mk.1-mk.1.gcd mk.2)

theorem main : Statement := by sorry
end OMA.S_oeis_a399145
