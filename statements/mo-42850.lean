import Mathlib

/-!
# Formulate edge length problem as convex optimization problem

Source: https://mathoverflow.net/questions/42850
Credit: @marcusbuffett
-/

namespace OMA.S_mo_42850

open scoped BigOperators

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def fits {n : ℕ} (left right p : Fin (n+1) → Plane) : Prop :=
  ∀ i, ∃ s ∈ Set.Icc (0 : ℝ) 1, p i = (1-s) • left i + s • right i

noncomputable def edgeLength {n : ℕ} (p : Fin (n+1) → Plane) (i : Fin n) : ℝ :=
  dist (p i.castSucc) (p i.succ)

def bounded {n : ℕ} (left right p : Fin (n+1) → Plane) (t : ℝ) : Prop :=
  fits left right p ∧ ∀ i, edgeLength p i ≤ t

def minimax {n : ℕ} (left right : Fin (n+1) → Plane)
    (q : (Fin (n+1) → Plane) × ℝ) : Prop :=
  bounded left right q.1 q.2 ∧
    ∀ p t, bounded left right p t → q.2 ≤ t

def critical {n : ℕ} (left right p : Fin (n+1) → Plane) (t : ℝ) : Prop :=
  fits left right p ∧ (∀ i, edgeLength p i = t) ∧
    ∀ other, bounded left right other t → ∀ i, edgeLength other i = t

/-- Is uniqueness for the maximum-edge-length minimization problem
equivalent to existence of an equilateral, Pareto-optimal path? -/
theorem main :
    ∀ (n : ℕ), 0 < n → ∀ (left right : Fin (n+1) → Plane),
      (∀ i, i ≠ 0 → i ≠ Fin.last n → left i ≠ right i) →
      ((∃! q, minimax left right q) ↔ ∃ p t, critical left right p t) := by
  sorry

end OMA.S_mo_42850
