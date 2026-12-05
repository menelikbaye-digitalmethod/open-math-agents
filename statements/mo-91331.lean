import Mathlib

namespace OMA.S_mo_91331

open Finset

/-- The exact maximum returned by processing candidates in order, from the unused points. -/
def packingRec {X : Type} [DecidableEq X] : List (Finset X) → Finset X → ℕ
  | [], _ => 0
  | a :: rest, s => if a ⊆ s then
      max (packingRec rest s) (packingRec rest (s \ a) + 1)
    else packingRec rest s

def admissible {X : Type} [MetricSpace X] (k : ℕ) (α : ℝ) (exactDiameter : Bool)
    (a : Finset X) : Prop :=
  a.card = k ∧ (∀ x ∈ a, ∀ y ∈ a, dist x y ≤ α) ∧
    (exactDiameter = true → Metric.diam (a : Set X) = α)

noncomputable def candidates {X : Type} [MetricSpace X] [Fintype X]
    (k : ℕ) (α : ℝ) (exactDiameter : Bool) : Finset (Finset X) := by
  classical
  exact univ.filter (admissible k α exactDiameter)

theorem main : ∀ (X : Type) [MetricSpace X] [Fintype X] [DecidableEq X]
    (k : ℕ) (α : ℝ), 0 < k → α < Metric.diam (Set.univ : Set X) →
    ∀ exactDiameter : Bool,
    (∀ x : X, ∃ a : Finset X, x ∈ a ∧ admissible k α exactDiameter a) →
      IsGreatest {m : ℕ | ∃ P : Finset (Finset X), P.card = m ∧
        (∀ a ∈ P, admissible k α exactDiameter a) ∧
        (P : Set (Finset X)).PairwiseDisjoint id}
        (packingRec (candidates (X := X) k α exactDiameter).toList univ) := by
  sorry

end OMA.S_mo_91331
