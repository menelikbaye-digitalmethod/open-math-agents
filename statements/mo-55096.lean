import Mathlib

/-! Source: https://mathoverflow.net/questions/55096 -/

namespace OMA.S_mo_55096

def finer {X : Type*} (d e : MetricSpace X) : Prop :=
  ∀ x, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ y, d.dist x y < δ → e.dist x y < ε

def routeCost {X : Type*} (d e : MetricSpace X) (x y : X) (via : List X) : ℝ :=
  (List.zipWith (fun a b => min (d.dist a b) (e.dist a b)) (x :: via) (via ++ [y])).sum

theorem main : ∀ (X : Type) (d e : MetricSpace X), ∃ m j : MetricSpace X,
    (∀ x y, m.dist x y = sInf (Set.range (routeCost d e x y))) ∧
    (∀ x y, j.dist x y = max (d.dist x y) (e.dist x y)) ∧
    finer d m ∧ finer e m ∧ (∀ k, finer d k → finer e k → finer m k) ∧
    finer j d ∧ finer j e ∧ (∀ k, finer k d → finer k e → finer k j) := by sorry

end OMA.S_mo_55096
