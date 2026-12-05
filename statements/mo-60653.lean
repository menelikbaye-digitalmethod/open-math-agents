import Mathlib
/-! # Connectivity in random points on a grid using a rope of fixed length
https://mathoverflow.net/questions/60653

A lower bound from capturing the sample in a rectangular subgrid. Rope networks
are finite connected unions of straight segments, allowing arbitrary junctions.
-/
namespace OMA.S_mo_60653
abbrev Plane := EuclideanSpace ℝ (Fin 2)
noncomputable def pos (p : ℕ × ℕ) : Plane := !₂[(p.1 : ℝ), (p.2 : ℝ)]
def box (l b : ℕ) := (Finset.range l) ×ˢ (Finset.range b)
noncomputable def feasible (s : Finset (ℕ × ℕ)) (n : ℝ) : Prop :=
  ∃ e : Finset (Plane × Plane), (∑ p ∈ e, dist p.1 p.2) ≤ n ∧
    IsConnected (⋃ p ∈ (e : Set (Plane × Plane)), segment ℝ p.1 p.2) ∧
    ∀ x ∈ s, pos x ∈ ⋃ p ∈ (e : Set (Plane × Plane)), segment ℝ p.1 p.2
noncomputable def prob (l b k : ℕ) (n : ℝ) : ℝ := by
  classical
  exact (((box l b).powersetCard k).filter (fun s => feasible s n)).card / (Nat.choose (l*b) k : ℝ)
theorem main : ∀ l b k a c : ℕ, ∀ n : ℝ, 0 < k → k ≤ l*b → 0 < a → a ≤ l → 0 < c → c ≤ b →
    ((a-1 : ℕ) : ℝ) * c + (c-1 : ℕ) ≤ n →
    (Nat.choose (a*c) k : ℝ) / Nat.choose (l*b) k ≤ prob l b k n := by sorry
end OMA.S_mo_60653
