import Mathlib

/-! # Does this planar graph property have a name, and what does it imply?
https://mathoverflow.net/questions/70739

A consequence of the quadratic isoperimetric hypothesis: every balanced
simple cycle separator has order at least a constant times √V. We use a
straight-line plane drawing, counting only vertices strictly on each side.
-/
namespace OMA.S_mo_70739
abbrev Plane := ℝ × ℝ
variable {α : Type*} [Fintype α] [DecidableEq α]

def support (p : α → Plane) (l : List α) : Set Plane :=
  ⋃ e ∈ (l.zip (l.drop 1)), segment ℝ (p e.1) (p e.2)

/-- A two-sided simple circuit; the closed walk's support is exactly the
boundary omitted by its two complementary regions. -/
structure Cut (G : SimpleGraph α) (p : α → Plane) where
  base : α
  walk : G.Walk base base
  cycle : walk.IsCycle
  left : Set Plane
  right : Set Plane
  left_open : IsOpen left
  right_open : IsOpen right
  left_conn : IsConnected left
  right_conn : IsConnected right
  disj : Disjoint left right
  cover : left ∪ right = (support p walk.support)ᶜ

noncomputable def count (p : α → Plane) (s : Set Plane) : ℕ := by
  classical
  exact (Finset.univ.filter (fun x => p x ∈ s)).card

theorem main : ∀ (G : SimpleGraph α) (p : α → Plane), Function.Injective p →
  (∀ a b x, G.Adj a b → p x ∈ segment ℝ (p a) (p b) → x = a ∨ x = b) →
  (∀ a b d e, G.Adj a b → G.Adj d e → a ≠ d → a ≠ e → b ≠ d → b ≠ e →
    Disjoint (segment ℝ (p a) (p b)) (segment ℝ (p d) (p e))) →
  ∀ c : ℝ, 0 < c →
  (∀ K : Cut G p, c * min (count p K.left : ℝ) (count p K.right : ℝ) ≤ (K.walk.length : ℝ)^2) →
  ∀ K : Cut G p, 3 * count p K.left ≤ 2 * Fintype.card α →
    3 * count p K.right ≤ 2 * Fintype.card α →
    min (1/6 : ℝ) (Real.sqrt (c/6)) * Real.sqrt (Fintype.card α) ≤ K.walk.length := by sorry
end OMA.S_mo_70739
