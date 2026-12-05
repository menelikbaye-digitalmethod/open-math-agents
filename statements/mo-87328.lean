import Mathlib
/-! # Bijective proof for bialgebra identity of LR coefficients
https://mathoverflow.net/questions/87328

Each LR coefficient is represented by its set of LR tableaux, a sum by a disjoint union, and a product by a Cartesian product. Rows, columns, and entries are indexed starting at zero. -/
namespace OMA.S_mo_87328
abbrev Part := {p : ℕ → ℕ // Antitone p ∧ ∃ n, ∀ i ≥ n, p i = 0}
def shape (p : Part) : Set (ℕ × ℕ) := {x | x.2 < p.val x.1}
def cells (a c : Part) := shape c \ shape a
def before (x y : ℕ × ℕ) : Prop := x.1 < y.1 ∨ (x.1 = y.1 ∧ y.2 ≤ x.2)
structure LR (a b c : Part) where
  fits : ∀ i, a.val i ≤ c.val i
  entry : cells a c → ℕ
  content : ∀ k, Nat.card {x : cells a c // entry x = k} = b.val k
  rows : ∀ x y, x.val.1 = y.val.1 → x.val.2 ≤ y.val.2 → entry x ≤ entry y
  cols : ∀ x y, x.val.2 = y.val.2 → x.val.1 < y.val.1 → entry x < entry y
  ballot : ∀ (y : cells a c) (k : ℕ), Nat.card {x : cells a c // before x.val y.val ∧ entry x = k+1} ≤ Nat.card {x : cells a c // before x.val y.val ∧ entry x = k}
theorem main : ∀ k l m n : Part, Nonempty ((Σ r, LR k l r × LR m n r) ≃ (Σ s : Part × Part × Part × Part, LR s.1 s.2.1 k × LR s.2.1 s.2.2.1 l × LR s.2.2.1 s.2.2.2 m × LR s.2.2.2 s.1 n)) := by sorry
end OMA.S_mo_87328
