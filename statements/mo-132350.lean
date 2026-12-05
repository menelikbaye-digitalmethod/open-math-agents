import Mathlib
/-! # Rectangology and squareology
https://mathoverflow.net/questions/132350

The stated intersection bound for parallel-sided squares, with the positive-area
and boundary-inclusive interpretations distinguished.
-/
namespace OMA.S_mo_132350
structure Sq where
  x : ℝ
  y : ℝ
  r : ℝ
  pos : 0 < r

def hit (a b : Sq) : Prop := |a.x-b.x| < a.r+b.r ∧ |a.y-b.y| < a.r+b.r

def touch (a b : Sq) : Prop := |a.x-b.x| ≤ a.r+b.r ∧ |a.y-b.y| ≤ a.r+b.r

def Bound (rel : Sq → Sq → Prop) := ∀ (n : ℕ) (a : Sq) (s : Fin n → Sq),
  (∀ i, a.r ≤ (s i).r ∧ rel a (s i)) → (∀ i j, i ≠ j → ¬hit (s i) (s j)) → n ≤ 4

theorem main : Bound hit ∧ ¬Bound touch := by sorry
end OMA.S_mo_132350
