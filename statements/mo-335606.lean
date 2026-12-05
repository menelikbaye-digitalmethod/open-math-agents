import Mathlib

/-!
# Expander graphs with many 4-cycles

Source: https://mathoverflow.net/questions/335606
Credit: @marcusbuffett

Use vertex expansion and allow the degree to grow. For each n at least
three, take the Cayley graph of the product of the cyclic groups of
orders two and n, with generators whose first coordinate is nonzero.
Every nonbacktracking two-edge path extends to a four-cycle that avoids
both trivial pairings specified in the question. Every nonempty set of
at most half the vertices has at least its own size in external neighbors.
-/

open Set

namespace OMA.S_mo_335606

abbrev Vertex (n : ℕ) := ZMod 2 × ZMod n

def adjacent {n : ℕ} (x y : Vertex n) : Prop := x.1 ≠ y.1

def boundary {n : ℕ} (S : Set (Vertex n)) : Set (Vertex n) :=
  {y | y ∉ S ∧ ∃ x ∈ S, adjacent x y}

theorem main : ∀ n : ℕ, 3 ≤ n →
    (∀ S : Set (Vertex n), S.Nonempty → S.ncard ≤ n → S.ncard ≤ (boundary S).ncard) ∧
    (∀ x y z : Vertex n, adjacent x y → adjacent y z → x ≠ z →
      ∃ w : Vertex n, w ≠ y ∧ adjacent x w ∧ adjacent w z ∧
        (y - x) + (z - y) = (w - x) + (z - w) ∧
        w - x ≠ y - x ∧ w - x ≠ z - y) := by
  sorry

end OMA.S_mo_335606
