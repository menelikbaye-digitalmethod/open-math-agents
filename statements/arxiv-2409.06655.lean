import Mathlib

/-!
# Score changes in the Hurwitz correlator algorithm

Norman Do, Jian He, and Heath Robertson, *The structure of Hurwitz numbers
with fixed ramification profile and varying genus*, Lemma 3.8.
https://arxiv.org/abs/2409.06655

The score sums the accumulated commutator indices, subtracts the sum of
the second operator indices, and adds the determinants of ordered pairs.
Merging the adjacent pair preserves the score. Passing the rightmost
positive operator past its neighbor lowers the score by twice a positive
integer, so neither move increases the score or changes its parity.
-/

namespace OMA.S_arxiv_2409_06655

def bracket (x y : ℤ × ℤ) : ℤ := x.1 * y.2 - y.1 * x.2

def pairSum : List (ℤ × ℤ) → ℤ
  | [] => 0
  | x :: xs => (xs.map (bracket x)).sum + pairSum xs

def score (k : ℤ) (xs : List (ℤ × ℤ)) : ℤ :=
  k - (xs.map Prod.snd).sum + pairSum xs

theorem main : ∀ (k : ℤ) (l r : List (ℤ × ℤ)) (x y : ℤ × ℤ),
    0 < x.1 → 0 < x.2 → y.1 ≤ 0 → 0 ≤ y.2 → (0 ≤ y.1 → 0 < y.2) →
    score (k + bracket x y) (l ++ (x + y) :: r) = score k (l ++ x :: y :: r) ∧
    ∃ t : ℤ, 0 < t ∧
      score k (l ++ y :: x :: r) = score k (l ++ x :: y :: r) - 2 * t := by
  sorry

end OMA.S_arxiv_2409_06655
