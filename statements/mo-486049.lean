import Mathlib

/-!
# Number of ways to reverse an order by adjacent swaps with single crossings

Source: https://mathoverflow.net/questions/486049
Credit: @zarnab222-dev

This states the cases 1 <= J <= 5 of the answer to the question. The question asks how many ways
there are to reverse the ordering of J things by repeatedly reversing a nearby (adjacent) pair,
where once a pair has been reversed it may not be reversed again; for J = 3 it finds two ways.
Stated here: for 1 <= J <= 5 that number N(J) satisfies
N(J) * prod_{i < J-1} (2i+1)^(J-1-i) = (J(J-1)/2)!, i.e. Stanley's staircase formula.
Conventions: the things are 0, ..., J-1 listed in the original order as List.range J. A move
swaps two adjacent entries that are still in their original relative order (ascending), which is
exactly a pair that has never been reversed; a sequence of moves is complete when no ascending
adjacent pair is left, i.e. when the order is fully reversed. `ways f l` counts the complete move
sequences from `l` using at most `f` moves; J * J moves are more than the J(J-1)/2 needed.
-/

namespace OMA.S_mo_486049

/-- Swap the entries at positions `i` and `i+1`. -/
def swapAt (l : List ℕ) (i : ℕ) : List ℕ :=
  (l.set i (l.getD (i + 1) 0)).set (i + 1) (l.getD i 0)

/-- Positions `i` whose adjacent pair `(l[i], l[i+1])` is still in original (ascending) order. -/
def ascents (l : List ℕ) : List ℕ :=
  (List.range (l.length - 1)).filter (fun i => decide (l.getD i 0 < l.getD (i + 1) 0))

/-- Number of complete move sequences from `l` with at most `f` moves. -/
def ways : ℕ → List ℕ → ℕ
  | 0, l => if ascents l = [] then 1 else 0
  | f + 1, l =>
    if ascents l = [] then 1 else ((ascents l).map (fun i => ways f (swapAt l i))).sum

theorem main : ∀ J : ℕ, 1 ≤ J → J ≤ 5 →
    ways (J * J) (List.range J) * ∏ i ∈ Finset.range (J - 1), (2 * i + 1) ^ (J - 1 - i) =
      Nat.factorial (J * (J - 1) / 2) := by
  sorry

end OMA.S_mo_486049
