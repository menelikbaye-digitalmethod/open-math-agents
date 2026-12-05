import Mathlib

/-!
# Greedy subset of {1..n} with no two distinct elements summing to a square

Question: what is the size of a largest subset A of {1, ..., n} such that x + y is never a perfect
square for distinct x, y in A? The asker runs the greedy algorithm (take 1; take each later
integer if its sum with every integer already taken is not a perfect square), reports the first
terms 1, 2, 4, 6, 9, 11, 13, 17, 18, 20, ... and the sizes 31 for n = 100, 221 for n = 1000,
and 845 for n = 4000 (the last one is not formalized).

Formalized here: the greedy algorithm exactly as described (`greedy n` is the list of chosen
integers among 1..n, in increasing order) and the reported computations: the first ten terms and
the sizes for n = 100 and 1000. The question about the size of a maximum such subset
(estimates, asymptotics) is NOT formalized.

Source: https://mathoverflow.net/questions/455042
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_455042

/-- `sqSum x y` holds when `x + y` is a perfect square. -/
def sqSum (x y : ℕ) : Bool := Nat.sqrt (x + y) * Nat.sqrt (x + y) == x + y

/-- Greedy list: process `1, ..., n` in order; keep `k` if `k + x` is not a square for any
already kept `x`. -/
def greedy (n : ℕ) : List ℕ :=
  (List.range n).foldl
    (fun L i => if L.all (fun x => !sqSum x (i + 1)) then L ++ [i + 1] else L) []

theorem main :
    (greedy 20 = [1, 2, 4, 6, 9, 11, 13, 17, 18, 20]) ∧
    (greedy 100).length = 31 ∧ (greedy 1000).length = 221 := by
  sorry

end OMA.S_mo_455042
