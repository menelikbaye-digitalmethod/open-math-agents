import Mathlib

open scoped BigOperators

namespace OMA.S_oeis_a214979

/-- The Lucas numbers with their ordinary indices. -/
def lucas : ℕ → ℕ
  | 0 => 2
  | 1 => 1
  | n + 2 => lucas (n + 1) + lucas n

/-- Greedy summand count for a list of distinct weights in descending order. -/
def greedyCount (n : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: rest =>
    if a ≤ n then 1 + greedyCount (n - a) rest else greedyCount n rest

/-- A prefix of the Lucas numbers large enough to represent `n`, ordered
by decreasing value. The initial Lucas values 2 and 1 are in this order. -/
def lucasWeights (n : ℕ) : List ℕ :=
  ((List.range n).map (fun i => lucas (i + 2))).reverse ++ [2, 1]

def lucasTotal (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), greedyCount k (lucasWeights k)

def fibonacciTotal (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), (Nat.zeckendorf k).length

/-- Kimberling's two conjectures on the cumulative greedy Lucas and
Zeckendorf summand counts.
Source: https://oeis.org/A214979 and https://cs.uwaterloo.ca/journals/JIS/VOL23/Kimberling/kimber12.pdf -/
theorem main :
    (∀ n : ℕ, lucasTotal n ≤ fibonacciTotal n) ∧
    Set.Infinite {n : ℕ | 0 < n ∧ lucasTotal n = fibonacciTotal n} := by
  sorry

end OMA.S_oeis_a214979
