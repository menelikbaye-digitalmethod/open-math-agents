import Mathlib

namespace OMA.S_arxiv_2003_02679

open scoped BigOperators

/--
Luis Ferroni, *On the Ehrhart Polynomial of Minimal Matroids*, Proposition 6.1
(https://arxiv.org/abs/2003.02679).

Count the allocations of n indistinguishable balls into k+1 labelled boxes
with nonincreasing capacities when n is at least the sum of all capacities
except that of the last box. The allocations are counted by choosing the
k separators in the stars-and-bars description of the empty spaces.
The binomial count is zero when there is a negative number of empty spaces.
-/
theorem main : ∀ (k n : ℕ) (c : Fin (k + 1) → ℕ),
    Antitone c → (∑ i : Fin k, c i.castSucc) ≤ n →
    Nat.card {a : Fin (k + 1) → ℕ // (∀ i, a i ≤ c i) ∧ ∑ i, a i = n} =
      if n ≤ (∑ i, c i) then (k + ((∑ i, c i) - n)).choose k else 0 := by sorry

end OMA.S_arxiv_2003_02679
