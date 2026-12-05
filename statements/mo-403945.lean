import Mathlib

/-!
# Integer sequences with unique k-subset sums

Source: https://mathoverflow.net/questions/403945
Problem posted on MathOverflow (CC BY-SA 4.0).

Start with M_0 = {1, ..., k}. Given M_i, let n be the least positive integer such that no sum
of k elements of M_i equals a sum of k - 1 elements of M_i plus n, and set M_(i+1) = M_i ∪ {n}.
The question asks, for k = 2, whether M_i is the set of the first Fibonacci numbers.

The answer is no: for k = 2 the added elements are 3, 5, 8, 13, 21 and then 30, which is not a
Fibonacci number (the sequence is OEIS A011185, as an answer on the thread observed).
-/

namespace OMA.S_mo_403945

/-- The sums of the `k`-element subsets of `M`. -/
def subsetSums (M : Finset ℕ) (k : ℕ) : Finset ℕ :=
  (M.powersetCard k).image (fun s => s.sum id)

/-- `n` may be added to `M`: it is positive and no `k`-subset sum of `M` equals a
`(k - 1)`-subset sum of `M` plus `n`. -/
def Admissible (M : Finset ℕ) (k n : ℕ) : Prop :=
  0 < n ∧ Disjoint (subsetSums M k) ((subsetSums M (k - 1)).image (· + n))

/-- The sets `M_i`: `M_0 = {1, ..., k}` and `M_(i+1)` adds the least admissible `n`. -/
noncomputable def seq (k : ℕ) : ℕ → Finset ℕ
  | 0 => Finset.Icc 1 k
  | i + 1 => insert (sInf {n | Admissible (seq k i) k n}) (seq k i)

/-- For `k = 2` the sets `M_i` do not consist of Fibonacci numbers only. -/
theorem main : ¬ ∀ i, ∀ x ∈ seq 2 i, ∃ j, x = Nat.fib j := by sorry

end OMA.S_mo_403945
