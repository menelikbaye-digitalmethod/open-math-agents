import Mathlib

/-!
# Around the Erdős-Ginzburg-Ziv theorem

Source: https://mathoverflow.net/questions/383872
Credit: @faddat

The question: For any positive integers k_1 ≤ k_2 ≤ ... ≤ k_n, the following two statements are
equivalent:
Statement 1: Every integer in the range [0, k_1 + ... + k_n] is representable as a sum of some
of the k_i (without repetitions);
Statement 2: Every set of k_1 + ... + k_n integers can be partitioned into n subsets such that
for each i in [n], the i-th subset contains k_i elements and the sum of these elements is
divisible by k_i.
The equivalence is not difficult to prove using the Erdős-Ginzburg-Ziv theorem, but I wonder
whether there is a direct combinatorial argument ...

The precise claim formalised here is the asserted equivalence of Statement 1 and Statement 2
(the request for a proof avoiding the Erdős-Ginzburg-Ziv theorem is a question about proof
methods and is not part of the statement).

Modelling choices:
* The tuple (k_1, ..., k_n) is a function `k : ℕ → ℕ` read on the indices `0, ..., n - 1`
  (`Finset.range n`); the hypotheses say these n values are positive and non-decreasing. Values
  of `k` at indices `≥ n` play no role.
* Statement 1: every natural number `m ≤ k_1 + ... + k_n` equals `∑ i ∈ T, k i` for some set of
  indices `T ⊆ Finset.range n` (a sum of some of the k_i, each index used at most once).
* Statement 2: a set of `k_1 + ... + k_n` integers is a `Finset ℤ` of that cardinality (so its
  elements are distinct). A partition into n subsets indexed by `i < n` is given by a labelling
  `f : ℤ → ℕ` sending every element of the set to a label `< n`; the i-th subset is the set of
  elements with label `i`. These subsets are automatically pairwise disjoint and cover the set.
  The i-th subset must have `k i` elements and its sum must be divisible by `k i`.
-/

namespace OMA.S_mo_383872

/-- For positive integers `k_1 ≤ ... ≤ k_n`: every integer in `[0, k_1 + ... + k_n]` is a
subset sum of the `k_i` if and only if every set of `k_1 + ... + k_n` integers can be partitioned
into parts of sizes `k_i` whose sums are divisible by `k_i`. -/
theorem main : ∀ (n : ℕ) (k : ℕ → ℕ), (∀ i < n, 0 < k i) →
    (∀ i j, i ≤ j → j < n → k i ≤ k j) →
    ((∀ m : ℕ, m ≤ ∑ i ∈ Finset.range n, k i →
        ∃ T ⊆ Finset.range n, ∑ i ∈ T, k i = m) ↔
     (∀ A : Finset ℤ, A.card = ∑ i ∈ Finset.range n, k i →
        ∃ f : ℤ → ℕ, (∀ x ∈ A, f x < n) ∧ ∀ i < n,
          (A.filter (fun x => f x = i)).card = k i ∧
          ((k i : ℕ) : ℤ) ∣ ∑ x ∈ A.filter (fun x => f x = i), x)) := by
  sorry

end OMA.S_mo_383872
