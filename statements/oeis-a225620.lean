import Mathlib

/-!
# A225620: Indices of partitions in the table of compositions of A228351.

Source: https://oeis.org/A225620
Credit: @timlantin

Two conjectures of Mikhail Kurkov on this entry (Oct 21 2023 comment, Oct 20 2023 formula):

(C1) This sequence is a sorted version of b(n) where b(2^k) = 2^k for k >= 0,
     b(n) = A080100(n)*(2*b(A053645(n)) + 1) otherwise.
(C2) a(A000070(m) - k) = 2^m - A228354(k) for m > 0, 0 < k <= A000041(m).

Reading of the source:
* A228351: the k-th composition (k >= 1) is obtained from the positions of the 1's in the reversed
  binary expansion of k, prepending 0 and taking first differences (Gus Wiseman's comment there).
  `comp` is the Haskell program of that entry, which computes exactly this:
  row n = A001511(n) : row (n div 2^A001511(n)), with A001511(n) = 1 + (2-adic valuation of n).
  For instance comp 58 = [2, 2, 1, 1] (58 = 111010 in base 2), as in the example of A225620.
* A225620 (offset 1): the increasing sequence of the indices k >= 1 whose composition is a
  partition, that is weakly decreasing (A228351: indices of weakly decreasing rows are A225620).
  So `a n = Nat.nth IsPartitionIndex (n - 1)`; a(1), a(2), ... = 1, 2, 3, 4, 6, 7, 8, 10, 12, ...
* (C1) A080100(n) = 2^(number of 0's in the binary expansion of n) and
  A053645(n) = n - 2^floor(log_2 n). `b` is defined for n >= 1 (the value `b 0 = 0` is junk and is
  never used). The phrase sorted version is read as: b is injective on the positive integers and
  a(n) is the n-th smallest value of b, so that a is the increasing enumeration of the values of b.
* (C2) A000041(m) is the number of partitions of m, `Fintype.card (Nat.Partition m)`, and
  A000070(m) = Sum_{j=0..m} A000041(j) (offset 0). Since 0 < k <= A000041(m) < A000070(m), the index
  A000070(m) - k is at least 1; the right-hand side is an integer subtraction.
* A228354 (offset 1): indices (k) of partitions in the list of compositions of j in colexicographic
  order, if 1 <= k <= 2^(j-1), j >= 1. The list of compositions of j in colexicographic order is
  A228525: compositions are compared as lists of parts read from the last part to the first
  (for j = 4: 1111, 211, 121, 31, 112, 22, 13, 4). `colexIndex c` is the 1-based position of c in
  that list, and a composition is a partition when its parts are weakly decreasing (211, 31, 22, 4).
  `A228354 k` is the k-th smallest such index, over all j >= 1: 1, 2, 4, 6, 8, 12, 16, 22, ...
* Checked numerically: (C1) for all values below 2^20, (C2) for all m <= 13 (372 cases).
-/

namespace OMA.S_oeis_a225620

/-- The k-th composition in the list A228351 (the empty list for k = 0). -/
def comp : ℕ → List ℕ
  | 0 => []
  | (n + 1) =>
    (padicValNat 2 (n + 1) + 1) :: comp ((n + 1) / 2 ^ (padicValNat 2 (n + 1) + 1))
decreasing_by exact Nat.div_lt_self (Nat.succ_pos n) (Nat.one_lt_two_pow (Nat.succ_ne_zero _))

/-- k >= 1 is the index of a partition: the k-th composition of A228351 is weakly decreasing. -/
def IsPartitionIndex (k : ℕ) : Prop :=
  0 < k ∧ (comp k).Pairwise (fun x y => y ≤ x)

/-- A225620, offset 1. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth IsPartitionIndex (n - 1)

/-- The sequence b of (C1): b(2^k) = 2^k, and otherwise
b(n) = 2^(number of 0's in binary n) * (2 * b(n - 2^floor(log_2 n)) + 1). -/
def b (n : ℕ) : ℕ :=
  if h : n = 0 then 0
  else if n = 2 ^ Nat.log 2 n then n
  else 2 ^ (Nat.digits 2 n).count 0 * (2 * b (n - 2 ^ Nat.log 2 n) + 1)
termination_by n
decreasing_by
  have := Nat.two_pow_pos (Nat.log 2 n)
  omega

/-- A000070(m) = Sum_{j=0..m} A000041(j). -/
def A000070 (m : ℕ) : ℕ := ∑ j ∈ Finset.range (m + 1), Fintype.card (Nat.Partition j)

/-- The 1-based position of the composition c of j in the list of the compositions of j in
colexicographic order (A228525). -/
noncomputable def colexIndex {j : ℕ} (c : Composition j) : ℕ :=
  (Finset.univ.filter (fun d : Composition j => d.blocks.reverse < c.blocks.reverse)).card + 1

/-- i is the index of a partition in the list of compositions of some j >= 1 in colexicographic
order, with 1 <= i <= 2^(j-1). -/
def IsColexPartitionIndex (i : ℕ) : Prop :=
  ∃ j : ℕ, 1 ≤ j ∧ 1 ≤ i ∧ i ≤ 2 ^ (j - 1) ∧
    ∃ c : Composition j, colexIndex c = i ∧ c.blocks.Pairwise (fun x y => y ≤ x)

/-- A228354, offset 1. -/
noncomputable def A228354 (k : ℕ) : ℕ := Nat.nth IsColexPartitionIndex (k - 1)

theorem main :
    -- (C1) a is the sorted version of b
    (Set.InjOn b (Set.Ioi 0) ∧
      ∀ n : ℕ, 1 ≤ n → a n = Nat.nth (fun x => ∃ i : ℕ, 0 < i ∧ b i = x) (n - 1)) ∧
    -- (C2)
    (∀ m k : ℕ, 0 < m → 0 < k → k ≤ Fintype.card (Nat.Partition m) →
      (a (A000070 m - k) : ℤ) = 2 ^ m - A228354 k) := by
  sorry

end OMA.S_oeis_a225620
