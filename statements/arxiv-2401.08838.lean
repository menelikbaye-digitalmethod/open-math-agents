import Mathlib

/-!
# The binary echelon tree uniquely maximizes the stairs2 index

Source: B. Currie, K. Wicke, On the maximum value of the stairs2 index,
https://arxiv.org/abs/2401.08838 (2024).
Credit: @marcusbuffett

The abstract recalls that the maximum value and the maximal trees of the stairs2 balance index
for leaf numbers that are not powers of two were an open problem in the literature (Fischer et
al., Tree balance indices), and shows that for all leaf numbers there is a unique rooted binary
tree maximizing the stairs2 index. This is Theorem 1 of the paper: for every `n ≥ 1` the binary
echelon tree `T_n^BE` is the only rooted binary tree with `n` leaves of maximum stairs2 index.

Formalization notes:
* `BTree` is the type of rooted binary trees with an order on the two children of every inner
  vertex; `Iso` is isomorphism of rooted binary trees, which forgets that order. A tree is
  determined up to isomorphism, so uniqueness is stated up to `Iso`.
* `stairs2 T` is `0` when `T` has one leaf and otherwise the mean, over the inner vertices `v`
  of `T`, of `min (n_{v_1}, n_{v_2}) / max (n_{v_1}, n_{v_2})`, where `n_{v_1}` and `n_{v_2}` are the
  numbers of leaves below the two children of `v` (Definition 1 of the paper; a tree with
  `n` leaves has `n - 1` inner vertices).
* `fb h` is the fully balanced tree with `2^h` leaves. `be n` is the binary echelon tree with
  `n` leaves: one leaf for `n = 1`, and for `n ≥ 2` the tree whose two maximal pending subtrees
  are `fb (log₂ k)` and `be (n - k)`, where `k = 2 ^ ⌊log₂ (n - 1)⌋` is the unique power of
  two with `n / 2 ≤ k < n`.
-/

namespace OMA.S_arxiv_2401_08838

/-- Rooted binary trees, with ordered children. -/
inductive BTree
  | leaf : BTree
  | node : BTree → BTree → BTree

namespace BTree

/-- The number of leaves. -/
def leaves : BTree → ℕ
  | leaf => 1
  | node l r => leaves l + leaves r

/-- The sum, over all inner vertices, of the ratio between the leaf numbers of the smaller and
the larger of its two pending subtrees. -/
def ratioSum : BTree → ℚ
  | leaf => 0
  | node l r => ratioSum l + ratioSum r +
      (min (leaves l) (leaves r) : ℕ) / (max (leaves l) (leaves r) : ℕ)

/-- The stairs2 index. -/
def stairs2 (T : BTree) : ℚ :=
  if T.leaves ≤ 1 then 0 else T.ratioSum / ((T.leaves : ℚ) - 1)

/-- Isomorphism of rooted binary trees: the two children of an inner vertex are unordered. -/
inductive Iso : BTree → BTree → Prop
  | leaf : Iso leaf leaf
  | node {l r l' r' : BTree} : Iso l l' → Iso r r' → Iso (node l r) (node l' r')
  | swap {l r l' r' : BTree} : Iso l r' → Iso r l' → Iso (node l r) (node l' r')

/-- The fully balanced tree of height `h`. -/
def fb : ℕ → BTree
  | 0 => leaf
  | h + 1 => node (fb h) (fb h)

/-- The binary echelon tree with `n` leaves (`n ≥ 1`). -/
def be (n : ℕ) : BTree :=
  if h : n ≤ 1 then leaf
  else node (fb (Nat.log 2 (n - 1))) (be (n - 2 ^ Nat.log 2 (n - 1)))
termination_by n
decreasing_by exact Nat.sub_lt (by omega) (Nat.two_pow_pos _)

end BTree

open BTree

/-- Theorem 1 of the source: for every `n ≥ 1`, the binary echelon tree on `n` leaves has
maximum stairs2 index among rooted binary trees with `n` leaves, and every rooted binary tree with
`n` leaves attaining that maximum is isomorphic to it. -/
theorem main : ∀ n : ℕ, 1 ≤ n →
    (be n).leaves = n ∧
      ∀ T : BTree, T.leaves = n →
        T.stairs2 ≤ (be n).stairs2 ∧ (T.stairs2 = (be n).stairs2 → Iso T (be n)) := by
  sorry

end OMA.S_arxiv_2401_08838
