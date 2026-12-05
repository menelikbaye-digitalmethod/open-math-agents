import Mathlib

/-!
# A299037: a(n) is the number of rooted binary trees with minimal Sackin index and n leaves.

Source: https://oeis.org/A299037
Credit: @timlantin

Conjectures (Omar E. Pol, comments of Feb 02 2018 and Mar 01 2018 in the entry). The sequence is
written as an irregular triangle read by rows, the row lengths being the terms of A011782
(1, 1, 2, 4, 8, ...):

    1;
    1;
    1, 1;
    1, 2, 1,  1;
    1, 3, 3,  5,  3,  3,  1,  1;
    1, 4, 6, 14, 17, 27, 28, 35, 28, 27, 17, 14, 6, 4, 1, 1;

* Conjecture 1: column 3 gives the nonzero terms of A000217.
* Conjecture 2: column 4 gives the nonzero terms of A000330.
* Conjecture 3: column 5 gives the nonzero terms of A212415.
* Conjecture 4: row sums give 1 together with A006893.

`main` is the conjunction of Conjectures 1 to 4.

Reading of the source:
* Trees. A rooted binary tree is a rooted tree in which every vertex has 0 or 2 children; trees
  are counted up to isomorphism of rooted trees, the children of a vertex being unordered (the
  entry is cross-referenced to A001190, and a(6) = 2, a(10) = 3 force this reading; the ordered
  count is the different sequence A345135). `BT` carries an order on the children and `Iso`
  forgets it; `a n` counts the classes in `Quot Iso`.
* Sackin index: the sum of the depths of the leaves (Fischer, arXiv:1801.10418, Definition 1).
* Triangle (author's comment of Feb 02 2018 in the entry): T(i, j) is defined for i >= 1 and
  1 <= j <= A011782(i-1); rows 1 and 2 contain a 1 each (n = 1 and n = 2 leaves), and row i runs
  over n = 2^(i-2) + 1, ..., 2^(i-1). Hence T(1, 1) = a(1) and T(i, j) = a(2^(i-2) + j) for
  i >= 2 (for i = 2 this is a(2), as in the source).
* Column 3 exists from row 4 on and reads 1, 3, 6, 10, ...: its k-th entry T(k+3, 3) is
  A000217(k), k >= 1. Column 4 also starts in row 4 and reads 1, 5, 14, 30, ...: T(k+3, 4) =
  A000330(k), k >= 1. Column 5 starts in row 5 and reads 3, 17, 55, 135, ...; the nonzero terms
  of A212415 = 0, 0, 3, 17, 55, 135, ... start at index 2, so T(k+3, 5) = A212415(k), k >= 2.
* Row sums are 1, 1, 2, 5, 20, 230, ... and A006893 = 1, 2, 5, 20, 230, 26795, ... has offset 1:
  the sum of row 1 is 1 and the sum of row i is A006893(i-1) for i >= 2.
* A000217 and A000330 are given by their defining closed forms. A212415 is defined in OEIS as the
  number of (w,x,y,z) in {1..n}^4 with w < x >= y <= z; the statement uses the closed form
  (n-1)*n*(n+1)*(5*n+2)/24 listed in that entry. A006893 is given by the recurrence
  a(1) = 1, a(n+1) = a(n)*(a(n)+3)/2 listed in that entry. All divisions are exact.
* Not stated: the two further items of the comment of Mar 01 2018,
    Conjecture 5: T(i,j) has i >= 0 where 'i' is the height of the rooted trees.
    Conjecture 6: For i >= 1, j is the number of leaves minus 2^(i-1).
  These are remarks about how the triangle could be indexed (shifting the row index so that it
  is the height of the trees, and reading j as an excess number of leaves); as worded they make
  no definite claim about the values of the sequence beyond the layout of the triangle fixed
  above, which is the author's own description, so there is nothing further to formalize.
* Checked by brute force (enumeration of all unordered rooted binary trees) for n = 1, ..., 20
  against the data 1, 1, 1, 1, 1, 2, 1, 1, 1, 3, 3, 5, 3, 3, 1, 1, 1, 4, 6, 14.
-/

namespace OMA.S_oeis_a299037

/-- Rooted binary trees: every vertex is a leaf or has exactly two children. The inductive type
orders the two children; the order is forgotten by `Iso` below. -/
inductive BT : Type
  | leaf : BT
  | node : BT → BT → BT
  deriving DecidableEq

/-- Number of leaves. -/
def leaves : BT → ℕ
  | BT.leaf => 1
  | BT.node l r => leaves l + leaves r

/-- Sackin index: the sum of the depths of the leaves. Passing from the two subtrees to the tree
increases the depth of every leaf by one. -/
def sackin : BT → ℕ
  | BT.leaf => 0
  | BT.node l r => sackin l + sackin r + (leaves l + leaves r)

/-- Isomorphism of rooted binary trees as unordered trees: at each vertex the two subtrees are
matched either in the same order or swapped. -/
inductive Iso : BT → BT → Prop
  | leaf : Iso BT.leaf BT.leaf
  | node {l r l' r' : BT} : Iso l l' → Iso r r' → Iso (BT.node l r) (BT.node l' r')
  | swap {l r l' r' : BT} : Iso l r' → Iso r l' → Iso (BT.node l r) (BT.node l' r')

/-- `t` has `n` leaves and its Sackin index is minimal among all rooted binary trees with `n`
leaves. -/
def IsMinSackin (n : ℕ) (t : BT) : Prop :=
  leaves t = n ∧ ∀ s : BT, leaves s = n → sackin t ≤ sackin s

/-- A299037(n): the number of rooted binary trees (up to isomorphism) with `n` leaves and minimal
Sackin index, counted as isomorphism classes, that is as elements of `Quot Iso`. -/
noncomputable def a (n : ℕ) : ℕ :=
  Set.ncard {c : Quot Iso | ∃ t : BT, Quot.mk Iso t = c ∧ IsMinSackin n t}

/-- Length of row `i` of the triangle, `i ≥ 1`: A011782(i - 1), that is 1, 1, 2, 4, 8, ... -/
def rowLen (i : ℕ) : ℕ := if i = 1 then 1 else 2 ^ (i - 2)

/-- The triangle: row 1 is `a 1`; row `i ≥ 2` lists `a n` for `n = 2^(i-2) + 1, ..., 2^(i-1)`,
so `T i j = a (2^(i-2) + j)` for `1 ≤ j ≤ 2^(i-2)`. -/
noncomputable def T (i j : ℕ) : ℕ := if i = 1 then a j else a (2 ^ (i - 2) + j)

/-- A000217, triangular numbers, offset 0: 0, 1, 3, 6, 10, ... -/
def A000217 (n : ℕ) : ℕ := n * (n + 1) / 2

/-- A000330, square pyramidal numbers, offset 0: 0, 1, 5, 14, 30, 55, ... -/
def A000330 (n : ℕ) : ℕ := n * (n + 1) * (2 * n + 1) / 6

/-- A212415, offset 0: 0, 0, 3, 17, 55, 135, 280, ...; closed form
a(n) = (n-1)*n*(n+1)*(5*n+2)/24 from the entry (Bruno Berselli, May 30 2012). -/
def A212415 (n : ℕ) : ℕ := (n - 1) * n * (n + 1) * (5 * n + 2) / 24

/-- A006893, offset 1: 1, 2, 5, 20, 230, 26795, ...; a(1) = 1, a(n+1) = a(n)*(a(n)+3)/2
(formula in the entry). The value at 0 is a dummy. -/
def A006893 : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | (n + 2) => A006893 (n + 1) * (A006893 (n + 1) + 3) / 2

theorem main :
    (∀ k : ℕ, 1 ≤ k → T (k + 3) 3 = A000217 k) ∧
    (∀ k : ℕ, 1 ≤ k → T (k + 3) 4 = A000330 k) ∧
    (∀ k : ℕ, 2 ≤ k → T (k + 3) 5 = A212415 k) ∧
    (∀ i : ℕ, 1 ≤ i →
      ∑ j ∈ Finset.Icc 1 (rowLen i), T i j = if i = 1 then 1 else A006893 (i - 1)) := by
  sorry

end OMA.S_oeis_a299037
