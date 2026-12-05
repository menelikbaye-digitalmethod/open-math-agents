import Mathlib

/-!
# A080070: symmetric terms of an iterated reflect-plant-reflect sequence of plane trees

Source: https://oeis.org/A080070 (see also A080067, A080068, A057164, A057163, A057548, A123050)

A080070 lists, as binary words, the parenthesizations obtained by simple iteration starting from
the empty parenthesization, where each successive one is obtained from the previous by
(1) reflecting it as a general (rooted plane) tree (A057164), (2) adding an extra stem below the
root (A057548: `w ↦ 1 w 0`), and (3) reflecting the underlying binary tree (A057163). So
A080068(n+1) = A080067(A080068(n)) with A080067 = A057163 ∘ A057548 ∘ A057164. The terms begin
`(empty), 10, 1010, 101100, 10110010, 1011100100, ...`.

The entry (Antti Karttunen) conjectures: only the terms in positions 0, 1, 2 and 4 are symmetric,
i.e. A057164(A080068(n)) = A080068(n) only for `n ∈ {0, 1, 2, 4}` (checked up to `n = 404631`).
If true, the formula given in A123050 is exact. `main` states this conjecture as an equivalence:
the `n`-th term is a symmetric general tree if and only if `n ∈ {0, 1, 2, 4}` (the `if` direction
is a finite check; the content is the `only if` direction).

Encoding:
* `BT` is a binary tree; its parenthesization (Dyck word, `true` = `1` = up, `false` = `0` =
  down) is `word leaf = []`, `word (node l r) = 1 (word l) 0 (word r)`, the standard
  correspondence used by A014486. As a general tree (forest), `node l r` is the forest whose first
  tree has the forest `l` as its children, followed by the forest `r`.
* `mirror` swaps left and right subtrees everywhere (A057163).
* `plant t = node t leaf` has word `1 (word t) 0` (A057548).
* `refl` is reflection of the general tree (A057164): reverse the forest and reflect every tree
  recursively (`fappend` concatenates forests). Its word is the reverse-complement of the
  original word: `word (refl t) = reverse (map not (word t))`, which was checked on all binary
  trees of height at most 3.
* Symmetry of a term as a general tree is stated directly on its Dyck word: the word equals its
  own reverse-complement.
The definition reproduces the listed terms of A080070.
-/

namespace OMA.S_oeis_a080070

/-- Binary trees. -/
inductive BT
  | leaf : BT
  | node : BT → BT → BT

namespace BT

/-- The Dyck word (parenthesization) of a binary tree; `true` is `1`, `false` is `0`. -/
def word : BT → List Bool
  | leaf => []
  | node l r => true :: word l ++ false :: word r

/-- Reflection of the binary tree (A057163). -/
def mirror : BT → BT
  | leaf => leaf
  | node l r => node (mirror r) (mirror l)

/-- Concatenation of the forests encoded by two binary trees. -/
def fappend : BT → BT → BT
  | leaf, b => b
  | node l r, b => node l (fappend r b)

/-- Reflection as a general tree / forest (A057164). -/
def refl : BT → BT
  | leaf => leaf
  | node l r => fappend (refl r) (node (refl l) leaf)

end BT

/-- The terms of A080068 / A080070 as binary trees: start from the empty tree; each step reflects
as a general tree, plants a new root stem, and reflects the binary tree. -/
def seqT : ℕ → BT
  | 0 => BT.leaf
  | n + 1 => BT.mirror (BT.node (BT.refl (seqT n)) BT.leaf)

theorem main : ∀ n : ℕ,
    ((seqT n).word.map not).reverse = (seqT n).word ↔ n ∈ ({0, 1, 2, 4} : Finset ℕ) := by
  sorry

end OMA.S_oeis_a080070
