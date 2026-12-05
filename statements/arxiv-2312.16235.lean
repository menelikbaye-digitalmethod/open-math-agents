import Mathlib

/-!
# Are rooted symmetric trees 0-rotatable?

Source: https://arxiv.org/abs/2312.16235 (Rafael I. Rofa, 0-rotatability of classes of rooted
symmetric trees. Are rooted symmetric trees 0-rotatable?, 2023)
Credit: @ivillar

Status: false as stated (counterexample: the tree on six vertices with edges `0-1`, `1-2`, `2-3`,
`3-4`, `3-5`, rooted at `0`, is a rooted symmetric tree, but no graceful labelling gives the
vertex `2` the label `0`), kept as the target of a disproof.

Row text: Based on these results, we conjecture that all spiders are 0-rotatable and raise the
more general question whether all symmetric rooted trees are 0-rotatable.

Definitions, as given in the abstract of the paper.
* A graceful labelling of a tree `T = (V, E)` is a bijective function `f` from `V` to the set
  `{0, 1, ..., |E|}` such that, if the edge `uv` is assigned the value `|f(u) - f(v)|`, then the
  edge labels are distinct numbers of the set `{1, 2, ..., |E|}`.
* A tree is 0-rotatable if for any of its vertices there is a graceful labelling that assigns
  the label `0` to that vertex.
* A rooted symmetric tree is a tree in which all vertices at the same level from the root
  vertex have the same degree.

`main` is the general question of the row (and of the title of the paper), in its positive
form: every rooted symmetric tree is 0-rotatable. The paper proves this for rooted symmetric
trees with at most `3` levels, and for symmetric spiders with legs of length at most `3` and
symmetric banana trees.

Conventions.
* A tree is a `SimpleGraph V` on a finite vertex type `V` with `G.IsTree`. The root is a vertex
  `r`, the level of a vertex `v` is the graph distance `G.dist r v`, and the degree of `v` is
  `G.degree v`.
* `|E|` is the number of edges `Nat.card G.edgeSet`. Labels are natural numbers, and
  `|f(u) - f(v)|` is `Int.natAbs (f u - f v)`, computed in `ℤ`.
* Bijective onto `{0, ..., |E|}`: `f` is injective, takes values at most `|E|`, and takes every
  value `k ≤ |E|`.
* Distinct edge labels: two adjacent pairs `(u, v)` and `(x, y)` with the same label are the same
  edge, that is `(u, v) = (x, y)` or `(u, v) = (y, x)`.
* The spider conjecture of the row. A spider whose legs all have the same length, rooted at its
  centre, is a rooted symmetric tree, so for these spiders the conjecture is a special case of
  `main`. The counterexample above is itself a spider, with legs of lengths `3`, `1` and `1`, so
  the conjecture also fails if spiders with legs of different lengths are allowed. For spiders
  with legs of equal length it is not decided here.
-/

namespace OMA.S_arxiv_2312_16235

/-- `f` is a graceful labelling of `G`: a bijection from the vertices onto `{0, ..., |E|}`
whose edge labels `|f u - f v|` are distinct numbers in `{1, ..., |E|}`. -/
def IsGracefulLabelling {V : Type} (G : SimpleGraph V) (f : V → ℕ) : Prop :=
  Function.Injective f ∧ (∀ v, f v ≤ Nat.card G.edgeSet) ∧
    (∀ k, k ≤ Nat.card G.edgeSet → ∃ v, f v = k) ∧
    (∀ u v, G.Adj u v → 1 ≤ Int.natAbs ((f u : ℤ) - f v) ∧
      Int.natAbs ((f u : ℤ) - f v) ≤ Nat.card G.edgeSet) ∧
    ∀ u v x y, G.Adj u v → G.Adj x y →
      Int.natAbs ((f u : ℤ) - f v) = Int.natAbs ((f x : ℤ) - f y) →
        (u = x ∧ v = y) ∨ (u = y ∧ v = x)

/-- `G` is 0-rotatable: every vertex gets the label `0` in some graceful labelling of `G`. -/
def IsZeroRotatable {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ v, ∃ f : V → ℕ, IsGracefulLabelling G f ∧ f v = 0

/-- `G` is a rooted symmetric tree with root `r`: a tree in which all vertices at the same level
(the same distance from `r`) have the same degree. -/
def IsRootedSymmetricTree {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : V) : Prop :=
  G.IsTree ∧ ∀ u w, G.dist r u = G.dist r w → G.degree u = G.degree w

/-- Every rooted symmetric tree is 0-rotatable (the question of Rofa, 2023). -/
theorem main : ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (r : V),
    IsRootedSymmetricTree G r → IsZeroRotatable G := by
  sorry

end OMA.S_arxiv_2312_16235
