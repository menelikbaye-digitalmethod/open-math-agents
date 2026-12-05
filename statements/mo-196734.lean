import Mathlib

/-!
# Counting increasing trees with at most two children per vertex

Source: https://mathoverflow.net/questions/196734
Credit: MathOverflow question 196734 ("Counting the orderings of outward-directed trees where the
degree of each vertex is 2").

`T` is a finite tree whose edges all point away from a distinguished vertex `v₁`, every vertex
having (out-)degree at most `2`, together with an ordering `f` of the vertices by `1, …, n`
consistent with the edge directions. The question asks for the number of all such trees with all
such orderings. The answer (binary trees with unordered children and increasing labels, a classical
result going back to André) is the Euler zigzag number `E n` (OEIS A000111):
`1, 1, 2, 5, 16, 61, …` for `n = 1, 2, 3, …`.

Formalization notes:
* A pair `(T, f)` is the same as a labelled tree on `{0, …, n - 1}` (vertex `i` has `f`-value
  `i + 1`) rooted at `0` in which every edge goes from a smaller to a larger label. Such a tree is
  recorded by its parent map `p : Fin n → Fin n` with `p i < i` for `i ≠ 0`, normalised by
  `p 0 = 0`; distinct pairs give distinct maps.
* "Degree at most `2`" is read as at most two children (outgoing edges) per vertex, as in the
  title and the answer on the page (a binary tree with unordered children).
* `E` is pinned down by `E 0 = E 1 = 1` and `2 E (n + 1) = ∑ₖ C(n, k) E k E (n - k)` for
  `n ≥ 1` (the coefficient form of `2 y' = 1 + y²`, `y = sec x + tan x`). `main` says that the
  sequence `1, count 1, count 2, …` satisfies these, i.e. `count n = E n` for every `n ≥ 1`.
-/

namespace OMA.S_mo_196734

/-- The number of children of the vertex `v` in the tree with parent map `p`
(the root `0` is nobody's child). -/
def numChildren {n : ℕ} (p : Fin n → Fin n) (v : Fin n) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => 0 < (i : ℕ) ∧ p i = v)).card

/-- The number of outward-directed trees on `n` vertices, each vertex having at most two
children, together with an ordering of the vertices consistent with the edge directions.
A vertex is named by its position `0, 1, …, n - 1` in the ordering; the tree is recorded by the
parent map `p`, where `p i < i` is the tail of the unique edge into a non-root vertex `i`
(normalised by `p 0 = 0` at the root). -/
def count (n : ℕ) : ℕ :=
  (Finset.univ.filter (fun p : Fin n → Fin n =>
    (∀ i : Fin n, (i : ℕ) = 0 → p i = i) ∧ (∀ i : Fin n, 0 < (i : ℕ) → p i < i) ∧
      ∀ v : Fin n, numChildren p v ≤ 2)).card

/-- `E` is the sequence of Euler zigzag numbers `1, 1, 1, 2, 5, 16, 61, …` (OEIS A000111, the
numbers of alternating permutations, `sec x + tan x = ∑ E n xⁿ / n!`): these three conditions
determine every value of `E`. -/
def IsZigzag (E : ℕ → ℕ) : Prop :=
  E 0 = 1 ∧ E 1 = 1 ∧
    ∀ n : ℕ, 1 ≤ n → 2 * E (n + 1) = ∑ k ∈ Finset.range (n + 1), n.choose k * E k * E (n - k)

/-- MathOverflow 196734: for `n ≥ 1` the number of such trees with orderings is the Euler zigzag
number `E n`. -/
theorem main : IsZigzag (fun n => if n = 0 then 1 else count n) := by
  sorry

end OMA.S_mo_196734
