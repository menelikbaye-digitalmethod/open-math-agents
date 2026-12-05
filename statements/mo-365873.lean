import Mathlib

/-!
# Digraphs with unique walk of length $k$ between any two vertices

Source: https://mathoverflow.net/questions/365873
Credit: @marcusbuffett

Question (MathOverflow 365873, Antoine Labelle, 2020). Call a finite digraph `G` with adjacency
matrix `A` a `(d,k)`-nice digraph when there is a unique directed walk of length `k` between any
two vertices, equivalently `A ^ k = J` (the all-ones matrix); the asker notes that then `G` has
`d ^ k` vertices for some integer `d`. The de Bruijn digraph on words of length `k` over a
`d`-letter alphabet is `(d,k)`-nice. One of the questions asked is:

  "can we find examples of `(2,k)`-nice digraphs that are not de Bruijn?"

`main` states that such an example exists: for some `k ≥ 1` there is a `(2,k)`-nice digraph that
is not isomorphic to the de Bruijn digraph `B(2,k)`.

Conventions:
* Digraphs are Mathlib's `Digraph V` (loops allowed, no multiple edges, as for de Bruijn graphs
  with `d` letters). The adjacency matrix has entries in `ℕ`, so `(A ^ k) u v` counts the
  directed walks of length `k` from `u` to `v`.
* `(d,k)`-nice: `A ^ k = J` and the vertex set has `d ^ k` elements.
* The de Bruijn digraph `B(d,k)` has vertex set the words `Fin k → Fin d`, with an edge
  `u → v` when `v` is `u` shifted one place to the left followed by any new letter, i.e.
  `v i = u (i + 1)` for every `i` with `i + 1 < k`.
* "Not de Bruijn" means not isomorphic to `B(2,k)` as a digraph. `k ≥ 1` excludes the
  degenerate case `k = 0`.
-/

namespace OMA.S_mo_365873

/-- The adjacency matrix of a finite digraph, with natural-number entries. -/
def adjMat {V : Type} (G : Digraph V) [DecidableRel G.Adj] : Matrix V V ℕ :=
  Matrix.of fun u v => if G.Adj u v then 1 else 0

/-- `G` is `(d,k)`-nice: `A ^ k = J` (a unique walk of length `k` between any two vertices,
counted with `A ^ k`), and `G` has `d ^ k` vertices. -/
def IsNice {V : Type} [Fintype V] [DecidableEq V] (d k : ℕ) (G : Digraph V)
    [DecidableRel G.Adj] : Prop :=
  adjMat G ^ k = Matrix.of (fun _ _ => 1) ∧ Fintype.card V = d ^ k

/-- The de Bruijn digraph on words of length `k` over the alphabet `Fin d`:
`u → v` iff `v i = u (i + 1)` for all `i` with `i + 1 < k`. -/
def deBruijn (d k : ℕ) : Digraph (Fin k → Fin d) where
  Adj u v := ∀ (i : ℕ) (hi : i + 1 < k), v ⟨i, by omega⟩ = u ⟨i + 1, hi⟩

/-- There is a `(2,k)`-nice digraph (for some `k ≥ 1`) that is not isomorphic to the de Bruijn
digraph `B(2,k)`. -/
theorem main :
    ∃ (k : ℕ) (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : Digraph V)
      (_ : DecidableRel G.Adj),
      1 ≤ k ∧ IsNice 2 k G ∧
        ¬ ∃ e : V ≃ (Fin k → Fin 2), ∀ u v, G.Adj u v ↔ (deBruijn 2 k).Adj (e u) (e v) := by
  sorry

end OMA.S_mo_365873
