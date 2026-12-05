import Mathlib

/-!
# Finite approximability of graphs with finitely many automorphisms

Source: https://mathoverflow.net/questions/466728 (David Gao, 10 March 2024)
Credit: @sobrien032

Question (MathOverflow 466728, David Gao, 2024). In this question, all graphs are understood to be
simple and undirected, and have countably many vertices and edges, but not necessarily finite.
[...] is the following true: given a graph `G = (V, E)`, a finite subset `F ⊂ V`, and finitely many
automorphisms `\phi_1, ..., \phi_n ∈ Aut(G)`, does there exist a finite graph `G_0 = (V_0, E_0)`
with `F ⊂ V_0` and finitely many automorphisms `\varphi_1, ..., \varphi_n ∈ Aut(G_0)` s.t.

1. `v_1, v_2 ∈ F` are adjacent in `G` iff they are adjacent in `G_0`;
2. If `v ∈ F` and `\phi_i(v) ∈ F` for some `1 ≤ i ≤ n`, then `\phi_i(v) = \varphi_i(v)`.

`main` states the affirmative answer: for every such `G`, `F` and `\phi_1, ..., \phi_n` there are
such a `G_0` and `\varphi_1, ..., \varphi_n`.

Conventions:
* A graph is a Mathlib `SimpleGraph V` (simple and undirected). Countably many vertices is
  `[Countable V]`, which allows `V` finite or countably infinite, as in the question (not
  necessarily finite); the edges are then countably many as well. `V` may live in any universe.
* `F` is a `Finset V`. Any finite subset is allowed, the empty one included.
* The automorphisms `\phi_1, ..., \phi_n` of `G` are a family `φ : Fin n → (G ≃g G)` of graph
  isomorphisms from `G` to itself (`SimpleGraph.Iso`), for an arbitrary `n : ℕ`; they need not be
  distinct. The automorphisms `\varphi_1, ..., \varphi_n` of `G_0` are `ψ : Fin n → (G₀ ≃g G₀)`,
  with the same index set, so `ψ i` is the automorphism that goes with `φ i`. No relation between
  the `ψ i` is required, as none is in the question.
* The finite graph `G_0 = (V_0, E_0)` is a `SimpleGraph V₀` on a type `V₀ : Type` with
  `Finite V₀`. Fixing the universe of `V₀` loses nothing: every finite type is in bijection with
  some `Fin m`.
* `F ⊂ V_0`: in type theory the new vertex type cannot literally contain a subset of `V`, so the
  inclusion is an injective map `ι : F ↪ V₀` from the subtype of the elements of `F`, and a vertex
  `v ∈ F` is read in `G_0` as `ι v`. Since `G_0` is only asked to exist, this is the same as the
  literal inclusion up to renaming the vertices of `G_0`.
* Condition 1 is stated for all `v₁ v₂ : F` (equal ones included, where both sides are false).
* Condition 2: `for some i` sits in the hypothesis, so the condition is for every `i` and every
  `v ∈ F` with `\phi_i(v) ∈ F`; the equality `\phi_i(v) = \varphi_i(v)` between elements of `F ⊂ V_0`
  is `ψ i (ι v) = ι ⟨φ i v, h⟩`, where `h` is the proof that `φ i v ∈ F`.

Not stated: the first paragraphs of the question are context and not the question asked (plain
finite approximability, which the question says is clear, and the version for an arbitrary group
action, which the question says is false in general). For a free group the question says the
problem reduces to the claim above, introduced by: i.e., is the following true; that claim is
what `main` states. The closing request for help is not a mathematical claim.

Known result: in the comments on the question, HJRW points out that the claim follows from a 1992
theorem of Hrushovski (Extending partial isomorphisms of graphs, Combinatorica 12), and the asker
confirms that this solves the question.
-/

namespace OMA.S_mo_466728

/-- Every countable simple graph `G` with finitely many automorphisms `φ 0, ..., φ (n - 1)` is
finitely approximable on every finite set `F` of vertices: there are a finite graph `G₀`
containing `F` (through `ι`), with the same adjacency on `F`, and automorphisms `ψ i` of `G₀`
such that `ψ i` agrees with `φ i` at every `v ∈ F` with `φ i v ∈ F`. -/
theorem main : ∀ (V : Type*) [Countable V] (G : SimpleGraph V) (F : Finset V) (n : ℕ)
    (φ : Fin n → (G ≃g G)),
    ∃ (V₀ : Type) (_ : Finite V₀) (G₀ : SimpleGraph V₀) (ι : F ↪ V₀) (ψ : Fin n → (G₀ ≃g G₀)),
      (∀ v₁ v₂ : F, G.Adj v₁ v₂ ↔ G₀.Adj (ι v₁) (ι v₂)) ∧
      (∀ (i : Fin n) (v : F) (h : φ i v ∈ F), ψ i (ι v) = ι ⟨φ i v, h⟩) := by
  sorry

end OMA.S_mo_466728
