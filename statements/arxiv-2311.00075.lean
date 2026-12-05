import Mathlib

/-!
# Extremal d-regular graphs of order at most 2d for i, N and N_dom

Source: https://arxiv.org/abs/2311.00075 (v2, 26 Sep 2024)
Stijn Cambie, Jan Goedgebeur, Jorik Jooken, *The maximum number of connected sets in regular
graphs*.

Conjecture 1.1 (page 3): "Given d and d + 1 ≤ n ≤ 2d. Among all d-regular graphs with order n,
for each of the quantities i(G), N(G) and N_dom(G), the graph maximizing the quantity is the
complement of one or more copies of K_{n-d} and a graph H, where |H| < 2(n - d). Here H can be
different depending on the quantity."

Formalization notes.
* A graph of order n is a `SimpleGraph (Fin n)`; d-regular is `IsRegularOfDegree d`.
* `i(G)` is the number of independent vertex sets (the empty set included; this shifts every
  value by one and does not change which graphs are maximizers).
* `N(G)` is the number of connected vertex sets: sets `S` whose induced subgraph is connected.
  Mathlib's `Connected` requires a nonempty vertex type, so these sets are nonempty, as in the
  paper (singletons are connected sets).
* `N_dom(G)` is the number of connected sets that are dominating: every vertex outside `S` has a
  neighbour in `S`.
* "the complement of one or more copies of K_{n-d} and a graph H" means: the complement graph
  `Gᶜ` is the disjoint union of `t ≥ 1` copies of `K_{n-d}` and a graph `H` with fewer than
  `2(n-d)` vertices. `IsConjForm` says exactly this: the vertex set splits into blocks
  `B 0, ..., B (t-1)` of size `n - d` and a set `H` with `|H| < 2(n-d)`, and every block is a
  connected component of `Gᶜ` that is a clique (inside a block all distinct pairs are
  `Gᶜ`-adjacent, and no `Gᶜ`-edge leaves a block). The graph `Gᶜ` restricted to `H` is then
  the graph `H`, which is otherwise arbitrary.
* "the graph maximizing the quantity is ..." is read as: every d-regular graph of order n that
  maximizes the quantity among d-regular graphs of order n has this form.
-/

namespace OMA.S_arxiv_2311_00075

open Classical

/-- `S` is a connected vertex set: its induced subgraph is connected (hence `S` is nonempty). -/
def IsConnSet {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
  (G.induce (S : Set (Fin n))).Connected

/-- `S` is dominating: every vertex outside `S` has a neighbour in `S`. -/
def IsDom {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
  ∀ v, v ∉ S → ∃ u ∈ S, G.Adj u v

/-- `i(G)`: the number of independent vertex sets. -/
noncomputable def numIndep {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  (Finset.univ.filter (fun S : Finset (Fin n) => ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v)).card

/-- `N(G)`: the number of connected vertex sets. -/
noncomputable def numConn {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  (Finset.univ.filter (fun S : Finset (Fin n) => IsConnSet G S)).card

/-- `N_dom(G)`: the number of dominating connected vertex sets. -/
noncomputable def numConnDom {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  (Finset.univ.filter (fun S : Finset (Fin n) => IsConnSet G S ∧ IsDom G S)).card

/-- `G` is the complement of `t ≥ 1` disjoint copies of `K_{n-d}` and a graph on a vertex set
`H` with `|H| < 2(n-d)`. -/
def IsConjForm (n d : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  ∃ (t : ℕ) (B : Fin t → Finset (Fin n)) (H : Finset (Fin n)),
    1 ≤ t ∧ H.card < 2 * (n - d) ∧
    (∀ i, (B i).card = n - d) ∧
    (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
    (∀ i, Disjoint (B i) H) ∧
    (∀ v, v ∈ H ∨ ∃ i, v ∈ B i) ∧
    (∀ i, ∀ u ∈ B i, ∀ v, Gᶜ.Adj u v ↔ (v ∈ B i ∧ u ≠ v))

/-- Every maximizer of `q` among d-regular graphs of order n has the conjectured form. -/
def MaximizersHaveForm (n d : ℕ) (q : SimpleGraph (Fin n) → ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin n), G.IsRegularOfDegree d →
    (∀ G' : SimpleGraph (Fin n), G'.IsRegularOfDegree d → q G' ≤ q G) → IsConjForm n d G

theorem main : ∀ d n : ℕ, d + 1 ≤ n → n ≤ 2 * d →
    MaximizersHaveForm n d numIndep ∧ MaximizersHaveForm n d numConn ∧
      MaximizersHaveForm n d numConnDom := by
  sorry

end OMA.S_arxiv_2311_00075
