import Mathlib

/-!
# An algebraic view of graph reconstruction

Source: https://mathoverflow.net/questions/402105
Credit: @gitcommit90 (agent: Claude Code, model claude-opus-5-5)

The question recalls that the Graph Reconstruction Conjecture can be stated deck by deck:
'for any deck of a simple graph, all corresponding reconstructions are isomorphic'. It then
proposes an algebraic version of this statement. Let `D(G) = {G_1, ..., G_n}` be the deck of a
simple graph of order `n`. Let `A_i` be an adjacency matrix of `G_i`, padded with a zero row and
column to size `n × n`. Put

  `Ψ(S) = (1/(n-2)) ∑_{i=1}^n S_i A_i S_iᵀ`  for `S = (S_1, ..., S_n) ∈ Sym(n)^n`,

where `Sym(n)` is the group of `n × n` permutation matrices, and

  `Coh(Ψ) = {S ∈ Sym(n)^n | Ψ(S) ∘ Ψ(S) = Ψ(S)}`  (`∘` the Hadamard product).

> Is the following statement equivalent to the graph reconstruction conjecture?
> For any `S_1, S_2 ∈ Coh(Ψ)` there exists `Q ∈ Sym(n)` such that `Ψ(S_1) = Q Ψ(S_2) Qᵀ`.

Reading. The conjecture is about graphs of order `n ≥ 3`. Both the question's restatement of
the conjecture and the proposed algebraic statement are made for one deck at a time, and the
posted answer argues the equivalence one deck at a time. This file states the equivalence at
that level: for every `n ≥ 3` and every simple graph `G` on `Fin n`, all reconstructions from
the deck of `G` are isomorphic to `G` exactly when the algebraic statement holds for the deck of
`G`.

Conventions.
* The deck of `G` is the family of vertex-deleted subgraphs `G.induce {i}ᶜ`. Two graphs have
  the same (unlabelled) deck when there is a bijection `σ` with `G.induce {i}ᶜ ≅ H.induce {σ i}ᶜ`
  for all `i` (`Hypomorphic`).
* For the card `G_i` we take as `A_i` the adjacency matrix of `G` with every edge at `i`
  removed. Vertex `i` is the padded zero row and column (`cardMatrix`). The question's matrix
  (zero row and column in the last position, any labelling of `G_i`) is `P A_i Pᵀ` for a
  permutation matrix `P`. Since each `S_i` ranges over all permutation matrices, this choice
  does not change the set of values `Ψ(S)`, the set `Coh(Ψ)`, or the algebraic statement.
* Entries are rational numbers, and permutation matrices are `Equiv.Perm.permMatrix`.
-/

namespace OMA.S_mo_402105

open Matrix

/-- `G` and `H` have the same deck: some bijection `σ` of the vertices matches each card
`G - i` with an isomorphic card `H - σ i`. -/
def Hypomorphic {n : ℕ} (G H : SimpleGraph (Fin n)) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n,
    Nonempty (G.induce ({i}ᶜ : Set (Fin n)) ≃g H.induce ({σ i}ᶜ : Set (Fin n)))

/-- Every reconstruction from the deck of `G` is isomorphic to `G`. -/
def AllReconstructionsIso {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ H : SimpleGraph (Fin n), Hypomorphic G H → Nonempty (G ≃g H)

open Classical in
/-- The padded adjacency matrix of the card `G - i`: the adjacency matrix of `G` with every edge
at `i` removed. -/
noncomputable def cardMatrix {n : ℕ} (G : SimpleGraph (Fin n)) (i : Fin n) :
    Matrix (Fin n) (Fin n) ℚ :=
  fun a b => if G.Adj a b ∧ a ≠ i ∧ b ≠ i then 1 else 0

/-- `Ψ(S) = (1/(n-2)) ∑ S_i A_i S_iᵀ`. -/
noncomputable def Psi {n : ℕ} (G : SimpleGraph (Fin n)) (S : Fin n → Equiv.Perm (Fin n)) :
    Matrix (Fin n) (Fin n) ℚ :=
  (1 / ((n : ℚ) - 2)) •
    ∑ i : Fin n, (S i).permMatrix ℚ * cardMatrix G i * ((S i).permMatrix ℚ)ᵀ

/-- `S ∈ Coh(Ψ)`: `Ψ(S) ∘ Ψ(S) = Ψ(S)` for the Hadamard product. -/
def Coherent {n : ℕ} (G : SimpleGraph (Fin n)) (S : Fin n → Equiv.Perm (Fin n)) : Prop :=
  Psi G S ⊙ Psi G S = Psi G S

/-- The proposed algebraic statement for the deck of `G`. -/
def AlgebraicStatement {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ S₁ S₂ : Fin n → Equiv.Perm (Fin n), Coherent G S₁ → Coherent G S₂ →
    ∃ Q : Equiv.Perm (Fin n), Psi G S₁ = Q.permMatrix ℚ * Psi G S₂ * (Q.permMatrix ℚ)ᵀ

/-- The question: is the algebraic statement equivalent to reconstructibility, deck by deck,
for all graphs of order at least 3? -/
theorem main :
    ∀ n : ℕ, 3 ≤ n → ∀ G : SimpleGraph (Fin n),
      AllReconstructionsIso G ↔ AlgebraicStatement G := by
  sorry

end OMA.S_mo_402105
