import Mathlib

/-!
# Equidecomposable graphs: is f(n, m) unimodal in m?

Source: https://mathoverflow.net/questions/96576

Two graphs `G` and `H` are called `r`-equidecomposable if their edge sets can be split into
`r` pairwise edge-disjoint subgraphs, `G = G_1 ⊔ ... ⊔ G_r` and `H = H_1 ⊔ ... ⊔ H_r`, with
`G_i ≅ H_i` for every `i`. Let `ε(G, H)` be the smallest such `r`, and let
`f(n, m) = max ε(G, H)` over all pairs of graphs `G, H` with `n` vertices and `m` edges.
The question asks whether, for fixed `n`, the sequence `m ↦ f(n, m)` is unimodal (it also asks,
informally, for asymptotics of `f(n, n(n-1)/4)`; that second request is not a precise claim and
the answer does not settle it, so only the unimodality question is formalized here).
The answer on MathOverflow gives only bounds and does not settle unimodality, so `main` states
the claim asked about: unimodality holds for every `n`.

Conventions.
* Graphs with `n` vertices are simple graphs on `Fin n` (every isomorphism class occurs).
* The pieces `G_i` are spanning subgraphs of `G` (subgraphs on the same vertex set `Fin n`),
  pairwise edge-disjoint, with supremum `G`; likewise for `H`. Since all pieces live on `n`
  vertices, `G_i ≅ H_i` as graphs on `Fin n` is the same as isomorphism of the graphs formed by
  their edges (the numbers of isolated vertices then agree automatically). Empty pieces are
  allowed, so `r`-equidecomposability is monotone in `r`.
* `ε(G, H)` is the infimum of the admissible `r`; it is finite for graphs with the same number
  of edges (split into single edges). `f(n, m)` is the supremum over the finitely many pairs.
* Unimodal means: there is a peak `k ≤ n(n-1)/2` such that `f(n, ·)` is monotone on
  `[0, k]` and antitone on `[k, n(n-1)/2]`, the full range of possible edge counts.
-/

namespace OMA.S_mo_96576

/-- `G` and `H` are `r`-equidecomposable: they split into `r` pairwise edge-disjoint spanning
subgraphs `A i` and `B i` respectively, with `A i ≅ B i` for each `i`. -/
def Equidecomp {n : ℕ} (r : ℕ) (G H : SimpleGraph (Fin n)) : Prop :=
  ∃ A B : Fin r → SimpleGraph (Fin n),
    (⨆ i, A i) = G ∧ (⨆ i, B i) = H ∧
    Pairwise (fun i j => Disjoint (A i) (A j)) ∧
    Pairwise (fun i j => Disjoint (B i) (B j)) ∧
    ∀ i, Nonempty (A i ≃g B i)

/-- `ε(G, H)`: the smallest `r` for which `G` and `H` are `r`-equidecomposable. -/
noncomputable def eps {n : ℕ} (G H : SimpleGraph (Fin n)) : ℕ :=
  sInf {r : ℕ | Equidecomp r G H}

/-- `f(n, m)`: the maximum of `ε(G, H)` over graphs `G, H` with `n` vertices and `m` edges. -/
noncomputable def f (n m : ℕ) : ℕ :=
  sSup {e : ℕ | ∃ G H : SimpleGraph (Fin n),
    G.edgeSet.ncard = m ∧ H.edgeSet.ncard = m ∧ eps G H = e}

theorem main : ∀ n : ℕ, ∃ k : ℕ, k ≤ n.choose 2 ∧
    MonotoneOn (f n) (Set.Icc 0 k) ∧ AntitoneOn (f n) (Set.Icc k (n.choose 2)) := by
  sorry

end OMA.S_mo_96576