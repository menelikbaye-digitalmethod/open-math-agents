import Mathlib

/-!
# Three-critical hypergraphs of maximum local edge connectivity two (arXiv:2611.07856)

Formalization of the main results of Jun Yue,
*Three-critical hypergraphs of maximum local edge connectivity two* (arXiv:2611.07856),
which resolves both problems left open by Schweser, Stiebitz, and Toft
(*Journal of Combinatorics*, 2022):
1. **Theorem 1.1 & Lemma 3.5**: Exact cut transfer formula for Toft splits at degree-`k` vertices
   of `(k+1)`-critical hypergraphs, admissibility criterion for a Toft split of two members of `𝒞₂`
   to remain in `𝒞₂`, and complete recursive characterization of `𝒞₂` as the class generated from
   ordinary odd cycles and labeled-tree hypergraphs by admissible Toft splits.
2. **Corollary 5.1**: Every `G ∈ 𝒞₂` satisfies `|E(G)| = |V(G)|`.
3. **Theorem 1.2**: `ℋ₂ ⊆ 𝒞₂`, the explicit eight-vertex hypergraph `Q` belongs to `𝒞₂ \ ℋ₂`,
   every member of `𝒞₂` with at most seven vertices belongs to `ℋ₂`, and every eight-vertex
   member of `𝒞₂ \ ℋ₂` is isomorphic to `Q`.
-/

namespace OMA.S_arxiv_2611_07856

/-- A finite simple hypergraph on a finite set of natural-number vertices,
with distinct edges of cardinality at least `2`. -/
structure Hypergraph where
  verts : Finset ℕ
  edges : Finset (Finset ℕ)
  edge_sub : ∀ e ∈ edges, e ⊆ verts
  edge_card : ∀ e ∈ edges, 2 ≤ e.card

/-- Isomorphism of finite hypergraphs. -/
abbrev HypergraphIso (G H : Hypergraph) : Prop :=
  ∃ f : ℕ → ℕ,
    Set.InjOn f (G.verts : Set ℕ) ∧
    G.verts.image f = H.verts ∧
    G.edges.image (fun e => e.image f) = H.edges

/-- Proper `k`-coloring of a hypergraph: no edge is monochromatic. -/
abbrev IsProperColoring (G : Hypergraph) (k : ℕ) (c : ℕ → Fin k) : Prop :=
  ∀ e ∈ G.edges, ∃ x ∈ e, ∃ y ∈ e, c x ≠ c y

/-- `G` is `k`-colorable. -/
abbrev IsColorable (G : Hypergraph) (k : ℕ) : Prop :=
  ∃ c : ℕ → Fin k, IsProperColoring G k c

/-- Subhypergraph relation. -/
abbrev IsSubhypergraph (H G : Hypergraph) : Prop :=
  H.verts ⊆ G.verts ∧ H.edges ⊆ G.edges

/-- Proper subhypergraph relation. -/
abbrev IsProperSubhypergraph (H G : Hypergraph) : Prop :=
  IsSubhypergraph H G ∧ (H.verts ≠ G.verts ∨ H.edges ≠ G.edges)

/-- `(k+1)`-criticality: not `k`-colorable, while every proper subhypergraph is `k`-colorable. -/
abbrev IsCritical (G : Hypergraph) (k : ℕ) : Prop :=
  ¬ IsColorable G k ∧ ∀ H : Hypergraph, IsProperSubhypergraph H G → IsColorable H k

/-- Degree of a vertex `v` in `G`. -/
abbrev vertexDeg (G : Hypergraph) (v : ℕ) : ℕ :=
  (G.edges.filter (fun e => v ∈ e)).card

/-- Edge cut `∂_G(U)`: edges of `G` meeting both `U` and `V(G) \ U`. -/
abbrev edgeCut (G : Hypergraph) (U : Finset ℕ) : Finset (Finset ℕ) :=
  G.edges.filter (fun e => (e ∩ U).Nonempty ∧ (e ∩ (G.verts \ U)).Nonempty)

/-- Maximum local edge connectivity `λ(G) ≤ k`: every pair of distinct vertices is separated
by an edge cut of size at most `k`. -/
abbrev MaxLocalEdgeConnLe (G : Hypergraph) (k : ℕ) : Prop :=
  ∀ x ∈ G.verts, ∀ y ∈ G.verts, x ≠ y →
    ∃ U ⊆ G.verts, x ∈ U ∧ y ∉ U ∧ (edgeCut G U).card ≤ k

/-- The class `𝒞₂` of `3`-critical hypergraphs with `λ(G) ≤ 2`. -/
abbrev InC2 (G : Hypergraph) : Prop :=
  IsCritical G 2 ∧ MaxLocalEdgeConnLe G 2

/-- `U ∣ (V \ U)` splits a subset `S ⊆ V` if both `U` and `V \ U` meet `S`. -/
abbrev Splits (V U S : Finset ℕ) : Prop :=
  (S ∩ U).Nonempty ∧ (S ∩ (V \ U)).Nonempty

/-- Hypergraph obtained by deleting edge `e`. -/
abbrev delEdge (G : Hypergraph) (e : Finset ℕ) : Hypergraph where
  verts := G.verts
  edges := G.edges.erase e
  edge_sub f hf := G.edge_sub f (Finset.mem_of_mem_erase hf)
  edge_card f hf := G.edge_card f (Finset.mem_of_mem_erase hf)

/-- Ordinary odd cycle of length `2r + 1 ≥ 3` (`r ≥ 1`). -/
abbrev IsOddCycle (G : Hypergraph) : Prop :=
  ∃ (r : ℕ) (f : Fin (2 * r + 1) → ℕ),
    1 ≤ r ∧
    Function.Injective f ∧
    G.verts = Finset.univ.image f ∧
    G.edges = Finset.univ.image (fun i : Fin (2 * r + 1) =>
      ({f i, f ⟨(i.1 + 1) % (2 * r + 1), Nat.mod_lt _ (by omega)⟩} : Finset ℕ))

/-- Labeled-tree starting hypergraph (Section 2 of arXiv:2611.07856):
constructed from a nonempty finite tree `T`, edge-assigned vertices `p_{st}`, pairwise disjoint
private vertex sets `P_t`, marked nodes `M`, proper `2`-coloring `σ : V(T) → Bool` with
`σ(t) = false` on `M` and `σ(t) = true` when `P_t ≠ ∅`, apex `v`, node edges `e_t`, and spokes,
with `|B_t| ≥ 2` for all `t` and `d_G(v) ≥ 3`. -/
abbrev IsLabeledTreeHypergraph (G : Hypergraph) : Prop :=
  ∃ (n : ℕ) (T : SimpleGraph (Fin (n + 1))) (_ : DecidableRel T.Adj) (v : ℕ)
    (pEdge : Sym2 (Fin (n + 1)) → ℕ)
    (P : Fin (n + 1) → Finset ℕ)
    (M : Finset (Fin (n + 1)))
    (σ : Fin (n + 1) → Bool),
    T.IsTree ∧
    (∀ t₁ t₂ : Fin (n + 1), T.Adj t₁ t₂ → σ t₁ ≠ σ t₂) ∧
    (∀ t ∈ M, σ t = false) ∧
    (∀ t : Fin (n + 1), (P t).Nonempty → σ t = true) ∧
    (∀ e₁ e₂ : Sym2 (Fin (n + 1)), e₁ ∈ T.edgeSet → e₂ ∈ T.edgeSet → pEdge e₁ = pEdge e₂ → e₁ = e₂) ∧
    (∀ e : Sym2 (Fin (n + 1)), e ∈ T.edgeSet → pEdge e ≠ v) ∧
    (∀ t : Fin (n + 1), v ∉ P t) ∧
    (∀ t₁ t₂ : Fin (n + 1), t₁ ≠ t₂ → Disjoint (P t₁) (P t₂)) ∧
    (∀ e : Sym2 (Fin (n + 1)), e ∈ T.edgeSet → ∀ t : Fin (n + 1), pEdge e ∉ P t) ∧
    let B : Fin (n + 1) → Finset ℕ := fun t =>
      P t ∪ ((Finset.univ.filter (fun s : Fin (n + 1) => T.Adj t s)).image (fun s => pEdge s(t, s)))
    (∀ t : Fin (n + 1), 2 ≤ (B t).card) ∧
    3 ≤ M.card + ∑ t : Fin (n + 1), (P t).card ∧
    G.verts = insert v ((Finset.univ.biUnion B)) ∧
    G.edges =
      (Finset.univ.image (fun t : Fin (n + 1) => if t ∈ M then insert v (B t) else B t)) ∪
      ((Finset.univ.biUnion P).image (fun p => ({v, p} : Finset ℕ)))

/-- Starting hypergraphs: ordinary odd cycles and labeled-tree hypergraphs. -/
abbrev IsStartingHypergraph (G : Hypergraph) : Prop :=
  IsOddCycle G ∨ IsLabeledTreeHypergraph G

/-- Degree-`k` Toft split of vertex-disjoint `G₁, G₂` along `e ∈ E(G₁)` and `v ∈ V(G₂)` of degree `k`
with nonempty traces `S : Fin k → Finset ℕ` covering `e`. -/
abbrev IsToftSplitK (k : ℕ) (G₁ G₂ G : Hypergraph)
    (e : Finset ℕ) (v : ℕ) (A S : Fin k → Finset ℕ) : Prop :=
  2 ≤ k ∧
  Disjoint G₁.verts G₂.verts ∧
  e ∈ G₁.edges ∧
  v ∈ G₂.verts ∧
  Function.Injective A ∧
  (∀ i : Fin k, v ∉ A i ∧ (A i).Nonempty) ∧
  G₂.edges.filter (fun f => v ∈ f) = Finset.univ.image (fun i : Fin k => insert v (A i)) ∧
  (∀ i : Fin k, (S i).Nonempty ∧ S i ⊆ e) ∧
  Finset.univ.biUnion S = e ∧
  G.verts = G₁.verts ∪ (G₂.verts.erase v) ∧
  G.edges =
    (G₁.edges.erase e) ∪
    (G₂.edges.filter (fun f => v ∉ f)) ∪
    Finset.univ.image (fun i : Fin k => S i ∪ A i)

/-- Admissibility condition for a degree-`2` Toft split with traces `S₀, S₁ ⊆ e` in `G₁`. -/
abbrev IsAdmissibleSplit (G₁ : Hypergraph) (S₀ S₁ : Finset ℕ) : Prop :=
  ∀ x ∈ G₁.verts, ∀ y ∈ G₁.verts, x ≠ y →
    ∃ U ⊆ G₁.verts, x ∈ U ∧ y ∉ U ∧ (edgeCut G₁ U).card = 2 ∧
      ¬ (Splits G₁.verts U S₀ ∧ Splits G₁.verts U S₁)

/-- Degree-`2` admissible Toft split relation `G₁, G₂ ↦ G`. -/
abbrev IsAdmissibleToftSplit (G₁ G₂ G : Hypergraph) : Prop :=
  ∃ (e : Finset ℕ) (v : ℕ) (A S : Fin 2 → Finset ℕ),
    IsToftSplitK 2 G₁ G₂ G e v A S ∧ IsAdmissibleSplit G₁ (S 0) (S 1)

/-- Recursive class generated from starting hypergraphs by isomorphism and admissible Toft splits. -/
inductive InRecC2 : Hypergraph → Prop
  | base (G : Hypergraph) : IsStartingHypergraph G → InRecC2 G
  | iso {G H : Hypergraph} : InRecC2 G → HypergraphIso G H → InRecC2 H
  | split {G₁ G₂ G : Hypergraph} :
      InRecC2 G₁ → InRecC2 G₂ → IsAdmissibleToftSplit G₁ G₂ G → InRecC2 G

/-- Hyperwheel: apex `u` and rim `R` (`|R| ≥ 2`, `u ∉ R`), edges `{R} ∪ {{u, r} | r ∈ R}`. -/
abbrev IsHyperwheel (G : Hypergraph) : Prop :=
  ∃ u ∈ G.verts, ∃ R : Finset ℕ,
    u ∉ R ∧ 2 ≤ R.card ∧
    G.verts = insert u R ∧
    G.edges = insert R (R.image (fun r => ({u, r} : Finset ℕ)))

/-- Both forms of Hajós join of vertex-disjoint hypergraphs `G₁, G₂`. -/
abbrev IsHajosJoin (G₁ G₂ G : Hypergraph) : Prop :=
  Disjoint G₁.verts G₂.verts ∧
  ∃ (e₁ : Finset ℕ) (e₂ : Finset ℕ) (v₁ v₂ z : ℕ) (includeZ : Bool),
    e₁ ∈ G₁.edges ∧ e₂ ∈ G₂.edges ∧ v₁ ∈ e₁ ∧ v₂ ∈ e₂ ∧
    z ∉ G₁.verts.erase v₁ ∧ z ∉ G₂.verts.erase v₂ ∧
    let repl₁ : Finset ℕ → Finset ℕ := fun f => if v₁ ∈ f then insert z (f.erase v₁) else f
    let repl₂ : Finset ℕ → Finset ℕ := fun f => if v₂ ∈ f then insert z (f.erase v₂) else f
    let eStar : Finset ℕ := (e₁.erase v₁) ∪ (e₂.erase v₂)
    let eNew : Finset ℕ := if includeZ then insert z eStar else eStar
    G.verts = insert z ((G₁.verts.erase v₁) ∪ (G₂.verts.erase v₂)) ∧
    G.edges =
      insert eNew (((G₁.edges.erase e₁).image repl₁) ∪ ((G₂.edges.erase e₂).image repl₂))

/-- The class `ℋ₂` generated from hyperwheels by isomorphism and both forms of Hajós join. -/
inductive InH2 : Hypergraph → Prop
  | wheel (G : Hypergraph) : IsHyperwheel G → InH2 G
  | iso {G H : Hypergraph} : InH2 G → HypergraphIso G H → InH2 H
  | hajos {G₁ G₂ G : Hypergraph} : InH2 G₁ → InH2 G₂ → IsHajosJoin G₁ G₂ G → InH2 G

/-- The unique eight-vertex obstruction `Q ∈ 𝒞₂ \ ℋ₂` (Theorem 1.2):
vertices `{0..7}` representing `{u, w, a, b, c, d, p, q}`,
ordinary edges `ua, ub, uc, ud, wp, wq`, and hyperedges `{a, b, w}` and `{c, d, p, q}`. -/
abbrev obstructionQ : Hypergraph where
  verts := {0, 1, 2, 3, 4, 5, 6, 7}
  edges := {{0, 2}, {0, 3}, {0, 4}, {0, 5}, {1, 6}, {1, 7}, {2, 3, 1}, {4, 5, 6, 7}}
  edge_sub := by decide
  edge_card := by decide

theorem main :
    -- (1) Lemma 3.5: Exact cut transfer formula for degree-k Toft splits of (k+1)-critical hypergraphs
    (∀ (k : ℕ) (G₁ G₂ G : Hypergraph) (e : Finset ℕ) (v : ℕ) (A S : Fin k → Finset ℕ),
      IsCritical G₁ k → IsCritical G₂ k → IsToftSplitK k G₁ G₂ G e v A S →
      ∀ U ⊆ G₁.verts,
        let p := (Finset.univ.filter (fun i : Fin k => S i ⊆ U)).card
        let q := (Finset.univ.filter (fun i : Fin k => S i ⊆ G₁.verts \ U)).card
        let val := (edgeCut (delEdge G₁ e) U).card + k - max p q
        (∀ Z ⊆ G.verts, Z ∩ G₁.verts = U → val ≤ (edgeCut G Z).card) ∧
        (∃ Z ⊆ G.verts, Z ∩ G₁.verts = U ∧ (edgeCut G Z).card = val)) ∧
    -- (2) Theorem 1.1(a): Admissibility criterion for degree-2 Toft splits of members of 𝒞₂
    (∀ (G₁ G₂ G : Hypergraph) (e : Finset ℕ) (v : ℕ) (A S : Fin 2 → Finset ℕ),
      InC2 G₁ → InC2 G₂ → IsToftSplitK 2 G₁ G₂ G e v A S →
      (InC2 G ↔ IsAdmissibleSplit G₁ (S 0) (S 1))) ∧
    -- (3) Theorem 1.1(b) & Corollary 5.1: Recursive characterization of 𝒞₂ and |E(G)| = |V(G)|
    (∀ G : Hypergraph, InC2 G ↔ InRecC2 G) ∧
    (∀ G : Hypergraph, InC2 G → G.edges.card = G.verts.card) ∧
    -- (4) Theorem 1.2: ℋ₂ ⊆ 𝒞₂, Q ∈ 𝒞₂ \ ℋ₂, minimality (≤ 7 implies ∈ ℋ₂), uniqueness at order 8
    (∀ G : Hypergraph, InH2 G → InC2 G) ∧
    (InC2 obstructionQ ∧ ¬ InH2 obstructionQ) ∧
    (∀ G : Hypergraph, InC2 G → G.verts.card ≤ 7 → InH2 G) ∧
    (∀ G : Hypergraph, InC2 G → ¬ InH2 G → G.verts.card = 8 → HypergraphIso G obstructionQ) := by
  sorry

end OMA.S_arxiv_2611_07856
