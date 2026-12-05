import OMAStatements.S_erdos_638

/-!
# Disproof of Erdős Problem 638

Formal disproof of `OMA.S_erdos_638.main` (Erdős Problem #638, `erdosproblems.com/638`).

Mathematical attribution:
- Problem: Paul Erdős (1997), *Some of my new and almost new problems and results in
  combinatorial number theory* (`[Er97d]`, Item 9, pp. 83-84).
- Informal disproof (first complete Lean formalization of a known result):
  Brian Saturnino (Apr 2026, disjoint-core Ramsey block construction and compactness
  obstruction on `erdosproblems.com/forum/thread/638`) and Kevin Barreto (Jan/Apr 2026,
  hereditary closure formulation and finite-obstruction remarks).
- Sparse triangle-Ramsey container method: Rajko Nenadov and Huy Tuan Pham (2024/2025),
  formalized here directly over `ℚ` with finite product grid counting.
-/

-- ============================================================================
-- Section from Defs.lean
-- ============================================================================

/-!
# Clean-Room Graph & Sparsity Foundations for Erdős Problem #638

This module develops from first principles:
1. Monochromatic triangle forcing (`ForcesMonoTriangle`) for arbitrary finite or infinite
   color palettes `C`, together with monotonicity in the graph and palette;
2. Finite graph models (`FiniteGraph`), subgraph homomorphisms (`EmbedsInto`), induced
   embeddings (`InducesInto`), downward-closed hereditary families, and finite subgraph
   realizations inside arbitrary host graphs `G : SimpleGraph V`;
3. **The `(2|S| - 3)`-Sparsity 2-Coloring Theorem (`two_colorable_of_sparse_subsets`)**:
   Every finite simple graph `G` in which every subset `S` of `≥ 4` vertices spans at most
   `2|S| - 3` edges admits a 2-edge-coloring with no monochromatic triangle!
   Consequently (`exists_dense_four_plus_subset`), every finite graph forcing a monochromatic
   triangle under 2 colors contains a vertex set `S` (`4 ≤ |S|`) spanning `≥ 2|S| - 2` edges.
-/

namespace Erdos638

open scoped Classical BigOperators
universe u v

/-! ## 1. Monochromatic Triangle Forcing -/

/-- `HasMonoTriangle G col` asserts that edge-coloring `col : Sym2 V → C` admits three
mutually adjacent vertices `x, y, z : V` in `G` whose three edges receive the same color. -/
def HasMonoTriangle {V : Type*} (G : SimpleGraph V) {C : Type*} (col : Sym2 V → C) : Prop :=
  ∃ x y z : V, G.Adj x y ∧ G.Adj y z ∧ G.Adj x z ∧
    col s(x, y) = col s(y, z) ∧ col s(y, z) = col s(x, z)

/-- `ForcesMonoTriangle G C` (`G → (K₃)²_C`) asserts that every coloring of the edges of `G`
by palette `C` yields a monochromatic triangle in `G`. -/
def ForcesMonoTriangle {V : Type*} (G : SimpleGraph V) (C : Type*) : Prop :=
  ∀ col : G.edgeSet → C, ∃ (x y z : V) (hab : G.Adj x y) (hbc : G.Adj y z) (hac : G.Adj x z),
    col ⟨s(x, y), hab⟩ = col ⟨s(y, z), hbc⟩ ∧
    col ⟨s(y, z), hbc⟩ = col ⟨s(x, z), hac⟩

lemma forcesMonoTriangle_iff_sym2 {V : Type*} (G : SimpleGraph V) (C : Type*) [Nonempty C] :
    ForcesMonoTriangle G C ↔ ∀ col : Sym2 V → C, HasMonoTriangle G col := by
  constructor
  · intro h col
    obtain ⟨x, y, z, hab, hbc, hac, h1, h2⟩ := h (fun e => col e.1)
    exact ⟨x, y, z, hab, hbc, hac, h1, h2⟩
  · intro h col
    let c₀ : C := Classical.arbitrary C
    let col' : Sym2 V → C := fun e => if he : e ∈ G.edgeSet then col ⟨e, he⟩ else c₀
    obtain ⟨x, y, z, hab, hbc, hac, h1, h2⟩ := h col'
    have mem_ab : s(x, y) ∈ G.edgeSet := hab
    have mem_bc : s(y, z) ∈ G.edgeSet := hbc
    have mem_ac : s(x, z) ∈ G.edgeSet := hac
    refine ⟨x, y, z, hab, hbc, hac, ?_, ?_⟩
    · simpa [col', mem_ab, mem_bc] using h1
    · simpa [col', mem_bc, mem_ac] using h2

lemma forcesMonoTriangle_of_palette_inj {V : Type*} {G : SimpleGraph V} {C₁ C₂ : Type*}
    (ι : C₁ → C₂) (hι : Function.Injective ι) (hG : ForcesMonoTriangle G C₂) :
    ForcesMonoTriangle G C₁ := by
  intro col
  obtain ⟨x, y, z, hab, hbc, hac, h1, h2⟩ := hG (fun e => ι (col e))
  exact ⟨x, y, z, hab, hbc, hac, hι h1, hι h2⟩

lemma forcesMonoTriangle_of_hom {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {C : Type*} (φ : V → W) (hφ : ∀ u w, G.Adj u w → H.Adj (φ u) (φ w))
    (hG : ForcesMonoTriangle G C) : ForcesMonoTriangle H C := by
  intro col
  let colG : G.edgeSet → C := fun e =>
    col ⟨Sym2.map φ e.1, by
      rcases e with ⟨p, hp⟩
      induction p using Sym2.ind with
      | _ u w => exact hφ u w hp⟩
  obtain ⟨x, y, z, hab, hbc, hac, h1, h2⟩ := hG colG
  exact ⟨φ x, φ y, φ z, hφ x y hab, hφ y z hbc, hφ x z hac, h1, h2⟩

lemma not_forcesMonoTriangle_of_card_edges_lt {V : Type*} [Fintype V] (G : SimpleGraph V)
    {k : ℕ} (hk : G.edgeFinset.card ≤ k) :
    ¬ForcesMonoTriangle G (Fin (k + 1)) := by
  intro hF
  -- Inject `G.edgeSet` into `Fin G.edgeFinset.card`, hence into `Fin (k + 1)`!
  have hcard : Fintype.card G.edgeSet = G.edgeFinset.card := by
    simp [SimpleGraph.edgeFinset]
  let eqv : G.edgeSet ≃ Fin (Fintype.card G.edgeSet) := Fintype.equivFin G.edgeSet
  let col : G.edgeSet → Fin (k + 1) := fun e =>
    ⟨(eqv e).val, by omega⟩
  obtain ⟨x, y, z, hab, hbc, hac, h1, h2⟩ := hF col
  have hinj : Function.Injective col := by
    intro e₁ e₂ heq
    apply eqv.injective
    ext
    simpa [col] using congrArg Fin.val heq
  have heq_edges : (⟨s(x, y), hab⟩ : G.edgeSet) = ⟨s(y, z), hbc⟩ := hinj h1
  have hsym_eq : s(x, y) = s(y, z) := congrArg Subtype.val heq_edges
  rw [Sym2.eq_iff] at hsym_eq
  rcases hsym_eq with ⟨hxy, _⟩ | ⟨hxz, _⟩
  · exact G.ne_of_adj hab hxy
  · exact G.ne_of_adj hac hxz

/-! ## 2. Canonical Finite Graph Models and Subgraph Families -/

/-- A canonical finite simple graph: vertex count `verts : ℕ` with graph `graph : SimpleGraph (Fin verts)`. -/
structure FiniteGraph where
  verts : ℕ
  graph : SimpleGraph (Fin verts)

/-- Injective adjacency-preserving embedding (ordinary subgraph copy) between `FiniteGraph`s. -/
def EmbedsInto (H G : FiniteGraph) : Prop :=
  ∃ φ : Fin H.verts → Fin G.verts, Function.Injective φ ∧
    ∀ u v, H.graph.Adj u v → G.graph.Adj (φ u) (φ v)

/-- Injective adjacency-reflecting embedding (induced subgraph copy) between `FiniteGraph`s. -/
def InducesInto (H G : FiniteGraph) : Prop :=
  ∃ φ : Fin H.verts → Fin G.verts, Function.Injective φ ∧
    ∀ u v, H.graph.Adj u v ↔ G.graph.Adj (φ u) (φ v)

lemma EmbedsInto.refl (G : FiniteGraph) : EmbedsInto G G :=
  ⟨id, Function.injective_id, fun _ _ h => h⟩

lemma InducesInto.refl (G : FiniteGraph) : InducesInto G G :=
  ⟨id, Function.injective_id, fun _ _ => Iff.rfl⟩

lemma EmbedsInto.trans {A B C : FiniteGraph} (h1 : EmbedsInto A B) (h2 : EmbedsInto B C) :
    EmbedsInto A C := by
  rcases h1 with ⟨f, hf, hadjf⟩
  rcases h2 with ⟨g, hg, hadjg⟩
  exact ⟨g ∘ f, hg.comp hf, fun u v h => hadjg _ _ (hadjf u v h)⟩

lemma InducesInto.trans {A B C : FiniteGraph} (h1 : InducesInto A B) (h2 : InducesInto B C) :
    InducesInto A C := by
  rcases h1 with ⟨f, hf, hadjf⟩
  rcases h2 with ⟨g, hg, hadjg⟩
  exact ⟨g ∘ f, hg.comp hf, fun u v => (hadjf u v).trans (hadjg _ _)⟩

lemma InducesInto.toEmbeds {H G : FiniteGraph} (h : InducesInto H G) : EmbedsInto H G := by
  rcases h with ⟨f, hf, hadj⟩
  exact ⟨f, hf, fun u v huv => (hadj u v).mp huv⟩

lemma EmbedsInto.verts_le {H G : FiniteGraph} (h : EmbedsInto H G) : H.verts ≤ G.verts := by
  rcases h with ⟨f, hf, -⟩
  simpa using Fintype.card_le_of_injective f hf

lemma EmbedsInto.edges_le {H G : FiniteGraph} (h : EmbedsInto H G) :
    H.graph.edgeFinset.card ≤ G.graph.edgeFinset.card := by
  rcases h with ⟨f, hf, hadj⟩
  have hinj : Function.Injective (Sym2.map f) := Sym2.map.injective hf
  have hsub : H.graph.edgeFinset.image (Sym2.map f) ⊆ G.graph.edgeFinset := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩
    rw [SimpleGraph.mem_edgeFinset] at he' ⊢
    induction e' using Sym2.ind with
    | _ u v => exact hadj u v he'
  calc H.graph.edgeFinset.card
      = (H.graph.edgeFinset.image (Sym2.map f)).card := (Finset.card_image_of_injective _ hinj).symm
    _ ≤ G.graph.edgeFinset.card := Finset.card_le_card hsub

/-- `ClosedUnderSubgraphs S` means `S` is closed under isomorphism and taking ordinary subgraphs. -/
def ClosedUnderSubgraphs (S : Set FiniteGraph) : Prop :=
  ∀ G ∈ S, ∀ H : FiniteGraph, EmbedsInto H G → H ∈ S

/-- `ClosedUnderInducedSubgraphs S` means `S` is closed under isomorphism and taking induced subgraphs. -/
def ClosedUnderInducedSubgraphs (S : Set FiniteGraph) : Prop :=
  ∀ G ∈ S, ∀ H : FiniteGraph, InducesInto H G → H ∈ S

/-- `AllFiniteSubgraphsIn G S`: every finite ordinary subgraph of `G : SimpleGraph V` belongs to `S`. -/
def AllFiniteSubgraphsIn {V : Type*} (G : SimpleGraph V) (S : Set FiniteGraph) : Prop :=
  ∀ H : FiniteGraph,
    (∃ φ : Fin H.verts → V, Function.Injective φ ∧ ∀ u v, H.graph.Adj u v → G.Adj (φ u) (φ v)) →
    H ∈ S

/-- `AllFiniteInducedSubgraphsIn G S`: every finite induced subgraph of `G : SimpleGraph V` belongs to `S`. -/
def AllFiniteInducedSubgraphsIn {V : Type*} (G : SimpleGraph V) (S : Set FiniteGraph) : Prop :=
  ∀ H : FiniteGraph,
    (∃ φ : Fin H.verts → V, Function.Injective φ ∧ ∀ u v, H.graph.Adj u v ↔ G.Adj (φ u) (φ v)) →
    H ∈ S

/-! ## 3. The `(2|S| - 3)`-Sparsity 2-Colorability Theorem -/

/-- Number of edges of `G` whose endpoints both lie in `S : Finset V`. -/
noncomputable def edgesInside {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Finset V) : ℕ :=
  (G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ S)).card

/-- `SparseFourSubsets G` holds when every subset `S` of `≥ 4` vertices spans at most `2|S| - 3` edges. -/
def SparseFourSubsets {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∀ S : Finset V, 4 ≤ S.card → edgesInside G S ≤ 2 * S.card - 3

lemma edgesInside_univ {V : Type*} [Fintype V] (G : SimpleGraph V) :
    edgesInside G Finset.univ = G.edgeFinset.card := by
  simp [edgesInside]

lemma edgesInside_le_of_emb {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (f : V → W) (hf : Function.Injective f)
    (hadj : ∀ u v, G.Adj u v → H.Adj (f u) (f v)) (S : Finset V) :
    edgesInside G S ≤ edgesInside H (S.image f) := by
  unfold edgesInside
  have hinj : Function.Injective (Sym2.map f) := Sym2.map.injective hf
  rw [← Finset.card_image_of_injective _ hinj]
  apply Finset.card_le_card
  intro e he
  rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩
  rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he' ⊢
  rcases he' with ⟨hadj', hmem'⟩
  induction e' using Sym2.ind with
  | _ u v =>
    refine ⟨hadj u v hadj', ?_⟩
    intro x hx
    simp only [Sym2.map_mk, Sym2.mem_iff] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_image_of_mem f (hmem' u (Sym2.mem_mk_left u v))
    · exact Finset.mem_image_of_mem f (hmem' v (Sym2.mem_mk_right u v))

lemma sparseFourSubsets_of_emb {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (f : V → W) (hf : Function.Injective f)
    (hadj : ∀ u v, G.Adj u v → H.Adj (f u) (f v))
    (hH : SparseFourSubsets H) : SparseFourSubsets G := by
  intro S hS
  have hcard : (S.image f).card = S.card := Finset.card_image_of_injective S hf
  calc edgesInside G S
      ≤ edgesInside H (S.image f) := edgesInside_le_of_emb f hf hadj S
    _ ≤ 2 * (S.image f).card - 3 := hH (S.image f) (by omega)
    _ = 2 * S.card - 3 := by rw [hcard]

private def swapBit (c : Fin 2) : Fin 2 := 1 - c

private lemma swapBit_ne (c : Fin 2) : swapBit c ≠ c := by
  fin_cases c <;> decide

/-- Local star-extension lemma: if `v` has neighbor set `N` of size `≤ 3` and `N` does not induce `K₃`,
any 2-coloring `col0` of the remaining edges extends to incident edges `(v, x)` without creating
a monochromatic triangle at `v`. -/
private lemma extend_star_two_coloring {V : Type*} (G : SimpleGraph V) (v : V)
    (N : Finset V) (hN_card : N.card ≤ 3) (hN_adj : ∀ x, G.Adj v x → x ∈ N)
    (hN_not_k3 : ∀ a ∈ N, ∀ b ∈ N, ∀ c ∈ N,
      a ≠ b → b ≠ c → a ≠ c → ¬(G.Adj a b ∧ G.Adj b c ∧ G.Adj a c))
    (col0 : Sym2 V → Fin 2) :
    ∃ ext : V → Fin 2, ∀ x y : V,
      G.Adj v x → G.Adj v y → G.Adj x y →
        ¬(ext x = ext y ∧ ext y = col0 s(x, y)) := by
  by_cases hex : ∃ a ∈ N, ∃ b ∈ N, G.Adj a b
  · obtain ⟨a, haN, b, hbN, hab⟩ := hex
    have hab_ne : a ≠ b := G.ne_of_adj hab
    have h_third_uniq : ∀ u ∈ N, ∀ w ∈ N, u ≠ a → u ≠ b → w ≠ a → w ≠ b → u = w := by
      intro u hu w hw hua hub hwa hwb
      by_contra huw
      have hsub : ({a, b, u, w} : Finset V) ⊆ N := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl <;> assumption
      have h4 : ({a, b, u, w} : Finset V).card = 4 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_insert_of_notMem, Finset.card_singleton]
        · simpa using huw
        · simp [hub.symm, hwb.symm]
        · simp [hab_ne, hua.symm, hwa.symm]
      have := Finset.card_le_card hsub
      omega
    by_cases hca : ∃ c ∈ N, c ≠ a ∧ c ≠ b ∧ G.Adj a c
    · obtain ⟨c, hcN, hca_ne, hcb_ne, hac⟩ := hca
      have hnbc : ¬G.Adj b c := fun hbc =>
        hN_not_k3 a haN b hbN c hcN hab_ne hcb_ne.symm hca_ne.symm ⟨hab, hbc, hac⟩
      refine ⟨fun z =>
        if z = a then col0 s(a, b)
        else if z = b then swapBit (col0 s(a, b))
        else swapBit (col0 s(a, c)), ?_⟩
      intro x y hvx hvy hxy ⟨h1, h2⟩
      have hxN : x ∈ N := hN_adj x hvx
      have hyN : y ∈ N := hN_adj y hvy
      have hxy_ne : x ≠ y := G.ne_of_adj hxy
      by_cases hxa : x = a
      · subst hxa
        by_cases hyb : y = b
        · subst hyb
          simp [hab_ne.symm] at h1
          exact swapBit_ne (col0 s(x, y)) h1.symm
        · have hyc : y = c := h_third_uniq y hyN c hcN hxy_ne.symm hyb hca_ne hcb_ne
          subst hyc
          have hya : y ≠ x := hxy_ne.symm
          simp [hya, hyb] at h1 h2
          exact swapBit_ne (col0 s(x, y)) h2
      · by_cases hxb : x = b
        · subst hxb
          by_cases hya : y = a
          · subst hya
            have hba : x ≠ y := hxy_ne
            have hsym : s(x, y) = s(y, x) := Sym2.eq_swap
            simp [hba] at h1 h2
            rw [hsym] at h2
            exact swapBit_ne (col0 s(y, x)) h1
          · have hyc : y = c := h_third_uniq y hyN c hcN hya hxy_ne.symm hca_ne hcb_ne
            subst hyc
            exact hnbc hxy
        · have hxc : x = c := h_third_uniq x hxN c hcN hxa hxb hca_ne hcb_ne
          subst hxc
          by_cases hya : y = a
          · subst hya
            have hsym : s(x, y) = s(y, x) := Sym2.eq_swap
            simp [hxa, hxb] at h1 h2
            rw [hsym] at h2
            exact swapBit_ne (col0 s(y, x)) (h1.trans h2)
          · by_cases hyb : y = b
            · subst hyb
              exact hnbc (G.adj_symm hxy)
            · exact hxy_ne (h_third_uniq x hxN y hyN hxa hxb hya hyb)
    · refine ⟨fun z =>
        if z = b then col0 s(a, b)
        else if z = a then swapBit (col0 s(a, b))
        else swapBit (col0 s(b, z)), ?_⟩
      intro x y hvx hvy hxy ⟨h1, h2⟩
      have hxN : x ∈ N := hN_adj x hvx
      have hyN : y ∈ N := hN_adj y hvy
      have hxy_ne : x ≠ y := G.ne_of_adj hxy
      by_cases hxb : x = b
      · subst hxb
        by_cases hya : y = a
        · subst hya
          simp [hab_ne] at h1 h2
          exact swapBit_ne (col0 s(y, x)) h1.symm
        · simp [hya, hxy_ne.symm] at h1 h2
          exact swapBit_ne (col0 s(x, y)) h2
      · by_cases hxa : x = a
        · subst hxa
          by_cases hyb : y = b
          · subst hyb
            simp [hab_ne] at h1 h2
            exact swapBit_ne (col0 s(x, y)) h1
          · exfalso
            exact hca ⟨y, hyN, hxy_ne.symm, hyb, hxy⟩
        · by_cases hyb : y = b
          · subst hyb
            have hsym : s(x, y) = s(y, x) := Sym2.eq_swap
            simp [hxb, hxa] at h1 h2
            rw [hsym] at h2
            exact swapBit_ne (col0 s(y, x)) (h1.trans h2)
          · by_cases hya : y = a
            · subst hya
              exfalso
              exact hca ⟨x, hxN, hxa, hxb, G.adj_symm hxy⟩
            · exact hxy_ne (h_third_uniq x hxN y hyN hxa hxb hya hyb)
  · refine ⟨fun _ => 0, ?_⟩
    intro x y hvx hvy hxy
    exfalso
    exact hex ⟨x, hN_adj x hvx, y, hN_adj y hvy, hxy⟩

private lemma neighbor_not_k3_of_sparse {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : SparseFourSubsets G) (v a b c : V)
    (hva : G.Adj v a) (hvb : G.Adj v b) (hvc : G.Adj v c)
    (hab_ne : a ≠ b) (hbc_ne : b ≠ c) (hac_ne : a ≠ c) :
    ¬(G.Adj a b ∧ G.Adj b c ∧ G.Adj a c) := by
  rintro ⟨hab, hbc, hac⟩
  have hv_ne_a : v ≠ a := G.ne_of_adj hva
  have hv_ne_b : v ≠ b := G.ne_of_adj hvb
  have hv_ne_c : v ≠ c := G.ne_of_adj hvc
  let S : Finset V := {v, a, b, c}
  have hS_card : S.card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
    · simpa using hbc_ne
    · simp [hab_ne, hac_ne]
    · simp [hv_ne_a, hv_ne_b, hv_ne_c]
  let E₆ : Finset (Sym2 V) := {s(v, a), s(v, b), s(v, c), s(a, b), s(b, c), s(a, c)}
  have hE₆_sub : E₆ ⊆ G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ S) := by
    intro e he
    simp only [E₆, Finset.mem_insert, Finset.mem_singleton] at he
    rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset]
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨hva, fun x hx => by simp only [Sym2.mem_iff] at hx; rcases hx with rfl | rfl <;> simp [S]⟩
    · exact ⟨hvb, fun x hx => by simp only [Sym2.mem_iff] at hx; rcases hx with rfl | rfl <;> simp [S]⟩
    · exact ⟨hvc, fun x hx => by simp only [Sym2.mem_iff] at hx; rcases hx with rfl | rfl <;> simp [S]⟩
    · exact ⟨hab, fun x hx => by simp only [Sym2.mem_iff] at hx; rcases hx with rfl | rfl <;> simp [S]⟩
    · exact ⟨hbc, fun x hx => by simp only [Sym2.mem_iff] at hx; rcases hx with rfl | rfl <;> simp [S]⟩
    · exact ⟨hac, fun x hx => by simp only [Sym2.mem_iff] at hx; rcases hx with rfl | rfl <;> simp [S]⟩
  have hE₆_card : E₆.card = 6 := by
    let g : Fin 4 → V := fun i => match i.val with
      | 0 => v
      | 1 => a
      | 2 => b
      | _ => c
    have hg_inj : Function.Injective g := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp [g] at hij ⊢
      all_goals first
        | exact absurd hij hv_ne_a
        | exact absurd hij hv_ne_b
        | exact absurd hij hv_ne_c
        | exact absurd hij.symm hv_ne_a
        | exact absurd hij.symm hv_ne_b
        | exact absurd hij.symm hv_ne_c
        | exact absurd hij hab_ne
        | exact absurd hij hac_ne
        | exact absurd hij.symm hab_ne
        | exact absurd hij hbc_ne
        | exact absurd hij.symm hac_ne
        | exact absurd hij.symm hbc_ne
    let E₀ : Finset (Sym2 (Fin 4)) := {s(0, 1), s(0, 2), s(0, 3), s(1, 2), s(2, 3), s(1, 3)}
    have hE₀_card : E₀.card = 6 := by decide
    have hE₆_eq : E₀.image (Sym2.map g) = E₆ := by
      ext e
      simp [E₀, E₆, g]
    rw [← hE₆_eq, Finset.card_image_of_injective _ (Sym2.map.injective hg_inj), hE₀_card]
  have h6 : 6 ≤ edgesInside G S := by
    unfold edgesInside
    calc 6 = E₆.card := hE₆_card.symm
      _ ≤ _ := Finset.card_le_card hE₆_sub
  have h5 : edgesInside G S ≤ 2 * S.card - 3 := hG S (by omega)
  omega

private lemma exists_deg_le_three_of_sparse {n : ℕ} (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) (hG : SparseFourSubsets G) :
    ∃ v : Fin n, G.degree v ≤ 3 := by
  by_cases hn4 : n < 4
  · refine ⟨⟨0, by omega⟩, ?_⟩
    have := G.degree_lt_card_verts ⟨0, by omega⟩
    simp at this
    omega
  · by_contra! hdeg
    have hsum_ge : 4 * n ≤ ∑ v : Fin n, G.degree v := by
      calc 4 * n = ∑ _v : Fin n, 4 := by simp [Nat.mul_comm]
        _ ≤ ∑ v : Fin n, G.degree v := Finset.sum_le_sum (fun v _ => hdeg v)
    have hshake : ∑ v : Fin n, G.degree v = 2 * G.edgeFinset.card :=
      G.sum_degrees_eq_twice_card_edges
    have huniv : G.edgeFinset.card ≤ 2 * n - 3 := by
      have h := hG Finset.univ (by simp; omega)
      simpa [edgesInside_univ] using h
    omega

/-- **The `(2|S| - 3)`-Sparsity 2-Coloring Theorem**:
Every finite graph `G` with `SparseFourSubsets G` admits a 2-coloring `Sym2 (Fin n) → Fin 2`
without monochromatic triangles. -/
theorem two_colorable_of_sparse_subsets :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)), SparseFourSubsets G →
      ∃ col : Sym2 (Fin n) → Fin 2, ¬HasMonoTriangle G col
  | 0, _G, _ => ⟨fun _ => 0, by rintro ⟨x, -⟩; exact Fin.elim0 x⟩
  | n + 1, G, hG => by
    obtain ⟨v, hv_deg⟩ := exists_deg_le_three_of_sparse (Nat.succ_pos n) G hG
    let emb : Fin n → Fin (n + 1) := v.succAbove
    have hemb_inj : Function.Injective emb := Fin.succAbove_right_injective
    let G' : SimpleGraph (Fin n) := SimpleGraph.comap emb G
    have hadj' : ∀ i j, G'.Adj i j → G.Adj (emb i) (emb j) := fun _ _ h => h
    have hG'_sparse : SparseFourSubsets G' := sparseFourSubsets_of_emb emb hemb_inj hadj' hG
    obtain ⟨col', hcol'⟩ := two_colorable_of_sparse_subsets n G' hG'_sparse
    have hex_pre : ∀ x : Fin (n + 1), x ≠ v → ∃ i : Fin n, emb i = x :=
      fun _ hxv => Fin.exists_succAbove_eq hxv
    let invEmb : (x : Fin (n + 1)) → x ≠ v → Fin n := fun x hxv => Classical.choose (hex_pre x hxv)
    have hinv_eq : ∀ x (hxv : x ≠ v), emb (invEmb x hxv) = x :=
      fun x hxv => Classical.choose_spec (hex_pre x hxv)
    let col0 : Sym2 (Fin (n + 1)) → Fin 2 :=
      Sym2.lift ⟨fun x y =>
        if hxv : x = v then 0
        else if hyv : y = v then 0
        else col' s(invEmb x hxv, invEmb y hyv), by
          intro x y
          by_cases hxv : x = v <;> by_cases hyv : y = v <;> simp [hxv, hyv, Sym2.eq_swap]⟩
    have hcol0_away : ∀ (x y : Fin (n + 1)) (hx : x ≠ v) (hy : y ≠ v),
        col0 s(x, y) = col' s(invEmb x hx, invEmb y hy) := by
      intro x y hx hy
      simp [col0, hx, hy]
    let N : Finset (Fin (n + 1)) := G.neighborFinset v
    have hN_card : N.card ≤ 3 := by simpa [N, SimpleGraph.card_neighborFinset_eq_degree] using hv_deg
    have hN_adj : ∀ x, G.Adj v x → x ∈ N := fun x hx => (G.mem_neighborFinset v x).mpr hx
    have hN_not_k3 : ∀ a ∈ N, ∀ b ∈ N, ∀ c ∈ N,
        a ≠ b → b ≠ c → a ≠ c → ¬(G.Adj a b ∧ G.Adj b c ∧ G.Adj a c) := by
      intro a ha b hb c hc hab hbc hac
      exact neighbor_not_k3_of_sparse hG v a b c
        ((G.mem_neighborFinset v a).mp ha)
        ((G.mem_neighborFinset v b).mp hb)
        ((G.mem_neighborFinset v c).mp hc) hab hbc hac
    obtain ⟨ext, hext⟩ := extend_star_two_coloring G v N hN_card hN_adj hN_not_k3 col0
    let col : Sym2 (Fin (n + 1)) → Fin 2 :=
      Sym2.lift ⟨fun x y =>
        if x = v then ext y
        else if y = v then ext x
        else col0 s(x, y), by
          intro x y
          by_cases hxv : x = v
          · subst hxv
            by_cases hyv : y = x
            · subst hyv; simp
            · simp [hyv]
          · by_cases hyv : y = v
            · subst hyv; simp [hxv]
            · simp [hxv, hyv, Sym2.eq_swap]⟩
    refine ⟨col, ?_⟩
    rintro ⟨x, y, z, hab, hbc, hac, h1, h2⟩
    by_cases hxv : x = v
    · subst hxv
      have hyv : y ≠ x := (G.ne_of_adj hab).symm
      have hzv : z ≠ x := (G.ne_of_adj hac).symm
      have hab_c : col s(x, y) = ext y := by simp [col]
      have hac_c : col s(x, z) = ext z := by simp [col]
      have hbc_c : col s(y, z) = col0 s(y, z) := by simp [col, hyv, hzv]
      apply hext y z hab hac hbc
      exact ⟨by rw [← hab_c, ← hac_c]; exact h1.trans h2, by rw [← hac_c, ← hbc_c]; exact h2.symm⟩
    · by_cases hyv : y = v
      · subst hyv
        have hxv' : x ≠ y := G.ne_of_adj hab
        have hzv : z ≠ y := (G.ne_of_adj hbc).symm
        have hab_c : col s(x, y) = ext x := by simp [col, hxv']
        have hbc_c : col s(y, z) = ext z := by simp [col]
        have hac_c : col s(x, z) = col0 s(x, z) := by simp [col, hxv', hzv]
        apply hext x z (G.adj_symm hab) hbc hac
        exact ⟨by rw [← hab_c, ← hbc_c]; exact h1, by rw [← hbc_c, ← hac_c]; exact h2⟩
      · by_cases hzv : z = v
        · subst hzv
          have hxv' : x ≠ z := G.ne_of_adj hac
          have hyv' : y ≠ z := G.ne_of_adj hbc
          have hac_c : col s(x, z) = ext x := by simp [col, hxv']
          have hbc_c : col s(y, z) = ext y := by simp [col, hyv']
          have hab_c : col s(x, y) = col0 s(x, y) := by simp [col, hxv', hyv']
          apply hext x y (G.adj_symm hac) (G.adj_symm hbc) hab
          exact ⟨by rw [← hac_c, ← hbc_c]; exact h2.symm, by rw [← hbc_c, ← hab_c]; exact h1.symm⟩
        · let ix := invEmb x hxv
          let iy := invEmb y hyv
          let iz := invEmb z hzv
          have hix : emb ix = x := hinv_eq x hxv
          have hiy : emb iy = y := hinv_eq y hyv
          have hiz : emb iz = z := hinv_eq z hzv
          have hab_c : col s(x, y) = col' s(ix, iy) := by simp [col, hxv, hyv, hcol0_away, ix, iy]
          have hbc_c : col s(y, z) = col' s(iy, iz) := by simp [col, hyv, hzv, hcol0_away, iy, iz]
          have hac_c : col s(x, z) = col' s(ix, iz) := by simp [col, hxv, hzv, hcol0_away, ix, iz]
          apply hcol'
          refine ⟨ix, iy, iz,
            by simpa [G', hix, hiy] using hab,
            by simpa [G', hiy, hiz] using hbc,
            by simpa [G', hix, hiz] using hac,
            by rw [← hab_c, ← hbc_c]; exact h1,
            by rw [← hbc_c, ← hac_c]; exact h2⟩

theorem not_forcesMonoTriangle_two_of_sparse {n : ℕ} {G : SimpleGraph (Fin n)}
    (hG : SparseFourSubsets G) : ¬ForcesMonoTriangle G (Fin 2) := by
  intro hF
  rw [forcesMonoTriangle_iff_sym2] at hF
  obtain ⟨col, hcol⟩ := two_colorable_of_sparse_subsets n G hG
  exact hcol (hF col)

/-- **Dense Subgraph Certificate**:
Every finite graph `G` with `ForcesMonoTriangle G (Fin 2)` contains a vertex subset `S`
of size `4 ≤ S.card` spanning at least `2 * S.card - 2` edges! -/
theorem exists_dense_four_plus_subset {n : ℕ} {G : SimpleGraph (Fin n)}
    (hG : ForcesMonoTriangle G (Fin 2)) :
    ∃ S : Finset (Fin n), 4 ≤ S.card ∧ 2 * S.card - 2 ≤ edgesInside G S := by
  by_contra! hsparse
  have hS : SparseFourSubsets G := by
    intro S hS4
    have hlt := hsparse S hS4
    omega
  exact not_forcesMonoTriangle_two_of_sparse hS hG

/-! ## 4. Minimal 2-Color Triangle-Forcing Cores (Clean-Room Formulation) -/

/-- `IsMinimalTwoRamsey M` means `M → (K₃)²_2` and no graph of strictly smaller `(verts, edges)`
embeds into `M` while still forcing a monochromatic triangle under 2 colors. -/
def IsMinimalTwoRamsey (M : FiniteGraph) : Prop :=
  ForcesMonoTriangle M.graph (Fin 2) ∧
  ∀ H : FiniteGraph, EmbedsInto H M → ForcesMonoTriangle H.graph (Fin 2) → EmbedsInto M H

/-- Every finite graph forcing a monochromatic triangle under 2 colors contains a minimal such core. -/
lemma exists_minimal_two_ramsey (G : FiniteGraph) (hG : ForcesMonoTriangle G.graph (Fin 2)) :
    ∃ M : FiniteGraph, IsMinimalTwoRamsey M ∧ EmbedsInto M G := by
  let W : ℕ := G.verts * G.verts + 1
  let P : ℕ → Prop := fun m =>
    ∃ H : FiniteGraph, EmbedsInto H G ∧ ForcesMonoTriangle H.graph (Fin 2) ∧
      H.verts * W + H.graph.edgeFinset.card = m
  have hP : ∃ m, P m := ⟨G.verts * W + G.graph.edgeFinset.card, G, EmbedsInto.refl G, hG, rfl⟩
  let m₀ := Nat.find hP
  obtain ⟨M, hMG, hM2, hm₀⟩ := Nat.find_spec hP
  refine ⟨M, ⟨hM2, ?_⟩, hMG⟩
  intro H hHM hH2
  have hHG : EmbedsInto H G := hHM.trans hMG
  have hmin : m₀ ≤ H.verts * W + H.graph.edgeFinset.card :=
    Nat.find_min' hP ⟨H, hHG, hH2, rfl⟩
  have hle_v : H.verts ≤ M.verts := hHM.verts_le
  have hle_e : H.graph.edgeFinset.card ≤ M.graph.edgeFinset.card := hHM.edges_le
  have heq_v : H.verts = M.verts := by
    by_contra hne
    have hlt_v : H.verts + 1 ≤ M.verts := Nat.succ_le_of_lt (lt_of_le_of_ne hle_v hne)
    have he_lt : H.graph.edgeFinset.card < W := by
      have h1 : H.graph.edgeFinset.card ≤ Fintype.card (Sym2 (Fin H.verts)) := Finset.card_le_univ _
      have h2 : Fintype.card (Sym2 (Fin H.verts)) ≤ G.verts * G.verts := by
        calc Fintype.card (Sym2 (Fin H.verts))
            ≤ Fintype.card (Fin H.verts × Fin H.verts) :=
              Fintype.card_le_of_surjective _ Sym2.mk_surjective
          _ = H.verts * H.verts := by simp
          _ ≤ G.verts * G.verts := Nat.mul_le_mul hHG.verts_le hHG.verts_le
      omega
    have hlt_tot : H.verts * W + H.graph.edgeFinset.card < M.verts * W + M.graph.edgeFinset.card := by
      calc H.verts * W + H.graph.edgeFinset.card
          < H.verts * W + W := by omega
        _ = (H.verts + 1) * W := by ring
        _ ≤ M.verts * W := Nat.mul_le_mul_right W hlt_v
        _ ≤ M.verts * W + M.graph.edgeFinset.card := Nat.le_add_right _ _
    have hm_eq : m₀ = M.verts * W + M.graph.edgeFinset.card := hm₀.symm
    omega
  have hm_eq : m₀ = M.verts * W + M.graph.edgeFinset.card := hm₀.symm
  have hprod_eq : H.verts * W = M.verts * W := by rw [heq_v]
  have heq_e : H.graph.edgeFinset.card = M.graph.edgeFinset.card := by omega
  rcases hHM with ⟨f, hf, hadj⟩
  have hbij : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨hf, by simp [heq_v]⟩
  let invf := Function.surjInv hbij.2
  have hfinv : ∀ x, f (invf x) = x := Function.surjInv_eq hbij.2
  have hinvf : ∀ y, invf (f y) = y := fun y => hf (hfinv (f y))
  have hinj_inv : Function.Injective invf := Function.RightInverse.injective hfinv
  have himg : H.graph.edgeFinset.image (Sym2.map f) = M.graph.edgeFinset := by
    apply Finset.eq_of_subset_of_card_le
    · intro e he
      rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩
      rw [SimpleGraph.mem_edgeFinset] at he' ⊢
      induction e' using Sym2.ind with
      | _ u v => exact hadj u v he'
    · rw [Finset.card_image_of_injective _ (Sym2.map.injective hf), heq_e]
  refine ⟨invf, hinj_inv, ?_⟩
  intro x y hxy
  have hmem : s(x, y) ∈ M.graph.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hxy
  rw [← himg] at hmem
  rcases Finset.mem_image.mp hmem with ⟨e', he', heq⟩
  rw [SimpleGraph.mem_edgeFinset] at he'
  induction e' using Sym2.ind with
  | _ u v =>
    simp only [Sym2.map_mk, Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simpa [hinvf] using he'
    · simpa [hinvf] using H.graph.adj_symm he'

end Erdos638

-- ============================================================================
-- Section from Container.lean
-- ============================================================================

/-!
# Self-Contained Rational Hypergraph Container Theorem (Nenadov–Pham 2024)

We formalize the short greedy container algorithm of Nenadov and Pham (*Combin. Probab. Comput.*
34 (2025), 621–624, `arXiv:2408.08514`) purely over `ℚ` on `Fin N₀`, using the single-function
sandwich invariance design (`containerStep ... F̂ = (F, C)` for every `F ⊆ F̂ ⊆ I`).
-/

namespace Erdos638.Container

open scoped Classical BigOperators

/-- A weighted hypergraph on `Fin N₀` is represented by its finite support `edges : Finset (Finset (Fin N₀))`
together with a rational weight function `wt : Finset (Fin N₀) → ℚ`. -/
structure WeightedHypergraph (N₀ : ℕ) where
  edges : Finset (Finset (Fin N₀))
  wt : Finset (Fin N₀) → ℚ

namespace WeightedHypergraph

variable {N₀ : ℕ}

/-- Total weight of a collection of edges `E`. -/
def weightOf (H : WeightedHypergraph N₀) (E : Finset (Finset (Fin N₀))) : ℚ :=
  ∑ e ∈ E, H.wt e

/-- Total weight of `H`. -/
def totalWeight (H : WeightedHypergraph N₀) : ℚ :=
  H.weightOf H.edges

/-- Codegree weight of a subset `X : Finset (Fin N₀)` inside an edge collection `E`:
sum of `H.wt e` over `e ∈ E` with `X ⊆ e`. -/
def codegWeight (H : WeightedHypergraph N₀) (E : Finset (Finset (Fin N₀))) (X : Finset (Fin N₀)) : ℚ :=
  ∑ e ∈ E.filter (fun e => X ⊆ e), H.wt e

/-- Vertex degree weight of `v : Fin N₀` inside an edge collection `E`. -/
def degWeight (H : WeightedHypergraph N₀) (E : Finset (Finset (Fin N₀))) (v : Fin N₀) : ℚ :=
  H.codegWeight E {v}

/-- `H` is valid of rank `≤ ℓ` on vertex domain `U` if all `e ∈ H.edges` satisfy
`e ⊆ U`, `1 ≤ e.card ≤ ℓ`, and `0 < H.wt e` (with non-negative weights everywhere). -/
structure IsValidOn (H : WeightedHypergraph N₀) (ℓ : ℕ) (U : Finset (Fin N₀)) : Prop where
  sub_domain : ∀ e ∈ H.edges, e ⊆ U
  nonempty_edge : ∀ e ∈ H.edges, 1 ≤ e.card
  card_le : ∀ e ∈ H.edges, e.card ≤ ℓ
  wt_pos : ∀ e ∈ H.edges, 0 < H.wt e
  wt_nonneg : ∀ e, 0 ≤ H.wt e
  total_pos : 0 < H.totalWeight

/-- `(p, K)`-uniformly-spread condition at global scale `N₀`. -/
def IsSpread (H : WeightedHypergraph N₀) (p K : ℚ) : Prop :=
  ∀ X : Finset (Fin N₀), 1 ≤ X.card →
    H.codegWeight H.edges X ≤ H.totalWeight * K * p ^ (X.card - 1) / (N₀ : ℚ)

/-- `I` is an independent set of `H` if no `e ∈ H.edges` satisfies `e ⊆ I`. -/
def IsIndep (H : WeightedHypergraph N₀) (I : Finset (Fin N₀)) : Prop :=
  ∀ e ∈ H.edges, ¬(e ⊆ I)

lemma weightOf_nonneg {H : WeightedHypergraph N₀} (hnn : ∀ e, 0 ≤ H.wt e)
    (E : Finset (Finset (Fin N₀))) : 0 ≤ H.weightOf E :=
  Finset.sum_nonneg (fun e _ => hnn e)

lemma weightOf_mono {H : WeightedHypergraph N₀} (hnn : ∀ e, 0 ≤ H.wt e)
    {E₁ E₂ : Finset (Finset (Fin N₀))} (h : E₁ ⊆ E₂) :
    H.weightOf E₁ ≤ H.weightOf E₂ :=
  Finset.sum_le_sum_of_subset_of_nonneg h (fun e _ _ => hnn e)

lemma weightOf_union_le {H : WeightedHypergraph N₀} (hnn : ∀ e, 0 ≤ H.wt e)
    (E₁ E₂ : Finset (Finset (Fin N₀))) :
    H.weightOf (E₁ ∪ E₂) ≤ H.weightOf E₁ + H.weightOf E₂ := by
  unfold weightOf
  have h := Finset.sum_union_inter (s₁ := E₁) (s₂ := E₂) (f := H.wt)
  have hinter : 0 ≤ ∑ e ∈ E₁ ∩ E₂, H.wt e := Finset.sum_nonneg (fun e _ => hnn e)
  linarith

lemma codegWeight_mono {H : WeightedHypergraph N₀} (hnn : ∀ e, 0 ≤ H.wt e)
    {E₁ E₂ : Finset (Finset (Fin N₀))} (h : E₁ ⊆ E₂) (X : Finset (Fin N₀)) :
    H.codegWeight E₁ X ≤ H.codegWeight E₂ X := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro e he
    rw [Finset.mem_filter] at he ⊢
    exact ⟨h he.1, he.2⟩
  · intro e _ _
    exact hnn e

lemma codegWeight_union_disjoint {H : WeightedHypergraph N₀}
    {E₁ E₂ : Finset (Finset (Fin N₀))} (hd : Disjoint E₁ E₂) (X : Finset (Fin N₀)) :
    H.codegWeight (E₁ ∪ E₂) X = H.codegWeight E₁ X + H.codegWeight E₂ X := by
  unfold codegWeight
  rw [Finset.filter_union, Finset.sum_union]
  exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hd

lemma degWeight_mono {H : WeightedHypergraph N₀} (hnn : ∀ e, 0 ≤ H.wt e)
    {E₁ E₂ : Finset (Finset (Fin N₀))} (h : E₁ ⊆ E₂) (v : Fin N₀) :
    H.degWeight E₁ v ≤ H.degWeight E₂ v :=
  codegWeight_mono hnn h {v}

end WeightedHypergraph

/-! ## Canonical Degree-Maximizing Choice with Lexicographic Tie-Breaking -/

section GreedyChoice

variable {N₀ : ℕ}

/-- Compare two vertices `u, v : Fin N₀` under score `score : Fin N₀ → ℚ`:
`betterVertex score u v` holds if `score v < score u`, or `score u = score v` and `u ≤ v`
(preferring larger degree, then smaller vertex index). -/
def betterVertex (score : Fin N₀ → ℚ) (u v : Fin N₀) : Prop :=
  score v < score u ∨ (score u = score v ∧ u ≤ v)

lemma betterVertex_refl (score : Fin N₀ → ℚ) (u : Fin N₀) : betterVertex score u u :=
  Or.inr ⟨rfl, le_rfl⟩

lemma betterVertex_trans {score : Fin N₀ → ℚ} {a b c : Fin N₀}
    (hab : betterVertex score a b) (hbc : betterVertex score b c) :
    betterVertex score a c := by
  rcases hab with h1 | ⟨h1, h1'⟩ <;> rcases hbc with h2 | ⟨h2, h2'⟩
  · exact Or.inl (lt_trans h2 h1)
  · exact Or.inl (by linarith)
  · exact Or.inl (by linarith)
  · exact Or.inr ⟨h1.trans h2, le_trans h1' h2'⟩

lemma betterVertex_total (score : Fin N₀ → ℚ) (u v : Fin N₀) :
    betterVertex score u v ∨ betterVertex score v u := by
  rcases lt_trichotomy (score u) (score v) with hlt | heq | hgt
  · exact Or.inr (Or.inl hlt)
  · rcases le_total u v with huv | hvu
    · exact Or.inl (Or.inr ⟨heq, huv⟩)
    · exact Or.inr (Or.inr ⟨heq.symm, hvu⟩)
  · exact Or.inl (Or.inl hgt)

lemma betterVertex_antisymm {score : Fin N₀ → ℚ} {u v : Fin N₀}
    (h1 : betterVertex score u v) (h2 : betterVertex score v u) : u = v := by
  rcases h1 with h1 | ⟨h1, h1'⟩ <;> rcases h2 with h2 | ⟨_, h2'⟩
  · exfalso; exact lt_asymm h1 h2
  · exfalso; linarith
  · exfalso; linarith
  · exact le_antisymm h1' h2'

/-- Every nonempty `S : Finset (Fin N₀)` has a unique `betterVertex`-best element. -/
lemma exists_best_vertex (score : Fin N₀ → ℚ) {S : Finset (Fin N₀)} (hS : S.Nonempty) :
    ∃ v ∈ S, ∀ u ∈ S, betterVertex score v u := by
  revert hS
  refine Finset.induction_on S (fun h => absurd rfl h.ne_empty) ?_
  intro x T hxT ih _
  by_cases hT : T.Nonempty
  · obtain ⟨b, hbT, hb⟩ := ih hT
    rcases betterVertex_total score x b with hab | hba
    · refine ⟨x, Finset.mem_insert_self x T, fun u hu => ?_⟩
      rcases Finset.mem_insert.mp hu with hux | huT
      · rw [hux]; exact betterVertex_refl score x
      · exact betterVertex_trans hab (hb u huT)
    · refine ⟨b, Finset.mem_insert_of_mem hbT, fun u hu => ?_⟩
      rcases Finset.mem_insert.mp hu with hux | huT
      · rw [hux]; exact hba
      · exact hb u huT
  · rw [Finset.not_nonempty_iff_eq_empty] at hT
    rw [hT]
    exact ⟨x, Finset.mem_singleton_self x, fun u hu => by
      rw [Finset.mem_singleton.mp hu]; exact betterVertex_refl score x⟩

/-- Pick the unique `betterVertex`-best element of a nonempty `Finset (Fin N₀)`. -/
noncomputable def pickBestVertex (score : Fin N₀ → ℚ) (S : Finset (Fin N₀))
    (hS : S.Nonempty) : Fin N₀ :=
  Classical.choose (exists_best_vertex score hS)

lemma pickBestVertex_mem (score : Fin N₀ → ℚ) {S : Finset (Fin N₀)} (hS : S.Nonempty) :
    pickBestVertex score S hS ∈ S :=
  (Classical.choose_spec (exists_best_vertex score hS)).1

lemma pickBestVertex_best (score : Fin N₀ → ℚ) {S : Finset (Fin N₀)} (hS : S.Nonempty) :
    ∀ u ∈ S, betterVertex score (pickBestVertex score S hS) u :=
  (Classical.choose_spec (exists_best_vertex score hS)).2

lemma pickBestVertex_deg_ge (score : Fin N₀ → ℚ) {S : Finset (Fin N₀)} (hS : S.Nonempty)
    {u : Fin N₀} (hu : u ∈ S) :
    score u ≤ score (pickBestVertex score S hS) := by
  rcases pickBestVertex_best score hS u hu with hlt | ⟨heq, _⟩
  · exact le_of_lt hlt
  · exact le_of_eq heq.symm

/-- **Sandwich Invariance of `pickBestVertex`**:
If `v = pickBestVertex score I hI` belongs to a subset `F̂ ⊆ I`, then `pickBestVertex score F̂ hF̂ = v`! -/
lemma pickBestVertex_sandwich (score : Fin N₀ → ℚ)
    {F_hat I : Finset (Fin N₀)} (hF_hat : F_hat.Nonempty) (hI : I.Nonempty)
    (hsub : F_hat ⊆ I) (hmem : pickBestVertex score I hI ∈ F_hat) :
    pickBestVertex score F_hat hF_hat = pickBestVertex score I hI := by
  apply betterVertex_antisymm
  · exact pickBestVertex_best score hF_hat _ hmem
  · exact pickBestVertex_best score hI _ (hsub (pickBestVertex_mem score hF_hat))

end GreedyChoice

/-! ## Inner Greedy State and Round Transition (Nenadov–Pham Lemma 2.1) -/

section GreedyProcess

variable {N₀ : ℕ}

/-- State during the `s`-round greedy loop of Nenadov–Pham Lemma 2.1. -/
structure GreedyState (N₀ : ℕ) where
  F : Finset (Fin N₀)
  Hp : Finset (Finset (Fin N₀))
  L : Finset (Finset (Fin N₀))
  D : Finset (Finset (Fin N₀))

/-- Active residual hyperedges `R = H[U \ F] \ D`: edges of `H` disjoint from `F` and not in `D`. -/
def GreedyState.R (H : WeightedHypergraph N₀) (st : GreedyState N₀) :
    Finset (Finset (Fin N₀)) :=
  (H.edges.filter (fun e => Disjoint e st.F)) \ st.D

/-- Candidate nonempty subsets `X ⊆ U` of size `1 ≤ |X| ≤ ℓ - 1`. -/
def smallSubsets (ℓ : ℕ) (U : Finset (Fin N₀)) : Finset (Finset (Fin N₀)) :=
  U.powerset.filter (fun X => 1 ≤ X.card ∧ X.card ≤ ℓ - 1)

/-- Single transition step of the greedy loop upon adding a chosen vertex `v`.
Notice this depends ONLY on `(H, ℓ, U, p, K, st, v)` and NOT on `S`! -/
def greedyAdvance (H : WeightedHypergraph N₀) (ℓ : ℕ) (U : Finset (Fin N₀))
    (p K : ℚ) (st : GreedyState N₀) (v : Fin N₀) : GreedyState N₀ :=
  let R := st.R H
  let newly := R.filter (fun e => v ∈ e)
  let R_rem := R.filter (fun e => v ∉ e)
  let Hp' := st.Hp ∪ newly
  let newL := (smallSubsets ℓ U \ st.L).filter (fun X =>
    H.totalWeight * K * p ^ X.card / (N₀ : ℚ) < H.codegWeight Hp' X)
  let L' := st.L ∪ newL
  let newD := newL.biUnion (fun X => R_rem.filter (fun e => X ⊆ e))
  let D' := st.D ∪ newD
  { F := insert v st.F, Hp := Hp', L := L', D := D' }

/-- Run `k` greedy rounds starting from `st`, picking vertices from `S \ st.F`. -/
noncomputable def runGreedyRounds (H : WeightedHypergraph N₀) (ℓ : ℕ) (U : Finset (Fin N₀))
    (p K : ℚ) (S : Finset (Fin N₀)) : ℕ → GreedyState N₀ → GreedyState N₀
  | 0, st => st
  | k + 1, st =>
    if hne : (S \ st.F).Nonempty then
      let v := pickBestVertex (H.degWeight (st.R H)) (S \ st.F) hne
      runGreedyRounds H ℓ U p K S k (greedyAdvance H ℓ U p K st v)
    else
      st

/-- Initial empty greedy state. -/
def initGreedyState : GreedyState N₀ :=
  { F := ∅, Hp := ∅, L := ∅, D := ∅ }

/-- Invariants maintained throughout the `s`-round greedy process. -/
structure GreedyInvariant (H : WeightedHypergraph N₀) (ℓ : ℕ) (U : Finset (Fin N₀))
    (p K : ℚ) (st : GreedyState N₀) : Prop where
  Hp_sub : st.Hp ⊆ H.edges
  D_sub : st.D ⊆ H.edges
  Hp_disjoint_D : Disjoint st.Hp st.D
  Hp_hits_F : ∀ e ∈ st.Hp, ¬Disjoint e st.F
  L_sub : st.L ⊆ smallSubsets ℓ U
  D_covered_by_L : ∀ e ∈ st.D, ∃ X ∈ st.L, X ⊆ e
  L_heavy : ∀ X ∈ st.L, H.totalWeight * K * p ^ X.card / (N₀ : ℚ) < H.codegWeight st.Hp X
  L_kills_R : ∀ X ∈ st.L, ∀ e ∈ st.R H, ¬(X ⊆ e)
  nonL_light : ∀ X ∈ smallSubsets ℓ U \ st.L,
    H.codegWeight st.Hp X ≤ H.totalWeight * K * p ^ X.card / (N₀ : ℚ)
  L_capped_disjoint : ∀ X ∈ smallSubsets ℓ U, Disjoint X st.F →
    H.codegWeight st.Hp X ≤ 2 * H.totalWeight * K * p ^ X.card / (N₀ : ℚ)
  partition_edges : H.edges ⊆ st.R H ∪ st.Hp ∪ st.D

lemma greedyInvariant_init (H : WeightedHypergraph N₀) (ℓ : ℕ) (U : Finset (Fin N₀))
    (p K : ℚ) (hH : H.IsValidOn ℓ U) (hp : 0 < p) (hK : 0 < K) (hN₀ : 0 < N₀) :
    GreedyInvariant H ℓ U p K initGreedyState := by
  have hW : 0 ≤ H.totalWeight := le_of_lt hH.total_pos
  refine
    { Hp_sub := Finset.empty_subset _
      D_sub := Finset.empty_subset _
      Hp_disjoint_D := Finset.disjoint_empty_left _
      Hp_hits_F := fun _ he => absurd he (Finset.notMem_empty _)
      L_sub := Finset.empty_subset _
      D_covered_by_L := fun _ he => absurd he (Finset.notMem_empty _)
      L_heavy := fun _ hX => absurd hX (Finset.notMem_empty _)
      L_kills_R := fun _ hX => absurd hX (Finset.notMem_empty _)
      nonL_light := ?_
      L_capped_disjoint := ?_
      partition_edges := ?_ }
  · intro X _
    simp only [initGreedyState, WeightedHypergraph.codegWeight, Finset.filter_empty, Finset.sum_empty]
    positivity
  · intro X _ _
    simp only [initGreedyState, WeightedHypergraph.codegWeight, Finset.filter_empty, Finset.sum_empty]
    positivity
  · intro e he
    simp [initGreedyState, GreedyState.R, he]

lemma greedyAdvance_R_subset (H : WeightedHypergraph N₀) (ℓ : ℕ) (U : Finset (Fin N₀))
    (p K : ℚ) (st : GreedyState N₀) (v : Fin N₀) :
    (greedyAdvance H ℓ U p K st v).R H ⊆ st.R H := by
  intro e he
  simp only [greedyAdvance, GreedyState.R, Finset.mem_sdiff, Finset.mem_filter,
    Finset.disjoint_insert_right, Finset.mem_union] at he ⊢
  exact ⟨⟨he.1.1, he.1.2.2⟩, fun hd => he.2 (Or.inl hd)⟩

lemma greedyAdvance_F (H : WeightedHypergraph N₀) (ℓ : ℕ) (U : Finset (Fin N₀))
    (p K : ℚ) (st : GreedyState N₀) (v : Fin N₀) :
    (greedyAdvance H ℓ U p K st v).F = insert v st.F := rfl

lemma greedyAdvance_Hp_disjoint_union (H : WeightedHypergraph N₀) (ℓ : ℕ) (U : Finset (Fin N₀))
    (p K : ℚ) (st : GreedyState N₀) (v : Fin N₀) (hinv : GreedyInvariant H ℓ U p K st) :
    Disjoint st.Hp ((st.R H).filter (fun e => v ∈ e)) := by
  rw [Finset.disjoint_left]
  intro e heHp heNew
  have hdisj : Disjoint e st.F := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp heNew).1).1).2
  exact hinv.Hp_hits_F e heHp hdisj

lemma greedyAdvance_weightOf_Hp (H : WeightedHypergraph N₀) (ℓ : ℕ) (U : Finset (Fin N₀))
    (p K : ℚ) (st : GreedyState N₀) (v : Fin N₀) (hinv : GreedyInvariant H ℓ U p K st) :
    H.weightOf (greedyAdvance H ℓ U p K st v).Hp =
      H.weightOf st.Hp + H.degWeight (st.R H) v := by
  have hd := greedyAdvance_Hp_disjoint_union H ℓ U p K st v hinv
  change ∑ e ∈ st.Hp ∪ (st.R H).filter (fun e => v ∈ e), H.wt e =
    (∑ e ∈ st.Hp, H.wt e) + ∑ e ∈ (st.R H).filter (fun e => {v} ⊆ e), H.wt e
  rw [Finset.sum_union hd]
  congr 1
  apply Finset.sum_congr ?_ (fun _ _ => rfl)
  ext e
  simp

lemma greedyAdvance_preserves (H : WeightedHypergraph N₀) (ℓ : ℕ) (U : Finset (Fin N₀))
    (p K : ℚ) (st : GreedyState N₀) (v : Fin N₀)
    (hH : H.IsValidOn ℓ U) (hsp : H.IsSpread p K)
    (hinv : GreedyInvariant H ℓ U p K st) :
    GreedyInvariant H ℓ U p K (greedyAdvance H ℓ U p K st v) := by
  set R := st.R H
  set newly := R.filter (fun e => v ∈ e)
  set R_rem := R.filter (fun e => v ∉ e)
  set Hp' := st.Hp ∪ newly
  set newL := (smallSubsets ℓ U \ st.L).filter (fun X =>
    H.totalWeight * K * p ^ X.card / (N₀ : ℚ) < H.codegWeight Hp' X)
  set L' := st.L ∪ newL
  set newD := newL.biUnion (fun X => R_rem.filter (fun e => X ⊆ e))
  set D' := st.D ∪ newD
  have hR_sub_edges : R ⊆ H.edges := fun e he =>
    (Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1).1
  have hR_disj_F : ∀ e ∈ R, Disjoint e st.F := fun e he =>
    (Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1).2
  have hR_not_D : ∀ e ∈ R, e ∉ st.D := fun e he => (Finset.mem_sdiff.mp he).2
  have hnewly_disj_Hp : Disjoint st.Hp newly :=
    greedyAdvance_Hp_disjoint_union H ℓ U p K st v hinv
  have hnewly_sub_edges : newly ⊆ H.edges :=
    (Finset.filter_subset _ _).trans hR_sub_edges
  have hnewD_sub_R_rem : newD ⊆ R_rem := by
    intro e he
    rcases Finset.mem_biUnion.mp he with ⟨X, _, heX⟩
    exact (Finset.mem_filter.mp heX).1
  have hnewD_sub_edges : newD ⊆ H.edges :=
    hnewD_sub_R_rem.trans ((Finset.filter_subset _ _).trans hR_sub_edges)
  refine
    { Hp_sub := Finset.union_subset hinv.Hp_sub hnewly_sub_edges
      D_sub := Finset.union_subset hinv.D_sub hnewD_sub_edges
      Hp_disjoint_D := ?_
      Hp_hits_F := ?_
      L_sub := ?_
      D_covered_by_L := ?_
      L_heavy := ?_
      L_kills_R := ?_
      nonL_light := ?_
      L_capped_disjoint := ?_
      partition_edges := ?_ }
  · -- `Disjoint Hp' D'`
    rw [Finset.disjoint_left]
    intro e heHp' heD'
    rcases Finset.mem_union.mp heHp' with heHp | heNew <;>
      rcases Finset.mem_union.mp heD' with heD | heNewD
    · exact Finset.disjoint_left.mp hinv.Hp_disjoint_D heHp heD
    · have heR : e ∈ R := (Finset.mem_filter.mp (hnewD_sub_R_rem heNewD)).1
      exact hinv.Hp_hits_F e heHp (hR_disj_F e heR)
    · exact hR_not_D e (Finset.mem_filter.mp heNew).1 heD
    · have hv_in : v ∈ e := (Finset.mem_filter.mp heNew).2
      have hv_not : v ∉ e := (Finset.mem_filter.mp (hnewD_sub_R_rem heNewD)).2
      exact hv_not hv_in
  · -- `Hp_hits_F`
    intro e heHp' hdisj'
    rw [greedyAdvance_F, Finset.disjoint_insert_right] at hdisj'
    rcases Finset.mem_union.mp heHp' with heHp | heNew
    · exact hinv.Hp_hits_F e heHp hdisj'.2
    · exact hdisj'.1 (Finset.mem_filter.mp heNew).2
  · -- `L_sub`
    refine Finset.union_subset hinv.L_sub ?_
    exact (Finset.filter_subset _ _).trans Finset.sdiff_subset
  · -- `D_covered_by_L`
    intro e heD'
    rcases Finset.mem_union.mp heD' with heD | heNewD
    · obtain ⟨X, hXL, hXe⟩ := hinv.D_covered_by_L e heD
      exact ⟨X, Finset.mem_union_left _ hXL, hXe⟩
    · rcases Finset.mem_biUnion.mp heNewD with ⟨X, hXnewL, heX⟩
      exact ⟨X, Finset.mem_union_right _ hXnewL, (Finset.mem_filter.mp heX).2⟩
  · -- `L_heavy`
    intro X hXL'
    rcases Finset.mem_union.mp hXL' with hXL | hXnewL
    · exact lt_of_lt_of_le (hinv.L_heavy X hXL)
        (H.codegWeight_mono hH.wt_nonneg Finset.subset_union_left X)
    · exact (Finset.mem_filter.mp hXnewL).2
  · -- `L_kills_R`
    intro X hXL' e heR' hXe
    have heR : e ∈ R := greedyAdvance_R_subset H ℓ U p K st v heR'
    rcases Finset.mem_union.mp hXL' with hXL | hXnewL
    · exact hinv.L_kills_R X hXL e heR hXe
    · simp only [greedyAdvance, GreedyState.R, Finset.mem_sdiff, Finset.mem_filter,
        Finset.disjoint_insert_right, Finset.mem_union] at heR'
      have heR_rem : e ∈ R_rem := Finset.mem_filter.mpr ⟨heR, heR'.1.2.1⟩
      have heNewD : e ∈ newD := Finset.mem_biUnion.mpr ⟨X, hXnewL, Finset.mem_filter.mpr ⟨heR_rem, hXe⟩⟩
      exact heR'.2 (Or.inr heNewD)
  · -- `nonL_light`
    intro X hXnon
    have hXs : X ∈ smallSubsets ℓ U := (Finset.mem_sdiff.mp hXnon).1
    have hXnotL' : X ∉ L' := (Finset.mem_sdiff.mp hXnon).2
    have hXnotL : X ∉ st.L := fun h => hXnotL' (Finset.mem_union_left _ h)
    have hXnotNew : X ∉ newL := fun h => hXnotL' (Finset.mem_union_right _ h)
    by_contra! hgt
    exact hXnotNew (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hXs, hXnotL⟩, hgt⟩)
  · -- `L_capped_disjoint`: key Nenadov–Pham observation!
    intro X hXs hXdisj
    rw [greedyAdvance_F, Finset.disjoint_insert_right] at hXdisj
    rcases hXdisj with ⟨hvX, hXdisjF⟩
    have hHp_eq : (greedyAdvance H ℓ U p K st v).Hp = st.Hp ∪ newly := rfl
    rw [hHp_eq]
    by_cases hXL : X ∈ st.L
    · have hzero : H.codegWeight newly X = 0 := by
        unfold WeightedHypergraph.codegWeight
        apply Finset.sum_eq_zero
        intro e he
        rcases Finset.mem_filter.mp he with ⟨heNew, hXe⟩
        exfalso
        exact hinv.L_kills_R X hXL e (Finset.mem_filter.mp heNew).1 hXe
      rw [H.codegWeight_union_disjoint hnewly_disj_Hp, hzero, add_zero]
      exact hinv.L_capped_disjoint X hXs hXdisjF
    · have hold := hinv.nonL_light X (Finset.mem_sdiff.mpr ⟨hXs, hXL⟩)
      have hXcard : 1 ≤ X.card := (Finset.mem_filter.mp hXs).2.1
      have hsub_ins : newly.filter (fun e => X ⊆ e) ⊆ H.edges.filter (fun e => insert v X ⊆ e) := by
        intro e he
        rcases Finset.mem_filter.mp he with ⟨heNew, hXe⟩
        rcases Finset.mem_filter.mp heNew with ⟨heR, hve⟩
        exact Finset.mem_filter.mpr ⟨hR_sub_edges heR, Finset.insert_subset_iff.mpr ⟨hve, hXe⟩⟩
      have hcard_ins : (insert v X).card = X.card + 1 := Finset.card_insert_of_notMem hvX
      have hdelta : H.codegWeight newly X ≤ H.totalWeight * K * p ^ X.card / (N₀ : ℚ) := by
        calc H.codegWeight newly X
            ≤ H.codegWeight H.edges (insert v X) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_ins (fun _ _ _ => hH.wt_nonneg _)
          _ ≤ H.totalWeight * K * p ^ ((insert v X).card - 1) / (N₀ : ℚ) :=
              hsp (insert v X) (by omega)
          _ = H.totalWeight * K * p ^ X.card / (N₀ : ℚ) := by rw [hcard_ins]; simp
      rw [H.codegWeight_union_disjoint hnewly_disj_Hp]
      have htwo : 2 * H.totalWeight * K * p ^ X.card / (N₀ : ℚ) =
          H.totalWeight * K * p ^ X.card / (N₀ : ℚ) + H.totalWeight * K * p ^ X.card / (N₀ : ℚ) := by ring
      linarith
  · -- `partition_edges`
    intro e he
    rcases Finset.mem_union.mp (hinv.partition_edges he) with heR_Hp | heD
    · rcases Finset.mem_union.mp heR_Hp with heR | heHp
      · by_cases hve : v ∈ e
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨heR, hve⟩)))
        · by_cases heNewD : e ∈ newD
          · exact Finset.mem_union_right _ (Finset.mem_union_right _ heNewD)
          · apply Finset.mem_union_left _ (Finset.mem_union_left _ _)
            simp only [greedyAdvance, GreedyState.R, Finset.mem_sdiff, Finset.mem_filter,
              Finset.disjoint_insert_right, Finset.mem_union]
            refine ⟨⟨he, hve, hR_disj_F e heR⟩, ?_⟩
            rintro (heD | heND)
            · exact hR_not_D e heR heD
            · exact heNewD heND
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _ heHp))
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ heD)

/-- Properties of `runGreedyRounds` after `k` rounds when `(I \ st.F).card ≥ k`. -/
lemma runGreedyRounds_spec (H : WeightedHypergraph N₀) (ℓ : ℕ) (U : Finset (Fin N₀))
    (p K : ℚ) (I : Finset (Fin N₀)) (hH : H.IsValidOn ℓ U) (hsp : H.IsSpread p K) :
    ∀ (k : ℕ) (st : GreedyState N₀),
      GreedyInvariant H ℓ U p K st →
      st.F ⊆ I →
      k ≤ (I \ st.F).card →
      let st' := runGreedyRounds H ℓ U p K I k st
      GreedyInvariant H ℓ U p K st' ∧
      st.F ⊆ st'.F ∧
      st'.F ⊆ I ∧
      st'.F.card = st.F.card + k ∧
      st'.R H ⊆ st.R H ∧
      (∀ u ∈ I \ st'.F, H.weightOf st.Hp + (k : ℚ) * H.degWeight (st'.R H) u ≤ H.weightOf st'.Hp) ∧
      (∀ F_hat : Finset (Fin N₀), st'.F ⊆ F_hat → F_hat ⊆ I →
        runGreedyRounds H ℓ U p K F_hat k st = st')
  | 0, st, hinv, hFI, _ => by
    simp only [runGreedyRounds]
    refine ⟨hinv, Finset.Subset.refl _, hFI, by omega, Finset.Subset.refl _, ?_, ?_⟩
    · intro u _; simp
    · intro _ _ _; trivial
  | k + 1, st, hinv, hFI, hk => by
    have hne : (I \ st.F).Nonempty := Finset.card_pos.mp (by omega)
    let v := pickBestVertex (H.degWeight (st.R H)) (I \ st.F) hne
    have hv_mem : v ∈ I \ st.F := pickBestVertex_mem (H.degWeight (st.R H)) hne
    have hv_I : v ∈ I := (Finset.mem_sdiff.mp hv_mem).1
    have hv_notF : v ∉ st.F := (Finset.mem_sdiff.mp hv_mem).2
    let st₁ := greedyAdvance H ℓ U p K st v
    have hrun_eq : runGreedyRounds H ℓ U p K I (k + 1) st = runGreedyRounds H ℓ U p K I k st₁ := by
      simp [runGreedyRounds, hne, v, st₁]
    have hinv₁ : GreedyInvariant H ℓ U p K st₁ := greedyAdvance_preserves H ℓ U p K st v hH hsp hinv
    have hF₁_sub : st₁.F ⊆ I := Finset.insert_subset_iff.mpr ⟨hv_I, hFI⟩
    have hsdiff_card : (I \ st₁.F).card + 1 = (I \ st.F).card := by
      have heq : insert v (I \ insert v st.F) = I \ st.F := by
        ext x
        simp only [Finset.mem_insert, Finset.mem_sdiff, not_or]
        constructor
        · rintro (rfl | ⟨hxI, _, hxF⟩)
          · exact ⟨hv_I, hv_notF⟩
          · exact ⟨hxI, hxF⟩
        · rintro ⟨hxI, hxF⟩
          by_cases hxv : x = v
          · exact Or.inl hxv
          · exact Or.inr ⟨hxI, hxv, hxF⟩
      have hv_not_sdiff : v ∉ I \ insert v st.F := by simp
      have hcard := Finset.card_insert_of_notMem hv_not_sdiff
      rw [heq] at hcard
      simpa [st₁, greedyAdvance_F] using hcard.symm
    obtain ⟨hinv', hsub₁', hF'_I, hcard', hR'_sub₁, hdeg_ih, hsand_ih⟩ :=
      runGreedyRounds_spec H ℓ U p K I hH hsp k st₁ hinv₁ hF₁_sub (by omega)
    rw [hrun_eq]
    set st' := runGreedyRounds H ℓ U p K I k st₁
    have hF_sub' : st.F ⊆ st'.F := (Finset.subset_insert v st.F).trans hsub₁'
    have hR'_sub : st'.R H ⊆ st.R H := hR'_sub₁.trans (greedyAdvance_R_subset H ℓ U p K st v)
    refine ⟨hinv', hF_sub', hF'_I, ?_, hR'_sub, ?_, ?_⟩
    · have hF₁_card : st₁.F.card = st.F.card + 1 := Finset.card_insert_of_notMem hv_notF
      omega
    · -- Equation (4) of Nenadov–Pham: `w(Hp') ≥ w(Hp) + (k + 1) * deg_{R'}(u)`
      intro u hu
      have hu_I : u ∈ I := (Finset.mem_sdiff.mp hu).1
      have hu_notF' : u ∉ st'.F := (Finset.mem_sdiff.mp hu).2
      have hu_notF : u ∉ st.F := fun h => hu_notF' (hF_sub' h)
      have hu_sdiff : u ∈ I \ st.F := Finset.mem_sdiff.mpr ⟨hu_I, hu_notF⟩
      have hdeg_le_v : H.degWeight (st'.R H) u ≤ H.degWeight (st.R H) v := by
        calc H.degWeight (st'.R H) u
            ≤ H.degWeight (st.R H) u := H.degWeight_mono hH.wt_nonneg hR'_sub u
          _ ≤ H.degWeight (st.R H) v := pickBestVertex_deg_ge _ hne hu_sdiff
      have hwt₁ : H.weightOf st₁.Hp = H.weightOf st.Hp + H.degWeight (st.R H) v :=
        greedyAdvance_weightOf_Hp H ℓ U p K st v hinv
      have hih_u := hdeg_ih u hu
      push_cast
      linarith
    · -- Sandwich invariance: `runGreedyRounds ... F_hat (k + 1) st = st'`!
      intro F_hat hst'_Fhat hFhat_I
      have hv_in_st' : v ∈ st'.F := hsub₁' (Finset.mem_insert_self v st.F)
      have hv_in_Fhat : v ∈ F_hat \ st.F :=
        Finset.mem_sdiff.mpr ⟨hst'_Fhat hv_in_st', hv_notF⟩
      have hne_hat : (F_hat \ st.F).Nonempty := ⟨v, hv_in_Fhat⟩
      have hsub_sdiff : F_hat \ st.F ⊆ I \ st.F := Finset.sdiff_subset_sdiff hFhat_I (Finset.Subset.refl _)
      have hpick_eq : pickBestVertex (H.degWeight (st.R H)) (F_hat \ st.F) hne_hat = v :=
        pickBestVertex_sandwich _ hne_hat hne hsub_sdiff hv_in_Fhat
      simp only [runGreedyRounds, hne_hat, dif_pos, hpick_eq]
      exact hsand_ih F_hat hst'_Fhat hFhat_I

/-- Equation (3) of Nenadov–Pham: `2 ^ ℓ * H.weightOf st.Hp ≥ p * H.weightOf st.D`! -/
lemma weightOf_D_bound {H : WeightedHypergraph N₀} {ℓ : ℕ} {U : Finset (Fin N₀)}
    {p K : ℚ} {st : GreedyState N₀}
    (hH : H.IsValidOn ℓ U) (hsp : H.IsSpread p K)
    (hp : 0 < p) (hinv : GreedyInvariant H ℓ U p K st) :
    p * H.weightOf st.D ≤ (2 : ℚ) ^ ℓ * H.weightOf st.Hp := by
  -- Step 1: `H.weightOf st.D ≤ ∑_{X ∈ st.L} H.codegWeight H.edges X`
  have hD_le_sumL : H.weightOf st.D ≤ ∑ X ∈ st.L, H.codegWeight H.edges X := by
    have hbi_le : ∀ T : Finset (Finset (Fin N₀)),
        H.weightOf (T.biUnion (fun X => H.edges.filter (fun e => X ⊆ e))) ≤
          ∑ X ∈ T, H.codegWeight H.edges X := by
      intro T
      refine Finset.induction_on T (by simp [WeightedHypergraph.weightOf]) ?_
      intro a B haB ih
      rw [Finset.biUnion_insert, Finset.sum_insert haB]
      calc H.weightOf (H.edges.filter (fun e => a ⊆ e) ∪
              B.biUnion (fun X => H.edges.filter (fun e => X ⊆ e)))
          ≤ H.weightOf (H.edges.filter (fun e => a ⊆ e)) +
              H.weightOf (B.biUnion (fun X => H.edges.filter (fun e => X ⊆ e))) :=
            H.weightOf_union_le hH.wt_nonneg _ _
        _ ≤ H.codegWeight H.edges a + ∑ X ∈ B, H.codegWeight H.edges X :=
            add_le_add le_rfl ih
    have hD_sub_bi : st.D ⊆ st.L.biUnion (fun X => H.edges.filter (fun e => X ⊆ e)) := by
      intro e heD
      obtain ⟨X, hXL, hXe⟩ := hinv.D_covered_by_L e heD
      exact Finset.mem_biUnion.mpr ⟨X, hXL, Finset.mem_filter.mpr ⟨hinv.D_sub heD, hXe⟩⟩
    exact (H.weightOf_mono hH.wt_nonneg hD_sub_bi).trans (hbi_le st.L)
  -- Step 2: For each `X ∈ st.L`, `p * H.codegWeight H.edges X ≤ H.codegWeight st.Hp X`
  have hp_sumL : p * ∑ X ∈ st.L, H.codegWeight H.edges X ≤ ∑ X ∈ st.L, H.codegWeight st.Hp X := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro X hXL
    have hXs : X ∈ smallSubsets ℓ U := hinv.L_sub hXL
    have hXcard : 1 ≤ X.card := (Finset.mem_filter.mp hXs).2.1
    have hspX := hsp X hXcard
    have hheavyX := hinv.L_heavy X hXL
    have hp_pow : p * (H.totalWeight * K * p ^ (X.card - 1) / (N₀ : ℚ)) =
        H.totalWeight * K * p ^ X.card / (N₀ : ℚ) := by
      have hpow : p * p ^ (X.card - 1) = p ^ X.card := by
        cases hxc : X.card with
        | zero => omega
        | succ m => simp [pow_succ']
      calc p * (H.totalWeight * K * p ^ (X.card - 1) / (N₀ : ℚ))
          = H.totalWeight * K * (p * p ^ (X.card - 1)) / (N₀ : ℚ) := by ring
        _ = H.totalWeight * K * p ^ X.card / (N₀ : ℚ) := by rw [hpow]
    have hmul : p * H.codegWeight H.edges X ≤ p * (H.totalWeight * K * p ^ (X.card - 1) / (N₀ : ℚ)) :=
      mul_le_mul_of_nonneg_left hspX (le_of_lt hp)
    linarith
  -- Step 3: Double-count `(X, e)` with `X ∈ st.L`, `e ∈ st.Hp`, `X ⊆ e`: each `e ∈ st.Hp` has `e.card ≤ ℓ`,
  -- so `e.powerset.card = 2 ^ e.card ≤ 2 ^ ℓ`!
  have hsumL_le_Hp : ∑ X ∈ st.L, H.codegWeight st.Hp X ≤ (2 : ℚ) ^ ℓ * H.weightOf st.Hp := by
    unfold WeightedHypergraph.codegWeight WeightedHypergraph.weightOf
    have hswap : ∑ X ∈ st.L, ∑ e ∈ st.Hp.filter (fun e => X ⊆ e), H.wt e =
        ∑ e ∈ st.Hp, ((st.L.filter (fun X => X ⊆ e)).card : ℚ) * H.wt e := by
      calc ∑ X ∈ st.L, ∑ e ∈ st.Hp.filter (fun e => X ⊆ e), H.wt e
          = ∑ X ∈ st.L, ∑ e ∈ st.Hp, (if X ⊆ e then H.wt e else 0) := by
              refine Finset.sum_congr rfl (fun X _ => ?_)
              rw [Finset.sum_filter]
        _ = ∑ e ∈ st.Hp, ∑ X ∈ st.L, (if X ⊆ e then H.wt e else 0) := Finset.sum_comm
        _ = ∑ e ∈ st.Hp, ((st.L.filter (fun X => X ⊆ e)).card : ℚ) * H.wt e := by
              refine Finset.sum_congr rfl (fun e _ => ?_)
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hswap, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro e heHp
    have he_card : e.card ≤ ℓ := hH.card_le e (hinv.Hp_sub heHp)
    have hsub_pow : st.L.filter (fun X => X ⊆ e) ⊆ e.powerset := by
      intro X hX
      exact Finset.mem_powerset.mpr (Finset.mem_filter.mp hX).2
    have hcard_pow : (st.L.filter (fun X => X ⊆ e)).card ≤ 2 ^ ℓ := by
      calc (st.L.filter (fun X => X ⊆ e)).card
          ≤ e.powerset.card := Finset.card_le_card hsub_pow
        _ = 2 ^ e.card := Finset.card_powerset e
        _ ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by norm_num) he_card
    have hcard_q : ((st.L.filter (fun X => X ⊆ e)).card : ℚ) ≤ (2 : ℚ) ^ ℓ := by
      exact_mod_cast hcard_pow
    exact mul_le_mul_of_nonneg_right hcard_q (hH.wt_nonneg e)
  have hpD : p * H.weightOf st.D ≤ p * ∑ X ∈ st.L, H.codegWeight H.edges X :=
    mul_le_mul_of_nonneg_left hD_le_sumL (le_of_lt hp)
  linarith

/-! ## Lower-Uniformity Projection (Case 1) and Single-Step Container Lemma 2.1 -/

/-- Project `Hp` onto `U \ F` by mapping each `e ∈ Hp` with `(e \ F).Nonempty` to `e \ F`
and summing weights across preimages. -/
def projectHypergraph (H : WeightedHypergraph N₀) (Hp : Finset (Finset (Fin N₀)))
    (F : Finset (Fin N₀)) : WeightedHypergraph N₀ where
  edges := (Hp.filter (fun e => (e \ F).Nonempty)).image (fun e => e \ F)
  wt := fun Y =>
    if Y.Nonempty ∧ Disjoint Y F then
      ∑ e ∈ Hp.filter (fun e => e \ F = Y), H.wt e
    else 0

lemma projectHypergraph_totalWeight {H : WeightedHypergraph N₀} {ℓ : ℕ} {U I : Finset (Fin N₀)}
    {p K : ℚ} {st : GreedyState N₀}
    (_hH : H.IsValidOn ℓ U) (hinv : GreedyInvariant H ℓ U p K st)
    (hF_sub : st.F ⊆ I) (hIndep : H.IsIndep I) :
    (projectHypergraph H st.Hp st.F).totalWeight = H.weightOf st.Hp := by
  -- Because `st.F ⊆ I` and `I` is independent in `H`, NO edge `e ∈ st.Hp ⊆ H.edges` satisfies `e ⊆ st.F`!
  -- Hence `(e \ st.F).Nonempty` holds for ALL `e ∈ st.Hp`!
  have hall_ne : ∀ e ∈ st.Hp, (e \ st.F).Nonempty := by
    intro e heHp
    rw [Finset.sdiff_nonempty]
    intro hsubF
    exact hIndep e (hinv.Hp_sub heHp) (hsubF.trans hF_sub)
  have hfilt_eq : st.Hp.filter (fun e => (e \ st.F).Nonempty) = st.Hp :=
    Finset.filter_true_of_mem hall_ne
  unfold WeightedHypergraph.totalWeight WeightedHypergraph.weightOf projectHypergraph
  dsimp only
  rw [hfilt_eq]
  rw [← Finset.sum_fiberwise_of_maps_to (s := st.Hp) (t := st.Hp.image (fun e => e \ st.F))
    (g := fun e => e \ st.F) (f := H.wt) (fun e he => Finset.mem_image_of_mem _ he)]
  apply Finset.sum_congr rfl
  intro Y hY
  rcases Finset.mem_image.mp hY with ⟨e₀, he₀, rfl⟩
  have hne₀ : (e₀ \ st.F).Nonempty := hall_ne e₀ he₀
  have hdisj₀ : Disjoint (e₀ \ st.F) st.F := Finset.sdiff_disjoint
  simp [hne₀, hdisj₀]

lemma projectHypergraph_valid_and_spread {H : WeightedHypergraph N₀} {ℓ : ℕ} {U I : Finset (Fin N₀)}
    {p K α : ℚ} {st : GreedyState N₀}
    (hℓ : 2 ≤ ℓ) (hH : H.IsValidOn ℓ U) (_hsp : H.IsSpread p K)
    (hp : 0 < p) (hK : 0 < K) (hα : 0 < α) (hN₀ : 0 < N₀)
    (hinv : GreedyInvariant H ℓ U p K st)
    (hF_sub : st.F ⊆ I) (hIndep : H.IsIndep I)
    (hheavy : α * p * H.totalWeight ≤ H.weightOf st.Hp) :
    let H₂ := projectHypergraph H st.Hp st.F
    H₂.IsValidOn (ℓ - 1) (U \ st.F) ∧
    H₂.IsSpread p (2 * K / α) ∧
    H₂.IsIndep (I \ st.F) := by
  set H₂ := projectHypergraph H st.Hp st.F
  have hall_ne : ∀ e ∈ st.Hp, (e \ st.F).Nonempty := by
    intro e heHp
    rw [Finset.sdiff_nonempty]
    intro hsubF
    exact hIndep e (hinv.Hp_sub heHp) (hsubF.trans hF_sub)
  have htot_eq : H₂.totalWeight = H.weightOf st.Hp :=
    projectHypergraph_totalWeight hH hinv hF_sub hIndep
  have htot_pos : 0 < H₂.totalWeight := by
    have hW : 0 < H.totalWeight := hH.total_pos
    have : 0 < α * p * H.totalWeight := by positivity
    linarith
  have hvalid : H₂.IsValidOn (ℓ - 1) (U \ st.F) := by
    refine
      { sub_domain := ?_
        nonempty_edge := ?_
        card_le := ?_
        wt_pos := ?_
        wt_nonneg := ?_
        total_pos := htot_pos }
    · intro Y hY
      rcases Finset.mem_image.mp hY with ⟨e, he, rfl⟩
      have heH : e ∈ H.edges := hinv.Hp_sub (Finset.mem_filter.mp he).1
      exact Finset.sdiff_subset_sdiff (hH.sub_domain e heH) (Finset.Subset.refl _)
    · intro Y hY
      rcases Finset.mem_image.mp hY with ⟨e, he, rfl⟩
      exact Finset.card_pos.mpr (Finset.mem_filter.mp he).2
    · intro Y hY
      rcases Finset.mem_image.mp hY with ⟨e, he, rfl⟩
      have heHp : e ∈ st.Hp := (Finset.mem_filter.mp he).1
      have he_le : e.card ≤ ℓ := hH.card_le e (hinv.Hp_sub heHp)
      -- Since `¬Disjoint e st.F`, `e` contains some `x ∈ st.F`, so `(e \ st.F).card < e.card ≤ ℓ`!
      have hnot_disj := hinv.Hp_hits_F e heHp
      rw [Finset.not_disjoint_iff] at hnot_disj
      obtain ⟨x, hxe, hxF⟩ := hnot_disj
      have hssub : e \ st.F ⊂ e := by
        refine Finset.ssubset_iff_of_subset Finset.sdiff_subset |>.mpr ?_
        exact ⟨x, hxe, by simp [hxF]⟩
      have hlt : (e \ st.F).card < e.card := Finset.card_lt_card hssub
      omega
    · intro Y hY
      rcases Finset.mem_image.mp hY with ⟨e, he, rfl⟩
      have heHp : e ∈ st.Hp := (Finset.mem_filter.mp he).1
      have hne : (e \ st.F).Nonempty := (Finset.mem_filter.mp he).2
      have hdisj : Disjoint (e \ st.F) st.F := Finset.sdiff_disjoint
      simp only [H₂, projectHypergraph, hne, hdisj, and_self, ↓reduceIte]
      have he_in : e ∈ st.Hp.filter (fun e' => e' \ st.F = e \ st.F) :=
        Finset.mem_filter.mpr ⟨heHp, rfl⟩
      calc 0 < H.wt e := hH.wt_pos e (hinv.Hp_sub heHp)
        _ ≤ ∑ e' ∈ st.Hp.filter (fun e' => e' \ st.F = e \ st.F), H.wt e' :=
            Finset.single_le_sum (fun e' _ => hH.wt_nonneg e') he_in
    · intro Y
      simp only [H₂, projectHypergraph]
      split_ifs
      · exact Finset.sum_nonneg (fun e _ => hH.wt_nonneg e)
      · exact le_rfl
  refine ⟨hvalid, ?_, ?_⟩
  · -- `(p, 2 * K / α)`-spread of `H₂`
    intro X hXcard
    by_cases hXsub : X ⊆ U \ st.F
    · by_cases hXle : X.card ≤ ℓ - 1
      · have hXdisj : Disjoint X st.F :=
          Disjoint.mono_left hXsub Finset.sdiff_disjoint
        have hXsmall : X ∈ smallSubsets ℓ U := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, hXcard, hXle⟩
          exact hXsub.trans Finset.sdiff_subset
        -- Show `H₂.codegWeight H₂.edges X = H.codegWeight st.Hp X`!
        have hcodeg_eq : H₂.codegWeight H₂.edges X = H.codegWeight st.Hp X := by
          unfold WeightedHypergraph.codegWeight
          have hfilt_Hp : st.Hp.filter (fun e => (e \ st.F).Nonempty) = st.Hp :=
            Finset.filter_true_of_mem hall_ne
          -- Fiberwise sum of `st.Hp.filter (X ⊆ ·)` under `e ↦ e \ st.F`
          have hmaps : ∀ e ∈ st.Hp.filter (fun e => X ⊆ e),
              e \ st.F ∈ H₂.edges.filter (fun Y => X ⊆ Y) := by
            intro e he
            rcases Finset.mem_filter.mp he with ⟨heHp, hXe⟩
            refine Finset.mem_filter.mpr ⟨?_, ?_⟩
            · simp only [H₂, projectHypergraph, hfilt_Hp]
              exact Finset.mem_image_of_mem _ heHp
            · exact Finset.subset_sdiff.mpr ⟨hXe, hXdisj⟩
          rw [← Finset.sum_fiberwise_of_maps_to hmaps]
          apply Finset.sum_congr rfl
          intro Y hY
          rcases Finset.mem_filter.mp hY with ⟨hYedges, hXY⟩
          rcases Finset.mem_image.mp hYedges with ⟨e₀, he₀, rfl⟩
          have hne₀ : (e₀ \ st.F).Nonempty := (Finset.mem_filter.mp he₀).2
          have hdisj₀ : Disjoint (e₀ \ st.F) st.F := Finset.sdiff_disjoint
          simp only [H₂, projectHypergraph, hne₀, hdisj₀, and_self, ↓reduceIte]
          apply Finset.sum_congr ?_ (fun _ _ => rfl)
          ext e
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨heHp, hfib⟩
            refine ⟨⟨heHp, ?_⟩, hfib⟩
            exact hXY.trans (hfib ▸ Finset.sdiff_subset)
          · rintro ⟨⟨heHp, _⟩, hfib⟩
            exact ⟨heHp, hfib⟩
        rw [hcodeg_eq]
        have hcap := hinv.L_capped_disjoint X hXsmall hXdisj
        -- Bound `2 * W * K * p ^ |X| / N₀ ≤ H₂.totalWeight * (2 * K / α) * p ^ (|X| - 1) / N₀`!
        have hp_pow : p ^ X.card = p * p ^ (X.card - 1) := by
          cases hxc : X.card with
          | zero => omega
          | succ m => simp [pow_succ']
        have hW_le : p * H.totalWeight ≤ H₂.totalWeight / α := by
          rw [htot_eq, le_div_iff₀ hα]
          linarith
        have hmul_nonneg : 0 ≤ 2 * K * p ^ (X.card - 1) / (N₀ : ℚ) := by positivity
        calc H.codegWeight st.Hp X
            ≤ 2 * H.totalWeight * K * p ^ X.card / (N₀ : ℚ) := hcap
          _ = (p * H.totalWeight) * (2 * K * p ^ (X.card - 1) / (N₀ : ℚ)) := by
              rw [hp_pow]; ring
          _ ≤ (H₂.totalWeight / α) * (2 * K * p ^ (X.card - 1) / (N₀ : ℚ)) :=
              mul_le_mul_of_nonneg_right hW_le hmul_nonneg
          _ = H₂.totalWeight * (2 * K / α) * p ^ (X.card - 1) / (N₀ : ℚ) := by ring
      · -- `X.card > ℓ - 1`: no edge of `H₂` has size `≥ X.card`, so `codegWeight = 0`!
        have hzero : H₂.codegWeight H₂.edges X = 0 := by
          unfold WeightedHypergraph.codegWeight
          apply Finset.sum_eq_zero
          intro Y hY
          rcases Finset.mem_filter.mp hY with ⟨hYe, hXY⟩
          have hYle := hvalid.card_le Y hYe
          have hXleY := Finset.card_le_card hXY
          omega
        rw [hzero]
        have : 0 ≤ H₂.totalWeight := le_of_lt htot_pos
        positivity
    · -- `¬(X ⊆ U \ st.F)`: no edge of `H₂` (all `⊆ U \ st.F`) contains `X`, so `codegWeight = 0`!
      have hzero : H₂.codegWeight H₂.edges X = 0 := by
        unfold WeightedHypergraph.codegWeight
        apply Finset.sum_eq_zero
        intro Y hY
        rcases Finset.mem_filter.mp hY with ⟨hYe, hXY⟩
        exfalso
        exact hXsub (hXY.trans (hvalid.sub_domain Y hYe))
      rw [hzero]
      have : 0 ≤ H₂.totalWeight := le_of_lt htot_pos
      positivity
  · -- `H₂.IsIndep (I \ st.F)`
    intro Y hY hYI
    rcases Finset.mem_image.mp hY with ⟨e, he, rfl⟩
    have heHp : e ∈ st.Hp := (Finset.mem_filter.mp he).1
    have heI : e ⊆ I := by
      intro x hxe
      by_cases hxF : x ∈ st.F
      · exact hF_sub hxF
      · exact (Finset.mem_sdiff.mp (hYI (Finset.mem_sdiff.mpr ⟨hxe, hxF⟩))).1
    exact hIndep e (hinv.Hp_sub heHp) heI

/-! ## Modular Helper Lemmas and Single-Step Container Lemma 2.1 -/

/-- For any edge subset `E ⊆ H.edges` whose edges all lie inside `W : Finset (Fin N₀)`,
`H.weightOf E ≤ ∑ v ∈ W, H.degWeight E v`. -/
lemma weightOf_le_sum_degWeight {H : WeightedHypergraph N₀} {ℓ : ℕ} {U W : Finset (Fin N₀)}
    (hH : H.IsValidOn ℓ U) {E : Finset (Finset (Fin N₀))}
    (hE_sub : E ⊆ H.edges) (hE_W : ∀ e ∈ E, e ⊆ W) :
    H.weightOf E ≤ ∑ v ∈ W, H.degWeight E v := by
  unfold WeightedHypergraph.weightOf WeightedHypergraph.degWeight WeightedHypergraph.codegWeight
  have hswap : ∑ v ∈ W, ∑ e ∈ E.filter (fun e => {v} ⊆ e), H.wt e =
      ∑ e ∈ E, ((W.filter (fun v => v ∈ e)).card : ℚ) * H.wt e := by
    calc ∑ v ∈ W, ∑ e ∈ E.filter (fun e => {v} ⊆ e), H.wt e
        = ∑ v ∈ W, ∑ e ∈ E, (if v ∈ e then H.wt e else 0) := by
            refine Finset.sum_congr rfl (fun v _ => ?_)
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl (fun e _ => ?_)
            simp
      _ = ∑ e ∈ E, ∑ v ∈ W, (if v ∈ e then H.wt e else 0) := Finset.sum_comm
      _ = ∑ e ∈ E, ((W.filter (fun v => v ∈ e)).card : ℚ) * H.wt e := by
            refine Finset.sum_congr rfl (fun e _ => ?_)
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hswap]
  apply Finset.sum_le_sum
  intro e heE
  have heH : e ∈ H.edges := hE_sub heE
  have heW : W.filter (fun v => v ∈ e) = e := by
    ext v
    simp only [Finset.mem_filter]
    exact ⟨fun h => h.2, fun hv => ⟨hE_W e heE hv, hv⟩⟩
  rw [heW]
  have h1 : (1 : ℚ) ≤ (e.card : ℚ) := by exact_mod_cast hH.nonempty_edge e heH
  calc H.wt e = 1 * H.wt e := (one_mul _).symm
    _ ≤ (e.card : ℚ) * H.wt e := mul_le_mul_of_nonneg_right h1 (hH.wt_nonneg e)

lemma degWeight_le_of_spread {H : WeightedHypergraph N₀} {p K : ℚ}
    (hsp : H.IsSpread p K) (v : Fin N₀) :
    H.degWeight H.edges v ≤ H.totalWeight * K / (N₀ : ℚ) := by
  have h := hsp {v} (by simp)
  simpa [WeightedHypergraph.degWeight] using h

/-- Any valid `(p, K)`-spread hypergraph on `U` satisfies `(N₀ : ℚ) / K ≤ U.card`. -/
lemma domain_card_ge_of_valid_spread {H : WeightedHypergraph N₀} {ℓ : ℕ} {U : Finset (Fin N₀)}
    {p K : ℚ} (hN₀ : 0 < N₀) (hK : 0 < K) (hH : H.IsValidOn ℓ U) (hsp : H.IsSpread p K) :
    (N₀ : ℚ) / K ≤ (U.card : ℚ) := by
  have h1 : H.totalWeight ≤ ∑ v ∈ U, H.degWeight H.edges v :=
    weightOf_le_sum_degWeight hH (Finset.Subset.refl _) hH.sub_domain
  have h2 : ∑ v ∈ U, H.degWeight H.edges v ≤ (U.card : ℚ) * (H.totalWeight * K / (N₀ : ℚ)) := by
    calc ∑ v ∈ U, H.degWeight H.edges v
        ≤ ∑ _v ∈ U, (H.totalWeight * K / (N₀ : ℚ)) :=
          Finset.sum_le_sum (fun v _ => degWeight_le_of_spread hsp v)
      _ = (U.card : ℚ) * (H.totalWeight * K / (N₀ : ℚ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hW_pos : 0 < H.totalWeight := hH.total_pos
  have hN₀_q : (0 : ℚ) < (N₀ : ℚ) := by exact_mod_cast hN₀
  have hineq : H.totalWeight ≤ (U.card : ℚ) * (H.totalWeight * K / (N₀ : ℚ)) := le_trans h1 h2
  have hmul : (N₀ : ℚ) * H.totalWeight ≤ ((U.card : ℚ) * K) * H.totalWeight := by
    have h := mul_le_mul_of_nonneg_left hineq (le_of_lt hN₀_q)
    have hrhs : (N₀ : ℚ) * ((U.card : ℚ) * (H.totalWeight * K / (N₀ : ℚ))) =
        ((U.card : ℚ) * K) * H.totalWeight := by
      field_simp [ne_of_gt hN₀_q]
    linarith
  have hNK : (N₀ : ℚ) ≤ (U.card : ℚ) * K := le_of_mul_le_mul_right hmul hW_pos
  rwa [div_le_iff₀ hK]

/-- Nenadov–Pham single-shrinkage algorithm (Lemma 2.1) for `ℓ = j + 1`. -/
noncomputable def containerStep :
    (j : ℕ) → (U : Finset (Fin N₀)) → (H : WeightedHypergraph N₀) →
    (p K : ℚ) → (S : Finset (Fin N₀)) → Finset (Fin N₀) × Finset (Fin N₀)
  | 0, U, H, _p, _K, _S =>
    (∅, U.filter (fun v => H.degWeight H.edges v = 0))
  | j + 1, U, H, p, K, S =>
    let ℓ := j + 2
    let s : ℕ := ⌈(N₀ : ℚ) * p⌉₊
    if S.card < s then
      (S, ∅)
    else
      let st := runGreedyRounds H ℓ U p K S s initGreedyState
      let α : ℚ := 1 / (2 : ℚ) ^ (ℓ + 2)
      if α * p * H.totalWeight ≤ H.weightOf st.Hp then
        let H₂ := projectHypergraph H st.Hp st.F
        let res := containerStep j (U \ st.F) H₂ p (2 * K / α) (S \ st.F)
        (st.F ∪ res.1, res.2)
      else
        let C := (U \ st.F).filter (fun v => H.degWeight (st.R H) v ≤ α * H.totalWeight / (N₀ : ℚ))
        (st.F, C)

/-- Shrinkage constant `δ_j(K) > 0` guaranteed by `containerStep j` (`ℓ = j + 1`). -/
def shrinkDelta : ℕ → ℚ → ℚ
  | 0, K => 1 / K
  | j + 1, K =>
    let α : ℚ := 1 / (2 : ℚ) ^ (j + 4)
    min (1 / (4 * K)) (shrinkDelta j (2 * K / α))

lemma shrinkDelta_pos : ∀ (j : ℕ) {K : ℚ}, 0 < K → 0 < shrinkDelta j K
  | 0, _K, hK => by simp [shrinkDelta]; positivity
  | j + 1, _K, hK => by
    simp only [shrinkDelta, lt_min_iff]
    exact ⟨by positivity, shrinkDelta_pos j (by positivity)⟩

/-- Base case `j = 0` (`ℓ = 1`) of `containerStep_spec`. -/
private lemma containerStep_zero_spec (U : Finset (Fin N₀)) (H : WeightedHypergraph N₀)
    (p K : ℚ) (I : Finset (Fin N₀))
    (hN₀ : 0 < N₀) (hK : 0 < K) (hH : H.IsValidOn 1 U) (hsp : H.IsSpread p K)
    (hIU : I ⊆ U) (hIndep : H.IsIndep I) :
    let FC := containerStep 0 U H p K I
    FC.1 ⊆ I ∧
    FC.2 ⊆ U \ FC.1 ∧
    I ⊆ FC.2 ∪ FC.1 ∧
    FC.1.card ≤ 1 * ⌈(N₀ : ℚ) * p⌉₊ ∧
    (FC.2.card : ℚ) + shrinkDelta 0 K * (N₀ : ℚ) ≤ (U.card : ℚ) ∧
    (∀ F_hat : Finset (Fin N₀), FC.1 ⊆ F_hat → F_hat ⊆ I →
      containerStep 0 U H p K F_hat = FC) := by
  dsimp only [containerStep, shrinkDelta]
  set C := U.filter (fun v => H.degWeight H.edges v = 0)
  refine ⟨Finset.empty_subset _, ?_, ?_, Nat.zero_le _, ?_, ?_⟩
  · simp [C, Finset.filter_subset]
  · intro v hvI
    rw [Finset.union_empty]
    refine Finset.mem_filter.mpr ⟨hIU hvI, ?_⟩
    unfold WeightedHypergraph.degWeight WeightedHypergraph.codegWeight
    apply Finset.sum_eq_zero
    intro e he
    rcases Finset.mem_filter.mp he with ⟨heH, hve⟩
    exfalso
    have hcard1 : e.card = 1 := le_antisymm (hH.card_le e heH) (hH.nonempty_edge e heH)
    obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp hcard1
    have hvw : v = w := Finset.mem_singleton.mp (hve (Finset.mem_singleton_self v))
    subst hvw
    exact hIndep {v} heH (Finset.singleton_subset_iff.mpr hvI)
  · have hCU : C ⊆ U := Finset.filter_subset _ U
    have h1 : H.totalWeight ≤ ∑ v ∈ U, H.degWeight H.edges v :=
      weightOf_le_sum_degWeight hH (Finset.Subset.refl _) hH.sub_domain
    have hsplit : ∑ v ∈ U, H.degWeight H.edges v = ∑ v ∈ U \ C, H.degWeight H.edges v := by
      rw [← Finset.sum_sdiff hCU]
      have h0 : ∑ v ∈ C, H.degWeight H.edges v = 0 :=
        Finset.sum_eq_zero (fun v hv => (Finset.mem_filter.mp hv).2)
      linarith
    have h2 : ∑ v ∈ U \ C, H.degWeight H.edges v ≤
        ((U \ C).card : ℚ) * (H.totalWeight * K / (N₀ : ℚ)) := by
      calc ∑ v ∈ U \ C, H.degWeight H.edges v
          ≤ ∑ _v ∈ U \ C, (H.totalWeight * K / (N₀ : ℚ)) :=
            Finset.sum_le_sum (fun v _ => degWeight_le_of_spread hsp v)
        _ = ((U \ C).card : ℚ) * (H.totalWeight * K / (N₀ : ℚ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hW_pos : 0 < H.totalWeight := hH.total_pos
    have hN₀_q : (0 : ℚ) < (N₀ : ℚ) := by exact_mod_cast hN₀
    have hineq : H.totalWeight ≤ ((U \ C).card : ℚ) * (H.totalWeight * K / (N₀ : ℚ)) := by linarith
    have hmul : (N₀ : ℚ) * H.totalWeight ≤ (((U \ C).card : ℚ) * K) * H.totalWeight := by
      have h := mul_le_mul_of_nonneg_left hineq (le_of_lt hN₀_q)
      have hrhs : (N₀ : ℚ) * (((U \ C).card : ℚ) * (H.totalWeight * K / (N₀ : ℚ))) =
          (((U \ C).card : ℚ) * K) * H.totalWeight := by
        field_simp [ne_of_gt hN₀_q]
      linarith
    have hNK : (N₀ : ℚ) ≤ ((U \ C).card : ℚ) * K := le_of_mul_le_mul_right hmul hW_pos
    have hdiv : 1 / K * (N₀ : ℚ) ≤ ((U \ C).card : ℚ) := by
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hK]
      exact hNK
    have hcard_add : (U \ C).card + C.card = U.card := Finset.card_sdiff_add_card_eq_card hCU
    have hcard_q : ((U \ C).card : ℚ) + (C.card : ℚ) = (U.card : ℚ) := by exact_mod_cast hcard_add
    linarith
  · intro _ _ _; rfl

/-- Case 2 shrinkage calculation extracted into its own fast lemma. -/
private lemma case2_shrink_bound {H : WeightedHypergraph N₀} {j : ℕ} {U : Finset (Fin N₀)}
    {p K : ℚ} {st : GreedyState N₀}
    (hN₀ : 0 < N₀) (hp : 0 < p) (hp1 : p ≤ 1) (hK : 0 < K)
    (hH : H.IsValidOn (j + 2) U) (hsp : H.IsSpread p K)
    (hinv : GreedyInvariant H (j + 2) U p K st)
    (hlt_Hp : H.weightOf st.Hp < (1 / (2 : ℚ) ^ (j + 4)) * p * H.totalWeight) :
    let α : ℚ := 1 / (2 : ℚ) ^ (j + 4)
    let C := (U \ st.F).filter (fun v => H.degWeight (st.R H) v ≤ α * H.totalWeight / (N₀ : ℚ))
    (C.card : ℚ) + shrinkDelta (j + 1) K * (N₀ : ℚ) ≤ (U.card : ℚ) := by
  let α : ℚ := 1 / (2 : ℚ) ^ (j + 4)
  set C := (U \ st.F).filter (fun v => H.degWeight (st.R H) v ≤ α * H.totalWeight / (N₀ : ℚ))
  have hα_pos : 0 < α := by positivity
  have hα_le_16 : α ≤ 1 / 16 := by
    dsimp only [α]
    have hpow : (16 : ℚ) ≤ (2 : ℚ) ^ (j + 4) := by
      calc (16 : ℚ) = (2 : ℚ) ^ 4 := by norm_num
        _ ≤ (2 : ℚ) ^ (j + 4) := pow_le_pow_right₀ (by norm_num) (by omega)
    exact one_div_le_one_div_of_le (by norm_num) hpow
  have hW_pos : 0 < H.totalWeight := hH.total_pos
  have hHp_quarter : H.weightOf st.Hp < H.totalWeight / 4 := by
    have hpW : α * p * H.totalWeight ≤ α * H.totalWeight := by
      have h1 : p * (α * H.totalWeight) ≤ 1 * (α * H.totalWeight) :=
        mul_le_mul_of_nonneg_right hp1 (by positivity)
      linarith
    have hαW : α * H.totalWeight ≤ (1 / 16) * H.totalWeight :=
      mul_le_mul_of_nonneg_right hα_le_16 (le_of_lt hW_pos)
    linarith
  have hD_quarter : H.weightOf st.D < H.totalWeight / 4 := by
    have hD_bd := weightOf_D_bound hH hsp hp hinv
    have hpow_α : (2 : ℚ) ^ (j + 2) * α = 1 / 4 := by
      dsimp only [α]
      have hexp : j + 4 = (j + 2) + 2 := by omega
      rw [hexp, pow_add]
      have h2l : (2 : ℚ) ^ (j + 2) ≠ 0 := by positivity
      field_simp [h2l]
      ring
    have hmul : (2 : ℚ) ^ (j + 2) * H.weightOf st.Hp < (2 : ℚ) ^ (j + 2) * (α * p * H.totalWeight) :=
      mul_lt_mul_of_pos_left hlt_Hp (by positivity)
    have hrhs : (2 : ℚ) ^ (j + 2) * (α * p * H.totalWeight) = p * (H.totalWeight / 4) := by
      calc (2 : ℚ) ^ (j + 2) * (α * p * H.totalWeight)
          = ((2 : ℚ) ^ (j + 2) * α) * (p * H.totalWeight) := by ring
        _ = (1 / 4) * (p * H.totalWeight) := by rw [hpow_α]
        _ = p * (H.totalWeight / 4) := by ring
    have hp_lt : p * H.weightOf st.D < p * (H.totalWeight / 4) := by linarith
    exact lt_of_mul_lt_mul_left hp_lt (le_of_lt hp)
  have hR_half : H.totalWeight / 2 < H.weightOf (st.R H) := by
    let wR := H.weightOf (st.R H)
    let wHp := H.weightOf st.Hp
    let wD := H.weightOf st.D
    have hcov : H.totalWeight ≤ wR + wHp + wD := by
      have hu1 : H.totalWeight ≤ H.weightOf (st.R H ∪ st.Hp ∪ st.D) :=
        H.weightOf_mono hH.wt_nonneg hinv.partition_edges
      have hu2 : H.weightOf (st.R H ∪ st.Hp ∪ st.D) ≤ H.weightOf (st.R H ∪ st.Hp) + wD :=
        H.weightOf_union_le hH.wt_nonneg (st.R H ∪ st.Hp) st.D
      have hu3 : H.weightOf (st.R H ∪ st.Hp) ≤ wR + wHp :=
        H.weightOf_union_le hH.wt_nonneg (st.R H) st.Hp
      linarith
    have h1 : wHp < H.totalWeight / 4 := hHp_quarter
    have h2 : wD < H.totalWeight / 4 := hD_quarter
    linarith
  have hR_sub_H : st.R H ⊆ H.edges := fun e he =>
    (Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1).1
  have hR_UF : ∀ e ∈ st.R H, e ⊆ U \ st.F := by
    intro e heR
    have heH : e ∈ H.edges := hR_sub_H heR
    have heDisj : Disjoint e st.F := (Finset.mem_filter.mp (Finset.mem_sdiff.mp heR).1).2
    exact Finset.subset_sdiff.mpr ⟨hH.sub_domain e heH, heDisj⟩
  have hR_le_sum : H.weightOf (st.R H) ≤ ∑ v ∈ U \ st.F, H.degWeight (st.R H) v :=
    weightOf_le_sum_degWeight hH hR_sub_H hR_UF
  have hC_sub_UF : C ⊆ U \ st.F := Finset.filter_subset _ _
  have hsplit : ∑ v ∈ U \ st.F, H.degWeight (st.R H) v =
      (∑ v ∈ C, H.degWeight (st.R H) v) + ∑ v ∈ (U \ st.F) \ C, H.degWeight (st.R H) v := by
    rw [add_comm, Finset.sum_sdiff hC_sub_UF]
  have hN₀_q : (0 : ℚ) < (N₀ : ℚ) := by exact_mod_cast hN₀
  have hsum_C : ∑ v ∈ C, H.degWeight (st.R H) v ≤ α * H.totalWeight := by
    have hC_card_le : (C.card : ℚ) ≤ (N₀ : ℚ) := by
      have hle : C.card ≤ Fintype.card (Fin N₀) := Finset.card_le_univ C
      simpa using hle
    calc ∑ v ∈ C, H.degWeight (st.R H) v
        ≤ ∑ _v ∈ C, (α * H.totalWeight / (N₀ : ℚ)) :=
          Finset.sum_le_sum (fun v hv => (Finset.mem_filter.mp hv).2)
      _ = (C.card : ℚ) * (α * H.totalWeight / (N₀ : ℚ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N₀ : ℚ) * (α * H.totalWeight / (N₀ : ℚ)) :=
          mul_le_mul_of_nonneg_right hC_card_le (by positivity)
      _ = α * H.totalWeight := by field_simp [ne_of_gt hN₀_q]
  have hCU : C ⊆ U := hC_sub_UF.trans Finset.sdiff_subset
  have hsum_rem : ∑ v ∈ (U \ st.F) \ C, H.degWeight (st.R H) v ≤
      ((U.card - C.card : ℕ) : ℚ) * (H.totalWeight * K / (N₀ : ℚ)) := by
    have hrem_sub : (U \ st.F) \ C ⊆ U \ C :=
      Finset.sdiff_subset_sdiff Finset.sdiff_subset (Finset.Subset.refl _)
    have hrem_card : ((U \ st.F) \ C).card ≤ U.card - C.card := by
      have hadd := Finset.card_sdiff_add_card_eq_card hCU
      have hle := Finset.card_le_card hrem_sub
      omega
    calc ∑ v ∈ (U \ st.F) \ C, H.degWeight (st.R H) v
        ≤ ∑ v ∈ (U \ st.F) \ C, H.degWeight H.edges v :=
          Finset.sum_le_sum (fun v _ => H.degWeight_mono hH.wt_nonneg hR_sub_H v)
      _ ≤ ∑ _v ∈ (U \ st.F) \ C, (H.totalWeight * K / (N₀ : ℚ)) :=
          Finset.sum_le_sum (fun v _ => degWeight_le_of_spread hsp v)
      _ = (((U \ st.F) \ C).card : ℚ) * (H.totalWeight * K / (N₀ : ℚ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((U.card - C.card : ℕ) : ℚ) * (H.totalWeight * K / (N₀ : ℚ)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hrem_card) (by positivity)
  have hαW : α * H.totalWeight ≤ (1 / 16) * H.totalWeight :=
    mul_le_mul_of_nonneg_right hα_le_16 (le_of_lt hW_pos)
  have hquarter_le : H.totalWeight / 4 ≤
      ((U.card - C.card : ℕ) : ℚ) * (H.totalWeight * K / (N₀ : ℚ)) := by linarith
  have hmul4 : (N₀ : ℚ) * H.totalWeight ≤
      (4 * K * ((U.card - C.card : ℕ) : ℚ)) * H.totalWeight := by
    have h := mul_le_mul_of_nonneg_left hquarter_le (by positivity : (0 : ℚ) ≤ 4 * (N₀ : ℚ))
    have hlhs : 4 * (N₀ : ℚ) * (H.totalWeight / 4) = (N₀ : ℚ) * H.totalWeight := by ring
    have hrhs : 4 * (N₀ : ℚ) * (((U.card - C.card : ℕ) : ℚ) * (H.totalWeight * K / (N₀ : ℚ))) =
        (4 * K * ((U.card - C.card : ℕ) : ℚ)) * H.totalWeight := by
      field_simp [ne_of_gt hN₀_q]
    linarith
  have hNK4 : (N₀ : ℚ) ≤ 4 * K * ((U.card - C.card : ℕ) : ℚ) :=
    le_of_mul_le_mul_right hmul4 hW_pos
  have hdiv4 : 1 / (4 * K) * (N₀ : ℚ) ≤ ((U.card - C.card : ℕ) : ℚ) := by
    have h4Kpos : 0 < 4 * K := by positivity
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ h4Kpos]
    linarith
  have hCleU : C.card ≤ U.card := Finset.card_le_card hCU
  have hsub_cast : (C.card : ℚ) + ((U.card - C.card : ℕ) : ℚ) = (U.card : ℚ) := by
    exact_mod_cast Nat.add_sub_of_le hCleU
  have hdel_le : shrinkDelta (j + 1) K ≤ 1 / (4 * K) := min_le_left _ _
  have hdel_mul : shrinkDelta (j + 1) K * (N₀ : ℚ) ≤ 1 / (4 * K) * (N₀ : ℚ) :=
    mul_le_mul_of_nonneg_right hdel_le (le_of_lt hN₀_q)
  linarith

/-- Full specification of `containerStep` (Nenadov–Pham Lemma 2.1 + Sandwich Invariance)! -/
theorem containerStep_spec :
    ∀ (j : ℕ) (U : Finset (Fin N₀)) (H : WeightedHypergraph N₀) (p K : ℚ) (I : Finset (Fin N₀)),
      0 < N₀ → 0 < p → p ≤ 1 → 0 < K →
      H.IsValidOn (j + 1) U →
      H.IsSpread p K →
      I ⊆ U →
      H.IsIndep I →
      let FC := containerStep j U H p K I
      FC.1 ⊆ I ∧
      FC.2 ⊆ U \ FC.1 ∧
      I ⊆ FC.2 ∪ FC.1 ∧
      FC.1.card ≤ (j + 1) * ⌈(N₀ : ℚ) * p⌉₊ ∧
      (FC.2.card : ℚ) + shrinkDelta j K * (N₀ : ℚ) ≤ (U.card : ℚ) ∧
      (∀ F_hat : Finset (Fin N₀), FC.1 ⊆ F_hat → F_hat ⊆ I →
        containerStep j U H p K F_hat = FC)
  | 0, U, H, p, K, I, hN₀, _hp, _hp1, hK, hH, hsp, hIU, hIndep =>
    containerStep_zero_spec U H p K I hN₀ hK hH hsp hIU hIndep
  | j + 1, U, H, p, K, I, hN₀, hp, hp1, hK, hH, hsp, hIU, hIndep => by
    let s : ℕ := ⌈(N₀ : ℚ) * p⌉₊
    by_cases hsmall : I.card < s
    · have hstep_eq : containerStep (j + 1) U H p K I = (I, ∅) := by
        unfold containerStep
        exact if_pos hsmall
      rw [hstep_eq]
      have hU_ge := domain_card_ge_of_valid_spread hN₀ hK hH hsp
      have hdel_le : shrinkDelta (j + 1) K ≤ 1 / (4 * K) := min_le_left _ _
      have hN₀_nonneg : (0 : ℚ) ≤ (N₀ : ℚ) := by positivity
      have h4K : 1 / (4 * K) * (N₀ : ℚ) ≤ (N₀ : ℚ) / K := by
        have hdiff : (N₀ : ℚ) / K - 1 / (4 * K) * (N₀ : ℚ) = 3 * (N₀ : ℚ) / (4 * K) := by
          field_simp [ne_of_gt hK]; ring
        have hnn : 0 ≤ 3 * (N₀ : ℚ) / (4 * K) := by positivity
        linarith
      refine ⟨Finset.Subset.refl _, Finset.empty_subset _, by simp, ?_, ?_, ?_⟩
      · calc I.card ≤ s := le_of_lt hsmall
          _ = 1 * s := (one_mul s).symm
          _ ≤ (j + 2) * s := Nat.mul_le_mul_right s (by omega)
      · have h1 : shrinkDelta (j + 1) K * (N₀ : ℚ) ≤ 1 / (4 * K) * (N₀ : ℚ) :=
          mul_le_mul_of_nonneg_right hdel_le hN₀_nonneg
        simp only [Finset.card_empty, Nat.cast_zero, zero_add]
        linarith
      · intro F_hat hI_Fhat hFhat_I
        have hFhat_eq : F_hat = I := Finset.Subset.antisymm hFhat_I hI_Fhat
        subst hFhat_eq
        exact hstep_eq
    · have hs_le : s ≤ I.card := le_of_not_gt hsmall
      have hinv₀ : GreedyInvariant H (j + 2) U p K initGreedyState :=
        greedyInvariant_init H (j + 2) U p K hH hp hK hN₀
      have hs_sdiff : s ≤ (I \ (initGreedyState : GreedyState N₀).F).card := by
        simpa [initGreedyState] using hs_le
      obtain ⟨hinv, _, hF_I, hF_card, _, hdeg_max, hsand_rounds⟩ :=
        runGreedyRounds_spec H (j + 2) U p K I hH hsp s initGreedyState hinv₀ (Finset.empty_subset _) hs_sdiff
      set st := runGreedyRounds H (j + 2) U p K I s initGreedyState
      have hF_card_eq : st.F.card = s := by simpa [initGreedyState] using hF_card
      let α : ℚ := 1 / (2 : ℚ) ^ (j + 4)
      have hα_pos : 0 < α := by positivity
      by_cases hcase1 : α * p * H.totalWeight ≤ H.weightOf st.Hp
      · obtain ⟨hH₂_valid, hH₂_sp, hH₂_indep⟩ :=
          projectHypergraph_valid_and_spread (by omega) hH hsp hp hK hα_pos hN₀ hinv hF_I hIndep hcase1
        set H₂ := projectHypergraph H st.Hp st.F
        have hK₂_pos : 0 < 2 * K / α := by positivity
        have hI₂_sub : I \ st.F ⊆ U \ st.F := Finset.sdiff_subset_sdiff hIU (Finset.Subset.refl _)
        obtain ⟨hF'_sub, hC_sub, hI₂_cov, hF'_card, hC_shrink, hsand_rec⟩ :=
          containerStep_spec j (U \ st.F) H₂ p (2 * K / α) (I \ st.F)
            hN₀ hp hp1 hK₂_pos hH₂_valid hH₂_sp hI₂_sub hH₂_indep
        set res := containerStep j (U \ st.F) H₂ p (2 * K / α) (I \ st.F)
        have hstep_eq : containerStep (j + 1) U H p K I = (st.F ∪ res.1, res.2) := by
          unfold containerStep
          rw [if_neg hsmall]
          exact if_pos hcase1
        rw [hstep_eq]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · exact Finset.union_subset hF_I (hF'_sub.trans Finset.sdiff_subset)
        · intro x hx
          have hx' := hC_sub hx
          rw [Finset.mem_sdiff, Finset.mem_sdiff] at hx'
          rw [Finset.mem_sdiff, Finset.mem_union]
          exact ⟨hx'.1.1, fun h => h.elim hx'.1.2 hx'.2⟩
        · intro x hxI
          by_cases hxF : x ∈ st.F
          · exact Finset.mem_union_right _ (Finset.mem_union_left _ hxF)
          · rcases Finset.mem_union.mp (hI₂_cov (Finset.mem_sdiff.mpr ⟨hxI, hxF⟩)) with hxC | hxF'
            · exact Finset.mem_union_left _ hxC
            · exact Finset.mem_union_right _ (Finset.mem_union_right _ hxF')
        · have hF'_s : res.1.card ≤ (j + 1) * s := hF'_card
          calc (st.F ∪ res.1).card
              ≤ st.F.card + res.1.card := Finset.card_union_le _ _
            _ ≤ s + (j + 1) * s := by omega
            _ = (j + 2) * s := by ring
        · have hdel_le : shrinkDelta (j + 1) K ≤ shrinkDelta j (2 * K / α) := min_le_right _ _
          have h1 : shrinkDelta (j + 1) K * (N₀ : ℚ) ≤ shrinkDelta j (2 * K / α) * (N₀ : ℚ) :=
            mul_le_mul_of_nonneg_right hdel_le (by positivity)
          have hUF_le : ((U \ st.F).card : ℚ) ≤ (U.card : ℚ) := by
            exact_mod_cast Finset.card_le_card Finset.sdiff_subset
          linarith
        · intro F_hat hFC_Fhat hFhat_I
          have hF_Fhat : st.F ⊆ F_hat := Finset.subset_union_left.trans hFC_Fhat
          have hnot_small_hat : ¬(F_hat.card < s) := by
            have := Finset.card_le_card hF_Fhat; omega
          have hst_hat : runGreedyRounds H (j + 2) U p K F_hat s initGreedyState = st :=
            hsand_rounds F_hat hF_Fhat hFhat_I
          have hres1_Fhat : res.1 ⊆ F_hat \ st.F := by
            intro x hx
            have hx_notF : x ∉ st.F := (Finset.mem_sdiff.mp (hF'_sub hx)).2
            exact Finset.mem_sdiff.mpr ⟨hFC_Fhat (Finset.mem_union_right _ hx), hx_notF⟩
          have hFhat_sdiff_I : F_hat \ st.F ⊆ I \ st.F :=
            Finset.sdiff_subset_sdiff hFhat_I (Finset.Subset.refl _)
          have hrec_hat : containerStep j (U \ st.F) H₂ p (2 * K / α) (F_hat \ st.F) = res :=
            hsand_rec (F_hat \ st.F) hres1_Fhat hFhat_sdiff_I
          conv_lhs => unfold containerStep
          rw [if_neg hnot_small_hat]
          change (let st_h := runGreedyRounds H (j + 2) U p K F_hat s initGreedyState;
            if α * p * H.totalWeight ≤ H.weightOf st_h.Hp then
              (st_h.F ∪ (containerStep j (U \ st_h.F) (projectHypergraph H st_h.Hp st_h.F)
                p (2 * K / α) (F_hat \ st_h.F)).1,
               (containerStep j (U \ st_h.F) (projectHypergraph H st_h.Hp st_h.F)
                p (2 * K / α) (F_hat \ st_h.F)).2)
            else _) = _
          rw [hst_hat, if_pos hcase1, hrec_hat]
      · have hlt_Hp : H.weightOf st.Hp < α * p * H.totalWeight := lt_of_not_ge hcase1
        set C := (U \ st.F).filter (fun v => H.degWeight (st.R H) v ≤ α * H.totalWeight / (N₀ : ℚ))
        have hstep_eq : containerStep (j + 1) U H p K I = (st.F, C) := by
          unfold containerStep
          rw [if_neg hsmall]
          exact if_neg hcase1
        rw [hstep_eq]
        refine ⟨hF_I, Finset.filter_subset _ _, ?_, ?_, ?_, ?_⟩
        · intro u huI
          by_cases huF : u ∈ st.F
          · exact Finset.mem_union_right _ huF
          · apply Finset.mem_union_left
            refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hIU huI, huF⟩, ?_⟩
            have hu_sdiff : u ∈ I \ st.F := Finset.mem_sdiff.mpr ⟨huI, huF⟩
            have hdeg := hdeg_max u hu_sdiff
            have hinit0 : H.weightOf (initGreedyState : GreedyState N₀).Hp = 0 := by
              simp [initGreedyState, WeightedHypergraph.weightOf]
            rw [hinit0, zero_add] at hdeg
            have hs_ge_Np : (N₀ : ℚ) * p ≤ (s : ℚ) := Nat.le_ceil _
            have hdeg_nonneg : 0 ≤ H.degWeight (st.R H) u :=
              Finset.sum_nonneg (fun e _ => hH.wt_nonneg e)
            have hNp_deg : (N₀ : ℚ) * p * H.degWeight (st.R H) u < α * p * H.totalWeight := by
              calc (N₀ : ℚ) * p * H.degWeight (st.R H) u
                  ≤ (s : ℚ) * H.degWeight (st.R H) u :=
                    mul_le_mul_of_nonneg_right hs_ge_Np hdeg_nonneg
                _ ≤ H.weightOf st.Hp := hdeg
                _ < α * p * H.totalWeight := hlt_Hp
            have hN₀_q : (0 : ℚ) < (N₀ : ℚ) := by exact_mod_cast hN₀
            have hcancel_p : (N₀ : ℚ) * H.degWeight (st.R H) u < α * H.totalWeight := by
              have h1 : p * ((N₀ : ℚ) * H.degWeight (st.R H) u) < p * (α * H.totalWeight) := by linarith
              exact lt_of_mul_lt_mul_left h1 (le_of_lt hp)
            rw [le_div_iff₀ hN₀_q]
            linarith [mul_comm (N₀ : ℚ) (H.degWeight (st.R H) u)]
        · calc st.F.card = 1 * s := by rw [one_mul, hF_card_eq]
            _ ≤ (j + 2) * s := Nat.mul_le_mul_right s (by omega)
        · exact case2_shrink_bound hN₀ hp hp1 hK hH hsp hinv hlt_Hp
        · intro F_hat hF_Fhat hFhat_I
          have hF_sub' : st.F ⊆ F_hat := hF_Fhat
          have hnot_small_hat : ¬(F_hat.card < s) := by
            have := Finset.card_le_card hF_sub'; omega
          have hst_hat : runGreedyRounds H (j + 2) U p K F_hat s initGreedyState = st :=
            hsand_rounds F_hat hF_sub' hFhat_I
          conv_lhs => unfold containerStep
          rw [if_neg hnot_small_hat]
          change (let st_h := runGreedyRounds H (j + 2) U p K F_hat s initGreedyState;
            if α * p * H.totalWeight ≤ H.weightOf st_h.Hp then _
            else (st_h.F, (U \ st_h.F).filter (fun v =>
              H.degWeight (st_h.R H) v ≤ α * H.totalWeight / (N₀ : ℚ)))) = _
          rw [hst_hat, if_neg hcase1]

/-! ## Outer Iterated Container Theorem (Nenadov–Pham Theorem 1.1 for 3-Uniform Hypergraphs) -/

/-- Restrict a 3-uniform unweighted hypergraph `H₃ : Finset (Finset (Fin N₀))` to edges inside `U`
with unit weight `1`. -/
def uniformInducedHypergraph (H₃ : Finset (Finset (Fin N₀))) (U : Finset (Fin N₀)) :
    WeightedHypergraph N₀ where
  edges := H₃.filter (fun e => e ⊆ U)
  wt := fun _ => 1

lemma uniformInducedHypergraph_totalWeight (H₃ : Finset (Finset (Fin N₀))) (U : Finset (Fin N₀)) :
    (uniformInducedHypergraph H₃ U).totalWeight = ((H₃.filter (fun e => e ⊆ U)).card : ℚ) := by
  simp [uniformInducedHypergraph, WeightedHypergraph.totalWeight, WeightedHypergraph.weightOf]

/-- Outer container loop running up to `t` iterations while `|(H₃)[U]| ≥ ε * |H₃|`. -/
noncomputable def buildContainer3 (H₃ : Finset (Finset (Fin N₀))) (p K ε : ℚ) :
    (t : ℕ) → (U : Finset (Fin N₀)) → (S : Finset (Fin N₀)) →
    Finset (Fin N₀) × Finset (Fin N₀)
  | 0, U, _S => (∅, U)
  | t + 1, U, S =>
    if ((H₃.filter (fun e => e ⊆ U)).card : ℚ) < ε * (H₃.card : ℚ) then
      (∅, U)
    else
      let H_U := uniformInducedHypergraph H₃ U
      let FC₁ := containerStep 2 U H_U p (K / ε) (S ∩ U)
      let FC₂ := buildContainer3 H₃ p K ε t FC₁.2 (S ∩ FC₁.2)
      (FC₁.1 ∪ FC₂.1, FC₂.2)

lemma uniformInduced_valid_spread {H₃ : Finset (Finset (Fin N₀))} {U : Finset (Fin N₀)}
    {p K ε : ℚ}
    (hH₃_card : ∀ e ∈ H₃, 1 ≤ e.card ∧ e.card ≤ 3)
    (hH₃_pos : 0 < H₃.card)
    (hsp₀ : (uniformInducedHypergraph H₃ (Finset.univ : Finset (Fin N₀))).IsSpread p K)
    (_hp : 0 < p) (_hK : 0 < K) (hε : 0 < ε) (_hN₀ : 0 < N₀)
    (hdense : ε * (H₃.card : ℚ) ≤ ((H₃.filter (fun e => e ⊆ U)).card : ℚ)) :
    let H_U := uniformInducedHypergraph H₃ U
    H_U.IsValidOn 3 U ∧ H_U.IsSpread p (K / ε) := by
  set H_U := uniformInducedHypergraph H₃ U
  have htot_eq : H_U.totalWeight = ((H₃.filter (fun e => e ⊆ U)).card : ℚ) :=
    uniformInducedHypergraph_totalWeight H₃ U
  have hM_pos : (0 : ℚ) < (H₃.card : ℚ) := by exact_mod_cast hH₃_pos
  have htot_pos : 0 < H_U.totalWeight := by
    rw [htot_eq]
    have : 0 < ε * (H₃.card : ℚ) := by positivity
    linarith
  refine ⟨?_, ?_⟩
  · refine
      { sub_domain := fun e he => (Finset.mem_filter.mp he).2
        nonempty_edge := fun e he => (hH₃_card e (Finset.mem_filter.mp he).1).1
        card_le := fun e he => (hH₃_card e (Finset.mem_filter.mp he).1).2
        wt_pos := fun _ _ => by norm_num [H_U, uniformInducedHypergraph]
        wt_nonneg := fun _ => by norm_num [H_U, uniformInducedHypergraph]
        total_pos := htot_pos }
  · intro X hXcard
    let H_all := uniformInducedHypergraph H₃ (Finset.univ : Finset (Fin N₀))
    have hsub_edges : H_U.edges.filter (fun e => X ⊆ e) ⊆ H_all.edges.filter (fun e => X ⊆ e) := by
      intro e he
      rcases Finset.mem_filter.mp he with ⟨heU, hXe⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp heU).1,
        Finset.subset_univ e⟩, hXe⟩
    have hcodeg_le : H_U.codegWeight H_U.edges X ≤ H_all.codegWeight H_all.edges X := by
      unfold WeightedHypergraph.codegWeight
      have h1 : H_U.wt = H_all.wt := rfl
      rw [h1]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub_edges (fun _ _ _ => by
        simp [H_all, uniformInducedHypergraph])
    have hall_tot : H_all.totalWeight = (H₃.card : ℚ) := by
      rw [uniformInducedHypergraph_totalWeight]
      have hfilt : H₃.filter (fun e => e ⊆ (Finset.univ : Finset (Fin N₀))) = H₃ :=
        Finset.filter_true_of_mem (fun e _ => Finset.subset_univ e)
      rw [hfilt]
    have hspX := hsp₀ X hXcard
    rw [hall_tot] at hspX
    have hM_le : (H₃.card : ℚ) ≤ H_U.totalWeight / ε := by
      rw [htot_eq, le_div_iff₀ hε]
      linarith
    have hmul_nn : 0 ≤ K * p ^ (X.card - 1) / (N₀ : ℚ) := by positivity
    calc H_U.codegWeight H_U.edges X
        ≤ H_all.codegWeight H_all.edges X := hcodeg_le
      _ ≤ (H₃.card : ℚ) * K * p ^ (X.card - 1) / (N₀ : ℚ) := hspX
      _ = (H₃.card : ℚ) * (K * p ^ (X.card - 1) / (N₀ : ℚ)) := by ring
      _ ≤ (H_U.totalWeight / ε) * (K * p ^ (X.card - 1) / (N₀ : ℚ)) :=
          mul_le_mul_of_nonneg_right hM_le hmul_nn
      _ = H_U.totalWeight * (K / ε) * p ^ (X.card - 1) / (N₀ : ℚ) := by ring

/-- Specification of `buildContainer3` by induction on fuel `t`:
every active iteration shrinks `U.card` by at least `shrinkDelta 2 (K / ε) * N₀`, so once
`t * shrinkDelta 2 (K / ε) > 1`, the process MUST halt with `< ε * H₃.card` edges in `C`,
AND satisfies exact idempotence `(buildContainer3 ... F_tot).2 = C`! -/
theorem buildContainer3_spec {H₃ : Finset (Finset (Fin N₀))} {p K ε : ℚ}
    (hN₀ : 0 < N₀) (hp : 0 < p) (hp1 : p ≤ 1) (hK : 0 < K) (hε : 0 < ε)
    (hH₃_card : ∀ e ∈ H₃, 1 ≤ e.card ∧ e.card ≤ 3)
    (hH₃_pos : 0 < H₃.card)
    (hsp₀ : (uniformInducedHypergraph H₃ (Finset.univ : Finset (Fin N₀))).IsSpread p K) :
    ∀ (t : ℕ) (U I : Finset (Fin N₀)),
      (∀ e ∈ H₃, ¬(e ⊆ I)) →
      let FC := buildContainer3 H₃ p K ε t U I
      FC.1 ⊆ I ∩ U ∧
      FC.2 ⊆ U \ FC.1 ∧
      I ∩ U ⊆ FC.2 ∪ FC.1 ∧
      FC.1.card ≤ 3 * t * ⌈(N₀ : ℚ) * p⌉₊ ∧
      (((H₃.filter (fun e => e ⊆ FC.2)).card : ℚ) < ε * (H₃.card : ℚ) ∨
        (FC.2.card : ℚ) + (t : ℚ) * (shrinkDelta 2 (K / ε) * (N₀ : ℚ)) ≤ (U.card : ℚ)) ∧
      (∀ F_hat : Finset (Fin N₀), FC.1 ⊆ F_hat → F_hat ⊆ I →
        buildContainer3 H₃ p K ε t U F_hat = FC)
  | 0, U, _I, _hIndep => by
    dsimp only [buildContainer3]
    refine ⟨Finset.empty_subset _, ?_, ?_, Nat.zero_le _, Or.inr (by simp), fun _ _ _ => rfl⟩
    · simp
    · intro x hx
      exact Finset.mem_union_left _ (Finset.mem_inter.mp hx).2
  | t + 1, U, I, hIndep => by
    by_cases hsparse : ((H₃.filter (fun e => e ⊆ U)).card : ℚ) < ε * (H₃.card : ℚ)
    · have heq : buildContainer3 H₃ p K ε (t + 1) U I = (∅, U) := by
        unfold buildContainer3
        exact if_pos hsparse
      rw [heq]
      refine ⟨Finset.empty_subset _, ?_, ?_, Nat.zero_le _, Or.inl hsparse, ?_⟩
      · simp
      · intro x hx
        exact Finset.mem_union_left _ (Finset.mem_inter.mp hx).2
      · intro F_hat _ _
        unfold buildContainer3
        exact if_pos hsparse
    · have hdense : ε * (H₃.card : ℚ) ≤ ((H₃.filter (fun e => e ⊆ U)).card : ℚ) :=
        le_of_not_gt hsparse
      obtain ⟨hHU_valid, hHU_sp⟩ :=
        uniformInduced_valid_spread hH₃_card hH₃_pos hsp₀ hp hK hε hN₀ hdense
      set H_U := uniformInducedHypergraph H₃ U
      have hKe_pos : 0 < K / ε := by positivity
      have hIU_indep : H_U.IsIndep (I ∩ U) := by
        intro e he hsub
        exact hIndep e (Finset.mem_filter.mp he).1 (hsub.trans Finset.inter_subset_left)
      obtain ⟨hF₁_sub, hC₁_sub, hIU_cov, hF₁_card, hC₁_shrink, hsand₁⟩ :=
        containerStep_spec 2 U H_U p (K / ε) (I ∩ U)
          hN₀ hp hp1 hKe_pos hHU_valid hHU_sp Finset.inter_subset_right hIU_indep
      set FC₁ := containerStep 2 U H_U p (K / ε) (I ∩ U)
      have hIndep_IC₁ : ∀ e ∈ H₃, ¬(e ⊆ I ∩ FC₁.2) := by
        intro e he hsub
        exact hIndep e he (hsub.trans Finset.inter_subset_left)
      obtain ⟨hF₂_sub, hC₂_sub, hIC₁_cov, hF₂_card, hC₂_or, hsand₂⟩ :=
        buildContainer3_spec hN₀ hp hp1 hK hε hH₃_card hH₃_pos hsp₀ t FC₁.2 (I ∩ FC₁.2) hIndep_IC₁
      set FC₂ := buildContainer3 H₃ p K ε t FC₁.2 (I ∩ FC₁.2)
      have hstep_eq : buildContainer3 H₃ p K ε (t + 1) U I = (FC₁.1 ∪ FC₂.1, FC₂.2) := by
        unfold buildContainer3
        exact if_neg hsparse
      rw [hstep_eq]
      have hFC₁_2_U : FC₁.2 ⊆ U := hC₁_sub.trans Finset.sdiff_subset
      have hF₂_IU : FC₂.1 ⊆ I ∩ U := by
        intro x hx
        have hx' := hF₂_sub hx
        rw [Finset.mem_inter, Finset.mem_inter] at hx'
        exact Finset.mem_inter.mpr ⟨hx'.1.1, hFC₁_2_U hx'.2⟩
      refine ⟨Finset.union_subset hF₁_sub hF₂_IU, ?_, ?_, ?_, ?_, ?_⟩
      · -- `FC₂.2 ⊆ U \ (FC₁.1 ∪ FC₂.1)`
        intro x hx
        have hx₂ := hC₂_sub hx
        rw [Finset.mem_sdiff] at hx₂
        have hx₁ := hC₁_sub hx₂.1
        rw [Finset.mem_sdiff] at hx₁
        rw [Finset.mem_sdiff, Finset.mem_union]
        exact ⟨hx₁.1, fun h => h.elim hx₁.2 hx₂.2⟩
      · -- `I ∩ U ⊆ FC₂.2 ∪ (FC₁.1 ∪ FC₂.1)`
        intro x hxIU
        rcases Finset.mem_union.mp (hIU_cov hxIU) with hxC₁ | hxF₁
        · have hxI : x ∈ I := (Finset.mem_inter.mp hxIU).1
          have hxIC₁ : x ∈ (I ∩ FC₁.2) ∩ FC₁.2 :=
            Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hxI, hxC₁⟩, hxC₁⟩
          rcases Finset.mem_union.mp (hIC₁_cov hxIC₁) with hxC₂ | hxF₂
          · exact Finset.mem_union_left _ hxC₂
          · exact Finset.mem_union_right _ (Finset.mem_union_right _ hxF₂)
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ hxF₁)
      · -- `(FC₁.1 ∪ FC₂.1).card ≤ 3 * (t + 1) * s`
        calc (FC₁.1 ∪ FC₂.1).card
            ≤ FC₁.1.card + FC₂.1.card := Finset.card_union_le _ _
          _ ≤ 3 * ⌈(N₀ : ℚ) * p⌉₊ + 3 * t * ⌈(N₀ : ℚ) * p⌉₊ := add_le_add hF₁_card hF₂_card
          _ = 3 * (t + 1) * ⌈(N₀ : ℚ) * p⌉₊ := by ring
      · -- Either `< ε * |H₃|` or cumulative shrinkage by `(t + 1) * shrinkDelta`!
        rcases hC₂_or with hlt | hshr₂
        · exact Or.inl hlt
        · right
          push_cast
          linarith
      · -- Sandwich invariance for `buildContainer3`!
        intro F_hat hFC_Fhat hFhat_I
        have hF₁_FhatU : FC₁.1 ⊆ F_hat ∩ U :=
          Finset.subset_inter (Finset.subset_union_left.trans hFC_Fhat)
            (hF₁_sub.trans Finset.inter_subset_right)
        have hFhatU_IU : F_hat ∩ U ⊆ I ∩ U :=
          Finset.inter_subset_inter_right hFhat_I
        have h1_eq : containerStep 2 U H_U p (K / ε) (F_hat ∩ U) = FC₁ :=
          hsand₁ (F_hat ∩ U) hF₁_FhatU hFhatU_IU
        have hF₂_FhatC₁ : FC₂.1 ⊆ F_hat ∩ FC₁.2 :=
          Finset.subset_inter (Finset.subset_union_right.trans hFC_Fhat)
            (hF₂_sub.trans Finset.inter_subset_right)
        have hFhatC₁_IC₁ : F_hat ∩ FC₁.2 ⊆ I ∩ FC₁.2 :=
          Finset.inter_subset_inter_right hFhat_I
        have h2_eq : buildContainer3 H₃ p K ε t FC₁.2 (F_hat ∩ FC₁.2) = FC₂ :=
          hsand₂ (F_hat ∩ FC₁.2) hF₂_FhatC₁ hFhatC₁_IC₁
        conv_lhs => unfold buildContainer3
        rw [if_neg hsparse]
        dsimp only
        rw [h1_eq, h2_eq]

/-- **Theorem 1.1 of Nenadov–Pham (Specialized to 3-Uniform Hypergraphs with Canonical Container Map)**:
Irreducible canonical container map so downstream proofs never unfold the internal greedy recursion! -/
private lemma canonicalContainer_exists (H₃ : Finset (Finset (Fin N₀))) (p K ε : ℚ)
    (F : Finset (Fin N₀)) :
    ∃ C : Finset (Fin N₀),
      C = (buildContainer3 H₃ p K ε (⌈1 / shrinkDelta 2 (K / ε)⌉₊ + 1) Finset.univ F).2 :=
  ⟨_, rfl⟩

noncomputable def canonicalContainer (H₃ : Finset (Finset (Fin N₀))) (p K ε : ℚ)
    (F : Finset (Fin N₀)) : Finset (Fin N₀) :=
  Classical.choose (canonicalContainer_exists H₃ p K ε F)

private lemma canonicalContainer_def (H₃ : Finset (Finset (Fin N₀))) (p K ε : ℚ)
    (F : Finset (Fin N₀)) :
    canonicalContainer H₃ p K ε F =
      (buildContainer3 H₃ p K ε (⌈1 / shrinkDelta 2 (K / ε)⌉₊ + 1) Finset.univ F).2 :=
  Classical.choose_spec (canonicalContainer_exists H₃ p K ε F)

theorem exists_fingerprint_for_indep {H₃ : Finset (Finset (Fin N₀))} {p K ε : ℚ}
    (hN₀ : 0 < N₀) (hp : 0 < p) (hp1 : p ≤ 1) (hK : 0 < K) (hε : 0 < ε)
    (hH₃_card : ∀ e ∈ H₃, 1 ≤ e.card ∧ e.card ≤ 3)
    (hH₃_pos : 0 < H₃.card)
    (hsp₀ : (uniformInducedHypergraph H₃ (Finset.univ : Finset (Fin N₀))).IsSpread p K)
    (I : Finset (Fin N₀)) (hIndep : ∀ e ∈ H₃, ¬(e ⊆ I)) :
    let t_max : ℕ := ⌈1 / shrinkDelta 2 (K / ε)⌉₊ + 1
    ∃ F : Finset (Fin N₀),
      F ⊆ I ∧
      F.card ≤ 3 * t_max * ⌈(N₀ : ℚ) * p⌉₊ ∧
      I ⊆ canonicalContainer H₃ p K ε F ∪ F ∧
      ((H₃.filter (fun e => e ⊆ canonicalContainer H₃ p K ε F)).card : ℚ) < ε * (H₃.card : ℚ) := by
  let δ := shrinkDelta 2 (K / ε)
  have hδ_pos : 0 < δ := shrinkDelta_pos 2 (by positivity)
  let t_max : ℕ := ⌈1 / δ⌉₊ + 1
  obtain ⟨hF_sub, _, hI_cov, hF_card, h_or, hsand⟩ :=
    buildContainer3_spec hN₀ hp hp1 hK hε hH₃_card hH₃_pos hsp₀ t_max Finset.univ I hIndep
  set FC := buildContainer3 H₃ p K ε t_max Finset.univ I
  have hF_I : FC.1 ⊆ I := by simpa using hF_sub
  have hcanon_eq : canonicalContainer H₃ p K ε FC.1 = FC.2 := by
    rw [canonicalContainer_def]
    exact congrArg Prod.snd (hsand FC.1 (Finset.Subset.refl _) hF_I)
  refine ⟨FC.1, hF_I, hF_card, ?_, ?_⟩
  · rw [hcanon_eq]
    intro x hxI
    exact hI_cov (Finset.mem_inter.mpr ⟨hxI, Finset.mem_univ x⟩)
  · rw [hcanon_eq]
    rcases h_or with hlt | hshr
    · exact hlt
    · -- Impossible! `(t_max : ℚ) * δ > 1`, so `t_max * (δ * N₀) > N₀ = univ.card`!
      exfalso
      have ht_gt : 1 / δ < (t_max : ℚ) := by
        have h1 : 1 / δ ≤ (⌈1 / δ⌉₊ : ℚ) := Nat.le_ceil _
        dsimp only [t_max]
        push_cast
        linarith
      have htδ_gt : 1 < (t_max : ℚ) * δ := by
        rwa [div_lt_iff₀ hδ_pos] at ht_gt
      have hN₀_q : (0 : ℚ) < (N₀ : ℚ) := by exact_mod_cast hN₀
      have hprod_gt : (N₀ : ℚ) < (t_max : ℚ) * (δ * (N₀ : ℚ)) := by
        calc (N₀ : ℚ) = 1 * (N₀ : ℚ) := (one_mul _).symm
          _ < ((t_max : ℚ) * δ) * (N₀ : ℚ) := mul_lt_mul_of_pos_right htδ_gt hN₀_q
          _ = (t_max : ℚ) * (δ * (N₀ : ℚ)) := by ring
      have huniv_card : ((Finset.univ : Finset (Fin N₀)).card : ℚ) = (N₀ : ℚ) := by simp
      have hC_nn : (0 : ℚ) ≤ (FC.2.card : ℚ) := by positivity
      linarith

end GreedyProcess

end Erdos638.Container

-- ============================================================================
-- Section from GridCounting.lean
-- ============================================================================

/-!
# Finite Product Grid Counting (`Fin N₀ → Fin m`) & Elementary Rational Power Bounds

Every probabilistic step of the `G(n, q)` + deletion + container argument is formalized here as
exact integer/rational cardinality counting on the finite function space `Ω := Fin N₀ → Fin m`
(with threshold `A < m` representing edge probability `q = A / m`), completely free of measure
theory, real logarithms, or Stirling's formula.
-/

namespace Erdos638.GridCounting

open scoped Classical BigOperators

section GridIdentities

variable {N₀ m : ℕ}

/-- The edge set `rawEdges A ω ⊆ Finset.univ` selected by a configuration `ω : Fin N₀ → Fin m`
at threshold `A`: index `i` is included iff `(ω i).val < A`. -/
def rawEdges (A : ℕ) (ω : Fin N₀ → Fin m) : Finset (Fin N₀) :=
  Finset.univ.filter (fun i => (ω i).val < A)

lemma mem_rawEdges {A : ℕ} {ω : Fin N₀ → Fin m} {i : Fin N₀} :
    i ∈ rawEdges A ω ↔ (ω i).val < A := by
  simp [rawEdges]

/-- Exact product-card identity on `Fin N₀ → Fin m`:
given disjoint sets `P, Z : Finset (Fin N₀)` ("present" and "absent" coordinates) and `A ≤ m`,
the number of `ω : Fin N₀ → Fin m` satisfying `P ⊆ rawEdges A ω` and `Disjoint Z (rawEdges A ω)` is:
`A ^ P.card * (m - A) ^ Z.card * m ^ (N₀ - P.card - Z.card)`
(and hence in `ℚ`, dividing by `m ^ N₀`, equals `(A / m) ^ P.card * (1 - A / m) ^ Z.card`!). -/
lemma card_grid_cylinder {A : ℕ} (hAm : A ≤ m) (hm : 0 < m)
    (P Z : Finset (Fin N₀)) (hdisj : Disjoint P Z) :
    (((Finset.univ : Finset (Fin N₀ → Fin m)).filter
      (fun ω => P ⊆ rawEdges A ω ∧ Disjoint Z (rawEdges A ω))).card : ℚ) =
      (m : ℚ) ^ N₀ * ((A : ℚ) / (m : ℚ)) ^ P.card * (1 - (A : ℚ) / (m : ℚ)) ^ Z.card := by
  -- Express the indicator of the filter as a product over `i : Fin N₀`, then swap `∑_{ω}` and `∏_{i}`
  -- via `Fintype.prod_sum` (`∏ i, ∑ x : Fin m, f i x = ∑ ω : Fin N₀ → Fin m, ∏ i, f i (ω i)`)!!
  let f : Fin N₀ → Fin m → ℚ := fun i x =>
    if i ∈ P then (if x.val < A then 1 else 0)
    else if i ∈ Z then (if A ≤ x.val then 1 else 0)
    else 1
  have hprod_ind : ∀ ω : Fin N₀ → Fin m,
      (∏ i : Fin N₀, f i (ω i)) =
        if P ⊆ rawEdges A ω ∧ Disjoint Z (rawEdges A ω) then 1 else 0 := by
    intro ω
    by_cases hok : P ⊆ rawEdges A ω ∧ Disjoint Z (rawEdges A ω)
    · rw [if_pos hok]
      apply Finset.prod_eq_one
      intro i _
      dsimp only [f]
      by_cases hiP : i ∈ P
      · have hlt : (ω i).val < A := mem_rawEdges.mp (hok.1 hiP)
        simp [hiP, hlt]
      · by_cases hiZ : i ∈ Z
        · have hnot : i ∉ rawEdges A ω := Finset.disjoint_left.mp hok.2 hiZ
          have hge : A ≤ (ω i).val := le_of_not_gt (mem_rawEdges.not.mp hnot)
          simp [hiP, hiZ, hge]
        · simp [hiP, hiZ]
    · rw [if_neg hok]
      -- Some coordinate `i₀` fails its condition, making `f i₀ (ω i₀) = 0`!
      have hex_zero : ∃ i₀ ∈ (Finset.univ : Finset (Fin N₀)), f i₀ (ω i₀) = 0 := by
        by_contra! hall_ne
        apply hok
        refine ⟨?_, ?_⟩
        · intro i hiP
          have hfi := hall_ne i (Finset.mem_univ i)
          dsimp only [f] at hfi
          rw [if_pos hiP] at hfi
          by_contra hnot
          have hlt_not : ¬((ω i).val < A) := mem_rawEdges.not.mp hnot
          simp [hlt_not] at hfi
        · rw [Finset.disjoint_left]
          intro i hiZ hiRaw
          have hi_notP : i ∉ P := Finset.disjoint_right.mp hdisj hiZ
          have hfi := hall_ne i (Finset.mem_univ i)
          dsimp only [f] at hfi
          rw [if_neg hi_notP, if_pos hiZ] at hfi
          have hlt : (ω i).val < A := mem_rawEdges.mp hiRaw
          have hnot_ge : ¬(A ≤ (ω i).val) := not_le_of_gt hlt
          simp [hnot_ge] at hfi
      obtain ⟨i₀, hi₀, hz⟩ := hex_zero
      exact Finset.prod_eq_zero hi₀ hz
  have hcard_as_sum :
      (((Finset.univ : Finset (Fin N₀ → Fin m)).filter
        (fun ω => P ⊆ rawEdges A ω ∧ Disjoint Z (rawEdges A ω))).card : ℚ) =
        ∑ ω : Fin N₀ → Fin m, ∏ i : Fin N₀, f i (ω i) := by
    simp only [hprod_ind, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hcard_as_sum, ← Fintype.prod_sum]
  -- Evaluate `∑ x : Fin m, f i x` for each `i : Fin N₀`:
  have hsum_P : (∑ x : Fin m, (if x.val < A then (1 : ℚ) else 0)) = (A : ℚ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 1
    -- `{x : Fin m | x.val < A}` has card `A` because `A ≤ m`!
    have heq : (Finset.univ : Finset (Fin m)).filter (fun x => x.val < A) =
        (Finset.range A).attach.image (fun k => ⟨k.1, lt_of_lt_of_le (Finset.mem_range.mp k.2) hAm⟩) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach,
        true_and, Subtype.exists]
      constructor
      · intro hx; exact ⟨x.val, Finset.mem_range.mpr hx, Fin.ext rfl⟩
      · rintro ⟨k, hk, rfl⟩; exact Finset.mem_range.mp hk
    rw [heq, Finset.card_image_of_injective]
    · simp
    · intro a b hab
      have hv : a.1 = b.1 := congrArg Fin.val hab
      exact Subtype.ext hv
  have hsum_Z : (∑ x : Fin m, (if A ≤ x.val then (1 : ℚ) else 0)) = (m : ℚ) - (A : ℚ) := by
    have htot : (∑ x : Fin m, ((if x.val < A then (1 : ℚ) else 0) + (if A ≤ x.val then 1 else 0))) =
        (m : ℚ) := by
      have h1 : ∀ x : Fin m, (if x.val < A then (1 : ℚ) else 0) + (if A ≤ x.val then 1 else 0) = 1 := by
        intro x
        by_cases h : x.val < A
        · simp [h, not_le_of_gt h]
        · simp [h, le_of_not_gt h]
      simp [h1]
    rw [Finset.sum_add_distrib, hsum_P] at htot
    linarith
  have hfactor : ∀ i : Fin N₀,
      (∑ x : Fin m, f i x) =
        if i ∈ P then (A : ℚ) else if i ∈ Z then (m : ℚ) - (A : ℚ) else (m : ℚ) := by
    intro i
    dsimp only [f]
    by_cases hiP : i ∈ P
    · simp [hiP, hsum_P]
    · by_cases hiZ : i ∈ Z
      · simp [hiP, hiZ, hsum_Z]
      · simp [hiP, hiZ]
  have hm_q : (m : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hm
  have hfactor_norm : ∀ i : Fin N₀,
      (∑ x : Fin m, f i x) =
        (m : ℚ) * (if i ∈ P then (A : ℚ) / (m : ℚ) else 1) *
          (if i ∈ Z then 1 - (A : ℚ) / (m : ℚ) else 1) := by
    intro i
    rw [hfactor i]
    by_cases hiP : i ∈ P
    · have hi_notZ : i ∉ Z := Finset.disjoint_left.mp hdisj hiP
      simp [hiP, hi_notZ]; field_simp [hm_q]
    · by_cases hiZ : i ∈ Z
      · simp [hiP, hiZ]; field_simp [hm_q]
      · simp [hiP, hiZ]
  simp only [hfactor_norm]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  have hp1 : (∏ _i : Fin N₀, (m : ℚ)) = (m : ℚ) ^ N₀ := by simp
  have hp2 : (∏ i : Fin N₀, (if i ∈ P then (A : ℚ) / (m : ℚ) else 1)) =
      ((A : ℚ) / (m : ℚ)) ^ P.card := by
    rw [← Finset.prod_filter]
    have hfP : (Finset.univ : Finset (Fin N₀)).filter (· ∈ P) = P := by ext x; simp
    rw [hfP, Finset.prod_const]
  have hp3 : (∏ i : Fin N₀, (if i ∈ Z then 1 - (A : ℚ) / (m : ℚ) else 1)) =
      (1 - (A : ℚ) / (m : ℚ)) ^ Z.card := by
    rw [← Finset.prod_filter]
    have hfZ : (Finset.univ : Finset (Fin N₀)).filter (· ∈ Z) = Z := by ext x; simp
    rw [hfZ, Finset.prod_const]
  rw [hp1, hp2, hp3]

end GridIdentities

/-! ## Elementary Rational Bernstein & Exponential Decay Inequalities -/

section RationalBounds

/-- **Bernstein Sum Bound over Small Subsets**:
For `0 ≤ q` and `1 ≤ lam`,
`∑_{F ⊆ Fin N₀ : F.card ≤ L} q ^ F.card ≤ lam ^ L * (1 + q / lam) ^ N₀`!
Proved in 10 lines directly from the binomial theorem `(q / lam + 1) ^ N₀`! -/
lemma sum_pow_card_le_bernstein (N₀ L : ℕ) {q lam : ℚ} (hq : 0 ≤ q) (hlam : 1 ≤ lam) :
    (∑ F ∈ (Finset.univ : Finset (Fin N₀)).powerset.filter (fun F => F.card ≤ L),
      q ^ F.card) ≤ lam ^ L * (1 + q / lam) ^ N₀ := by
  have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one hlam
  -- Multiply each term `F` (`F.card ≤ L`) by `1 ≤ lam ^ (L - F.card)`!
  have hterm : ∀ F ∈ (Finset.univ : Finset (Fin N₀)).powerset.filter (fun F => F.card ≤ L),
      q ^ F.card ≤ lam ^ L * (q / lam) ^ F.card := by
    intro F hF
    have hFc : F.card ≤ L := (Finset.mem_filter.mp hF).2
    have hpow_ge1 : (1 : ℚ) ≤ lam ^ (L - F.card) := one_le_pow₀ hlam
    have hsplit : lam ^ L = lam ^ (L - F.card) * lam ^ F.card := by
      rw [← pow_add, Nat.sub_add_cancel hFc]
    have hcancel : lam ^ F.card * (q / lam) ^ F.card = q ^ F.card := by
      rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero _ (ne_of_gt hlam_pos))]
    calc q ^ F.card = 1 * q ^ F.card := (one_mul _).symm
      _ ≤ lam ^ (L - F.card) * q ^ F.card :=
          mul_le_mul_of_nonneg_right hpow_ge1 (pow_nonneg hq _)
      _ = lam ^ (L - F.card) * (lam ^ F.card * (q / lam) ^ F.card) := by rw [hcancel]
      _ = lam ^ L * (q / lam) ^ F.card := by rw [← mul_assoc, ← hsplit]
  calc (∑ F ∈ (Finset.univ : Finset (Fin N₀)).powerset.filter (fun F => F.card ≤ L), q ^ F.card)
      ≤ ∑ F ∈ (Finset.univ : Finset (Fin N₀)).powerset.filter (fun F => F.card ≤ L),
          lam ^ L * (q / lam) ^ F.card := Finset.sum_le_sum hterm
    _ ≤ ∑ F ∈ (Finset.univ : Finset (Fin N₀)).powerset,
          lam ^ L * (q / lam) ^ F.card :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun F _ _ => by positivity)
    _ = lam ^ L * ∑ F ∈ (Finset.univ : Finset (Fin N₀)).powerset, (q / lam) ^ F.card :=
        (Finset.mul_sum _ _ _).symm
    _ = lam ^ L * (1 + q / lam) ^ N₀ := by
        congr 1
        -- Group `powerset` by `F.card ∈ range (N₀ + 1)` and apply `add_pow`!
        rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (N₀ + 1)) (g := Finset.card)
          (fun F hF => Finset.mem_range.mpr (Nat.lt_succ_of_le (by
            have := Finset.card_le_univ F; simpa using this)))]
        have hbinom := add_pow (q / lam) 1 N₀
        rw [add_comm 1 (q / lam), hbinom]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        have hfib : ((Finset.univ : Finset (Fin N₀)).powerset.filter (fun F => F.card = k)) =
            (Finset.univ : Finset (Fin N₀)).powersetCard k := by
          ext F; simp [Finset.mem_powersetCard]
        rw [hfib]
        have hconst : ∀ F ∈ (Finset.univ : Finset (Fin N₀)).powersetCard k,
            (q / lam) ^ F.card = (q / lam) ^ k :=
          fun F hF => by rw [(Finset.mem_powersetCard.mp hF).2]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, one_pow, mul_one, mul_comm]

/-- **Bernstein Lower-Tail Bound on `U : Finset (Fin N₀)`**:
For `0 ≤ q ≤ 1` and `B_del : ℕ`, the sum over all `E_bad ⊆ U` with `E_bad.card ≤ B_del` of
`q ^ E_bad.card * (1 - q) ^ (U \ E_bad).card` is at most `2 ^ B_del * (1 - q / 2) ^ U.card`! -/
lemma sum_tail_subsets_le {N₀ : ℕ} (U : Finset (Fin N₀)) (B_del : ℕ) {q : ℚ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (∑ E ∈ U.powerset.filter (fun E => E.card ≤ B_del),
      q ^ E.card * (1 - q) ^ (U \ E).card) ≤
      (2 : ℚ) ^ B_del * (1 - q / 2) ^ U.card := by
  have h1q : 0 ≤ 1 - q := by linarith
  have hterm : ∀ E ∈ U.powerset.filter (fun E => E.card ≤ B_del),
      q ^ E.card * (1 - q) ^ (U \ E).card ≤
        (2 : ℚ) ^ B_del * ((q / 2) ^ E.card * (1 - q) ^ (U.card - E.card)) := by
    intro E hE
    rcases Finset.mem_filter.mp hE with ⟨hEU_pow, hEc⟩
    have hEU : E ⊆ U := Finset.mem_powerset.mp hEU_pow
    have hsdiff : (U \ E).card = U.card - E.card := by
      have h := Finset.card_sdiff_add_card_eq_card hEU; omega
    rw [hsdiff]
    have hpow2 : (1 : ℚ) ≤ (2 : ℚ) ^ (B_del - E.card) := one_le_pow₀ (by norm_num)
    have hsplit : (2 : ℚ) ^ B_del = (2 : ℚ) ^ (B_del - E.card) * (2 : ℚ) ^ E.card := by
      rw [← pow_add, Nat.sub_add_cancel hEc]
    have hcancel : (2 : ℚ) ^ E.card * (q / 2) ^ E.card = q ^ E.card := by
      rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero _ (by norm_num))]
    calc q ^ E.card * (1 - q) ^ (U.card - E.card)
        = 1 * (q ^ E.card * (1 - q) ^ (U.card - E.card)) := (one_mul _).symm
      _ ≤ (2 : ℚ) ^ (B_del - E.card) * (q ^ E.card * (1 - q) ^ (U.card - E.card)) :=
          mul_le_mul_of_nonneg_right hpow2 (by positivity)
      _ = (2 : ℚ) ^ (B_del - E.card) * ((2 : ℚ) ^ E.card * (q / 2) ^ E.card * (1 - q) ^ (U.card - E.card)) := by
          rw [hcancel]
      _ = (2 : ℚ) ^ B_del * ((q / 2) ^ E.card * (1 - q) ^ (U.card - E.card)) := by
          rw [hsplit]; ring
  calc (∑ E ∈ U.powerset.filter (fun E => E.card ≤ B_del), q ^ E.card * (1 - q) ^ (U \ E).card)
      ≤ ∑ E ∈ U.powerset.filter (fun E => E.card ≤ B_del),
          (2 : ℚ) ^ B_del * ((q / 2) ^ E.card * (1 - q) ^ (U.card - E.card)) :=
        Finset.sum_le_sum hterm
    _ ≤ ∑ E ∈ U.powerset,
          (2 : ℚ) ^ B_del * ((q / 2) ^ E.card * (1 - q) ^ (U.card - E.card)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => by positivity)
    _ = (2 : ℚ) ^ B_del * ∑ E ∈ U.powerset, (q / 2) ^ E.card * (1 - q) ^ (U.card - E.card) :=
        (Finset.mul_sum _ _ _).symm
    _ = (2 : ℚ) ^ B_del * (1 - q / 2) ^ U.card := by
        congr 1
        rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (U.card + 1)) (g := Finset.card)
          (fun E hE => Finset.mem_range.mpr (Nat.lt_succ_of_le
            (Finset.card_le_card (Finset.mem_powerset.mp hE))))]
        have hbinom := add_pow (q / 2) (1 - q) U.card
        have hbase : q / 2 + (1 - q) = 1 - q / 2 := by ring
        rw [hbase] at hbinom
        rw [hbinom]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        have hfib : (U.powerset.filter (fun E => E.card = k)) = U.powersetCard k := by
          ext E; simp [Finset.mem_powersetCard]
        rw [hfib]
        have hconst : ∀ E ∈ U.powersetCard k,
            (q / 2) ^ E.card * (1 - q) ^ (U.card - E.card) =
              (q / 2) ^ k * (1 - q) ^ (U.card - k) :=
          fun E hE => by rw [(Finset.mem_powersetCard.mp hE).2]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard,
            nsmul_eq_mul, mul_comm]

/-- Elementary 3-line rational convexity lemma:
For all `k : ℕ` and `0 ≤ z` with `2 * k * z ≤ 1`, `(1 + z) ^ k ≤ 1 + 2 * k * z`! -/
lemma one_add_pow_le_linear (k : ℕ) {z : ℚ} (hz : 0 ≤ z) (hkz : 2 * (k : ℚ) * z ≤ 1) :
    (1 + z) ^ k ≤ 1 + 2 * (k : ℚ) * z := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hkz' : 2 * (k : ℚ) * z ≤ 1 := by push_cast at hkz; linarith
    have hstep := ih hkz'
    rw [pow_succ]
    have hmul : (1 + z) ^ k * (1 + z) ≤ (1 + 2 * (k : ℚ) * z) * (1 + z) :=
      mul_le_mul_of_nonneg_right hstep (by linarith)
    have hexpand : (1 + 2 * (k : ℚ) * z) * (1 + z) =
        1 + (2 * (k : ℚ) + 1) * z + (2 * (k : ℚ) * z) * z := by ring
    have hsq : (2 * (k : ℚ) * z) * z ≤ 1 * z := mul_le_mul_of_nonneg_right hkz' hz
    push_cast
    linarith

/-- Elementary rational Bernoulli lower bound: `1 + k * y ≤ (1 + y) ^ k` for `0 ≤ y`. -/
lemma one_add_mul_le_pow (k : ℕ) {y : ℚ} (hy : 0 ≤ y) :
    1 + (k : ℚ) * y ≤ (1 + y) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    have hmul : (1 + (k : ℚ) * y) * (1 + y) ≤ (1 + y) ^ k * (1 + y) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    have hexp : (1 + (k : ℚ) * y) * (1 + y) = 1 + ((k : ℚ) + 1) * y + (k : ℚ) * y ^ 2 := by ring
    have hnn : 0 ≤ (k : ℚ) * y ^ 2 := by positivity
    push_cast
    linarith

/-- Block decay bound: if `0 < y < 1` and `b : ℕ` satisfies `2 ≤ b * y`, then `(1 - y) ^ b ≤ 1 / 2`! -/
lemma one_sub_pow_block_le_half {b : ℕ} {y : ℚ} (hy0 : 0 < y) (hy1 : y < 1)
    (hby : 2 ≤ (b : ℚ) * y) :
    (1 - y) ^ b ≤ 1 / 2 := by
  have h1y_pos : 0 < 1 + y := by linarith
  have hsub_le_inv : 1 - y ≤ 1 / (1 + y) := by
    rw [le_div_iff₀ h1y_pos]
    have : (1 - y) * (1 + y) = 1 - y ^ 2 := by ring
    have : 0 ≤ y ^ 2 := sq_nonneg y
    linarith
  have hpow : (1 - y) ^ b ≤ (1 / (1 + y)) ^ b :=
    pow_le_pow_left₀ (by linarith) hsub_le_inv b
  have hbern : (3 : ℚ) ≤ (1 + y) ^ b := by
    have h := one_add_mul_le_pow b (le_of_lt hy0)
    linarith
  calc (1 - y) ^ b
      ≤ (1 / (1 + y)) ^ b := hpow
    _ = 1 / (1 + y) ^ b := one_div_pow _ _
    _ ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hbern
    _ ≤ 1 / 2 := by norm_num

end RationalBounds

end Erdos638.GridCounting

-- ============================================================================
-- Section from SparseRamsey.lean
-- ============================================================================

/-!
# Locally Sparse `r`-Color Triangle-Ramsey Graphs via Finite Product Counting

In this module we prove from first principles (zero probability/measure theory, zero real analysis):

**Theorem (`exists_locally_sparse_triangle_ramsey`)**:
For every number of colors `r ≥ 1` and every vertex threshold `B ≥ 4`, there exists a finite
simple graph `W : FiniteGraph` such that:
1. `ForcesMonoTriangle W.graph (Fin r)` (`W → (K₃)²_r`), and
2. For every subset `S : Finset (Fin W.verts)` with `4 ≤ S.card ≤ B`,
   `edgesInside W.graph S ≤ 2 * S.card - 3`!

Combined with `exists_dense_four_plus_subset` from `Erdos638.Defs`, this immediately yields the
**Finite Core Avoidance Theorem (`exists_ramsey_avoiding_family`)**:
Given ANY finite set `F` of finite 2-Ramsey graphs (in particular minimal 2-Ramsey cores, taking
`B` to be the maximum vertex count in `F`), there exists a finite graph `W` with `W → (K₃)²_r`
into which NO member of `F` embeds as an ordinary subgraph!
-/

namespace Erdos638

open scoped Classical BigOperators
open Erdos638.Container

/-! ## 1. Classical Multicolor Triangle Ramsey Number `R_r(3)` -/

/-- Explicit recursive upper bound for the `r`-color triangle Ramsey number on complete graphs:
`ramseyBound 0 = 1`, `ramseyBound (r + 1) = (r + 1) * ramseyBound r + 2`.
Note `ramseyBound 1 = 3`, `ramseyBound 2 = 8` (`≥ R(3,3) = 6`). -/
def ramseyBound : ℕ → ℕ
  | 0 => 1
  | r + 1 => (r + 1) * ramseyBound r + 2

lemma ramseyBound_ge_three {r : ℕ} (hr : 1 ≤ r) : 3 ≤ ramseyBound r := by
  cases r with
  | zero => omega
  | succ r =>
    simp only [ramseyBound]
    have hpos : 1 ≤ ramseyBound r := by
      induction r with
      | zero => decide
      | succ k ih => simp [ramseyBound]
    nlinarith

/-- Classical Ramsey theorem for triangles on complete graphs `⊤ : SimpleGraph (Fin (ramseyBound r))`. -/
theorem completeGraph_forcesMonoTriangle :
    ∀ (r : ℕ), 1 ≤ r →
      ∀ col : Sym2 (Fin (ramseyBound r)) → Fin r,
        HasMonoTriangle (⊤ : SimpleGraph (Fin (ramseyBound r))) col
  | 0, hr, _ => absurd hr (by decide)
  | 1, _, col => by
    let v0 : Fin (ramseyBound 1) := ⟨0, by decide⟩
    let v1 : Fin (ramseyBound 1) := ⟨1, by decide⟩
    let v2 : Fin (ramseyBound 1) := ⟨2, by decide⟩
    refine ⟨v0, v1, v2, by simp [v0, v1], by simp [v1, v2], by simp [v0, v2], ?_, ?_⟩
    · exact Subsingleton.elim _ _
    · exact Subsingleton.elim _ _
  | r + 2, _, col => by
    let R' := ramseyBound (r + 1)
    have hR'_ge3 : 3 ≤ R' := ramseyBound_ge_three (by omega)
    let N := ramseyBound (r + 2)
    have hN_eq : N = (r + 2) * R' + 2 := rfl
    let v0 : Fin N := ⟨0, by omega⟩
    let rest : Finset (Fin N) := Finset.univ.erase v0
    have hrest_card : rest.card = (r + 2) * R' + 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ v0), Finset.card_univ, Fintype.card_fin]
      omega
    -- Partition `rest` into `r + 2` color fibers according to `col s(v0, u)`:
    -- since `rest.card > (r + 2) * R'`, some color `c₀ : Fin (r + 2)` has fiber of size `≥ R' + 1 ≥ R'`!
    have hex_fiber : ∃ c₀ : Fin (r + 2), R' ≤ (rest.filter (fun u => col s(v0, u) = c₀)).card := by
      by_contra! hlt
      have hsum_eq : ∑ c : Fin (r + 2), (rest.filter (fun u => col s(v0, u) = c)).card = rest.card := by
        simpa using Finset.card_eq_sum_card_fiberwise
          (f := fun u => col s(v0, u)) (s := rest) (t := Finset.univ)
          (fun _ _ => Finset.mem_univ _) |>.symm
      have hsum_le : ∑ c : Fin (r + 2), (rest.filter (fun u => col s(v0, u) = c)).card ≤
          (r + 2) * R' := by
        have h1 : ∀ c ∈ (Finset.univ : Finset (Fin (r + 2))),
            (rest.filter (fun u => col s(v0, u) = c)).card ≤ R' - 1 := by
          intro c _; have := hlt c; omega
        calc ∑ c : Fin (r + 2), (rest.filter (fun u => col s(v0, u) = c)).card
            ≤ ∑ _c : Fin (r + 2), (R' - 1) := Finset.sum_le_sum h1
          _ = (r + 2) * (R' - 1) := by simp
          _ ≤ (r + 2) * R' := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      omega
    obtain ⟨c₀, hc₀_card⟩ := hex_fiber
    let fib := rest.filter (fun u => col s(v0, u) = c₀)
    obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hc₀_card
    -- Check if `S` already contains an edge `s(u, w)` (`u ≠ w`) of color `c₀`:
    by_cases hex_c₀ : ∃ u ∈ S, ∃ w ∈ S, u ≠ w ∧ col s(u, w) = c₀
    · obtain ⟨u, huS, w, hwS, huw, hcol_uw⟩ := hex_c₀
      have hu_fib : u ∈ fib := hS_sub huS
      have hw_fib : w ∈ fib := hS_sub hwS
      have hv0_u : v0 ≠ u := (Finset.mem_erase.mp (Finset.mem_filter.mp hu_fib).1).1.symm
      have hv0_w : v0 ≠ w := (Finset.mem_erase.mp (Finset.mem_filter.mp hw_fib).1).1.symm
      have hcol_v0u : col s(v0, u) = c₀ := (Finset.mem_filter.mp hu_fib).2
      have hcol_v0w : col s(v0, w) = c₀ := (Finset.mem_filter.mp hw_fib).2
      exact ⟨v0, u, w, hv0_u, huw, hv0_w,
        by rw [hcol_v0u, hcol_uw], by rw [hcol_uw, hcol_v0w]⟩
    · -- Every distinct pair `u ≠ w` in `S` has `col s(u, w) ≠ c₀`!
      -- Biject `Fin R' ≃ S` and map `Fin (r + 2) \ {c₀}` to `Fin (r + 1)` via `c₀.predAbove`!
      have hex_c₀_neg : ∀ u ∈ S, ∀ w ∈ S, u ≠ w → col s(u, w) ≠ c₀ := by
        intro u hu w hw huw hcol
        exact hex_c₀ ⟨u, hu, w, hw, huw, hcol⟩
      have hcard_S : Fintype.card S = R' := by simpa using hS_card
      let embS : Fin R' ≃ S := (Fintype.equivFinOfCardEq hcard_S).symm
      let shrinkColor : Fin (r + 2) → Fin (r + 1) := fun c =>
        if hlt : c.val < c₀.val then ⟨c.val, by omega⟩
        else ⟨c.val - 1, by omega⟩
      have hshrink_inj_away : ∀ a b : Fin (r + 2), a ≠ c₀ → b ≠ c₀ →
          shrinkColor a = shrinkColor b → a = b := by
        intro a b ha hb heq
        have ha_ne : a.val ≠ c₀.val := Fin.val_ne_of_ne ha
        have hb_ne : b.val ≠ c₀.val := Fin.val_ne_of_ne hb
        have hval := congrArg Fin.val heq
        simp only [shrinkColor] at hval
        by_cases hal : a.val < c₀.val <;> by_cases hbl : b.val < c₀.val <;>
          simp [hal, hbl] at hval <;> ext <;> omega
      let col' : Sym2 (Fin R') → Fin (r + 1) :=
        Sym2.lift ⟨fun i j => shrinkColor (col s((embS i).1, (embS j).1)), by
          intro i j; simp [Sym2.eq_swap]⟩
      obtain ⟨i, j, k, hij, hjk, hik, h1, h2⟩ :=
        completeGraph_forcesMonoTriangle (r + 1) (by omega) col'
      have hij_ne : (embS i).1 ≠ (embS j).1 := fun h => hij (embS.injective (Subtype.ext h))
      have hjk_ne : (embS j).1 ≠ (embS k).1 := fun h => hjk (embS.injective (Subtype.ext h))
      have hik_ne : (embS i).1 ≠ (embS k).1 := fun h => hik (embS.injective (Subtype.ext h))
      have hc_ij : col s((embS i).1, (embS j).1) ≠ c₀ :=
        hex_c₀_neg (embS i).1 (embS i).2 (embS j).1 (embS j).2 hij_ne
      have hc_jk : col s((embS j).1, (embS k).1) ≠ c₀ :=
        hex_c₀_neg (embS j).1 (embS j).2 (embS k).1 (embS k).2 hjk_ne
      have hc_ik : col s((embS i).1, (embS k).1) ≠ c₀ :=
        hex_c₀_neg (embS i).1 (embS i).2 (embS k).1 (embS k).2 hik_ne
      refine ⟨(embS i).1, (embS j).1, (embS k).1, hij_ne, hjk_ne, hik_ne, ?_, ?_⟩
      · exact hshrink_inj_away _ _ hc_ij hc_jk h1
      · exact hshrink_inj_away _ _ hc_jk hc_ik h2

/-! ## 2. Indexing the Edges and Triangles of `K_n` on `Fin (n.choose 2)` -/

section CompleteHypergraph

/-- All non-diagonal edges of the complete graph on `Fin n` (`powersetCard 2`). -/
def completeEdges (n : ℕ) : Finset (Finset (Fin n)) :=
  (Finset.univ : Finset (Fin n)).powersetCard 2

lemma card_completeEdges (n : ℕ) : (completeEdges n).card = n.choose 2 := by
  simp [completeEdges, Finset.card_powersetCard]

/-- Canonical equivalence `Fin (n.choose 2) ≃ completeEdges n`. -/
noncomputable def edgeIndexEquiv (n : ℕ) : Fin (n.choose 2) ≃ completeEdges n :=
  (Fintype.equivFinOfCardEq (by simp [card_completeEdges])).symm

/-- Map a 3-vertex subset `t ∈ powersetCard 3` to the 3-element `Finset (Fin (n.choose 2))`
of its three 2-element subsets! -/
noncomputable def triangleEdgeIndices (n : ℕ) (t : Finset (Fin n)) : Finset (Fin (n.choose 2)) :=
  (t.powersetCard 2).attach.image (fun e : { x // x ∈ t.powersetCard 2 } =>
    let he : e.1 ∈ completeEdges n := by
      rw [completeEdges, Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, (Finset.mem_powersetCard.mp e.2).2⟩
    (edgeIndexEquiv n).symm ⟨e.1, he⟩)

lemma triangleEdgeIndices_card {n : ℕ} {t : Finset (Fin n)}
    (ht : t ∈ (Finset.univ : Finset (Fin n)).powersetCard 3) :
    (triangleEdgeIndices n t).card = 3 := by
  have ht3 : t.card = 3 := (Finset.mem_powersetCard.mp ht).2
  unfold triangleEdgeIndices
  rw [Finset.card_image_of_injective]
  · rw [Finset.card_attach, Finset.card_powersetCard, ht3]; decide
  · intro a b hab
    have hsub := (edgeIndexEquiv n).symm.injective hab
    have hv : a.1 = b.1 := congrArg (Subtype.val : completeEdges n → Finset (Fin n)) hsub
    exact Subtype.ext hv

lemma triangleEdgeIndices_injective (n : ℕ) :
    Set.InjOn (triangleEdgeIndices n) ((Finset.univ : Finset (Fin n)).powersetCard 3) := by
  intro t₁ ht₁ t₂ ht₂ heq
  have ht₁_3 : t₁.card = 3 := (Finset.mem_powersetCard.mp ht₁).2
  have ht₂_3 : t₂.card = 3 := (Finset.mem_powersetCard.mp ht₂).2
  have hmem_iff : ∀ {t : Finset (Fin n)}, t.card = 3 → ∀ x : Fin n,
      x ∈ t ↔ ∃ i ∈ triangleEdgeIndices n t, x ∈ ((edgeIndexEquiv n) i).1 := by
    intro t htc x
    constructor
    · intro hxt
      have hrem : 1 ≤ (t.erase x).card := by
        rw [Finset.card_erase_of_mem hxt]; omega
      obtain ⟨y, hy⟩ := Finset.card_pos.mp hrem
      have hy_ne : y ≠ x := (Finset.mem_erase.mp hy).1
      have hyt : y ∈ t := (Finset.mem_erase.mp hy).2
      let pair : Finset (Fin n) := {x, y}
      have hpair_mem : pair ∈ t.powersetCard 2 := by
        rw [Finset.mem_powersetCard]
        refine ⟨?_, Finset.card_pair hy_ne.symm⟩
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hzy
        · exact hxt
        · rw [Finset.mem_singleton.mp hzy]; exact hyt
      have hpair_comp : pair ∈ completeEdges n := by
        rw [completeEdges, Finset.mem_powersetCard]
        exact ⟨Finset.subset_univ _, Finset.card_pair hy_ne.symm⟩
      let idx := (edgeIndexEquiv n).symm ⟨pair, hpair_comp⟩
      refine ⟨idx, ?_, ?_⟩
      · unfold triangleEdgeIndices
        exact Finset.mem_image.mpr ⟨⟨pair, hpair_mem⟩, Finset.mem_attach _ _, rfl⟩
      · simp [idx, pair]
    · rintro ⟨i, hi, hxi⟩
      unfold triangleEdgeIndices at hi
      rcases Finset.mem_image.mp hi with ⟨⟨pair, hpair⟩, _, rfl⟩
      simp only [Equiv.apply_symm_apply] at hxi
      exact (Finset.mem_powersetCard.mp hpair).1 hxi
  ext x
  rw [hmem_iff ht₁_3, hmem_iff ht₂_3, heq]

/-- The 3-uniform triangle hypergraph `T(K_n)` on `Fin (n.choose 2)`. -/
private lemma triangleHypergraph_exists (n : ℕ) :
    ∃ H : Finset (Finset (Fin (n.choose 2))),
      H = ((Finset.univ : Finset (Fin n)).powersetCard 3).image (triangleEdgeIndices n) :=
  ⟨_, rfl⟩

noncomputable def triangleHypergraph (n : ℕ) : Finset (Finset (Fin (n.choose 2))) :=
  Classical.choose (triangleHypergraph_exists n)

private lemma triangleHypergraph_def (n : ℕ) :
    triangleHypergraph n =
      ((Finset.univ : Finset (Fin n)).powersetCard 3).image (triangleEdgeIndices n) :=
  Classical.choose_spec (triangleHypergraph_exists n)

lemma card_triangleHypergraph (n : ℕ) : (triangleHypergraph n).card = n.choose 3 := by
  rw [triangleHypergraph_def]
  rw [Finset.card_image_of_injOn (triangleEdgeIndices_injective n),
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

lemma triangleHypergraph_uniform (n : ℕ) :
    ∀ e ∈ triangleHypergraph n, 1 ≤ e.card ∧ e.card ≤ 3 := by
  intro e he
  rw [triangleHypergraph_def] at he
  rcases Finset.mem_image.mp he with ⟨t, ht, rfl⟩
  have hc := triangleEdgeIndices_card ht
  omega

lemma two_mul_choose_two (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  induction n with
  | zero => decide
  | succ k ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    cases k with
    | zero => decide
    | succ j => simp at ih ⊢; nlinarith

/-- Crucial algebraic identity: `3 * n.choose 3 = (n - 2) * n.choose 2` for all `n`! -/
lemma three_mul_choose_three (n : ℕ) : 3 * n.choose 3 = (n - 2) * n.choose 2 := by
  cases n with
  | zero => decide
  | succ n =>
    cases n with
    | zero => decide
    | succ m =>
      induction m with
      | zero => decide
      | succ k ih =>
        have h1 : (k + 3).choose 3 = (k + 2).choose 2 + (k + 2).choose 3 :=
          Nat.choose_succ_succ (k + 2) 2
        have h2 : (k + 3).choose 2 = (k + 2) + (k + 2).choose 2 := by
          have ha : (k + 3).choose 2 = (k + 2).choose 1 + (k + 2).choose 2 :=
            Nat.choose_succ_succ (k + 2) 1
          rw [ha, Nat.choose_one_right]
        have hk2 : 2 * (k + 2).choose 2 = (k + 2) * (k + 1) := two_mul_choose_two (k + 2)
        have ih' : 3 * (k + 2).choose 3 = k * (k + 2).choose 2 := by simpa using ih
        change 3 * (k + 3).choose 3 = (k + 1) * (k + 3).choose 2
        nlinarith

theorem triangleHypergraph_isSpread (m : ℕ) (hm : 1 ≤ m) :
    (uniformInducedHypergraph (triangleHypergraph (m ^ 2 + 2))
      (Finset.univ : Finset (Fin ((m ^ 2 + 2).choose 2)))).IsSpread (1 / (m : ℚ)) 3 := by
  let n := m ^ 2 + 2
  let N₀ := n.choose 2
  let p : ℚ := 1 / (m : ℚ)
  let H_all := uniformInducedHypergraph (triangleHypergraph n) (Finset.univ : Finset (Fin N₀))
  have hn_ge3 : 3 ≤ n := by dsimp [n]; nlinarith
  have hN₀_pos : 0 < N₀ := Nat.choose_pos (by omega)
  have hM_eq : H_all.totalWeight = (n.choose 3 : ℚ) := by
    rw [uniformInducedHypergraph_totalWeight]
    have hfilt : (triangleHypergraph n).filter (fun e => e ⊆ Finset.univ) = triangleHypergraph n :=
      Finset.filter_true_of_mem (fun e _ => Finset.subset_univ e)
    rw [hfilt, card_triangleHypergraph]
  have h_abs : (3 : ℚ) * (n.choose 3 : ℚ) / (N₀ : ℚ) = (m : ℚ) ^ 2 := by
    have hid : 3 * n.choose 3 = m ^ 2 * N₀ := by
      have h := three_mul_choose_three n
      have hsub : n - 2 = m ^ 2 := by dsimp [n]; omega
      rw [hsub] at h
      exact h
    have hN₀_q : (N₀ : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hN₀_pos
    rw [div_eq_iff hN₀_q]
    exact_mod_cast hid
  intro X hX1
  have hcodeg_eq_card : H_all.codegWeight H_all.edges X =
      (((triangleHypergraph n).filter (fun e => X ⊆ e)).card : ℚ) := by
    unfold WeightedHypergraph.codegWeight
    have hfilt : H_all.edges = triangleHypergraph n :=
      Finset.filter_true_of_mem (fun e _ => Finset.subset_univ e)
    have hwt : H_all.wt = fun _ => (1 : ℚ) := rfl
    rw [hfilt, hwt, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hcodeg_eq_card, hM_eq]
  have hrhs_rw : (n.choose 3 : ℚ) * 3 * p ^ (X.card - 1) / (N₀ : ℚ) =
      (m : ℚ) ^ 2 * p ^ (X.card - 1) := by
    calc (n.choose 3 : ℚ) * 3 * p ^ (X.card - 1) / (N₀ : ℚ)
        = ((3 : ℚ) * (n.choose 3 : ℚ) / (N₀ : ℚ)) * p ^ (X.card - 1) := by ring
      _ = (m : ℚ) ^ 2 * p ^ (X.card - 1) := by rw [h_abs]
  rw [hrhs_rw]
  by_cases hX4 : 4 ≤ X.card
  · -- `|X| ≥ 4`: no 3-element hyperedge can contain `X`, so count is `0`!
    have hzero : ((triangleHypergraph n).filter (fun e => X ⊆ e)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro e he hXe
      have he3 := (triangleHypergraph_uniform n e he).2
      have := Finset.card_le_card hXe
      omega
    rw [hzero]
    simp only [Nat.cast_zero]
    positivity
  · -- `X.card ∈ {1, 2, 3}`!
    have hX_cases : X.card = 1 ∨ X.card = 2 ∨ X.card = 3 := by omega
    rcases hX_cases with h1 | h2 | h3
    · -- `X.card = 1`: `X = {i₀}`, edge `pair₀` has size 2, so any `t ∈ powersetCard 3` with
      -- `i₀ ∈ triangleEdgeIndices n t` satisfies `pair₀ ⊆ t`, giving at most `(Finset.univ \ pair₀).card = n - 2 = m^2`!
      rw [h1]
      simp only [Nat.sub_self, pow_zero, mul_one]
      obtain ⟨i₀, rfl⟩ := Finset.card_eq_one.mp h1
      let pair₀ := ((edgeIndexEquiv n) i₀).1
      have hpair₀_2 : pair₀.card = 2 :=
        (Finset.mem_powersetCard.mp ((edgeIndexEquiv n) i₀).2).2
      -- Inject `(triangleHypergraph n).filter ({i₀} ⊆ ·)` into `Finset.univ \ pair₀`!
      -- Every `e` in the filter is `triangleEdgeIndices n t` for a unique `t ∈ powersetCard 3`
      -- containing `pair₀`, hence `t \ pair₀` is a singleton `{z}` with `z ∈ univ \ pair₀`!
      have hcard_le : ((triangleHypergraph n).filter (fun e => {i₀} ⊆ e)).card ≤ m ^ 2 := by
        have hpre : ((triangleHypergraph n).filter (fun e => {i₀} ⊆ e)).card ≤
            (((Finset.univ : Finset (Fin n)).powersetCard 3).filter (fun t => pair₀ ⊆ t)).card := by
          rw [triangleHypergraph_def]
          have hsub : (((Finset.univ : Finset (Fin n)).powersetCard 3).image (triangleEdgeIndices n)).filter
              (fun e => {i₀} ⊆ e) ⊆
              (((Finset.univ : Finset (Fin n)).powersetCard 3).filter (fun t => pair₀ ⊆ t)).image
                (triangleEdgeIndices n) := by
            intro e he
            rcases Finset.mem_filter.mp he with ⟨he_img, hi₀⟩
            rcases Finset.mem_image.mp he_img with ⟨t, ht, rfl⟩
            have hi₀_in : i₀ ∈ triangleEdgeIndices n t := hi₀ (Finset.mem_singleton_self i₀)
            unfold triangleEdgeIndices at hi₀_in
            rcases Finset.mem_image.mp hi₀_in with ⟨⟨p', hp'⟩, _, heq_i⟩
            have hp'_eq : p' = pair₀ := by
              have h := congrArg (edgeIndexEquiv n) heq_i
              simpa [pair₀] using congrArg Subtype.val h
            subst hp'_eq
            exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨ht, (Finset.mem_powersetCard.mp hp').1⟩)
          calc _ ≤ _ := Finset.card_le_card hsub
            _ ≤ _ := Finset.card_image_le
        -- Map `u ∈ Finset.univ \ pair₀` to `insert u pair₀` (surjective onto `{t : card=3 ∧ pair₀ ⊆ t}`)!
        have hsurj : (((Finset.univ : Finset (Fin n)).powersetCard 3).filter (fun t => pair₀ ⊆ t)) ⊆
            ((Finset.univ : Finset (Fin n)) \ pair₀).image (fun u => insert u pair₀) := by
          intro t ht
          rcases Finset.mem_filter.mp ht with ⟨ht3, hsub0⟩
          have htc : t.card = 3 := (Finset.mem_powersetCard.mp ht3).2
          have hsdiff_c : (t \ pair₀).card = 1 := by
            have := Finset.card_sdiff_add_card_eq_card hsub0
            omega
          obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hsdiff_c
          have hu_in_sdiff : u ∈ t \ pair₀ := hu_eq ▸ Finset.mem_singleton_self u
          have hu_not : u ∉ pair₀ := (Finset.mem_sdiff.mp hu_in_sdiff).2
          refine Finset.mem_image.mpr ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu_not⟩, ?_⟩
          ext z
          simp only [Finset.mem_insert]
          constructor
          · rintro (rfl | hzp)
            · exact (Finset.mem_sdiff.mp hu_in_sdiff).1
            · exact hsub0 hzp
          · intro hzt
            by_cases hzp : z ∈ pair₀
            · exact Or.inr hzp
            · left
              have : z ∈ t \ pair₀ := Finset.mem_sdiff.mpr ⟨hzt, hzp⟩
              rw [hu_eq] at this
              exact Finset.mem_singleton.mp this
        have hrem_card : ((Finset.univ : Finset (Fin n)) \ pair₀).card = m ^ 2 := by
          have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ pair₀)
          simp only [Finset.card_univ, Fintype.card_fin, hpair₀_2] at h
          dsimp [n] at h
          omega
        calc ((triangleHypergraph n).filter (fun e => {i₀} ⊆ e)).card
            ≤ (((Finset.univ : Finset (Fin n)).powersetCard 3).filter (fun t => pair₀ ⊆ t)).card := hpre
          _ ≤ (((Finset.univ : Finset (Fin n)) \ pair₀).image (fun u => insert u pair₀)).card :=
              Finset.card_le_card hsurj
          _ ≤ ((Finset.univ : Finset (Fin n)) \ pair₀).card := Finset.card_image_le
          _ = m ^ 2 := hrem_card
      exact_mod_cast hcard_le
    · -- `X.card = 2`: two distinct edges `pair₁ ≠ pair₂` have `(pair₁ ∪ pair₂).card ≥ 3`,
      -- so AT MOST ONE 3-element set `t` can contain `pair₁ ∪ pair₂`!
      rw [h2]
      obtain ⟨i₁, i₂, hi₁₂, rfl⟩ := Finset.card_eq_two.mp h2
      let pair₁ := ((edgeIndexEquiv n) i₁).1
      let pair₂ := ((edgeIndexEquiv n) i₂).1
      have hp1_c : pair₁.card = 2 := (Finset.mem_powersetCard.mp ((edgeIndexEquiv n) i₁).2).2
      have hp2_c : pair₂.card = 2 := (Finset.mem_powersetCard.mp ((edgeIndexEquiv n) i₂).2).2
      have hp_ne : pair₁ ≠ pair₂ := fun h =>
        hi₁₂ ((edgeIndexEquiv n).injective (Subtype.ext h))
      -- Therefore `pair₁ ∪ pair₂` has `≥ 3` elements!
      have hunion_ge3 : 3 ≤ (pair₁ ∪ pair₂).card := by
        by_contra! hlt3
        have hle2 : (pair₁ ∪ pair₂).card ≤ 2 := by omega
        have heq1 : pair₁ = pair₁ ∪ pair₂ :=
          Finset.eq_of_subset_of_card_le Finset.subset_union_left (by omega)
        have heq2 : pair₂ = pair₁ ∪ pair₂ :=
          Finset.eq_of_subset_of_card_le Finset.subset_union_right (by omega)
        exact hp_ne (heq1.trans heq2.symm)
      have hcard_le1 : ((triangleHypergraph n).filter (fun e => {i₁, i₂} ⊆ e)).card ≤ 1 := by
        refine Finset.card_le_one.mpr ?_
        intro e_a hea e_b heb
        rcases Finset.mem_filter.mp hea with ⟨hea_H, hXa⟩
        rcases Finset.mem_filter.mp heb with ⟨heb_H, hXb⟩
        rw [triangleHypergraph_def] at hea_H heb_H
        rcases Finset.mem_image.mp hea_H with ⟨ta, hta, rfl⟩
        rcases Finset.mem_image.mp heb_H with ⟨tb, htb, rfl⟩
        congr 1
        have hsub_u : ∀ {t : Finset (Fin n)}, {i₁, i₂} ⊆ triangleEdgeIndices n t → pair₁ ∪ pair₂ ⊆ t := by
          intro t hXt
          have h1_in : i₁ ∈ triangleEdgeIndices n t := hXt (by simp)
          have h2_in : i₂ ∈ triangleEdgeIndices n t := hXt (by simp)
          unfold triangleEdgeIndices at h1_in h2_in
          rcases Finset.mem_image.mp h1_in with ⟨⟨q₁, hq₁⟩, _, heq1⟩
          rcases Finset.mem_image.mp h2_in with ⟨⟨q₂, hq₂⟩, _, heq2⟩
          have hq₁_eq : q₁ = pair₁ := by
            simpa [pair₁] using congrArg Subtype.val (congrArg (edgeIndexEquiv n) heq1)
          have hq₂_eq : q₂ = pair₂ := by
            simpa [pair₂] using congrArg Subtype.val (congrArg (edgeIndexEquiv n) heq2)
          subst hq₁_eq hq₂_eq
          exact Finset.union_subset (Finset.mem_powersetCard.mp hq₁).1 (Finset.mem_powersetCard.mp hq₂).1
        have hua := hsub_u hXa
        have hub := hsub_u hXb
        have hta3 : ta.card = 3 := (Finset.mem_powersetCard.mp hta).2
        have htb3 : tb.card = 3 := (Finset.mem_powersetCard.mp htb).2
        have eq_a : pair₁ ∪ pair₂ = ta := Finset.eq_of_subset_of_card_le hua (by omega)
        have eq_b : pair₁ ∪ pair₂ = tb := Finset.eq_of_subset_of_card_le hub (by omega)
        exact eq_a.symm.trans eq_b
      have hm_q : (1 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
      have hm_ne : (m : ℚ) ≠ 0 := by positivity
      have hrhs : (m : ℚ) ^ 2 * p ^ (2 - 1) = (m : ℚ) := by
        dsimp [p]; field_simp [hm_ne]
      rw [hrhs]
      have hc_q : (((triangleHypergraph n).filter (fun e => {i₁, i₂} ⊆ e)).card : ℚ) ≤ 1 := by
        exact_mod_cast hcard_le1
      linarith
    · -- `X.card = 3`: every `e ∈ triangleHypergraph n` with `X ⊆ e` has `e.card ≤ 3 = X.card`, so `e = X` (`≤ 1`)!
      rw [h3]
      have hcard_le1 : ((triangleHypergraph n).filter (fun e => X ⊆ e)).card ≤ 1 := by
        refine Finset.card_le_one.mpr ?_
        intro ea hea eb heb
        rcases Finset.mem_filter.mp hea with ⟨hea_H, hXa⟩
        rcases Finset.mem_filter.mp heb with ⟨heb_H, hXb⟩
        have hea_eq : X = ea := Finset.eq_of_subset_of_card_le hXa (by
          have := (triangleHypergraph_uniform n ea hea_H).2; omega)
        have heb_eq : X = eb := Finset.eq_of_subset_of_card_le hXb (by
          have := (triangleHypergraph_uniform n eb heb_H).2; omega)
        exact hea_eq.symm.trans heb_eq
      have hm_ne : (m : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt (by omega : 0 < m)
      have hrhs : (m : ℚ) ^ 2 * p ^ (3 - 1) = 1 := by
        dsimp [p]; field_simp [hm_ne]
      rw [hrhs]
      exact_mod_cast hcard_le1

/-! ## 3. Ramsey Supersaturation via Exact Binomial Absorption -/

lemma choose_absorption {n R k : ℕ} (hR : k ≤ R) (_hn : R ≤ n) :
    R.choose k * n.choose R = n.choose k * (n - k).choose (R - k) := by
  rw [mul_comm, Nat.choose_mul hR]

lemma card_powersetCard_superset {n R : ℕ} {A : Finset (Fin n)} (hAR : A.card ≤ R) :
    (((Finset.univ : Finset (Fin n)).powersetCard R).filter (fun S => A ⊆ S)).card =
      (n - A.card).choose (R - A.card) := by
  let rest : Finset (Fin n) := Finset.univ \ A
  have hrest_card : rest.card = n - A.card := by
    have h : rest.card + A.card = (Finset.univ : Finset (Fin n)).card :=
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A)
    simp at h; omega
  have heq : (((Finset.univ : Finset (Fin n)).powersetCard R).filter (fun S => A ⊆ S)) =
      (rest.powersetCard (R - A.card)).image (fun T => A ∪ T) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.mem_image]
    constructor
    · rintro ⟨hScard, hAS⟩
      refine ⟨S \ A, ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ S) (Finset.Subset.refl A), ?_⟩,
        Finset.union_sdiff_of_subset hAS⟩
      have h := Finset.card_sdiff_add_card_eq_card hAS
      omega
    · rintro ⟨T, ⟨hTrest, hTcard⟩, rfl⟩
      have hdisj : Disjoint A T :=
        Disjoint.mono_right hTrest Finset.sdiff_disjoint.symm
      refine ⟨?_, Finset.subset_union_left⟩
      rw [Finset.card_union_of_disjoint hdisj, hTcard]
      omega
  rw [heq, Finset.card_image_of_injOn]
  · rw [Finset.card_powersetCard, hrest_card]
  · intro T₁ hT₁ T₂ hT₂ hu
    dsimp only at hu
    have hd₁ : Disjoint A T₁ :=
      Disjoint.mono_right (Finset.mem_powersetCard.mp hT₁).1 Finset.sdiff_disjoint.symm
    have hd₂ : Disjoint A T₂ :=
      Disjoint.mono_right (Finset.mem_powersetCard.mp hT₂).1 Finset.sdiff_disjoint.symm
    have hs₁ : (A ∪ T₁) \ A = T₁ := Finset.union_sdiff_cancel_left hd₁
    have hs₂ : (A ∪ T₂) \ A = T₂ := Finset.union_sdiff_cancel_left hd₂
    rw [← hs₁, ← hs₂, hu]

private lemma card_biUnion_le_sum {α β : Type*} [DecidableEq β] (s : Finset α) (f : α → Finset β) :
    (s.biUnion f).card ≤ ∑ a ∈ s, (f a).card := by
  refine Finset.induction_on s (by simp) ?_
  intro x T hxT ih
  rw [Finset.biUnion_insert, Finset.sum_insert hxT]
  calc (f x ∪ T.biUnion f).card
      ≤ (f x).card + (T.biUnion f).card := Finset.card_union_le _ _
    _ ≤ (f x).card + ∑ a ∈ T, (f a).card := Nat.add_le_add_left ih _

theorem ramsey_supersaturation {r n : ℕ} (hr : 1 ≤ r)
    (hn : ramseyBound r ≤ n)
    (C : Fin r → Finset (Fin (n.choose 2)))
    (htri_small :
      (∑ c : Fin r, (((triangleHypergraph n).filter (fun e => e ⊆ C c)).card : ℚ)) ≤
        (n.choose 3 : ℚ) / (2 * ((ramseyBound r).choose 3 : ℚ))) :
    let U_uncov := (Finset.univ : Finset (Fin (n.choose 2))) \ Finset.univ.biUnion C
    (n.choose 2 : ℚ) / (2 * ((ramseyBound r).choose 2 : ℚ)) ≤ (U_uncov.card : ℚ) := by
  dsimp only
  let R := ramseyBound r
  have hR3 : 3 ≤ R := ramseyBound_ge_three hr
  set U_uncov := (Finset.univ : Finset (Fin (n.choose 2))) \ Finset.univ.biUnion C
  let allR := (Finset.univ : Finset (Fin n)).powersetCard R
  let badEdgeSets := U_uncov.biUnion (fun i => allR.filter (fun S => ((edgeIndexEquiv n) i).1 ⊆ S))
  let badTriSets := (Finset.univ : Finset (Fin r)).biUnion (fun c =>
    (((Finset.univ : Finset (Fin n)).powersetCard 3).filter
      (fun t => triangleEdgeIndices n t ⊆ C c)).biUnion
      (fun t => allR.filter (fun S => t ⊆ S)))
  -- Define a global color assignment `edgeColor : Fin (n.choose 2) → Fin r` picking a covering color when one exists!
  let c0 : Fin r := ⟨0, by omega⟩
  let edgeColor : Fin (n.choose 2) → Fin r := fun idx =>
    if hex : ∃ c : Fin r, idx ∈ C c then Classical.choose hex else c0
  have hedgeColor_spec : ∀ idx : Fin (n.choose 2), idx ∉ U_uncov → idx ∈ C (edgeColor idx) := by
    intro idx hnotU
    have hex : ∃ c : Fin r, idx ∈ C c := by
      by_contra hnone
      apply hnotU
      rw [Finset.mem_sdiff]
      refine ⟨Finset.mem_univ idx, ?_⟩
      rw [Finset.mem_biUnion]
      rintro ⟨c, _, hc⟩
      exact hnone ⟨c, hc⟩
    simp only [edgeColor, hex, ↓reduceDIte]
    exact Classical.choose_spec hex
  have hcover : allR ⊆ badEdgeSets ∪ badTriSets := by
    intro S hS
    by_cases hunc : ∃ i ∈ U_uncov, ((edgeIndexEquiv n) i).1 ⊆ S
    · obtain ⟨i, hiU, hiS⟩ := hunc
      exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, hiU, Finset.mem_filter.mpr ⟨hS, hiS⟩⟩)
    · apply Finset.mem_union_right
      have hS_card : Fintype.card S = R := by
        simpa using (Finset.mem_powersetCard.mp hS).2
      let emb : Fin R ≃ S := (Fintype.equivFinOfCardEq hS_card).symm
      let pairIdx : (u v : Fin R) → u ≠ v → Fin (n.choose 2) := fun u v huv =>
        have hne : (emb u).1 ≠ (emb v).1 := fun h => huv (emb.injective (Subtype.ext h))
        (edgeIndexEquiv n).symm ⟨{(emb u).1, (emb v).1}, by
          rw [completeEdges, Finset.mem_powersetCard]
          exact ⟨Finset.subset_univ _, Finset.card_pair hne⟩⟩
      have hpairIdx_symm : ∀ (u v : Fin R) (huv : u ≠ v),
          pairIdx u v huv = pairIdx v u huv.symm := by
        intro u v huv
        apply (edgeIndexEquiv n).injective
        ext z
        simp [pairIdx, or_comm]
      have hpairIdx_in_C : ∀ (u v : Fin R) (huv : u ≠ v),
          pairIdx u v huv ∈ C (edgeColor (pairIdx u v huv)) := by
        intro u v huv
        apply hedgeColor_spec
        intro hmemU
        apply hunc ⟨pairIdx u v huv, hmemU, ?_⟩
        have hval : ((edgeIndexEquiv n) (pairIdx u v huv)).1 = {(emb u).1, (emb v).1} := by
          simp [pairIdx]
        rw [hval]
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hzv
        · exact (emb u).2
        · rw [Finset.mem_singleton.mp hzv]; exact (emb v).2
      let col : Sym2 (Fin R) → Fin r :=
        Sym2.lift ⟨fun u v =>
          if huv : u = v then c0
          else edgeColor (pairIdx u v huv), by
            intro u v
            by_cases huv : u = v
            · subst huv; simp
            · have hvu : v ≠ u := Ne.symm huv
              dsimp only
              rw [dif_neg huv, dif_neg hvu, hpairIdx_symm u v huv]⟩
      obtain ⟨u, v, w, huv_adj, hvw_adj, huw_adj, h1, h2⟩ :=
        completeGraph_forcesMonoTriangle r hr col
      have huv : u ≠ v := huv_adj
      have hvw : v ≠ w := hvw_adj
      have huw : u ≠ w := huw_adj
      have hcol_uv : col s(u, v) = edgeColor (pairIdx u v huv) := by simp [col, huv]
      have hcol_vw : col s(v, w) = edgeColor (pairIdx v w hvw) := by simp [col, hvw]
      have hcol_uw : col s(u, w) = edgeColor (pairIdx u w huw) := by simp [col, huw]
      let c_star : Fin r := col s(u, v)
      have hc_uv : edgeColor (pairIdx u v huv) = c_star := hcol_uv.symm
      have hc_vw : edgeColor (pairIdx v w hvw) = c_star := hcol_vw.symm.trans h1.symm
      have hc_uw : edgeColor (pairIdx u w huw) = c_star := hcol_uw.symm.trans (h1.trans h2).symm
      -- Build the 3-element subset `t = {(emb u).1, (emb v).1, (emb w).1} ⊆ S`!
      let eu := (emb u).1
      let ev := (emb v).1
      let ew := (emb w).1
      have heu_ev : eu ≠ ev := fun h => huv (emb.injective (Subtype.ext h))
      have hev_ew : ev ≠ ew := fun h => hvw (emb.injective (Subtype.ext h))
      have heu_ew : eu ≠ ew := fun h => huw (emb.injective (Subtype.ext h))
      let t : Finset (Fin n) := {eu, ev, ew}
      have ht_card : t.card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simpa using hev_ew
        · simp [heu_ev, heu_ew]
      have ht_sub_S : t ⊆ S := by
        intro z hz
        simp only [t, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact (emb u).2
        · exact (emb v).2
        · exact (emb w).2
      have ht_pow3 : t ∈ (Finset.univ : Finset (Fin n)).powersetCard 3 :=
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ t, ht_card⟩
      have ht_in_C : triangleEdgeIndices n t ⊆ C c_star := by
        intro idx hidx
        unfold triangleEdgeIndices at hidx
        rcases Finset.mem_image.mp hidx with ⟨⟨p, hp⟩, _, hidx_eq⟩
        have hp_val : ((edgeIndexEquiv n) idx).1 = p := by
          rw [← hidx_eq]; simp
        rcases Finset.mem_powersetCard.mp hp with ⟨hp_sub, hp_c⟩
        obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hp_c
        have hx_t : x ∈ t := hp_sub (by simp)
        have hy_t : y ∈ t := hp_sub (by simp)
        simp only [t, Finset.mem_insert, Finset.mem_singleton] at hx_t hy_t
        have hp_cases : ({x, y} : Finset (Fin n)) = {eu, ev} ∨
            ({x, y} : Finset (Fin n)) = {ev, ew} ∨ ({x, y} : Finset (Fin n)) = {eu, ew} := by
          rcases hx_t with rfl | rfl | rfl <;> rcases hy_t with rfl | rfl | rfl
          · exact absurd rfl hxy
          · exact Or.inl rfl
          · exact Or.inr (Or.inr rfl)
          · exact Or.inl (Finset.pair_comm ev eu)
          · exact absurd rfl hxy
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Finset.pair_comm ew eu))
          · exact Or.inr (Or.inl (Finset.pair_comm ew ev))
          · exact absurd rfl hxy
        rcases hp_cases with heq | heq | heq
        · have hid_eq : idx = pairIdx u v huv := by
            apply (edgeIndexEquiv n).injective
            apply Subtype.ext
            rw [hp_val, heq]; simp [pairIdx, eu, ev]
          rw [hid_eq, ← hc_uv]; exact hpairIdx_in_C u v huv
        · have hid_eq : idx = pairIdx v w hvw := by
            apply (edgeIndexEquiv n).injective
            apply Subtype.ext
            rw [hp_val, heq]; simp [pairIdx, ev, ew]
          rw [hid_eq, ← hc_vw]; exact hpairIdx_in_C v w hvw
        · have hid_eq : idx = pairIdx u w huw := by
            apply (edgeIndexEquiv n).injective
            apply Subtype.ext
            rw [hp_val, heq]; simp [pairIdx, eu, ew]
          rw [hid_eq, ← hc_uw]; exact hpairIdx_in_C u w huw
      exact Finset.mem_biUnion.mpr ⟨c_star, Finset.mem_univ c_star,
        Finset.mem_biUnion.mpr ⟨t, Finset.mem_filter.mpr ⟨ht_pow3, ht_in_C⟩,
          Finset.mem_filter.mpr ⟨hS, ht_sub_S⟩⟩⟩
  -- Now count sizes of `allR`, `badEdgeSets`, and `badTriSets`!
  have hallR_card : allR.card = n.choose R := by
    simp [allR, Finset.card_powersetCard]
  have hbadE_card : badEdgeSets.card ≤ U_uncov.card * (n - 2).choose (R - 2) := by
    calc badEdgeSets.card
        ≤ ∑ i ∈ U_uncov, (allR.filter (fun S => ((edgeIndexEquiv n) i).1 ⊆ S)).card :=
          card_biUnion_le_sum _ _
      _ = ∑ _i ∈ U_uncov, (n - 2).choose (R - 2) := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          have hc2 : ((edgeIndexEquiv n) i).1.card = 2 :=
            (Finset.mem_powersetCard.mp ((edgeIndexEquiv n) i).2).2
          have h := card_powersetCard_superset (R := R) (A := ((edgeIndexEquiv n) i).1) (by omega)
          simpa [allR, hc2] using h
      _ = U_uncov.card * (n - 2).choose (R - 2) := by simp
  have htri_img_card : ∀ c : Fin r,
      (((Finset.univ : Finset (Fin n)).powersetCard 3).filter
        (fun t => triangleEdgeIndices n t ⊆ C c)).card =
        ((triangleHypergraph n).filter (fun e => e ⊆ C c)).card := by
    intro c
    rw [triangleHypergraph_def]
    rw [Finset.filter_image, Finset.card_image_of_injOn]
    exact (triangleEdgeIndices_injective n).mono (Finset.filter_subset _ _)
  have hbadT_card : badTriSets.card ≤
      (∑ c : Fin r, ((triangleHypergraph n).filter (fun e => e ⊆ C c)).card) *
        (n - 3).choose (R - 3) := by
    calc badTriSets.card
        ≤ ∑ c : Fin r,
            ((((Finset.univ : Finset (Fin n)).powersetCard 3).filter
              (fun t => triangleEdgeIndices n t ⊆ C c)).biUnion
              (fun t => allR.filter (fun S => t ⊆ S))).card :=
          card_biUnion_le_sum _ _
      _ ≤ ∑ c : Fin r,
            ∑ t ∈ ((Finset.univ : Finset (Fin n)).powersetCard 3).filter
              (fun t => triangleEdgeIndices n t ⊆ C c),
              (allR.filter (fun S => t ⊆ S)).card := by
          refine Finset.sum_le_sum (fun c _ => card_biUnion_le_sum _ _)
      _ = ∑ c : Fin r,
            ((triangleHypergraph n).filter (fun e => e ⊆ C c)).card * (n - 3).choose (R - 3) := by
          refine Finset.sum_congr rfl (fun c _ => ?_)
          have hinner : ∀ t ∈ ((Finset.univ : Finset (Fin n)).powersetCard 3).filter
              (fun t => triangleEdgeIndices n t ⊆ C c),
              (allR.filter (fun S => t ⊆ S)).card = (n - 3).choose (R - 3) := by
            intro t ht
            have hc3 : t.card = 3 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp ht).1).2
            have h := card_powersetCard_superset (R := R) (A := t) (by omega)
            simpa [allR, hc3] using h
          rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, htri_img_card c]
      _ = (∑ c : Fin r, ((triangleHypergraph n).filter (fun e => e ⊆ C c)).card) *
            (n - 3).choose (R - 3) := (Finset.sum_mul _ _ _).symm
  have hnat_ineq : n.choose R ≤
      U_uncov.card * (n - 2).choose (R - 2) +
        (∑ c : Fin r, ((triangleHypergraph n).filter (fun e => e ⊆ C c)).card) *
          (n - 3).choose (R - 3) := by
    calc n.choose R = allR.card := hallR_card.symm
      _ ≤ (badEdgeSets ∪ badTriSets).card := Finset.card_le_card hcover
      _ ≤ badEdgeSets.card + badTriSets.card := Finset.card_union_le _ _
      _ ≤ _ := Nat.add_le_add hbadE_card hbadT_card
  -- Convert `hnat_ineq` to `ℚ` using the two absorption identities!
  have habs2 : (R.choose 2 : ℚ) * (n.choose R : ℚ) =
      (n.choose 2 : ℚ) * ((n - 2).choose (R - 2) : ℚ) := by
    exact_mod_cast choose_absorption (by omega) hn
  have habs3 : (R.choose 3 : ℚ) * (n.choose R : ℚ) =
      (n.choose 3 : ℚ) * ((n - 3).choose (R - 3) : ℚ) := by
    exact_mod_cast choose_absorption hR3 hn
  have hnR_pos : (0 : ℚ) < (n.choose R : ℚ) := by exact_mod_cast Nat.choose_pos hn
  have hn2_pos : (0 : ℚ) < (n.choose 2 : ℚ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hn3_pos : (0 : ℚ) < (n.choose 3 : ℚ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hR2_pos : (0 : ℚ) < (R.choose 2 : ℚ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hR3_pos : (0 : ℚ) < (R.choose 3 : ℚ) := by exact_mod_cast Nat.choose_pos hR3
  set T_sum : ℚ := ∑ c : Fin r, (((triangleHypergraph n).filter (fun e => e ⊆ C c)).card : ℚ)
  have hq_ineq : (n.choose R : ℚ) ≤
      (U_uncov.card : ℚ) * ((n - 2).choose (R - 2) : ℚ) +
        T_sum * ((n - 3).choose (R - 3) : ℚ) := by
    have hcast : (n.choose R : ℚ) ≤
        ((U_uncov.card * (n - 2).choose (R - 2) +
          (∑ c : Fin r, ((triangleHypergraph n).filter (fun e => e ⊆ C c)).card) *
            (n - 3).choose (R - 3) : ℕ) : ℚ) := by
      exact_mod_cast hnat_ineq
    simpa [T_sum, Nat.cast_add, Nat.cast_mul, Nat.cast_sum] using hcast
  -- Multiply both sides by `(n.choose 2 : ℚ) * (n.choose 3 : ℚ)`!
  have hmul := mul_le_mul_of_nonneg_left hq_ineq (by positivity : (0 : ℚ) ≤ (n.choose 2 : ℚ) * (n.choose 3 : ℚ))
  have hrw1 : (n.choose 2 : ℚ) * (n.choose 3 : ℚ) * ((U_uncov.card : ℚ) * ((n - 2).choose (R - 2) : ℚ)) =
      (U_uncov.card : ℚ) * (R.choose 2 : ℚ) * (n.choose 3 : ℚ) * (n.choose R : ℚ) := by
    calc (n.choose 2 : ℚ) * (n.choose 3 : ℚ) * ((U_uncov.card : ℚ) * ((n - 2).choose (R - 2) : ℚ))
        = (U_uncov.card : ℚ) * (n.choose 3 : ℚ) * ((n.choose 2 : ℚ) * ((n - 2).choose (R - 2) : ℚ)) := by ring
      _ = (U_uncov.card : ℚ) * (n.choose 3 : ℚ) * ((R.choose 2 : ℚ) * (n.choose R : ℚ)) := by rw [← habs2]
      _ = (U_uncov.card : ℚ) * (R.choose 2 : ℚ) * (n.choose 3 : ℚ) * (n.choose R : ℚ) := by ring
  have hrw2 : (n.choose 2 : ℚ) * (n.choose 3 : ℚ) * (T_sum * ((n - 3).choose (R - 3) : ℚ)) =
      T_sum * (R.choose 3 : ℚ) * (n.choose 2 : ℚ) * (n.choose R : ℚ) := by
    calc (n.choose 2 : ℚ) * (n.choose 3 : ℚ) * (T_sum * ((n - 3).choose (R - 3) : ℚ))
        = T_sum * (n.choose 2 : ℚ) * ((n.choose 3 : ℚ) * ((n - 3).choose (R - 3) : ℚ)) := by ring
      _ = T_sum * (n.choose 2 : ℚ) * ((R.choose 3 : ℚ) * (n.choose R : ℚ)) := by rw [← habs3]
      _ = T_sum * (R.choose 3 : ℚ) * (n.choose 2 : ℚ) * (n.choose R : ℚ) := by ring
  rw [mul_add, hrw1, hrw2] at hmul
  -- Cancel `(n.choose R : ℚ) > 0`!
  have hcancel_nR : (n.choose 2 : ℚ) * (n.choose 3 : ℚ) ≤
      (U_uncov.card : ℚ) * (R.choose 2 : ℚ) * (n.choose 3 : ℚ) +
        T_sum * (R.choose 3 : ℚ) * (n.choose 2 : ℚ) := by
    have hmul' : ((n.choose 2 : ℚ) * (n.choose 3 : ℚ)) * (n.choose R : ℚ) ≤
        ((U_uncov.card : ℚ) * (R.choose 2 : ℚ) * (n.choose 3 : ℚ) +
          T_sum * (R.choose 3 : ℚ) * (n.choose 2 : ℚ)) * (n.choose R : ℚ) := by linarith
    exact le_of_mul_le_mul_right hmul' hnR_pos
  -- From `htri_small : T_sum ≤ n.choose 3 / (2 * R.choose 3)`, we have `T_sum * R.choose 3 ≤ n.choose 3 / 2`!
  have hT_half : T_sum * (R.choose 3 : ℚ) ≤ (n.choose 3 : ℚ) / 2 := by
    have h1 : T_sum ≤ (n.choose 3 : ℚ) / (2 * (R.choose 3 : ℚ)) := htri_small
    rw [le_div_iff₀ (by positivity : (0 : ℚ) < 2 * (R.choose 3 : ℚ))] at h1
    linarith
  have hT_term : T_sum * (R.choose 3 : ℚ) * (n.choose 2 : ℚ) ≤
      (n.choose 2 : ℚ) * (n.choose 3 : ℚ) / 2 := by
    have h := mul_le_mul_of_nonneg_right hT_half (le_of_lt hn2_pos)
    linarith
  have hU_term : (n.choose 2 : ℚ) * (n.choose 3 : ℚ) / 2 ≤
      (U_uncov.card : ℚ) * (R.choose 2 : ℚ) * (n.choose 3 : ℚ) := by linarith
  have hcancel_n3 : (n.choose 2 : ℚ) ≤ (U_uncov.card : ℚ) * (2 * (R.choose 2 : ℚ)) := by
    have hmul2 : ((n.choose 2 : ℚ)) * (n.choose 3 : ℚ) ≤
        ((U_uncov.card : ℚ) * (2 * (R.choose 2 : ℚ))) * (n.choose 3 : ℚ) := by linarith
    exact le_of_mul_le_mul_right hmul2 hn3_pos
  rwa [div_le_iff₀ (by positivity : (0 : ℚ) < 2 * (R.choose 2 : ℚ))]

end CompleteHypergraph

/-! ## 4. Locally Sparse Triangle-Ramsey Existence via Finite Grid Alteration -/

section AlterationConstruction

open Erdos638.GridCounting

/-- Convert a set of edge indices `E ⊆ Fin (n.choose 2)` into a `SimpleGraph (Fin n)`. -/
noncomputable def graphOfEdgeIndices (n : ℕ) (E : Finset (Fin (n.choose 2))) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ ∃ i ∈ E, ((edgeIndexEquiv n) i).1 = {u, v}
  symm := by
    constructor
    intro u v h
    rcases h with ⟨huv, i, hi, heq⟩
    exact ⟨huv.symm, i, hi, heq.trans (Finset.pair_comm u v)⟩
  loopless := by
    constructor
    intro u h
    exact h.1 rfl

lemma graphOfEdgeIndices_adj_iff {n : ℕ} {E : Finset (Fin (n.choose 2))} {u v : Fin n}
    (huv : u ≠ v) :
    (graphOfEdgeIndices n E).Adj u v ↔
      (edgeIndexEquiv n).symm ⟨{u, v}, by
        rw [completeEdges, Finset.mem_powersetCard]
        exact ⟨Finset.subset_univ _, Finset.card_pair huv⟩⟩ ∈ E := by
  have hpair_comp : ({u, v} : Finset (Fin n)) ∈ completeEdges n := by
    rw [completeEdges, Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, Finset.card_pair huv⟩
  unfold graphOfEdgeIndices
  dsimp only
  constructor
  · rintro ⟨_, i, hiE, heq⟩
    have hid : (edgeIndexEquiv n).symm ⟨{u, v}, hpair_comp⟩ = i := by
      apply (edgeIndexEquiv n).injective
      apply Subtype.ext
      simpa using heq.symm
    rwa [hid]
  · intro hmem
    exact ⟨huv, (edgeIndexEquiv n).symm ⟨{u, v}, hpair_comp⟩, hmem, by simp⟩

/-- Set of edge indices inside a vertex subset `S : Finset (Fin n)`. -/
noncomputable def indicesInside (n : ℕ) (S : Finset (Fin n)) : Finset (Fin (n.choose 2)) :=
  Finset.univ.filter (fun i => ((edgeIndexEquiv n) i).1 ⊆ S)

lemma card_indicesInside {n : ℕ} (S : Finset (Fin n)) :
    (indicesInside n S).card = S.card.choose 2 := by
  have heq : (indicesInside n S).image (fun i => ((edgeIndexEquiv n) i).1) = S.powersetCard 2 := by
    ext p
    simp only [indicesInside, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_powersetCard]
    constructor
    · rintro ⟨i, hpS, rfl⟩
      exact ⟨hpS, (Finset.mem_powersetCard.mp ((edgeIndexEquiv n) i).2).2⟩
    · rintro ⟨hpS, hpc⟩
      have hp_comp : p ∈ completeEdges n := by
        rw [completeEdges, Finset.mem_powersetCard]
        exact ⟨Finset.subset_univ _, hpc⟩
      exact ⟨(edgeIndexEquiv n).symm ⟨p, hp_comp⟩, by simpa using hpS, by simp⟩
  rw [← Finset.card_powersetCard 2 S, ← heq, Finset.card_image_of_injective]
  intro i j hij
  exact (edgeIndexEquiv n).injective (Subtype.ext hij)

private noncomputable def twoSetToSym2 {n : ℕ} (p : Finset (Fin n)) (hp : p.card = 2) : Sym2 (Fin n) :=
  s(Classical.choose (Finset.card_eq_two.mp hp),
    Classical.choose (Classical.choose_spec (Finset.card_eq_two.mp hp)))

private lemma twoSetToSym2_eq_pair {n : ℕ} {p : Finset (Fin n)} (hp : p.card = 2) :
    ∃ a b : Fin n, a ≠ b ∧ p = {a, b} ∧ twoSetToSym2 p hp = s(a, b) := by
  let a := Classical.choose (Finset.card_eq_two.mp hp)
  let h2 := Classical.choose_spec (Finset.card_eq_two.mp hp)
  let b := Classical.choose h2
  let h3 := Classical.choose_spec h2
  exact ⟨a, b, h3.1, h3.2, rfl⟩

lemma edgesInside_graphOfEdgeIndices (n : ℕ) (E : Finset (Fin (n.choose 2))) (S : Finset (Fin n)) :
    edgesInside (graphOfEdgeIndices n E) S = (E ∩ indicesInside n S).card := by
  let toSym2 : Fin (n.choose 2) → Sym2 (Fin n) := fun i =>
    twoSetToSym2 ((edgeIndexEquiv n) i).1
      (Finset.mem_powersetCard.mp ((edgeIndexEquiv n) i).2).2
  have htoSym2_spec : ∀ i : Fin (n.choose 2),
      ∃ a b : Fin n, a ≠ b ∧ ((edgeIndexEquiv n) i).1 = {a, b} ∧ toSym2 i = s(a, b) :=
    fun i => twoSetToSym2_eq_pair _
  have htoSym2_mem : ∀ i : Fin (n.choose 2), ∀ x : Fin n,
      x ∈ toSym2 i ↔ x ∈ ((edgeIndexEquiv n) i).1 := by
    intro i x
    obtain ⟨a, b, _, hp_eq, hs_eq⟩ := htoSym2_spec i
    rw [hs_eq, hp_eq]
    simp
  have htoSym2_inj : Function.Injective toSym2 := by
    intro i j hij
    apply (edgeIndexEquiv n).injective
    apply Subtype.ext
    ext x
    rw [← htoSym2_mem i x, ← htoSym2_mem j x, hij]
  let target := (graphOfEdgeIndices n E).edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ S)
  have htarget_eq : edgesInside (graphOfEdgeIndices n E) S = target.card := by
    unfold edgesInside
    congr 1
    ext e
    simp [target]
  rw [htarget_eq]
  have himg_eq : (E ∩ indicesInside n S).image toSym2 = target := by
    ext e
    simp only [target, Finset.mem_image, Finset.mem_inter, indicesInside, Finset.mem_filter,
      Finset.mem_univ, true_and, SimpleGraph.mem_edgeFinset]
    constructor
    · rintro ⟨i, ⟨hiE, hiS⟩, rfl⟩
      obtain ⟨a, b, hab, hp_eq, hs_eq⟩ := htoSym2_spec i
      rw [hs_eq]
      refine ⟨⟨hab, i, hiE, hp_eq⟩, ?_⟩
      intro x hx
      rw [← hs_eq] at hx
      exact hiS ((htoSym2_mem i x).mp hx)
    · induction e using Sym2.ind with
      | _ u v =>
        rintro ⟨⟨_huv, i, hiE, hp_uv⟩, hmemS⟩
        obtain ⟨a, b, hab, hp_ab, hs_ab⟩ := htoSym2_spec i
        refine ⟨i, ⟨hiE, ?_⟩, ?_⟩
        · intro x hx
          rw [hp_uv] at hx
          rcases Finset.mem_insert.mp hx with hxu | hxv
          · rw [hxu]; exact hmemS u (Sym2.mem_mk_left u v)
          · rw [Finset.mem_singleton.mp hxv]
            exact hmemS v (Sym2.mem_mk_right u v)
        · rw [hs_ab, Sym2.eq_iff]
          have hset_eq : ({a, b} : Finset (Fin n)) = {u, v} := hp_ab.symm.trans hp_uv
          have ha_mem : a ∈ ({u, v} : Finset (Fin n)) := hset_eq ▸ by simp
          have hb_mem : b ∈ ({u, v} : Finset (Fin n)) := hset_eq ▸ by simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha_mem hb_mem
          rcases ha_mem with hau | hav <;> rcases hb_mem with hbu | hbv
          · exfalso; exact hab (hau.trans hbu.symm)
          · exact Or.inl ⟨hau, hbv⟩
          · exact Or.inr ⟨hav, hbu⟩
          · exfalso; exact hab (hav.trans hbv.symm)
  rw [← himg_eq, Finset.card_image_of_injective _ htoSym2_inj]

/-- All dense `(2|S| - 2)`-edge subsets `D ⊆ Fin (n.choose 2)` coming from vertex sets `S`
with `4 ≤ S.card ≤ B`! -/
noncomputable def denseObstructions (n B : ℕ) : Finset (Finset (Fin (n.choose 2))) :=
  ((Finset.univ : Finset (Fin n)).powerset.filter (fun S => 4 ≤ S.card ∧ S.card ≤ B)).biUnion
    (fun S => (indicesInside n S).powersetCard (2 * S.card - 2))

/-- Altered edge set: delete ALL edges belonging to ANY `D ∈ denseObstructions n B` that is
completely present in `raw` (`D ⊆ raw`)! -/
noncomputable def purgeDenseObstructions (n B : ℕ) (raw : Finset (Fin (n.choose 2))) :
    Finset (Fin (n.choose 2)) :=
  raw \ ((denseObstructions n B).filter (fun D => D ⊆ raw)).biUnion id

/-- **Deterministic Sparsity Guarantee**:
For ANY `raw`, `G = graphOfEdgeIndices n (purgeDenseObstructions n B raw)` has
`edgesInside G S ≤ 2 * S.card - 3` for EVERY `S` with `4 ≤ S.card ≤ B`! -/
lemma purgeDenseObstructions_sparse (n B : ℕ) (raw : Finset (Fin (n.choose 2)))
    (S : Finset (Fin n)) (hS4 : 4 ≤ S.card) (hSB : S.card ≤ B) :
    edgesInside (graphOfEdgeIndices n (purgeDenseObstructions n B raw)) S ≤ 2 * S.card - 3 := by
  rw [edgesInside_graphOfEdgeIndices]
  set E := purgeDenseObstructions n B raw
  by_contra! hge
  have hle_needed : 2 * S.card - 2 ≤ (E ∩ indicesInside n S).card := by omega
  obtain ⟨D, hD_sub, hD_card⟩ := Finset.exists_subset_card_eq hle_needed
  have hD_E : D ⊆ E := hD_sub.trans Finset.inter_subset_left
  have hD_indS : D ⊆ indicesInside n S := hD_sub.trans Finset.inter_subset_right
  have hD_raw : D ⊆ raw := hD_E.trans Finset.sdiff_subset
  have hD_obs : D ∈ denseObstructions n B := by
    unfold denseObstructions
    refine Finset.mem_biUnion.mpr ⟨S, ?_, Finset.mem_powersetCard.mpr ⟨hD_indS, hD_card⟩⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ S), hS4, hSB⟩
  -- Since `4 ≤ S.card`, `2 * S.card - 2 ≥ 6 ≥ 1`, so `D` has an element `x₀ ∈ D`!
  have hD_pos : 0 < D.card := by omega
  obtain ⟨x₀, hx₀D⟩ := Finset.card_pos.mp hD_pos
  have hx₀E : x₀ ∈ E := hD_E hx₀D
  have hx₀_del : x₀ ∈ ((denseObstructions n B).filter (fun D' => D' ⊆ raw)).biUnion id :=
    Finset.mem_biUnion.mpr ⟨D, Finset.mem_filter.mpr ⟨hD_obs, hD_raw⟩, hx₀D⟩
  exact (Finset.mem_sdiff.mp hx₀E).2 hx₀_del

/-- Upper bound on total number of `D ∈ denseObstructions n B`:
for each `S` (`4 ≤ S.card ≤ B`), `indicesInside n S` has size `S.card.choose 2 ≤ B ^ 2`,
so `(indicesInside n S).powersetCard (2 * S.card - 2)` has size `≤ 2 ^ (B ^ 2)`.
Even simpler: we bound `∑ D ∈ denseObstructions n B, q ^ D.card`! -/
lemma sum_denseObstructions_prob {m B A : ℕ} (hm : 1 ≤ m) (_hB : 4 ≤ B) :
    let n := m ^ 2 + 2
    let q : ℚ := (A : ℚ) / (m : ℚ)
    (∑ D ∈ denseObstructions n B, q ^ D.card) ≤
      ((B + 1 : ℕ) : ℚ) * (2 : ℚ) ^ (B * B) * ((3 : ℚ) * ((A + 1 : ℕ) : ℚ) ^ 2) ^ B * (m : ℚ) ^ 2 := by
  let n := m ^ 2 + 2
  let q : ℚ := (A : ℚ) / (m : ℚ)
  have hm_pos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (by omega : 0 < m)
  have hm_ne : (m : ℚ) ≠ 0 := ne_of_gt hm_pos
  have hn_le_3m2 : (n : ℚ) ≤ 3 * (m : ℚ) ^ 2 := by
    have hm1 : (1 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
    have hm2 : (1 : ℚ) ≤ (m : ℚ) ^ 2 := by nlinarith
    have hcast : (n : ℚ) = (m : ℚ) ^ 2 + 2 := by dsimp [n]; push_cast; ring
    linarith
  unfold denseObstructions
  -- Use `Finset.sum_biUnion_le` over `S` (`4 ≤ S.card ≤ B`)!
  have hbi_le : ∀ (T : Finset (Finset (Fin n))) (g : Finset (Fin n) → Finset (Finset (Fin (n.choose 2)))),
      (∑ D ∈ T.biUnion g, q ^ D.card) ≤ ∑ S ∈ T, ∑ D ∈ g S, q ^ D.card := by
    intro T g
    refine Finset.induction_on T (by simp) ?_
    intro S₀ R hS₀R ih
    rw [Finset.biUnion_insert, Finset.sum_insert hS₀R]
    have hunion : (∑ D ∈ g S₀ ∪ R.biUnion g, q ^ D.card) ≤
        (∑ D ∈ g S₀, q ^ D.card) + ∑ D ∈ R.biUnion g, q ^ D.card := by
      have h := Finset.sum_union_inter (s₁ := g S₀) (s₂ := R.biUnion g) (f := fun D => q ^ D.card)
      have hinter : 0 ≤ ∑ D ∈ g S₀ ∩ R.biUnion g, q ^ D.card :=
        Finset.sum_nonneg (fun D _ => by positivity)
      linarith
    linarith
  calc (∑ D ∈ ((Finset.univ : Finset (Fin n)).powerset.filter (fun S => 4 ≤ S.card ∧ S.card ≤ B)).biUnion
          (fun S => (indicesInside n S).powersetCard (2 * S.card - 2)), q ^ D.card)
      ≤ ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset.filter (fun S => 4 ≤ S.card ∧ S.card ≤ B),
          ∑ D ∈ (indicesInside n S).powersetCard (2 * S.card - 2), q ^ D.card := hbi_le _ _
    _ ≤ ∑ k ∈ Finset.Icc 4 B,
          (n.choose k : ℚ) * ((2 : ℚ) ^ (B * B) * q ^ (2 * k - 2)) := by
        -- Group by `k = S.card ∈ Finset.Icc 4 B`!
        rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.Icc 4 B) (g := Finset.card)
          (fun S hS => Finset.mem_Icc.mpr (Finset.mem_filter.mp hS).2)]
        apply Finset.sum_le_sum
        intro k hk
        rcases Finset.mem_Icc.mp hk with ⟨hk4, hkB⟩
        have hfib_eq : (((Finset.univ : Finset (Fin n)).powerset.filter
            (fun S => 4 ≤ S.card ∧ S.card ≤ B)).filter (fun S => S.card = k)) =
            (Finset.univ : Finset (Fin n)).powersetCard k := by
          ext S
          simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
            Finset.mem_powersetCard]
          exact ⟨fun h => h.2, fun h => ⟨⟨by omega, by omega⟩, h⟩⟩
        rw [hfib_eq]
        have hinner : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
            (∑ D ∈ (indicesInside n S).powersetCard (2 * S.card - 2), q ^ D.card) ≤
              (2 : ℚ) ^ (B * B) * q ^ (2 * k - 2) := by
          intro S hS
          have hSk : S.card = k := (Finset.mem_powersetCard.mp hS).2
          have hconst : ∀ D ∈ (indicesInside n S).powersetCard (2 * S.card - 2),
              q ^ D.card = q ^ (2 * k - 2) := by
            intro D hD
            rw [(Finset.mem_powersetCard.mp hD).2, hSk]
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          -- `((indicesInside n S).powersetCard (2 * S.card - 2)).card ≤ (indicesInside n S).powerset.card = 2 ^ (k.choose 2) ≤ 2 ^ (B * B)`!
          have hsub_pow : (indicesInside n S).powersetCard (2 * S.card - 2) ⊆
              (indicesInside n S).powerset :=
            fun D hD => Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hD).1
          have hle_2B : ((indicesInside n S).powersetCard (2 * S.card - 2)).card ≤ 2 ^ (B * B) := by
            have hk_ch : k.choose 2 ≤ B * B := by
              have h := two_mul_choose_two k
              have hkB2 : k * (k - 1) ≤ B * B :=
                Nat.mul_le_mul hkB ((Nat.sub_le k 1).trans hkB)
              omega
            calc ((indicesInside n S).powersetCard (2 * S.card - 2)).card
                ≤ (indicesInside n S).powerset.card := Finset.card_le_card hsub_pow
              _ = 2 ^ (indicesInside n S).card := Finset.card_powerset _
              _ = 2 ^ (k.choose 2) := by rw [card_indicesInside, hSk]
              _ ≤ 2 ^ (B * B) := Nat.pow_le_pow_right (by norm_num) hk_ch
          exact_mod_cast hle_2B
        calc (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
              ∑ D ∈ (indicesInside n S).powersetCard (2 * S.card - 2), q ^ D.card)
            ≤ ∑ _S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
                ((2 : ℚ) ^ (B * B) * q ^ (2 * k - 2)) := Finset.sum_le_sum hinner
          _ = (n.choose k : ℚ) * ((2 : ℚ) ^ (B * B) * q ^ (2 * k - 2)) := by
              rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
                  nsmul_eq_mul]
    _ ≤ ∑ _k ∈ Finset.Icc 4 B,
          ((2 : ℚ) ^ (B * B) * ((3 : ℚ) * ((A + 1 : ℕ) : ℚ) ^ 2) ^ B * (m : ℚ) ^ 2) := by
        apply Finset.sum_le_sum
        intro k hk
        rcases Finset.mem_Icc.mp hk with ⟨hk4, hkB⟩
        -- Note `n.choose k ≤ n ^ k ≤ (3 * m ^ 2) ^ k = 3 ^ k * m ^ (2 * k)`!
        -- And `q ^ (2 * k - 2) = A ^ (2 * k - 2) / m ^ (2 * k - 2) ≤ (A + 1) ^ (2 * k) / m ^ (2 * k - 2)`!
        -- Multiplying cancels `m ^ (2 * k - 2)` leaving `m ^ 2`!!
        have hch_le_pow : n.choose k ≤ n ^ k := by
          -- `(n + 1) ^ k = ∑ j ∈ range (k + 1), n ^ j * 1 ^ (k - j) * k.choose j`? No:
          -- Map `powersetCard k (Fin n)` injectively? No: `k`-subsets of `Fin n`:
          -- By induction on `n`: `(n + 1).choose k = n.choose k + n.choose (k - 1)`?
          -- Even simpler: by induction on `k` using `k * n.choose k ≤ n * n.choose (k - 1)` (from `(k) * C(n, k) = n * C(n - 1, k - 1) ≤ n * C(n, k - 1)`)!!
          have haux : ∀ j : ℕ, n.choose j ≤ n ^ j := by
            intro j
            induction j with
            | zero => simp
            | succ j ih =>
              have hstep : ∀ x : ℕ, x.choose (j + 1) ≤ x * x.choose j := by
                intro x
                induction x with
                | zero => simp
                | succ x ihx =>
                  rw [Nat.choose_succ_succ]
                  have hmono : x.choose j ≤ (x + 1).choose j :=
                    Nat.choose_le_succ x j
                  calc x.choose j + x.choose (j + 1)
                      ≤ x.choose j + x * x.choose j := Nat.add_le_add_left ihx _
                    _ = (x + 1) * x.choose j := by ring
                    _ ≤ (x + 1) * (x + 1).choose j := Nat.mul_le_mul_left _ hmono
              calc n.choose (j + 1)
                  ≤ n * n.choose j := hstep n
                _ ≤ n * n ^ j := Nat.mul_le_mul_left n ih
                _ = n ^ (j + 1) := by ring
          exact haux k
        have hch_q : (n.choose k : ℚ) ≤ (3 : ℚ) ^ k * (m : ℚ) ^ (2 * k) := by
          have h1 : (n.choose k : ℚ) ≤ (n : ℚ) ^ k := by exact_mod_cast hch_le_pow
          have h2 : (n : ℚ) ^ k ≤ (3 * (m : ℚ) ^ 2) ^ k :=
            pow_le_pow_left₀ (by positivity) hn_le_3m2 k
          have h3 : (3 * (m : ℚ) ^ 2) ^ k = (3 : ℚ) ^ k * (m : ℚ) ^ (2 * k) := by
            rw [mul_pow, ← pow_mul]
          linarith
        have hq_pow : q ^ (2 * k - 2) ≤ (((A + 1 : ℕ) : ℚ) ^ 2) ^ k / (m : ℚ) ^ (2 * k - 2) := by
          dsimp [q]
          rw [div_pow]
          apply div_le_div_of_nonneg_right _ (by positivity)
          have hA_le : (A : ℚ) ≤ ((A + 1 : ℕ) : ℚ) := by push_cast; linarith
          have hle_exp : 2 * k - 2 ≤ 2 * k := Nat.sub_le _ _
          calc (A : ℚ) ^ (2 * k - 2)
              ≤ ((A + 1 : ℕ) : ℚ) ^ (2 * k - 2) := pow_le_pow_left₀ (by positivity) hA_le _
            _ ≤ ((A + 1 : ℕ) : ℚ) ^ (2 * k) :=
                pow_le_pow_right₀ (by push_cast; linarith) hle_exp
            _ = (((A + 1 : ℕ) : ℚ) ^ 2) ^ k := by rw [← pow_mul]
        have hm_split : (m : ℚ) ^ (2 * k) = (m : ℚ) ^ 2 * (m : ℚ) ^ (2 * k - 2) := by
          rw [← pow_add]
          congr 1; omega
        have hprod_k : (n.choose k : ℚ) * q ^ (2 * k - 2) ≤
            ((3 : ℚ) * ((A + 1 : ℕ) : ℚ) ^ 2) ^ B * (m : ℚ) ^ 2 := by
          calc (n.choose k : ℚ) * q ^ (2 * k - 2)
              ≤ ((3 : ℚ) ^ k * (m : ℚ) ^ (2 * k)) *
                  ((((A + 1 : ℕ) : ℚ) ^ 2) ^ k / (m : ℚ) ^ (2 * k - 2)) :=
                mul_le_mul hch_q hq_pow (by positivity) (by positivity)
            _ = ((3 : ℚ) * ((A + 1 : ℕ) : ℚ) ^ 2) ^ k * (m : ℚ) ^ 2 := by
                rw [hm_split, mul_pow]
                have hm_p_ne : (m : ℚ) ^ (2 * k - 2) ≠ 0 := pow_ne_zero _ hm_ne
                field_simp [hm_p_ne]
            _ ≤ ((3 : ℚ) * ((A + 1 : ℕ) : ℚ) ^ 2) ^ B * (m : ℚ) ^ 2 := by
                apply mul_le_mul_of_nonneg_right _ (by positivity)
                apply pow_le_pow_right₀ _ hkB
                have hA1 : (1 : ℚ) ≤ ((A + 1 : ℕ) : ℚ) := by push_cast; linarith
                nlinarith
        calc (n.choose k : ℚ) * ((2 : ℚ) ^ (B * B) * q ^ (2 * k - 2))
            = (2 : ℚ) ^ (B * B) * ((n.choose k : ℚ) * q ^ (2 * k - 2)) := by ring
          _ ≤ (2 : ℚ) ^ (B * B) * (((3 : ℚ) * ((A + 1 : ℕ) : ℚ) ^ 2) ^ B * (m : ℚ) ^ 2) :=
              mul_le_mul_of_nonneg_left hprod_k (by positivity)
          _ = (2 : ℚ) ^ (B * B) * ((3 : ℚ) * ((A + 1 : ℕ) : ℚ) ^ 2) ^ B * (m : ℚ) ^ 2 := by ring
    _ = ((Finset.Icc 4 B).card : ℚ) *
          ((2 : ℚ) ^ (B * B) * ((3 : ℚ) * ((A + 1 : ℕ) : ℚ) ^ 2) ^ B * (m : ℚ) ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((B + 1 : ℕ) : ℚ) * (2 : ℚ) ^ (B * B) * ((3 : ℚ) * ((A + 1 : ℕ) : ℚ) ^ 2) ^ B * (m : ℚ) ^ 2 := by
        have hcard_le : (Finset.Icc 4 B).card ≤ B + 1 := by
          have hsub : Finset.Icc 4 B ⊆ Finset.range (B + 1) := by
            intro x hx; exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hx).2)
          calc (Finset.Icc 4 B).card ≤ (Finset.range (B + 1)).card := Finset.card_le_card hsub
            _ = B + 1 := Finset.card_range _
        have hcast : ((Finset.Icc 4 B).card : ℚ) ≤ ((B + 1 : ℕ) : ℚ) := by exact_mod_cast hcard_le
        have hpos_fac : 0 ≤ (2 : ℚ) ^ (B * B) * ((3 : ℚ) * ((A + 1 : ℕ) : ℚ) ^ 2) ^ B * (m : ℚ) ^ 2 := by
          positivity
        nlinarith

end AlterationConstruction

end Erdos638

-- ============================================================================
-- Section from AlterationBound.lean
-- ============================================================================

/-!
# Finite Grid Probabilistic Union Bound & Core Avoidance Theorem

Combining `Erdos638.Container`, `Erdos638.GridCounting`, and `Erdos638.SparseRamsey`, we prove:

1. **`exists_locally_sparse_triangle_ramsey`**:
   For every `r ≥ 1` and `B ≥ 4`, there exists a finite simple graph `W : FiniteGraph` such that:
   - `ForcesMonoTriangle W.graph (Fin r)` (`W → (K₃)²_r`), and
   - `∀ S : Finset (Fin W.verts), 4 ≤ S.card → S.card ≤ B → edgesInside W.graph S ≤ 2 * S.card - 3`.

2. **`exists_ramsey_avoiding_family`**:
   For every `r ≥ 1` and every finite family `ℱ : Finset FiniteGraph` of finite 2-Ramsey graphs
   (`∀ M ∈ ℱ, ForcesMonoTriangle M.graph (Fin 2)`), there exists `W : FiniteGraph` with
   `ForcesMonoTriangle W.graph (Fin r)` such that `∀ M ∈ ℱ, ¬EmbedsInto M W`!
-/

namespace Erdos638

open scoped Classical BigOperators
open Erdos638.Container Erdos638.GridCounting

/-! ## Helper Lemmas Connecting Container Expansion & Markov Obstruction Bound -/

/-- Adding a set `F` of size `|F| ≤ L` to a container `C₀ ⊆ Fin (n.choose 2)` creates at most
`L * n` additional triangles in `triangleHypergraph n`!
Why? Every new triangle `e ∈ triangleHypergraph n` with `e ⊆ C₀ ∪ F` and `¬(e ⊆ C₀)` must
contain some element `i ∈ F` (`¬Disjoint e F`); and by the `|X| = 1` bound in `SparseRamsey`,
each `i ∈ F` lies in at most `n` triangles of `K_n` (in fact `n - 2`)! -/
lemma triangleHypergraph_union_add_le {m : ℕ} (hm : 1 ≤ m)
    (C₀ F : Finset (Fin ((m ^ 2 + 2).choose 2))) :
    let n := m ^ 2 + 2
    (((triangleHypergraph n).filter (fun e => e ⊆ C₀ ∪ F)).card : ℚ) ≤
      (((triangleHypergraph n).filter (fun e => e ⊆ C₀)).card : ℚ) +
        (F.card : ℚ) * (m : ℚ) ^ 2 := by
  let n := m ^ 2 + 2
  have hsub : (triangleHypergraph n).filter (fun e => e ⊆ C₀ ∪ F) ⊆
      (triangleHypergraph n).filter (fun e => e ⊆ C₀) ∪
        F.biUnion (fun i => (triangleHypergraph n).filter (fun e => {i} ⊆ e)) := by
    intro e he
    rcases Finset.mem_filter.mp he with ⟨heH, heCF⟩
    by_cases heC₀ : e ⊆ C₀
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨heH, heC₀⟩)
    · apply Finset.mem_union_right
      -- Since `e ⊆ C₀ ∪ F` and `¬(e ⊆ C₀)`, some `i ∈ e` belongs to `F`!
      have hex : ∃ i ∈ e, i ∈ F := by
        by_contra! hall
        apply heC₀
        intro x hxe
        rcases Finset.mem_union.mp (heCF hxe) with hxC | hxF
        · exact hxC
        · exfalso; exact hall x hxe hxF
      obtain ⟨i, hie, hiF⟩ := hex
      exact Finset.mem_biUnion.mpr ⟨i, hiF,
        Finset.mem_filter.mpr ⟨heH, Finset.singleton_subset_iff.mpr hie⟩⟩
  -- For each `i`, `(triangleHypergraph n).filter ({i} ⊆ ·)` has card `≤ m ^ 2` by `triangleHypergraph_isSpread`!
  have hdeg_m2 : ∀ i : Fin (n.choose 2),
      (((triangleHypergraph n).filter (fun e => {i} ⊆ e)).card : ℚ) ≤ (m : ℚ) ^ 2 := by
    intro i
    have hsp := triangleHypergraph_isSpread m hm {i} (by simp)
    let H_all := uniformInducedHypergraph (triangleHypergraph n) (Finset.univ : Finset (Fin (n.choose 2)))
    have hcodeg : H_all.codegWeight H_all.edges {i} =
        (((triangleHypergraph n).filter (fun e => {i} ⊆ e)).card : ℚ) := by
      unfold WeightedHypergraph.codegWeight
      have hfilt : H_all.edges = triangleHypergraph n :=
        Finset.filter_true_of_mem (fun e _ => Finset.subset_univ e)
      have hwt : H_all.wt = fun _ => (1 : ℚ) := rfl
      rw [hfilt, hwt, Finset.sum_const, nsmul_eq_mul, mul_one]
    have htot : H_all.totalWeight = (n.choose 3 : ℚ) := by
      rw [uniformInducedHypergraph_totalWeight]
      have hfilt : (triangleHypergraph n).filter (fun e => e ⊆ Finset.univ) = triangleHypergraph n :=
        Finset.filter_true_of_mem (fun e _ => Finset.subset_univ e)
      rw [hfilt, card_triangleHypergraph]
    have habs : (n.choose 3 : ℚ) * 3 * (1 / (m : ℚ)) ^ (({i} : Finset _).card - 1) / (n.choose 2 : ℚ) =
        (m : ℚ) ^ 2 := by
      simp only [Finset.card_singleton, Nat.sub_self, pow_zero, mul_one]
      have hid : 3 * n.choose 3 = m ^ 2 * n.choose 2 := by
        have h := three_mul_choose_three n
        have hs : n - 2 = m ^ 2 := by dsimp [n]; omega
        rwa [hs] at h
      have hN_pos : 0 < n.choose 2 := Nat.choose_pos (by dsimp [n]; nlinarith)
      have hN_q : (n.choose 2 : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hN_pos
      rw [mul_comm (n.choose 3 : ℚ) 3, div_eq_iff hN_q]
      exact_mod_cast hid
    change H_all.codegWeight H_all.edges {i} ≤
      H_all.totalWeight * 3 * (1 / (m : ℚ)) ^ (({i} : Finset _).card - 1) / (n.choose 2 : ℚ) at hsp
    rw [hcodeg, htot, habs] at hsp
    exact hsp
  have hbi_card : (F.biUnion (fun i => (triangleHypergraph n).filter (fun e => {i} ⊆ e))).card ≤
      ∑ i ∈ F, ((triangleHypergraph n).filter (fun e => {i} ⊆ e)).card := by
    refine Finset.induction_on F (by simp) ?_
    intro x T hxT ih
    rw [Finset.biUnion_insert, Finset.sum_insert hxT]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left ih _)
  have hnat : ((triangleHypergraph n).filter (fun e => e ⊆ C₀ ∪ F)).card ≤
      ((triangleHypergraph n).filter (fun e => e ⊆ C₀)).card +
        ∑ i ∈ F, ((triangleHypergraph n).filter (fun e => {i} ⊆ e)).card := by
    calc _ ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_union_le _ _
      _ ≤ _ := Nat.add_le_add_left hbi_card _
  have hq : (((triangleHypergraph n).filter (fun e => e ⊆ C₀ ∪ F)).card : ℚ) ≤
      (((triangleHypergraph n).filter (fun e => e ⊆ C₀)).card : ℚ) +
        ∑ i ∈ F, (((triangleHypergraph n).filter (fun e => {i} ⊆ e)).card : ℚ) := by
    exact_mod_cast hnat
  have hsum_F : (∑ i ∈ F, (((triangleHypergraph n).filter (fun e => {i} ⊆ e)).card : ℚ)) ≤
      (F.card : ℚ) * (m : ℚ) ^ 2 := by
    calc _ ≤ ∑ _i ∈ F, (m : ℚ) ^ 2 := Finset.sum_le_sum (fun i _ => hdeg_m2 i)
      _ = (F.card : ℚ) * (m : ℚ) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
  linarith

/-- Markov's inequality on `Ω = Fin N₀ → Fin m` for `denseObstructions n B`:
At most `(1 / 2) * m ^ N₀` configurations `ω` have more than `2 * C_obs * m ^ 2` dense obstructions
`D ⊆ rawEdges A ω`, and when `ω` has `≤ 2 * C_obs * m ^ 2` such obstructions,
`(rawEdges A ω \ purgeDenseObstructions n B (rawEdges A ω)).card ≤ 2 * B * (2 * C_obs * m ^ 2)`! -/
lemma card_many_obstructions_lt_half {m B A : ℕ} (hm : 1 ≤ m) (hB : 4 ≤ B) (hAm : A ≤ m) :
    let n := m ^ 2 + 2
    let N₀ := n.choose 2
    let C_obs : ℕ := ⌈((B + 1 : ℕ) : ℚ) * (2 : ℚ) ^ (B * B) *
      ((3 : ℚ) * ((A + 1 : ℕ) : ℚ) ^ 2) ^ B⌉₊ + 1
    let badObs : Finset (Fin N₀ → Fin m) :=
      Finset.univ.filter (fun ω =>
        2 * C_obs * m ^ 2 < ((denseObstructions n B).filter (fun D => D ⊆ rawEdges A ω)).card)
    (badObs.card : ℚ) < (1 / 2 : ℚ) * (m : ℚ) ^ N₀ ∧
    ∀ ω : Fin N₀ → Fin m, ω ∉ badObs →
      (rawEdges A ω \ purgeDenseObstructions n B (rawEdges A ω)).card ≤
        4 * B * C_obs * m ^ 2 := by
  let n := m ^ 2 + 2
  let N₀ := n.choose 2
  let C_obs : ℕ := ⌈((B + 1 : ℕ) : ℚ) * (2 : ℚ) ^ (B * B) *
    ((3 : ℚ) * ((A + 1 : ℕ) : ℚ) ^ 2) ^ B⌉₊ + 1
  let badObs : Finset (Fin N₀ → Fin m) :=
    Finset.univ.filter (fun ω =>
      2 * C_obs * m ^ 2 < ((denseObstructions n B).filter (fun D => D ⊆ rawEdges A ω)).card)
  refine ⟨?_, ?_⟩
  · -- Double-count pairs `(ω, D)` with `D ∈ denseObstructions n B` and `D ⊆ rawEdges A ω`!
    have hsum_ω : (∑ ω : Fin N₀ → Fin m,
        (((denseObstructions n B).filter (fun D => D ⊆ rawEdges A ω)).card : ℚ)) =
        ∑ D ∈ denseObstructions n B,
          (((Finset.univ : Finset (Fin N₀ → Fin m)).filter (fun ω => D ⊆ rawEdges A ω)).card : ℚ) := by
      calc (∑ ω : Fin N₀ → Fin m,
              (((denseObstructions n B).filter (fun D => D ⊆ rawEdges A ω)).card : ℚ))
          = ∑ ω : Fin N₀ → Fin m, ∑ D ∈ denseObstructions n B,
              (if D ⊆ rawEdges A ω then (1 : ℚ) else 0) := by
              refine Finset.sum_congr rfl (fun ω _ => ?_)
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        _ = ∑ D ∈ denseObstructions n B, ∑ ω : Fin N₀ → Fin m,
              (if D ⊆ rawEdges A ω then (1 : ℚ) else 0) := Finset.sum_comm
        _ = ∑ D ∈ denseObstructions n B,
              (((Finset.univ : Finset (Fin N₀ → Fin m)).filter (fun ω => D ⊆ rawEdges A ω)).card : ℚ) := by
              refine Finset.sum_congr rfl (fun D _ => ?_)
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    -- Each term on the RHS equals `m ^ N₀ * (A / m) ^ D.card` by `card_grid_cylinder` with `Z = ∅`!
    have hrhs_eq : (∑ D ∈ denseObstructions n B,
        (((Finset.univ : Finset (Fin N₀ → Fin m)).filter (fun ω => D ⊆ rawEdges A ω)).card : ℚ)) =
        (m : ℚ) ^ N₀ * ∑ D ∈ denseObstructions n B, ((A : ℚ) / (m : ℚ)) ^ D.card := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun D _ => ?_)
      have hcyl := card_grid_cylinder (N₀ := N₀) (m := m) hAm (by omega) D ∅
        (Finset.disjoint_empty_right D)
      simpa using hcyl
    have hexp_bd := sum_denseObstructions_prob (m := m) (B := B) (A := A) hm hB
    have hC_obs_gt : ((B + 1 : ℕ) : ℚ) * (2 : ℚ) ^ (B * B) *
        ((3 : ℚ) * ((A + 1 : ℕ) : ℚ) ^ 2) ^ B < (C_obs : ℚ) := by
      let X_rat : ℚ := ((B + 1 : ℕ) : ℚ) * (2 : ℚ) ^ (B * B) *
        ((3 : ℚ) * ((A + 1 : ℕ) : ℚ) ^ 2) ^ B
      have h1 : X_rat ≤ (⌈X_rat⌉₊ : ℚ) := Nat.le_ceil X_rat
      have hcast : (C_obs : ℚ) = (⌈X_rat⌉₊ : ℚ) + 1 := by
        change ((⌈X_rat⌉₊ + 1 : ℕ) : ℚ) = (⌈X_rat⌉₊ : ℚ) + 1
        exact Nat.cast_add_one _
      change X_rat < (C_obs : ℚ)
      linarith
    have hm2_pos : (0 : ℚ) < (m : ℚ) ^ 2 := by positivity
    have hmN_pos : (0 : ℚ) < (m : ℚ) ^ N₀ := by positivity
    have htot_lt : (∑ ω : Fin N₀ → Fin m,
        (((denseObstructions n B).filter (fun D => D ⊆ rawEdges A ω)).card : ℚ)) <
        (m : ℚ) ^ N₀ * ((C_obs : ℚ) * (m : ℚ) ^ 2) := by
      rw [hsum_ω, hrhs_eq]
      apply mul_lt_mul_of_pos_left _ hmN_pos
      have hstrict : ((B + 1 : ℕ) : ℚ) * (2 : ℚ) ^ (B * B) *
          ((3 : ℚ) * ((A + 1 : ℕ) : ℚ) ^ 2) ^ B * (m : ℚ) ^ 2 <
          (C_obs : ℚ) * (m : ℚ) ^ 2 := mul_lt_mul_of_pos_right hC_obs_gt hm2_pos
      linarith
    -- On the other hand, summing over `ω ∈ badObs` gives `≥ badObs.card * (2 * C_obs * m ^ 2)`!
    have hbad_le_sum : (badObs.card : ℚ) * (2 * (C_obs : ℚ) * (m : ℚ) ^ 2) ≤
        ∑ ω : Fin N₀ → Fin m,
          (((denseObstructions n B).filter (fun D => D ⊆ rawEdges A ω)).card : ℚ) := by
      calc (badObs.card : ℚ) * (2 * (C_obs : ℚ) * (m : ℚ) ^ 2)
          = ∑ _ω ∈ badObs, (2 * (C_obs : ℚ) * (m : ℚ) ^ 2) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ ω ∈ badObs,
              (((denseObstructions n B).filter (fun D => D ⊆ rawEdges A ω)).card : ℚ) := by
              refine Finset.sum_le_sum (fun ω hω => ?_)
              have hlt_nat : 2 * C_obs * m ^ 2 ≤
                  ((denseObstructions n B).filter (fun D => D ⊆ rawEdges A ω)).card :=
                le_of_lt (Finset.mem_filter.mp hω).2
              have hcast : ((2 * C_obs * m ^ 2 : ℕ) : ℚ) ≤
                  (((denseObstructions n B).filter (fun D => D ⊆ rawEdges A ω)).card : ℚ) := by
                exact_mod_cast hlt_nat
              simpa [Nat.cast_mul, Nat.cast_pow] using hcast
        _ ≤ ∑ ω : Fin N₀ → Fin m,
              (((denseObstructions n B).filter (fun D => D ⊆ rawEdges A ω)).card : ℚ) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                (fun _ _ _ => by positivity)
    have hC_pos : (0 : ℚ) < (C_obs : ℚ) * (m : ℚ) ^ 2 := by
      have : 0 < C_obs := by dsimp [C_obs]; omega
      positivity
    have hcomb : (badObs.card : ℚ) * (2 * ((C_obs : ℚ) * (m : ℚ) ^ 2)) <
        ((1 / 2 : ℚ) * (m : ℚ) ^ N₀) * (2 * ((C_obs : ℚ) * (m : ℚ) ^ 2)) := by
      linarith
    exact lt_of_mul_lt_mul_right hcomb (by positivity)
  · -- When `ω ∉ badObs`, at most `2 * C_obs * m ^ 2` sets `D` are deleted, and each `D` has `≤ 2 * B` edges!
    intro ω hnotBad
    have hle_cnt : ((denseObstructions n B).filter (fun D => D ⊆ rawEdges A ω)).card ≤
        2 * C_obs * m ^ 2 := by
      by_contra! hgt
      exact hnotBad (Finset.mem_filter.mpr ⟨Finset.mem_univ ω, hgt⟩)
    have hsub_del : rawEdges A ω \ purgeDenseObstructions n B (rawEdges A ω) ⊆
        ((denseObstructions n B).filter (fun D => D ⊆ rawEdges A ω)).biUnion id := by
      intro x hx
      rcases Finset.mem_sdiff.mp hx with ⟨hxRaw, hxNotPurge⟩
      unfold purgeDenseObstructions at hxNotPurge
      by_contra hxNotBi
      exact hxNotPurge (Finset.mem_sdiff.mpr ⟨hxRaw, hxNotBi⟩)
    have hD_card_le : ∀ D ∈ denseObstructions n B, D.card ≤ 2 * B := by
      intro D hD
      unfold denseObstructions at hD
      rcases Finset.mem_biUnion.mp hD with ⟨S, hS, hD_pow⟩
      have hSB : S.card ≤ B := (Finset.mem_filter.mp hS).2.2
      have hDc : D.card = 2 * S.card - 2 := (Finset.mem_powersetCard.mp hD_pow).2
      omega
    have hbi_le : ∀ T : Finset (Finset (Fin N₀)),
        (T.biUnion id).card ≤ ∑ D ∈ T, D.card := by
      intro T
      refine Finset.induction_on T (by simp) ?_
      intro D₀ R hD₀R ih
      rw [Finset.biUnion_insert, Finset.sum_insert hD₀R]
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left ih _)
    calc (rawEdges A ω \ purgeDenseObstructions n B (rawEdges A ω)).card
        ≤ (((denseObstructions n B).filter (fun D => D ⊆ rawEdges A ω)).biUnion id).card :=
          Finset.card_le_card hsub_del
      _ ≤ ∑ D ∈ (denseObstructions n B).filter (fun D => D ⊆ rawEdges A ω), D.card := hbi_le _
      _ ≤ ∑ _D ∈ (denseObstructions n B).filter (fun D => D ⊆ rawEdges A ω), (2 * B) :=
          Finset.sum_le_sum (fun D hD => hD_card_le D (Finset.mem_filter.mp hD).1)
      _ = ((denseObstructions n B).filter (fun D => D ⊆ rawEdges A ω)).card * (2 * B) := by simp
      _ ≤ (2 * C_obs * m ^ 2) * (2 * B) := Nat.mul_le_mul_right _ hle_cnt
      _ = 4 * B * C_obs * m ^ 2 := by ring

/-! ## Container Union Bound & Main Sparse Triangle-Ramsey Theorem -/

/-- If `graphOfEdgeIndices n E` fails `ForcesMonoTriangle _ (Fin r)` (`r ≥ 1`), then `E` can be
partitioned into `r` pairwise disjoint subsets `I : Fin r → Finset (Fin (n.choose 2))` such that
`E = Finset.univ.biUnion I` and each `I c` is an independent set of `triangleHypergraph n`! -/
lemma partition_into_triangle_free_color_classes {r n : ℕ} (hr : 1 ≤ r)
    {E : Finset (Fin (n.choose 2))}
    (hnot : ¬ForcesMonoTriangle (graphOfEdgeIndices n E) (Fin r)) :
    ∃ I : Fin r → Finset (Fin (n.choose 2)),
      (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (I c₁) (I c₂)) ∧
      E = Finset.univ.biUnion I ∧
      (∀ c : Fin r, ∀ e ∈ triangleHypergraph n, ¬(e ⊆ I c)) := by
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  rw [forcesMonoTriangle_iff_sym2] at hnot
  have hex_col : ∃ col : Sym2 (Fin n) → Fin r, ¬HasMonoTriangle (graphOfEdgeIndices n E) col := by
    by_contra! hall
    exact hnot hall
  obtain ⟨col, hcol⟩ := hex_col
  -- Map each edge index `i : Fin (n.choose 2)` to its `Sym2 (Fin n)` unordered pair!
  let edgeSym2 : Fin (n.choose 2) → Sym2 (Fin n) := fun i =>
    let p := ((edgeIndexEquiv n) i).1
    have hp2 : p.card = 2 := (Finset.mem_powersetCard.mp ((edgeIndexEquiv n) i).2).2
    s(Classical.choose (Finset.card_eq_two.mp hp2),
      Classical.choose (Classical.choose_spec (Finset.card_eq_two.mp hp2)))
  have hedgeSym2_eq : ∀ (u v : Fin n) (huv : u ≠ v),
      edgeSym2 ((edgeIndexEquiv n).symm ⟨{u, v}, by
        rw [completeEdges, Finset.mem_powersetCard]
        exact ⟨Finset.subset_univ _, Finset.card_pair huv⟩⟩) = s(u, v) := by
    intro u v huv
    let idx := (edgeIndexEquiv n).symm ⟨{u, v}, by
      rw [completeEdges, Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, Finset.card_pair huv⟩⟩
    have hp_uv : ((edgeIndexEquiv n) idx).1 = {u, v} := by simp [idx]
    let p := ((edgeIndexEquiv n) idx).1
    have hp2 : p.card = 2 := (Finset.mem_powersetCard.mp ((edgeIndexEquiv n) idx).2).2
    let a := Classical.choose (Finset.card_eq_two.mp hp2)
    let h2 := Classical.choose_spec (Finset.card_eq_two.mp hp2)
    let b := Classical.choose h2
    let h3 := Classical.choose_spec h2
    change s(a, b) = s(u, v)
    rw [Sym2.eq_iff]
    have hset_eq : ({a, b} : Finset (Fin n)) = {u, v} := h3.2.symm.trans hp_uv
    have ha : a ∈ ({u, v} : Finset (Fin n)) := hset_eq ▸ by simp
    have hb : b ∈ ({u, v} : Finset (Fin n)) := hset_eq ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with hau | hav <;> rcases hb with hbu | hbv
    · exfalso; exact h3.1 (hau.trans hbu.symm)
    · exact Or.inl ⟨hau, hbv⟩
    · exact Or.inr ⟨hav, hbu⟩
    · exfalso; exact h3.1 (hav.trans hbv.symm)
  let I : Fin r → Finset (Fin (n.choose 2)) := fun c => E.filter (fun i => col (edgeSym2 i) = c)
  refine ⟨I, ?_, ?_, ?_⟩
  · intro c₁ c₂ hne
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    have h1 := (Finset.mem_filter.mp hi₁).2
    have h2 := (Finset.mem_filter.mp hi₂).2
    exact hne (h1.symm.trans h2)
  · ext i
    simp only [I, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    exact ⟨fun hi => ⟨col (edgeSym2 i), hi, rfl⟩, fun ⟨_, hi, _⟩ => hi⟩
  · intro c e he hsub
    rw [triangleHypergraph_def] at he
    rcases Finset.mem_image.mp he with ⟨t, ht, rfl⟩
    have ht3 : t.card = 3 := (Finset.mem_powersetCard.mp ht).2
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp ht3
    have mem_idx : ∀ (u v : Fin n) (huv : u ≠ v),
        ({u, v} : Finset (Fin n)) ⊆ {x, y, z} →
        (edgeIndexEquiv n).symm ⟨{u, v}, by
          rw [completeEdges, Finset.mem_powersetCard]
          exact ⟨Finset.subset_univ _, Finset.card_pair huv⟩⟩ ∈
          triangleEdgeIndices n {x, y, z} := by
      intro u v huv huv_sub
      unfold triangleEdgeIndices
      have hp_t : ({u, v} : Finset (Fin n)) ∈ ({x, y, z} : Finset (Fin n)).powersetCard 2 :=
        Finset.mem_powersetCard.mpr ⟨huv_sub, Finset.card_pair huv⟩
      exact Finset.mem_image.mpr ⟨⟨{u, v}, hp_t⟩, Finset.mem_attach _ _, rfl⟩
    have hxy_sub : ({x, y} : Finset (Fin n)) ⊆ {x, y, z} := by intro w hw; simp at hw ⊢; tauto
    have hyz_sub : ({y, z} : Finset (Fin n)) ⊆ {x, y, z} := by intro w hw; simp at hw ⊢; tauto
    have hxz_sub : ({x, z} : Finset (Fin n)) ⊆ {x, y, z} := by intro w hw; simp at hw ⊢; tauto
    have hxy_I := hsub (mem_idx x y hxy hxy_sub)
    have hyz_I := hsub (mem_idx y z hyz hyz_sub)
    have hxz_I := hsub (mem_idx x z hxz hxz_sub)
    rcases Finset.mem_filter.mp hxy_I with ⟨hxy_E, hxy_col⟩
    rcases Finset.mem_filter.mp hyz_I with ⟨hyz_E, hyz_col⟩
    rcases Finset.mem_filter.mp hxz_I with ⟨hxz_E, hxz_col⟩
    rw [hedgeSym2_eq x y hxy] at hxy_col
    rw [hedgeSym2_eq y z hyz] at hyz_col
    rw [hedgeSym2_eq x z hxz] at hxz_col
    apply hcol
    refine ⟨x, y, z,
      (graphOfEdgeIndices_adj_iff hxy).mpr hxy_E,
      (graphOfEdgeIndices_adj_iff hyz).mpr hyz_E,
      (graphOfEdgeIndices_adj_iff hxz).mpr hxz_E,
      hxy_col.trans hyz_col.symm,
      hyz_col.trans hxz_col.symm⟩

/-- Sum of `∏ c : Fin r, g (F c)` over all tuples `F : Fin r → α` (`F ∈ (Fin r → s)`) equals
`(∑ x ∈ s, g x) ^ r`! -/
private lemma sum_pi_pow_eq {α : Type*} [DecidableEq α] (r : ℕ) (s : Finset α) (g : α → ℚ) :
    (∑ F ∈ Fintype.piFinset (fun _ : Fin r => s), ∏ c : Fin r, g (F c)) =
      (∑ x ∈ s, g x) ^ r := by
  rw [← Finset.prod_univ_sum]
  simp

/-- General 2-level indicator covering bound (free of any specific `Finset` terms):
if every `x ∈ S` belongs to `C a b` for some `a ∈ A` and `b ∈ B a`, then
`(S.card : ℚ) ≤ ∑ a ∈ A, ∑ b ∈ B a, ((C a b).card : ℚ)`! -/
private lemma card_le_double_sum_of_witness {Ω α β : Type*} [Fintype Ω]
    (S : Finset Ω) (A : Finset α) (B : α → Finset β) (C : α → β → Finset Ω)
    (hwit : ∀ x ∈ S, ∃ a ∈ A, ∃ b ∈ B a, x ∈ C a b) :
    (S.card : ℚ) ≤ ∑ a ∈ A, ∑ b ∈ B a, ((C a b).card : ℚ) := by
  let indS : Ω → ℚ := fun x => if x ∈ S then 1 else 0
  let indC : α → β → Ω → ℚ := fun a b x => if x ∈ C a b then 1 else 0
  have hindC_nn : ∀ a b x, 0 ≤ indC a b x := by
    intro a b x; dsimp [indC]; split_ifs <;> norm_num
  have hpt : ∀ x : Ω, indS x ≤ ∑ a ∈ A, ∑ b ∈ B a, indC a b x := by
    intro x
    dsimp [indS]
    by_cases hx : x ∈ S
    · rw [if_pos hx]
      obtain ⟨a₀, ha₀, b₀, hb₀, hx₀⟩ := hwit x hx
      have h1 : (1 : ℚ) = indC a₀ b₀ x := by dsimp [indC]; rw [if_pos hx₀]
      calc (1 : ℚ)
          = indC a₀ b₀ x := h1
        _ ≤ ∑ b ∈ B a₀, indC a₀ b x :=
            Finset.single_le_sum (fun b _ => hindC_nn a₀ b x) hb₀
        _ ≤ ∑ a ∈ A, ∑ b ∈ B a, indC a b x :=
            Finset.single_le_sum
              (fun a _ => Finset.sum_nonneg (fun b _ => hindC_nn a b x)) ha₀
    · rw [if_neg hx]
      exact Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun b _ => hindC_nn a b x))
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset Ω)) (fun x _ => hpt x)
  have hlhs : (∑ x : Ω, indS x) = (S.card : ℚ) := by
    dsimp [indS]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hfilt : (Finset.univ : Finset Ω).filter (· ∈ S) = S := by ext x; simp
    rw [hfilt]
  have hrhs : (∑ x : Ω, ∑ a ∈ A, ∑ b ∈ B a, indC a b x) =
      ∑ a ∈ A, ∑ b ∈ B a, ((C a b).card : ℚ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    dsimp [indC]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hfilt : (Finset.univ : Finset Ω).filter (· ∈ C a b) = C a b := by ext x; simp
    rw [hfilt]
  linarith

private lemma rat_prod_nonneg {ι : Type*} (s : Finset ι) (g : ι → ℚ)
    (hg : ∀ i ∈ s, 0 ≤ g i) : 0 ≤ ∏ i ∈ s, g i := by
  revert hg
  refine Finset.induction_on s (by simp) ?_
  intro x T hxT ih hg
  rw [Finset.prod_insert hxT]
  exact mul_nonneg (hg x (Finset.mem_insert_self x T))
    (ih (fun y hy => hg y (Finset.mem_insert_of_mem hy)))

private lemma nat_le_du_ceil_div (N₀ D_U : ℕ) (hDU : 1 ≤ D_U) :
    N₀ ≤ D_U * ⌈(N₀ : ℚ) / (D_U : ℚ)⌉₊ := by
  have hDU_q : (0 : ℚ) < (D_U : ℚ) := by exact_mod_cast (by omega : 0 < D_U)
  have h1 : (N₀ : ℚ) / (D_U : ℚ) ≤ (⌈(N₀ : ℚ) / (D_U : ℚ)⌉₊ : ℚ) := Nat.le_ceil _
  rw [div_le_iff₀ hDU_q] at h1
  have h2 : (N₀ : ℚ) ≤ ((D_U * ⌈(N₀ : ℚ) / (D_U : ℚ)⌉₊ : ℕ) : ℚ) := by
    rw [Nat.cast_mul]; linarith
  exact Nat.cast_le.mp h2

/-- Pure rational exponential-combination inequality (zero `Finset` terms in context!): -/
private lemma combine_prob_factors
    {r D_U N₀ U_min B_del L K_m A T : ℕ}
    (hr : 1 ≤ r) (hDU : 1 ≤ D_U) (hA : 1 ≤ A) (hKm : 1 ≤ K_m)
    (hN₀_le_DU : N₀ ≤ D_U * U_min)
    (hN₀_ge : (8 * A * K_m) ^ 4 ≤ 2 * N₀)
    (hL_le : L ≤ 3 * T * (8 * A * K_m) ^ 3)
    (hBdel_le : B_del ≤ (8 * A * K_m) ^ 3)
    (hA_ge : 128 * D_U * (3 * r * T * (8 * r * D_U) + 2) ≤ A) :
    let m := 8 * A * K_m
    let q : ℚ := (A : ℚ) / (m : ℚ)
    let lam_nat := 8 * r * D_U
    let lam : ℚ := (lam_nat : ℚ)
    (2 : ℚ) ^ B_del * lam ^ (r * L) *
      ((1 + q / lam) ^ (r * N₀) * (1 - q / 2) ^ U_min) ≤ 1 / 2 := by
  let m := 8 * A * K_m
  have hm1 : 1 ≤ m := by
    calc 1 ≤ 8 * 1 * 1 := by decide
      _ ≤ 8 * A * K_m := Nat.mul_le_mul (Nat.mul_le_mul_left 8 hA) hKm
  let q : ℚ := (A : ℚ) / (m : ℚ)
  let lam_nat := 8 * r * D_U
  have hlam_ge1 : 1 ≤ lam_nat := by dsimp [lam_nat]; nlinarith
  let lam : ℚ := (lam_nat : ℚ)
  have hlam1 : (1 : ℚ) ≤ lam := by
    change ((1 : ℕ) : ℚ) ≤ (lam_nat : ℚ)
    exact Nat.cast_le.mpr hlam_ge1
  have hq_pos : 0 < q := by positivity
  have hq_le_eighth : q ≤ 1 / 8 := by
    dsimp [q]
    rw [div_le_iff₀ (by positivity : (0 : ℚ) < (m : ℚ))]
    have hm_eq : (m : ℚ) = 8 * (A : ℚ) * (K_m : ℚ) := by dsimp [m]; push_cast; ring
    have hK1 : (1 : ℚ) ≤ (K_m : ℚ) := by exact_mod_cast hKm
    have hA0 : (0 : ℚ) ≤ (A : ℚ) := by positivity
    nlinarith
  have hcomb_exp : (1 + q / lam) ^ (r * N₀) * (1 - q / 2) ^ U_min ≤ (1 - q / 4) ^ U_min := by
    have h1_qlam : (1 : ℚ) ≤ 1 + q / lam := by
      have : 0 ≤ q / lam := by positivity
      linarith
    have hpow_up : (1 + q / lam) ^ (r * N₀) ≤ ((1 + q / lam) ^ (r * D_U)) ^ U_min := by
      rw [← pow_mul]
      apply pow_le_pow_right₀ h1_qlam
      calc r * N₀ ≤ r * (D_U * U_min) := Nat.mul_le_mul_left r hN₀_le_DU
        _ = r * D_U * U_min := (Nat.mul_assoc r D_U U_min).symm
    have hlin : (1 + q / lam) ^ (r * D_U) ≤ 1 + q / 4 := by
      have hlam_eq : lam = 8 * (r : ℚ) * (D_U : ℚ) := by dsimp [lam, lam_nat]; push_cast; ring
      have hrDU_ne : (r : ℚ) * (D_U : ℚ) ≠ 0 := by positivity
      have h2kz : 2 * ((r * D_U : ℕ) : ℚ) * (q / lam) = q / 4 := by
        rw [hlam_eq]; push_cast; field_simp [hrDU_ne]; ring
      have hle1 : 2 * ((r * D_U : ℕ) : ℚ) * (q / lam) ≤ 1 := by rw [h2kz]; linarith
      have h := one_add_pow_le_linear (r * D_U) (by positivity) hle1
      rwa [h2kz] at h
    have hstep_base : (1 + q / lam) ^ (r * D_U) * (1 - q / 2) ≤ 1 - q / 4 := by
      have hmul : (1 + q / lam) ^ (r * D_U) * (1 - q / 2) ≤ (1 + q / 4) * (1 - q / 2) :=
        mul_le_mul_of_nonneg_right hlin (by linarith)
      have hsq : 0 ≤ q ^ 2 / 8 := by positivity
      have hid : (1 + q / 4) * (1 - q / 2) = 1 - q / 4 - q ^ 2 / 8 := by ring
      linarith
    have hbase_nn : 0 ≤ (1 + q / lam) ^ (r * D_U) * (1 - q / 2) :=
      mul_nonneg (by positivity) (by linarith)
    calc (1 + q / lam) ^ (r * N₀) * (1 - q / 2) ^ U_min
        ≤ ((1 + q / lam) ^ (r * D_U)) ^ U_min * (1 - q / 2) ^ U_min :=
          mul_le_mul_of_nonneg_right hpow_up (pow_nonneg (by linarith) _)
      _ = ((1 + q / lam) ^ (r * D_U) * (1 - q / 2)) ^ U_min := (mul_pow _ _ _).symm
      _ ≤ (1 - q / 4) ^ U_min := pow_le_pow_left₀ hbase_nn hstep_base U_min
  let E_pos : ℕ := (3 * r * T * lam_nat + 1) * m ^ 3
  have hpos_pow2 : (2 : ℚ) ^ B_del * lam ^ (r * L) ≤ (2 : ℚ) ^ E_pos := by
    have hlam_2 : lam ≤ (2 : ℚ) ^ lam_nat := by
      have hle_pow : ∀ k : ℕ, k ≤ 2 ^ k := by
        intro k
        induction k with
        | zero => simp
        | succ j ih =>
          have h1 : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by decide)
          rw [pow_succ]; omega
      have hcast : (lam_nat : ℚ) ≤ ((2 ^ lam_nat : ℕ) : ℚ) := Nat.cast_le.mpr (hle_pow lam_nat)
      simpa [lam, Nat.cast_pow] using hcast
    have hlam_rL : lam ^ (r * L) ≤ (2 : ℚ) ^ (lam_nat * (r * L)) := by
      calc lam ^ (r * L) ≤ ((2 : ℚ) ^ lam_nat) ^ (r * L) :=
            pow_le_pow_left₀ (by positivity) hlam_2 _
        _ = (2 : ℚ) ^ (lam_nat * (r * L)) := (pow_mul _ _ _).symm
    have hexp_le : B_del + lam_nat * (r * L) ≤ E_pos := by
      have h1 : lam_nat * (r * L) ≤ lam_nat * (r * (3 * T * m ^ 3)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hL_le)
      have hbdel : B_del ≤ m ^ 3 := hBdel_le
      dsimp [E_pos]
      nlinarith
    calc (2 : ℚ) ^ B_del * lam ^ (r * L)
        ≤ (2 : ℚ) ^ B_del * (2 : ℚ) ^ (lam_nat * (r * L)) :=
          mul_le_mul_of_nonneg_left hlam_rL (by positivity)
      _ = (2 : ℚ) ^ (B_del + lam_nat * (r * L)) := (pow_add _ _ _).symm
      _ ≤ (2 : ℚ) ^ E_pos := pow_le_pow_right₀ (by norm_num) hexp_le
  let b : ℕ := 64 * K_m
  have hb_block : (1 - q / 4) ^ b ≤ 1 / 2 := by
    apply one_sub_pow_block_le_half (by linarith) (by linarith)
    have h2eq : (b : ℚ) * (q / 4) = 2 := by
      dsimp [b, q, m]
      have hA_ne : (A : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt (by omega : 0 < A)
      have hKm_ne : (K_m : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt (by omega : 0 < K_m)
      push_cast
      field_simp [hA_ne, hKm_ne]
      ring
    linarith
  let C_exp : ℕ := 3 * r * T * lam_nat + 2
  have hb_blocks_fit : b * (E_pos + 1) ≤ U_min := by
    have hE1_le : E_pos + 1 ≤ C_exp * m ^ 3 := by
      dsimp [E_pos, C_exp]
      have hm3_ge1 : 1 ≤ m ^ 3 := Nat.one_le_pow 3 m hm1
      nlinarith
    have h_m4 : 2 * D_U * (b * (E_pos + 1)) ≤ m ^ 4 := by
      have hAK_le : A * K_m ≤ 8 * A * K_m := by nlinarith
      calc 2 * D_U * (b * (E_pos + 1))
          ≤ 2 * D_U * (b * (C_exp * m ^ 3)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hE1_le)
        _ = (128 * D_U * C_exp) * K_m * m ^ 3 := by dsimp [b]; ring
        _ ≤ A * K_m * m ^ 3 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hA_ge)
        _ ≤ (8 * A * K_m) * m ^ 3 :=
            Nat.mul_le_mul_right _ hAK_le
        _ = m ^ 4 := by dsimp [m]; ring
    have h_2DU : m ^ 4 ≤ 2 * D_U * U_min := by
      calc m ^ 4 ≤ 2 * N₀ := hN₀_ge
        _ ≤ 2 * (D_U * U_min) := Nat.mul_le_mul_left 2 hN₀_le_DU
        _ = 2 * D_U * U_min := by ring
    exact Nat.le_of_mul_le_mul_left (h_m4.trans h_2DU) (by omega)
  have hneg_pow2 : (1 - q / 4) ^ U_min ≤ (1 / 2 : ℚ) ^ (E_pos + 1) := by
    calc (1 - q / 4) ^ U_min
        ≤ (1 - q / 4) ^ (b * (E_pos + 1)) :=
          pow_le_pow_of_le_one (by linarith) (by linarith) hb_blocks_fit
      _ = ((1 - q / 4) ^ b) ^ (E_pos + 1) := pow_mul _ _ _
      _ ≤ (1 / 2 : ℚ) ^ (E_pos + 1) :=
          pow_le_pow_left₀ (pow_nonneg (by linarith) _) hb_block _
  have hnn_comb : 0 ≤ (1 + q / lam) ^ (r * N₀) * (1 - q / 2) ^ U_min :=
    mul_nonneg (by positivity) (pow_nonneg (by linarith) _)
  calc (2 : ℚ) ^ B_del * lam ^ (r * L) * ((1 + q / lam) ^ (r * N₀) * (1 - q / 2) ^ U_min)
      ≤ (2 : ℚ) ^ E_pos * (1 - q / 4) ^ U_min :=
        mul_le_mul hpos_pow2 hcomb_exp hnn_comb (by positivity)
    _ ≤ (2 : ℚ) ^ E_pos * (1 / 2 : ℚ) ^ (E_pos + 1) :=
        mul_le_mul_of_nonneg_left hneg_pow2 (by positivity)
    _ = 1 / 2 := by
        rw [pow_succ, ← mul_assoc, ← mul_pow]
        norm_num

/-- Elementary inequality `n ≤ 2 ^ n` for all `n : ℕ`. -/
private lemma le_two_pow_self (n : ℕ) : n ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    rw [pow_succ]
    omega


/-! ## Parameterized Container Union Bound Lemma -/

private lemma disjoint_biUnion_card_eq {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (F : α → Finset β)
    (hdisj : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Disjoint (F a) (F b)) :
    (s.biUnion F).card = ∑ a ∈ s, (F a).card := by
  revert hdisj
  refine Finset.induction_on s (by simp) ?_
  intro x T hxT ih hdisj
  have hT_disj : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → Disjoint (F a) (F b) :=
    fun a ha b hb hab => hdisj a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb) hab
  have hx_disj : Disjoint (F x) (T.biUnion F) := by
    rw [Finset.disjoint_biUnion_right]
    intro y hyT
    exact hdisj x (Finset.mem_insert_self x T) y (Finset.mem_insert_of_mem hyT)
      (fun h => hxT (h ▸ hyT))
  rw [Finset.biUnion_insert, Finset.card_union_of_disjoint hx_disj, Finset.sum_insert hxT,
      ih hT_disj]

set_option maxHeartbeats 800000 in
/-- Parameterized core union-bound lemma on `Ω = Fin N₀ → Fin m`:
Given ANY parameters `(r, B, A, K_m, C_obs, T)` satisfying the polynomial bounds, the set of
configurations `ω` with `≤ B_del` deleted edges whose purged graph fails `r`-color triangle-Ramsey
has cardinality `≤ (1 / 2) * m ^ N₀`! -/
private lemma card_badRamsey_le_half
    {r B A K_m B_del T : ℕ}
    (hr : 1 ≤ r)
    (hA_pos : 1 ≤ A)
    (hKm_pos : 1 ≤ K_m)
    (hT_ge : 3 * (⌈1 / shrinkDelta 2 (3 / (1 / ((4 * r * (ramseyBound r).choose 3 : ℕ) : ℚ)))⌉₊ + 1) ≤ T)
    (hA_ge : 128 * (2 * (ramseyBound r).choose 2) *
      (3 * r * T * (8 * r * (2 * (ramseyBound r).choose 2)) + 2) ≤ A)
    (hR_le_m : ramseyBound r ≤ 8 * A * K_m)
    (h18_le_m : 18 * T * (4 * r * (ramseyBound r).choose 3) ≤ 8 * A * K_m)
    (hm_ge2 : 2 ≤ 8 * A * K_m)
    (hBdel_le_m3 : B_del ≤ (8 * A * K_m) ^ 3) :
    let m := 8 * A * K_m
    let n := m ^ 2 + 2
    let N₀ := n.choose 2
    let badRamsey : Finset (Fin N₀ → Fin m) :=
      Finset.univ.filter (fun ω =>
        (rawEdges A ω \ purgeDenseObstructions n B (rawEdges A ω)).card ≤ B_del ∧
        ¬ForcesMonoTriangle
          (graphOfEdgeIndices n (purgeDenseObstructions n B (rawEdges A ω))) (Fin r))
    (badRamsey.card : ℚ) ≤ (1 / 2 : ℚ) * (m : ℚ) ^ N₀ := by
  let R := ramseyBound r
  have hR3 : 3 ≤ R := ramseyBound_ge_three hr
  let D_U : ℕ := 2 * R.choose 2
  have hDU_pos : 1 ≤ D_U := by
    have : 1 ≤ R.choose 2 := Nat.choose_pos (by omega)
    dsimp [D_U]; omega
  let D_tri : ℕ := 4 * r * R.choose 3
  have hDtri_pos : 1 ≤ D_tri := by
    have : 1 ≤ R.choose 3 := Nat.choose_pos hR3
    dsimp [D_tri]; nlinarith
  let ε : ℚ := 1 / (D_tri : ℚ)
  have hε_pos : 0 < ε := by positivity
  let lam_nat : ℕ := 8 * r * D_U
  have hlam_ge1 : 1 ≤ lam_nat := by dsimp [lam_nat]; nlinarith
  let C_exp : ℕ := 3 * r * T * lam_nat + 2

  let m : ℕ := 8 * A * K_m
  have hm1 : 1 ≤ m := by omega
  have hAm : A ≤ m := by
    dsimp [m]
    calc A = A * 1 := (mul_one A).symm
      _ ≤ A * (8 * K_m) := Nat.mul_le_mul_left A (by omega)
      _ = 8 * A * K_m := by ring
  let n : ℕ := m ^ 2 + 2
  have hn_ge_R : R ≤ n := by
    have hm_le_n : m ≤ n := by dsimp [n]; nlinarith
    omega
  let N₀ : ℕ := n.choose 2
  have hN₀_pos : 0 < N₀ := Nat.choose_pos (by dsimp [n]; nlinarith)
  let p : ℚ := 1 / (m : ℚ)
  let q : ℚ := (A : ℚ) / (m : ℚ)
  have hp_pos : 0 < p := by positivity
  have hp_le1 : p ≤ 1 := by
    dsimp [p]; rw [div_le_one (by positivity)]; exact_mod_cast hm1
  have hq_pos : 0 < q := by positivity
  have hq_le_eighth : q ≤ 1 / 8 := by
    dsimp [q]
    rw [div_le_iff₀ (by positivity : (0 : ℚ) < (m : ℚ))]
    have hm_eq : (m : ℚ) = 8 * (A : ℚ) * (K_m : ℚ) := by dsimp [m]; push_cast; ring
    have hK1 : (1 : ℚ) ≤ (K_m : ℚ) := by exact_mod_cast hKm_pos
    have hA0 : (0 : ℚ) ≤ (A : ℚ) := by positivity
    nlinarith
  have hq_le1 : q ≤ 1 := by linarith

  set badRamsey : Finset (Fin N₀ → Fin m) :=
    Finset.univ.filter (fun ω =>
      (rawEdges A ω \ purgeDenseObstructions n B (rawEdges A ω)).card ≤ B_del ∧
      ¬ForcesMonoTriangle
        (graphOfEdgeIndices n (purgeDenseObstructions n B (rawEdges A ω))) (Fin r))

  let L : ℕ := T * ⌈(N₀ : ℚ) * p⌉₊
  let smallSets : Finset (Finset (Fin N₀)) :=
    (Finset.univ : Finset (Fin N₀)).powerset.filter (fun F => F.card ≤ L)
  let tupleSpace : Finset (Fin r → Finset (Fin N₀)) :=
    Fintype.piFinset (fun _ : Fin r => smallSets)
  let H₃ := triangleHypergraph n
  let contOf : Finset (Fin N₀) → Finset (Fin N₀) := fun F =>
    canonicalContainer H₃ p 3 ε F ∪ F
  let uncovOf : (Fin r → Finset (Fin N₀)) → Finset (Fin N₀) := fun F =>
    Finset.univ \ Finset.univ.biUnion (fun c => contOf (F c))

  have h2N₀_eq : 2 * N₀ = n * (n - 1) := two_mul_choose_two n
  have hN₀_ge : m ^ 4 ≤ 2 * N₀ := by
    have hn1 : m ^ 2 ≤ n - 1 := by dsimp [n]; omega
    have hn0 : m ^ 2 ≤ n := by dsimp [n]; omega
    have hmul := Nat.mul_le_mul hn0 hn1
    have hm4 : m ^ 2 * m ^ 2 = m ^ 4 := by ring
    omega
  have hN₀_le : N₀ ≤ 2 * m ^ 4 := by
    have hm_ge2' : 2 ≤ m := hm_ge2
    have hm2 : 2 ≤ m ^ 2 := by nlinarith
    have hprod : n * (n - 1) ≤ 4 * m ^ 4 := by
      dsimp [n]
      calc (m ^ 2 + 2) * (m ^ 2 + 2 - 1)
          = (m ^ 2 + 2) * (m ^ 2 + 1) := by congr 1
        _ ≤ (2 * m ^ 2) * (2 * m ^ 2) := Nat.mul_le_mul (by omega) (by omega)
        _ = 4 * m ^ 4 := by ring
    omega
  have hceil_Np_le : ⌈(N₀ : ℚ) * p⌉₊ ≤ 3 * m ^ 3 := by
    rw [Nat.ceil_le]
    dsimp [p]
    rw [mul_one_div, div_le_iff₀ (by positivity : (0 : ℚ) < (m : ℚ))]
    have hcast : (N₀ : ℚ) ≤ 2 * (m : ℚ) ^ 4 := by exact_mod_cast hN₀_le
    have hm4_pos : (0 : ℚ) ≤ (m : ℚ) ^ 4 := by positivity
    push_cast
    nlinarith
  have hL_le : L ≤ 3 * T * m ^ 3 := by
    dsimp [L]
    calc T * ⌈(N₀ : ℚ) * p⌉₊ ≤ T * (3 * m ^ 3) := Nat.mul_le_mul_left T hceil_Np_le
      _ = 3 * T * m ^ 3 := by ring

  let U_min : ℕ := ⌈(N₀ : ℚ) / (D_U : ℚ)⌉₊
  let validTuples : Finset (Fin r → Finset (Fin N₀)) :=
    tupleSpace.filter (fun F =>
      (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (F c₁) (F c₂)) ∧ U_min ≤ (uncovOf F).card)

  have hbadRamsey_witness : ∀ ω ∈ badRamsey,
      ∃ F ∈ validTuples,
        ∃ E ∈ (uncovOf F).powerset.filter (fun E => E.card ≤ B_del),
          (Finset.univ.biUnion F ∪ E) ⊆ rawEdges A ω ∧
            Disjoint (uncovOf F \ E) (rawEdges A ω) := by
    intro ω hω
    rcases Finset.mem_filter.mp hω with ⟨_, hdel_ω, hnot_ram⟩
    set E_purged := purgeDenseObstructions n B (rawEdges A ω)
    obtain ⟨I, hI_disj, hE_eq_biI, hI_indep⟩ :=
      partition_into_triangle_free_color_classes hr hnot_ram
    have hH₃_pos : 0 < H₃.card := by
      rw [card_triangleHypergraph]
      exact Nat.choose_pos (by dsimp [n]; nlinarith)
    have hsp₀ := triangleHypergraph_isSpread m hm1
    have hex_F : ∀ c : Fin r, ∃ Fc : Finset (Fin N₀),
        Fc ⊆ I c ∧
        Fc.card ≤ L ∧
        I c ⊆ contOf Fc ∧
        ((H₃.filter (fun e => e ⊆ canonicalContainer H₃ p 3 ε Fc)).card : ℚ) < ε * (H₃.card : ℚ) := by
      intro c
      obtain ⟨Fc, hFc_sub, hFc_card, hIc_cov, htri_lt⟩ :=
        exists_fingerprint_for_indep hN₀_pos hp_pos hp_le1 (by norm_num) hε_pos
          (triangleHypergraph_uniform n) hH₃_pos hsp₀ (I c) (hI_indep c)
      refine ⟨Fc, hFc_sub, ?_, hIc_cov, htri_lt⟩
      exact hFc_card.trans (Nat.mul_le_mul_right _ hT_ge)
    let F : Fin r → Finset (Fin N₀) := fun c => Classical.choose (hex_F c)
    have hF_spec := fun c => Classical.choose_spec (hex_F c)
    have hF_in_tuple : F ∈ tupleSpace := by
      rw [Fintype.mem_piFinset]
      intro c
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), (hF_spec c).2.1⟩
    have hF_disj : ∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (F c₁) (F c₂) :=
      fun c₁ c₂ hne => Disjoint.mono (hF_spec c₁).1 (hF_spec c₂).1 (hI_disj c₁ c₂ hne)
    have hU_ge : U_min ≤ (uncovOf F).card := by
      have hLm2_le : (L : ℚ) * (m : ℚ) ^ 2 ≤ ε * (n.choose 3 : ℚ) := by
        have h6M : (m : ℚ) ^ 6 ≤ 6 * (n.choose 3 : ℚ) := by
          have hid : 6 * n.choose 3 = m ^ 2 * (2 * N₀) := by
            have h := three_mul_choose_three n
            have hs : n - 2 = m ^ 2 := Nat.add_sub_cancel _ _
            rw [hs] at h
            dsimp [N₀]
            linarith
          have hm6_nat : m ^ 6 ≤ 6 * n.choose 3 := by
            calc m ^ 6 = m ^ 2 * m ^ 4 := by ring
              _ ≤ m ^ 2 * (2 * N₀) := Nat.mul_le_mul_left _ hN₀_ge
              _ = 6 * n.choose 3 := hid.symm
          exact_mod_cast hm6_nat
        have hL_q : (L : ℚ) ≤ 3 * (T : ℚ) * (m : ℚ) ^ 3 := by exact_mod_cast hL_le
        have hm_big : 18 * (T : ℚ) * (D_tri : ℚ) ≤ (m : ℚ) := by exact_mod_cast h18_le_m
        have h1 : (L : ℚ) * (m : ℚ) ^ 2 * (D_tri : ℚ) ≤ (n.choose 3 : ℚ) := by
          calc (L : ℚ) * (m : ℚ) ^ 2 * (D_tri : ℚ)
              ≤ (3 * (T : ℚ) * (m : ℚ) ^ 3) * (m : ℚ) ^ 2 * (D_tri : ℚ) := by
                apply mul_le_mul_of_nonneg_right _ (by positivity)
                exact mul_le_mul_of_nonneg_right hL_q (by positivity)
            _ = (18 * (T : ℚ) * (D_tri : ℚ)) * ((m : ℚ) ^ 5 / 6) := by ring
            _ ≤ (m : ℚ) * ((m : ℚ) ^ 5 / 6) :=
                mul_le_mul_of_nonneg_right hm_big (by positivity)
            _ = (m : ℚ) ^ 6 / 6 := by ring
            _ ≤ (n.choose 3 : ℚ) := by linarith
        dsimp [ε]
        rw [one_div_mul_eq_div, le_div_iff₀ (by positivity : (0 : ℚ) < (D_tri : ℚ))]
        exact h1
      have htri_each : ∀ c : Fin r,
          (((H₃.filter (fun e => e ⊆ contOf (F c))).card : ℚ)) ≤ 2 * ε * (n.choose 3 : ℚ) := by
        intro c
        let canon_c := canonicalContainer H₃ p 3 ε (F c)
        have hexp_add := triangleHypergraph_union_add_le hm1 canon_c (F c)
        have hcanon_lt : (((H₃.filter (fun e => e ⊆ canon_c)).card : ℚ)) < ε * (n.choose 3 : ℚ) := by
          have h : (((H₃.filter (fun e => e ⊆ canon_c)).card : ℚ)) < ε * (H₃.card : ℚ) :=
            (hF_spec c).2.2.2
          have hcardH : (H₃.card : ℚ) = (n.choose 3 : ℚ) := by
            exact_mod_cast card_triangleHypergraph n
          rwa [hcardH] at h
        have hFc_m2 : ((F c).card : ℚ) * (m : ℚ) ^ 2 ≤ (L : ℚ) * (m : ℚ) ^ 2 :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast (hF_spec c).2.1) (by positivity)
        have heq_cont : H₃.filter (fun e => e ⊆ contOf (F c)) =
            (triangleHypergraph (m ^ 2 + 2)).filter (fun e => e ⊆ canon_c ∪ F c) := by
          ext e; simp [H₃, n, contOf, canon_c]
        have hexp_add' : (((H₃.filter (fun e => e ⊆ contOf (F c))).card : ℚ)) ≤
            (((H₃.filter (fun e => e ⊆ canon_c)).card : ℚ)) + ((F c).card : ℚ) * (m : ℚ) ^ 2 := by
          have h0 : (((triangleHypergraph (m ^ 2 + 2)).filter (fun e => e ⊆ canon_c ∪ F c)).card : ℚ) ≤
              (((triangleHypergraph (m ^ 2 + 2)).filter (fun e => e ⊆ canon_c)).card : ℚ) +
                ((F c).card : ℚ) * (m : ℚ) ^ 2 := hexp_add
          have heq_can : H₃.filter (fun e => e ⊆ canon_c) =
              (triangleHypergraph (m ^ 2 + 2)).filter (fun e => e ⊆ canon_c) := by
            ext e; simp [H₃, n]
          rw [heq_cont, heq_can]
          exact h0
        linarith
      have htri_sum : (∑ c : Fin r, (((H₃.filter (fun e => e ⊆ contOf (F c))).card : ℚ))) ≤
          (n.choose 3 : ℚ) / (2 * (R.choose 3 : ℚ)) := by
        calc (∑ c : Fin r, (((H₃.filter (fun e => e ⊆ contOf (F c))).card : ℚ)))
            ≤ ∑ _c : Fin r, (2 * ε * (n.choose 3 : ℚ)) := Finset.sum_le_sum (fun c _ => htri_each c)
          _ = (r : ℚ) * (2 * ε * (n.choose 3 : ℚ)) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ = (n.choose 3 : ℚ) / (2 * (R.choose 3 : ℚ)) := by
              dsimp [ε, D_tri]
              have hr_ne : (r : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt (by omega : 0 < r)
              have hR3_ne : (R.choose 3 : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt (Nat.choose_pos hR3)
              push_cast
              field_simp [hr_ne, hR3_ne]
              ring
      have hsup := ramsey_supersaturation hr hn_ge_R (fun c => contOf (F c)) htri_sum
      dsimp only at hsup
      have hDU_eq : (2 * (R.choose 2 : ℚ)) = (D_U : ℚ) := by dsimp [D_U]; push_cast; ring
      rw [hDU_eq] at hsup
      exact Nat.ceil_le.mpr hsup
    have hF_valid : F ∈ validTuples :=
      Finset.mem_filter.mpr ⟨hF_in_tuple, hF_disj, hU_ge⟩
    let E_bad : Finset (Fin N₀) := rawEdges A ω ∩ uncovOf F
    have hE_bad_sub_U : E_bad ⊆ uncovOf F := Finset.inter_subset_right
    have hE_bad_sub_del : E_bad ⊆ rawEdges A ω \ E_purged := by
      intro x hx
      rcases Finset.mem_inter.mp hx with ⟨hxRaw, hxUnc⟩
      refine Finset.mem_sdiff.mpr ⟨hxRaw, ?_⟩
      intro hxPurged
      rw [hE_eq_biI, Finset.mem_biUnion] at hxPurged
      rcases hxPurged with ⟨c, _, hxIc⟩
      have hxCont : x ∈ contOf (F c) := (hF_spec c).2.2.1 hxIc
      have hxInBi : x ∈ Finset.univ.biUnion (fun c' => contOf (F c')) :=
        Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ c, hxCont⟩
      exact (Finset.mem_sdiff.mp hxUnc).2 hxInBi
    have hE_bad_card : E_bad.card ≤ B_del :=
      (Finset.card_le_card hE_bad_sub_del).trans hdel_ω
    have hF_raw : Finset.univ.biUnion F ∪ E_bad ⊆ rawEdges A ω := by
      refine Finset.union_subset ?_ Finset.inter_subset_left
      intro x hx
      rcases Finset.mem_biUnion.mp hx with ⟨c, _, hxFc⟩
      have hxIc : x ∈ I c := (hF_spec c).1 hxFc
      have hxPurged : x ∈ E_purged := by
        rw [hE_eq_biI]; exact Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ c, hxIc⟩
      exact Finset.sdiff_subset hxPurged
    have hZ_disj : Disjoint (uncovOf F \ E_bad) (rawEdges A ω) := by
      rw [Finset.disjoint_left]
      intro x hxZ hxRaw
      rcases Finset.mem_sdiff.mp hxZ with ⟨hxUnc, hxNotBad⟩
      exact hxNotBad (Finset.mem_inter.mpr ⟨hxRaw, hxUnc⟩)
    exact ⟨F, hF_valid, E_bad,
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hE_bad_sub_U, hE_bad_card⟩,
      hF_raw, hZ_disj⟩

  let cylSet : (Fin r → Finset (Fin N₀)) → Finset (Fin N₀) → Finset (Fin N₀ → Fin m) := fun F E =>
    Finset.univ.filter (fun ω =>
      (Finset.univ.biUnion F ∪ E) ⊆ rawEdges A ω ∧
        Disjoint (uncovOf F \ E) (rawEdges A ω))

  have hstep1 : (badRamsey.card : ℚ) ≤
      ∑ F ∈ validTuples,
        ∑ E ∈ (uncovOf F).powerset.filter (fun E => E.card ≤ B_del),
          ((cylSet F E).card : ℚ) := by
    apply card_le_double_sum_of_witness badRamsey validTuples
      (fun F => (uncovOf F).powerset.filter (fun E => E.card ≤ B_del)) cylSet
    intro ω hω
    obtain ⟨F, hF, E, hE, h1, h2⟩ := hbadRamsey_witness ω hω
    exact ⟨F, hF, E, hE, Finset.mem_filter.mpr ⟨Finset.mem_univ ω, h1, h2⟩⟩

  -- Evaluate each cylinder size via `card_grid_cylinder` and bound the inner sum over `E` via `sum_tail_subsets_le`!
  have hinner_F : ∀ F ∈ validTuples,
      (∑ E ∈ (uncovOf F).powerset.filter (fun E => E.card ≤ B_del),
        (((Finset.univ : Finset (Fin N₀ → Fin m)).filter (fun ω =>
          (Finset.univ.biUnion F ∪ E) ⊆ rawEdges A ω ∧
            Disjoint (uncovOf F \ E) (rawEdges A ω))).card : ℚ)) ≤
      (m : ℚ) ^ N₀ * ((2 : ℚ) ^ B_del * (1 - q / 2) ^ U_min) * ∏ c : Fin r, q ^ (F c).card := by
    intro F hF
    rcases (Finset.mem_filter.mp hF).2 with ⟨hF_disj, hU_ge⟩
    have hbiF_disj_U : Disjoint (Finset.univ.biUnion F) (uncovOf F) := by
      rw [Finset.disjoint_left]
      intro x hxBiF hxUnc
      rcases Finset.mem_biUnion.mp hxBiF with ⟨c, _, hxFc⟩
      have hxCont : x ∈ contOf (F c) := Finset.mem_union_right _ hxFc
      have hxBiCont : x ∈ Finset.univ.biUnion (fun c' => contOf (F c')) :=
        Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ c, hxCont⟩
      exact (Finset.mem_sdiff.mp hxUnc).2 hxBiCont
    have hbiF_card : (Finset.univ.biUnion F).card = ∑ c : Fin r, (F c).card :=
      disjoint_biUnion_card_eq Finset.univ F (fun c₁ _ c₂ _ hne => hF_disj c₁ c₂ hne)
    have hq_prod : q ^ (Finset.univ.biUnion F).card = ∏ c : Fin r, q ^ (F c).card := by
      rw [hbiF_card, Finset.prod_pow_eq_pow_sum]
    have hcyl_sum :
        (∑ E ∈ (uncovOf F).powerset.filter (fun E => E.card ≤ B_del),
          (((Finset.univ : Finset (Fin N₀ → Fin m)).filter (fun ω =>
            (Finset.univ.biUnion F ∪ E) ⊆ rawEdges A ω ∧
              Disjoint (uncovOf F \ E) (rawEdges A ω))).card : ℚ)) =
        ((m : ℚ) ^ N₀ * ∏ c : Fin r, q ^ (F c).card) *
          ∑ E ∈ (uncovOf F).powerset.filter (fun E => E.card ≤ B_del),
            q ^ E.card * (1 - q) ^ (uncovOf F \ E).card := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun E hE => ?_)
      have hEU : E ⊆ uncovOf F := Finset.mem_powerset.mp (Finset.mem_filter.mp hE).1
      have hd_FE : Disjoint (Finset.univ.biUnion F) E :=
        Disjoint.mono_right hEU hbiF_disj_U
      have hd_PZ : Disjoint (Finset.univ.biUnion F ∪ E) (uncovOf F \ E) := by
        rw [Finset.disjoint_union_left]
        exact ⟨Disjoint.mono_right Finset.sdiff_subset hbiF_disj_U, Finset.sdiff_disjoint.symm⟩
      have hcyl := card_grid_cylinder (N₀ := N₀) (m := m) hAm (by omega)
        (Finset.univ.biUnion F ∪ E) (uncovOf F \ E) hd_PZ
      rw [hcyl, Finset.card_union_of_disjoint hd_FE, pow_add]
      change (m : ℚ) ^ N₀ * (q ^ (Finset.univ.biUnion F).card * q ^ E.card) *
          (1 - q) ^ (uncovOf F \ E).card = _
      rw [hq_prod]
      ring
    rw [hcyl_sum]
    have htail := sum_tail_subsets_le (uncovOf F) B_del (le_of_lt hq_pos) hq_le1
    have h1q2_nn : 0 ≤ 1 - q / 2 := by linarith
    have hpow_mono : (1 - q / 2) ^ (uncovOf F).card ≤ (1 - q / 2) ^ U_min :=
      pow_le_pow_of_le_one h1q2_nn (by linarith) hU_ge
    have htail' : (∑ E ∈ (uncovOf F).powerset.filter (fun E => E.card ≤ B_del),
        q ^ E.card * (1 - q) ^ (uncovOf F \ E).card) ≤
        (2 : ℚ) ^ B_del * (1 - q / 2) ^ U_min :=
      htail.trans (mul_le_mul_of_nonneg_left hpow_mono (by positivity))
    have hprod_F_nn : 0 ≤ ∏ c : Fin r, q ^ (F c).card :=
      rat_prod_nonneg Finset.univ _ (fun _ _ => pow_nonneg (le_of_lt hq_pos) _)
    calc ((m : ℚ) ^ N₀ * ∏ c : Fin r, q ^ (F c).card) *
          (∑ E ∈ (uncovOf F).powerset.filter (fun E => E.card ≤ B_del),
            q ^ E.card * (1 - q) ^ (uncovOf F \ E).card)
        ≤ ((m : ℚ) ^ N₀ * ∏ c : Fin r, q ^ (F c).card) *
            ((2 : ℚ) ^ B_del * (1 - q / 2) ^ U_min) :=
          mul_le_mul_of_nonneg_left htail' (mul_nonneg (by positivity) hprod_F_nn)
      _ = (m : ℚ) ^ N₀ * ((2 : ℚ) ^ B_del * (1 - q / 2) ^ U_min) * ∏ c : Fin r, q ^ (F c).card := by ring

  -- Sum over `F ∈ validTuples ⊆ tupleSpace`, factor out `(∑_{Fc ∈ smallSets} q^|Fc|)^r`, and apply Bernstein + block decay!
  let lam : ℚ := (lam_nat : ℚ)
  have hlam1 : (1 : ℚ) ≤ lam := by
    change ((1 : ℕ) : ℚ) ≤ (lam_nat : ℚ)
    exact Nat.cast_le.mpr hlam_ge1
  have hsum_tuples : (∑ F ∈ validTuples, ∏ c : Fin r, q ^ (F c).card) ≤
      lam ^ (r * L) * (1 + q / lam) ^ (r * N₀) := by
    calc (∑ F ∈ validTuples, ∏ c : Fin r, q ^ (F c).card)
        ≤ ∑ F ∈ tupleSpace, ∏ c : Fin r, q ^ (F c).card :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => rat_prod_nonneg Finset.univ _ (fun _ _ => pow_nonneg (le_of_lt hq_pos) _))
      _ = (∑ Fc ∈ smallSets, q ^ Fc.card) ^ r := sum_pi_pow_eq r smallSets (fun Fc => q ^ Fc.card)
      _ ≤ (lam ^ L * (1 + q / lam) ^ N₀) ^ r :=
          pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => by positivity))
            (sum_pow_card_le_bernstein N₀ L (le_of_lt hq_pos) hlam1) r
      _ = lam ^ (r * L) * (1 + q / lam) ^ (r * N₀) := by
          rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm L r, mul_comm N₀ r]

  have h1q2_pow_nn : 0 ≤ (1 - q / 2) ^ U_min := pow_nonneg (by linarith) _
  have hcoef_nn : 0 ≤ (m : ℚ) ^ N₀ * ((2 : ℚ) ^ B_del * (1 - q / 2) ^ U_min) :=
    mul_nonneg (by positivity) (mul_nonneg (by positivity) h1q2_pow_nn)
  have htot_bound1 : (badRamsey.card : ℚ) ≤
      (m : ℚ) ^ N₀ * ((2 : ℚ) ^ B_del * lam ^ (r * L) *
        ((1 + q / lam) ^ (r * N₀) * (1 - q / 2) ^ U_min)) := by
    have ha : (badRamsey.card : ℚ) ≤
        ∑ F ∈ validTuples,
          (m : ℚ) ^ N₀ * ((2 : ℚ) ^ B_del * (1 - q / 2) ^ U_min) * ∏ c : Fin r, q ^ (F c).card :=
      hstep1.trans (Finset.sum_le_sum hinner_F)
    have hb : (∑ F ∈ validTuples,
        (m : ℚ) ^ N₀ * ((2 : ℚ) ^ B_del * (1 - q / 2) ^ U_min) * ∏ c : Fin r, q ^ (F c).card) =
        ((m : ℚ) ^ N₀ * ((2 : ℚ) ^ B_del * (1 - q / 2) ^ U_min)) *
          ∑ F ∈ validTuples, ∏ c : Fin r, q ^ (F c).card :=
      (Finset.mul_sum _ _ _).symm
    have hc : ((m : ℚ) ^ N₀ * ((2 : ℚ) ^ B_del * (1 - q / 2) ^ U_min)) *
        (∑ F ∈ validTuples, ∏ c : Fin r, q ^ (F c).card) ≤
        ((m : ℚ) ^ N₀ * ((2 : ℚ) ^ B_del * (1 - q / 2) ^ U_min)) *
          (lam ^ (r * L) * (1 + q / lam) ^ (r * N₀)) :=
      mul_le_mul_of_nonneg_left hsum_tuples hcoef_nn
    let X1 := (m : ℚ) ^ N₀
    let X2 := (2 : ℚ) ^ B_del
    let X3 := (1 - q / 2) ^ U_min
    let X4 := lam ^ (r * L)
    let X5 := (1 + q / lam) ^ (r * N₀)
    have hd : (X1 * (X2 * X3)) * (X4 * X5) = X1 * (X2 * X4 * (X5 * X3)) := by ring
    exact ha.trans (hb.trans_le (hc.trans_eq hd))

  have hN₀_le_DU_Umin : N₀ ≤ D_U * U_min := nat_le_du_ceil_div N₀ D_U hDU_pos
  have hprod_half : (2 : ℚ) ^ B_del * lam ^ (r * L) *
      ((1 + q / lam) ^ (r * N₀) * (1 - q / 2) ^ U_min) ≤ 1 / 2 :=
    combine_prob_factors hr hDU_pos hA_pos hKm_pos hN₀_le_DU_Umin hN₀_ge hL_le hBdel_le_m3 hA_ge

  calc (badRamsey.card : ℚ)
      ≤ (m : ℚ) ^ N₀ * ((2 : ℚ) ^ B_del * lam ^ (r * L) *
          ((1 + q / lam) ^ (r * N₀) * (1 - q / 2) ^ U_min)) := htot_bound1
    _ ≤ (m : ℚ) ^ N₀ * (1 / 2 : ℚ) := mul_le_mul_of_nonneg_left hprod_half (by positivity)
    _ = (1 / 2 : ℚ) * (m : ℚ) ^ N₀ := by ring

/-- **Main Finite Sparse Triangle-Ramsey Theorem**:
For every `r ≥ 1` and `B ≥ 4`, there exists a finite simple graph `W : FiniteGraph` such that:
1. `ForcesMonoTriangle W.graph (Fin r)` (`W → (K₃)²_r`), and
2. `∀ S : Finset (Fin W.verts), 4 ≤ S.card → S.card ≤ B → edgesInside W.graph S ≤ 2 * S.card - 3`! -/
theorem exists_locally_sparse_triangle_ramsey (r B : ℕ) (hr : 1 ≤ r) (hB : 4 ≤ B) :
    ∃ W : FiniteGraph,
      ForcesMonoTriangle W.graph (Fin r) ∧
      ∀ S : Finset (Fin W.verts), 4 ≤ S.card → S.card ≤ B →
        edgesInside W.graph S ≤ 2 * S.card - 3 := by
  let R := ramseyBound r
  have hR3 : 3 ≤ R := ramseyBound_ge_three hr
  let D_U : ℕ := 2 * R.choose 2
  have hDU_pos : 1 ≤ D_U := by
    have : 1 ≤ R.choose 2 := Nat.choose_pos (by omega)
    dsimp [D_U]; omega
  let D_tri : ℕ := 4 * r * R.choose 3
  let T : ℕ := 3 * (⌈1 / shrinkDelta 2 (3 / (1 / (D_tri : ℚ)))⌉₊ + 1)
  let lam_nat : ℕ := 8 * r * D_U
  let A : ℕ := 128 * D_U * (3 * r * T * lam_nat + 2)
  have hA_pos : 1 ≤ A := by
    have : 1 ≤ 3 * r * T * lam_nat + 2 := by omega
    dsimp [A]; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  let C_obs : ℕ := ⌈((B + 1 : ℕ) : ℚ) * (2 : ℚ) ^ (B * B) *
    ((3 : ℚ) * ((A + 1 : ℕ) : ℚ) ^ 2) ^ B⌉₊ + 1
  let K_m : ℕ := R + 4 * B * C_obs + 18 * T * D_tri + 2
  have hKm_pos : 1 ≤ K_m := by dsimp [K_m]; omega
  let m : ℕ := 8 * A * K_m
  have hm1 : 1 ≤ m := by
    calc 1 ≤ 8 * 1 * 1 := by decide
      _ ≤ 8 * A * K_m := Nat.mul_le_mul (Nat.mul_le_mul_left 8 hA_pos) hKm_pos
  have hAm : A ≤ m := by
    calc A = A * 1 := (mul_one A).symm
      _ ≤ A * (8 * K_m) := Nat.mul_le_mul_left A (by omega)
      _ = 8 * A * K_m := by ring
  let n : ℕ := m ^ 2 + 2
  let N₀ : ℕ := n.choose 2
  have hMarkov := card_many_obstructions_lt_half (m := m) (B := B) (A := A) hm1 hB hAm
  let badObs : Finset (Fin N₀ → Fin m) :=
    Finset.univ.filter (fun ω =>
      2 * C_obs * m ^ 2 < ((denseObstructions n B).filter (fun D => D ⊆ rawEdges A ω)).card)
  let B_del : ℕ := 4 * B * C_obs * m ^ 2
  let badRamsey : Finset (Fin N₀ → Fin m) :=
    Finset.univ.filter (fun ω =>
      (rawEdges A ω \ purgeDenseObstructions n B (rawEdges A ω)).card ≤ B_del ∧
      ¬ForcesMonoTriangle
        (graphOfEdgeIndices n (purgeDenseObstructions n B (rawEdges A ω))) (Fin r))
  have h8A_ge1 : 1 ≤ 8 * A := by omega
  have hR_le_m : R ≤ 8 * A * K_m := by
    calc R ≤ K_m := by dsimp [K_m]; omega
      _ = 1 * K_m := (one_mul K_m).symm
      _ ≤ (8 * A) * K_m := Nat.mul_le_mul_right K_m h8A_ge1
  have h18_le_m : 18 * T * D_tri ≤ 8 * A * K_m := by
    calc 18 * T * D_tri ≤ K_m := by dsimp [K_m]; omega
      _ = 1 * K_m := (one_mul K_m).symm
      _ ≤ (8 * A) * K_m := Nat.mul_le_mul_right K_m h8A_ge1
  have hm_ge2 : 2 ≤ 8 * A * K_m := by
    calc 2 ≤ K_m := by dsimp [K_m]; omega
      _ = 1 * K_m := (one_mul K_m).symm
      _ ≤ (8 * A) * K_m := Nat.mul_le_mul_right K_m h8A_ge1
  have hBdel_le_m3 : B_del ≤ m ^ 3 := by
    have h4BC_le_m : 4 * B * C_obs ≤ m := by
      calc 4 * B * C_obs ≤ K_m := by dsimp [K_m]; omega
        _ = 1 * K_m := (one_mul K_m).symm
        _ ≤ (8 * A) * K_m := Nat.mul_le_mul_right K_m h8A_ge1
    calc B_del = (4 * B * C_obs) * m ^ 2 := rfl
      _ ≤ m * m ^ 2 := Nat.mul_le_mul_right (m ^ 2) h4BC_le_m
      _ = m ^ 3 := by ring
  have hbadRam_le := card_badRamsey_le_half (B := B) hr hA_pos hKm_pos
    (le_refl T) (le_refl A) hR_le_m h18_le_m hm_ge2 hBdel_le_m3
  have hbadObs_lt : (badObs.card : ℚ) < (1 / 2 : ℚ) * (m : ℚ) ^ N₀ := hMarkov.1
  have hunion_lt : ((badObs ∪ badRamsey).card : ℚ) < (m : ℚ) ^ N₀ := by
    have hu_nat : (badObs ∪ badRamsey).card ≤ badObs.card + badRamsey.card :=
      Finset.card_union_le _ _
    have hu_q : ((badObs ∪ badRamsey).card : ℚ) ≤ (badObs.card : ℚ) + (badRamsey.card : ℚ) := by
      exact_mod_cast hu_nat
    dsimp only at hbadRam_le
    linarith
  have huniv_card : ((Finset.univ : Finset (Fin N₀ → Fin m)).card : ℚ) = (m : ℚ) ^ N₀ := by
    simp [Fintype.card_pi]
  have hstrict_card : (badObs ∪ badRamsey).card < (Finset.univ : Finset (Fin N₀ → Fin m)).card := by
    rw [← @Nat.cast_lt ℚ, huniv_card]
    exact hunion_lt
  have hex_good : ∃ ω₀ ∈ (Finset.univ : Finset (Fin N₀ → Fin m)), ω₀ ∉ badObs ∪ badRamsey := by
    by_contra! hall
    exact not_le_of_gt hstrict_card (Finset.card_le_card hall)
  obtain ⟨ω₀, _, hnot_bad⟩ := hex_good
  rw [Finset.mem_union, not_or] at hnot_bad
  rcases hnot_bad with ⟨hnot_obs, hnot_ram⟩
  have hdel_ω₀ : (rawEdges A ω₀ \ purgeDenseObstructions n B (rawEdges A ω₀)).card ≤ B_del :=
    hMarkov.2 ω₀ hnot_obs
  have hram : ForcesMonoTriangle
      (graphOfEdgeIndices n (purgeDenseObstructions n B (rawEdges A ω₀))) (Fin r) := by
    by_contra hfail
    exact hnot_ram (Finset.mem_filter.mpr ⟨Finset.mem_univ ω₀, hdel_ω₀, hfail⟩)
  refine ⟨⟨n, graphOfEdgeIndices n (purgeDenseObstructions n B (rawEdges A ω₀))⟩, hram, ?_⟩
  intro S hS4 hSB
  exact purgeDenseObstructions_sparse n B (rawEdges A ω₀) S hS4 hSB

/-- **Finite Core Avoidance Theorem**:
For every `r ≥ 1` and every finite family `ℱ : Finset FiniteGraph` of finite 2-Ramsey graphs
(`∀ M ∈ ℱ, ForcesMonoTriangle M.graph (Fin 2)`), there exists `W : FiniteGraph` such that:
1. `ForcesMonoTriangle W.graph (Fin r)` (`W → (K₃)²_r`), and
2. `∀ M ∈ ℱ, ¬EmbedsInto M W`! -/
theorem exists_ramsey_avoiding_family (r : ℕ) (hr : 1 ≤ r) (ℱ : Finset FiniteGraph)
    (hℱ : ∀ M ∈ ℱ, ForcesMonoTriangle M.graph (Fin 2)) :
    ∃ W : FiniteGraph,
      ForcesMonoTriangle W.graph (Fin r) ∧
      ∀ M ∈ ℱ, ¬EmbedsInto M W := by
  -- Set `B := 4 + ∑ M ∈ ℱ, M.verts` so `4 ≤ B` and `M.verts ≤ B` for every `M ∈ ℱ`!
  let B : ℕ := 4 + ∑ M ∈ ℱ, M.verts
  obtain ⟨W, hW_ramsey, hW_sparse⟩ := exists_locally_sparse_triangle_ramsey r B hr (by omega)
  refine ⟨W, hW_ramsey, ?_⟩
  intro M hM_mem ⟨φ, hφ_inj, hφ_adj⟩
  -- By `exists_dense_four_plus_subset`, `M` contains a subset `S ⊆ Fin M.verts` with `4 ≤ S.card`
  -- and `2 * S.card - 2 ≤ edgesInside M.graph S`!
  obtain ⟨S, hS4, hS_dense⟩ := exists_dense_four_plus_subset (hℱ M hM_mem)
  -- Push `S` forward along `φ` into `Fin W.verts` via order-independent `Finset.map`!
  let φ_emb : Fin M.verts ↪ Fin W.verts := ⟨φ, hφ_inj⟩
  have himg_eq_map : @Finset.image _ _ (Classical.decEq _) φ S = S.map φ_emb := by
    ext x; simp [φ_emb]
  have hedges_push : edgesInside M.graph S ≤ edgesInside W.graph (S.map φ_emb) := by
    rw [← himg_eq_map]
    exact edgesInside_le_of_emb φ hφ_inj hφ_adj S
  have hS'_card : (S.map φ_emb).card = S.card := Finset.card_map φ_emb
  have hM_le_B : M.verts ≤ B := by
    have hle_sum : M.verts ≤ ∑ M' ∈ ℱ, M'.verts :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) hM_mem
    dsimp [B]; omega
  have hS_le_M : S.card ≤ M.verts := by
    have h := Finset.card_le_univ S; simpa using h
  have hW_S' := hW_sparse (S.map φ_emb) (by omega) (by omega)
  omega

end Erdos638

-- ============================================================================
-- Section from Compactness.lean
-- ============================================================================

/-!
# Clean-Room Ultrafilter Triangle-Coloring Compactness & Block-Disjointness Obstruction

In pure ZFC, we construct a sequence of finite graphs `blockGraph : ℕ → FiniteGraph` and prove:

1. **Ultrafilter Triangle-Coloring Compactness (`exists_finite_induced_two_ramsey`)**:
   If `G : SimpleGraph V` (on an arbitrary type `V`) satisfies `ForcesMonoTriangle G (Fin 2)`,
   then some finite subset `S : Finset V` already induces a finite graph `H` satisfying
   `ForcesMonoTriangle H.graph (Fin 2)`.
   *Proof*: Otherwise, for every `S : Finset V` we may choose a triangle-free 2-coloring `c_S` of `G[S]`.
   Extend `Filter.atTop : Filter (Finset V)` to an ultrafilter `𝒰 : Ultrafilter (Finset V)` and set
   `col e = 1` iff `{S | c_S e = 1} ∈ 𝒰`. On any triangle `{x, y, z}` of `G`, intersecting `{S | {x,y,z} ⊆ S} ∈ 𝒰`
   with the three ultrafilter color sets produces a single finite set `S ⊇ {x, y, z}` on which `c_S`
   makes `{x, y, z}` monochromatic — contradiction!

2. **Recursive Disjoint-Core Block Sequence (`blockGraph : ℕ → FiniteGraph`)**:
   Using `exists_ramsey_avoiding_family`, we recursively select `blockGraph k` (`k : ℕ`) so that:
   - `ForcesMonoTriangle (blockGraph k).graph (Fin (k + 2))` (`W_k → (K₃)²_{k+2}`), and
   - `blockGraph (k + 1)` avoids ALL minimal 2-Ramsey cores that embed into `blockGraph 0, ..., blockGraph k`!

3. **Age Obstruction Theorem (`finite_color_obstruction_ordinary` & `finite_color_obstruction_induced`)**:
   Let `𝒮_ord` (resp. `𝒮_ind`) be the set of all finite graphs embedding as ordinary (resp. induced)
   subgraphs into some `blockGraph k`. For ANY host graph `G : SimpleGraph V` (finite or infinite,
   in ANY universe) with `AllFiniteSubgraphsIn G 𝒮_ord` (or `AllFiniteInducedSubgraphsIn G 𝒮_ind`),
   there exists a FINITE number `m : ℕ` (`1 ≤ m`) such that `¬ForcesMonoTriangle G (Fin m)`!
   Consequently, for **every infinite cardinal `κ`** (and every infinite palette `C`),
   `¬ForcesMonoTriangle G C`!
-/

namespace Erdos638

open scoped Classical BigOperators
open Filter

/-! ## 1. Induced `FiniteGraph` on a `Finset V` & Ultrafilter Compactness -/

/-- Canonical `FiniteGraph` induced by `G : SimpleGraph V` on a finite vertex subset `S : Finset V`. -/
noncomputable def inducedFiniteGraph {V : Type*} (G : SimpleGraph V) (S : Finset V) :
    Σ' (H : FiniteGraph), ∃ φ : Fin H.verts → V,
      Function.Injective φ ∧
      (∀ i, φ i ∈ S) ∧
      (∀ w ∈ S, ∃ i, φ i = w) ∧
      (∀ i j, H.graph.Adj i j ↔ G.Adj (φ i) (φ j)) := by
  let eqv : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let φ : Fin S.card → V := fun i => (eqv i).1
  have hφ_inj : Function.Injective φ := Subtype.val_injective.comp eqv.injective
  let H : FiniteGraph := ⟨S.card, SimpleGraph.comap φ G⟩
  refine ⟨H, φ, hφ_inj, fun i => (eqv i).2, ?_, fun i j => ?_⟩
  · intro w hw
    exact ⟨eqv.symm ⟨w, hw⟩, by simp [φ]⟩
  · simp [H]

/-- **Ultrafilter Compactness for 2-Color Triangle Forcing**:
If `ForcesMonoTriangle G (Fin 2)` holds on `G : SimpleGraph V`, then some finite induced subgraph
`H : FiniteGraph` of `G` already satisfies `ForcesMonoTriangle H.graph (Fin 2)`! -/
theorem exists_finite_induced_two_ramsey {V : Type*} {G : SimpleGraph V}
    (hG : ForcesMonoTriangle G (Fin 2)) :
    ∃ (H : FiniteGraph) (φ : Fin H.verts → V),
      Function.Injective φ ∧
      (∀ i j, H.graph.Adj i j ↔ G.Adj (φ i) (φ j)) ∧
      ForcesMonoTriangle H.graph (Fin 2) := by
  by_contra! hnone
  -- For every `S : Finset V`, its induced finite graph `H_S` does NOT force a monochromatic triangle under 2 colors!
  have hex_local : ∀ S : Finset V,
      ∃ c : Sym2 V → Fin 2, ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S,
        G.Adj x y → G.Adj y z → G.Adj x z →
          ¬(c s(x, y) = c s(y, z) ∧ c s(y, z) = c s(x, z)) := by
    intro S
    let pack := inducedFiniteGraph G S
    let H := pack.1
    obtain ⟨φ, hφ_inj, hφ_inS, hφ_surjS, hφ_adj⟩ := pack.2
    have hnotH : ¬ForcesMonoTriangle H.graph (Fin 2) :=
      fun hF => hnone H φ hφ_inj hφ_adj hF
    rw [forcesMonoTriangle_iff_sym2] at hnotH
    have hex_cH : ∃ cH : Sym2 (Fin H.verts) → Fin 2, ¬HasMonoTriangle H.graph cH := by
      by_contra! hall
      exact hnotH hall
    obtain ⟨cH, hcH⟩ := hex_cH
    -- Extend `cH` to `Sym2 V → Fin 2` using `hφ_surjS` on `S`!
    let invS : (w : V) → w ∈ S → Fin H.verts := fun w hw => Classical.choose (hφ_surjS w hw)
    have hinvS_eq : ∀ w (hw : w ∈ S), φ (invS w hw) = w :=
      fun w hw => Classical.choose_spec (hφ_surjS w hw)
    let c : Sym2 V → Fin 2 :=
      Sym2.lift ⟨fun x y =>
        if hx : x ∈ S then
          if hy : y ∈ S then cH s(invS x hx, invS y hy) else 0
        else 0, by
          intro x y
          by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> simp [hx, hy, Sym2.eq_swap]⟩
    refine ⟨c, ?_⟩
    intro x hx y hy z hz hab hbc hac ⟨h1, h2⟩
    let ix := invS x hx
    let iy := invS y hy
    let iz := invS z hz
    have hix : φ ix = x := hinvS_eq x hx
    have hiy : φ iy = y := hinvS_eq y hy
    have hiz : φ iz = z := hinvS_eq z hz
    have hc_xy : c s(x, y) = cH s(ix, iy) := by simp [c, hx, hy, ix, iy]
    have hc_yz : c s(y, z) = cH s(iy, iz) := by simp [c, hy, hz, iy, iz]
    have hc_xz : c s(x, z) = cH s(ix, iz) := by simp [c, hx, hz, ix, iz]
    apply hcH
    refine ⟨ix, iy, iz,
      (hφ_adj ix iy).mpr (by rwa [hix, hiy]),
      (hφ_adj iy iz).mpr (by rwa [hiy, hiz]),
      (hφ_adj ix iz).mpr (by rwa [hix, hiz]),
      by rw [← hc_xy, ← hc_yz]; exact h1,
      by rw [← hc_yz, ← hc_xz]; exact h2⟩
  let locCol : Finset V → Sym2 V → Fin 2 := fun S => Classical.choose (hex_local S)
  have hloc_spec := fun S => Classical.choose_spec (hex_local S)
  -- Extend `Filter.atTop : Filter (Finset V)` (which is `NeBot` since `Finset V` is directed/semilatticeSup!)
  -- to an ultrafilter `𝒰 : Ultrafilter (Finset V)`!
  let 𝒰 : Ultrafilter (Finset V) := Ultrafilter.of (Filter.atTop : Filter (Finset V))
  have h𝒰_le : (𝒰 : Filter (Finset V)) ≤ Filter.atTop := Ultrafilter.of_le Filter.atTop
  -- Define global coloring `col : Sym2 V → Fin 2` along `𝒰`!
  let col : Sym2 V → Fin 2 := fun e =>
    if {S : Finset V | locCol S e = 1} ∈ 𝒰 then 1 else 0
  have hcol_ev : ∀ e : Sym2 V, {S : Finset V | locCol S e = col e} ∈ (𝒰 : Filter (Finset V)) := by
    intro e
    dsimp only [col]
    by_cases h1 : {S : Finset V | locCol S e = 1} ∈ 𝒰
    · rw [if_pos h1]; exact h1
    · rw [if_neg h1]
      -- Since `𝒰` is an ultrafilter and `Fin 2` has only `0` and `1`, `{S | locCol S e ≠ 1} ∈ 𝒰`!
      have hcompl : {S : Finset V | locCol S e = 1}ᶜ ∈ 𝒰 :=
        Ultrafilter.compl_mem_iff_notMem.mpr h1
      apply Filter.mem_of_superset hcompl
      intro S hS
      have hne1 : locCol S e ≠ 1 := hS
      have hv := (locCol S e).isLt
      have hval_ne : (locCol S e).val ≠ 1 := fun h => hne1 (Fin.ext h)
      ext; simp; omega
  rw [forcesMonoTriangle_iff_sym2] at hG
  obtain ⟨x, y, z, hab, hbc, hac, hm1, hm2⟩ := hG col
  have hxyz_atTop : {S : Finset V | ({x, y, z} : Finset V) ⊆ S} ∈ (Filter.atTop : Filter (Finset V)) :=
    Filter.mem_atTop ({x, y, z} : Finset V)
  have hxyz_𝒰 : {S : Finset V | ({x, y, z} : Finset V) ⊆ S} ∈ (𝒰 : Filter (Finset V)) :=
    h𝒰_le hxyz_atTop
  have hinter : ({S : Finset V | ({x, y, z} : Finset V) ⊆ S} ∩
      ({S : Finset V | locCol S s(x, y) = col s(x, y)} ∩
        ({S : Finset V | locCol S s(y, z) = col s(y, z)} ∩
          {S : Finset V | locCol S s(x, z) = col s(x, z)}))) ∈ (𝒰 : Filter (Finset V)) :=
    Filter.inter_mem hxyz_𝒰 (Filter.inter_mem (hcol_ev s(x, y))
      (Filter.inter_mem (hcol_ev s(y, z)) (hcol_ev s(x, z))))
  obtain ⟨S₀, hS₀_sub, hc_ab, hc_bc, hc_ac⟩ := Filter.nonempty_of_mem hinter
  have hxS₀ : x ∈ S₀ := hS₀_sub (by simp)
  have hyS₀ : y ∈ S₀ := hS₀_sub (by simp)
  have hzS₀ : z ∈ S₀ := hS₀_sub (by simp)
  have heq_ab : locCol S₀ s(x, y) = col s(x, y) := hc_ab
  have heq_bc : locCol S₀ s(y, z) = col s(y, z) := hc_bc
  have heq_ac : locCol S₀ s(x, z) = col s(x, z) := hc_ac
  have hspec₀ : ¬(locCol S₀ s(x, y) = locCol S₀ s(y, z) ∧ locCol S₀ s(y, z) = locCol S₀ s(x, z)) :=
    hloc_spec S₀ x hxS₀ y hyS₀ z hzS₀ hab hbc hac
  exact hspec₀ ⟨by rw [heq_ab, heq_bc, hm1], by rw [heq_bc, heq_ac, hm2]⟩

/-! ## 2. Enumeration of All `FiniteGraph`s up to Vertex Bound `N` & Block Sequence -/

/-- Finite `Finset` of ALL canonical `FiniteGraph`s `⟨v, G⟩` with `v ≤ N` and `G → (K₃)²_2`!
Notice that for fixed `v : ℕ`, `SimpleGraph (Fin v)` is a `Fintype`! -/
noncomputable def twoRamseyGraphsUpTo (N : ℕ) : Finset FiniteGraph :=
  (Finset.range (N + 1)).biUnion (fun v =>
    ((Finset.univ : Finset (SimpleGraph (Fin v))).filter
      (fun G => ForcesMonoTriangle G (Fin 2))).image (fun G => ⟨v, G⟩))

lemma mem_twoRamseyGraphsUpTo {N : ℕ} {M : FiniteGraph} :
    M ∈ twoRamseyGraphsUpTo N ↔ M.verts ≤ N ∧ ForcesMonoTriangle M.graph (Fin 2) := by
  rcases M with ⟨v, G⟩
  unfold twoRamseyGraphsUpTo
  simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨w, hw, G', hG', heq⟩
    cases heq
    exact ⟨by omega, hG'⟩
  · rintro ⟨hv, hG⟩
    exact ⟨v, by omega, G, hG, rfl⟩

/-- Recursive construction of the block prefix `blockPrefix k : Fin (k + 1) → FiniteGraph`?
Even simpler: define `blockList : ℕ → List FiniteGraph` by recursion on `k`:
at step `k`, collect `ℱ_k := twoRamseyGraphsUpTo (max_{W ∈ blockList k} W.verts)` — wait:
ANY 2-Ramsey graph `M` that embeds into some earlier block `W ∈ blockList k` MUST satisfy
`M.verts ≤ W.verts ≤ maxVerts`!!
WAIT A SECOND!! STOP AND ADMIRE THAT SIMPLICITY!!
We don't even need to filter by "minimal 2-Ramsey cores of earlier blocks" during recursion —
if `blockGraph (k + 1)` avoids **EVERY** 2-Ramsey graph `M` of order `M.verts ≤ max_{i ≤ k} (blockGraph i).verts`,
then in particular NO minimal 2-Ramsey core `M` embedding into ANY `blockGraph i` (`i ≤ k`) can
EVER embed into `blockGraph (k + 1)`!! -/
noncomputable def blockList : ℕ → List FiniteGraph
  | 0 => []
  | k + 1 =>
    let prev := blockList k
    let maxV : ℕ := (prev.map FiniteGraph.verts).foldr max 0
    let ℱ : Finset FiniteGraph := twoRamseyGraphsUpTo maxV
    have hℱ : ∀ M ∈ ℱ, ForcesMonoTriangle M.graph (Fin 2) :=
      fun _ hM => (mem_twoRamseyGraphsUpTo.mp hM).2
    let W := Classical.choose (exists_ramsey_avoiding_family (k + 2) (by omega) ℱ hℱ)
    W :: prev

lemma blockList_length (k : ℕ) : (blockList k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [blockList, ih]

/-- `blockGraph k` (`k : ℕ`) is the `k`-th sparse triangle-Ramsey block (`W_k → (K₃)²_{k + 2}`). -/
noncomputable def blockGraph (k : ℕ) : FiniteGraph :=
  match blockList (k + 1) with
  | W :: _ => W
  | [] => ⟨0, ⊥⟩

lemma blockList_mem_iff : ∀ (n : ℕ) (G : FiniteGraph),
    G ∈ blockList n ↔ ∃ k < n, blockGraph k = G
  | 0, G => by simp [blockList]
  | n + 1, G => by
    have hcons : blockList (n + 1) = blockGraph n :: blockList n := rfl
    rw [hcons, List.mem_cons, blockList_mem_iff n G]
    constructor
    · rintro (rfl | ⟨k, hkn, rfl⟩)
      · exact ⟨n, Nat.lt_succ_self n, rfl⟩
      · exact ⟨k, Nat.lt_succ_of_lt hkn, rfl⟩
    · rintro ⟨k, hkn1, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hkn1 with hlt | rfl
      · exact Or.inr ⟨k, hlt, rfl⟩
      · exact Or.inl rfl

lemma blockGraph_ramsey (k : ℕ) : ForcesMonoTriangle (blockGraph k).graph (Fin (k + 2)) := by
  let prev := blockList k
  let maxV : ℕ := (prev.map FiniteGraph.verts).foldr max 0
  let ℱ : Finset FiniteGraph := twoRamseyGraphsUpTo maxV
  have hℱ : ∀ M ∈ ℱ, ForcesMonoTriangle M.graph (Fin 2) :=
    fun _ hM => (mem_twoRamseyGraphsUpTo.mp hM).2
  have hspec := Classical.choose_spec (exists_ramsey_avoiding_family (k + 2) (by omega) ℱ hℱ)
  have heq : blockGraph k = Classical.choose (exists_ramsey_avoiding_family (k + 2) (by omega) ℱ hℱ) := by
    unfold blockGraph blockList
    rfl
  rw [heq]
  exact hspec.1

/-- **Unique Block Property**:
If `M` is ANY finite 2-Ramsey graph (`ForcesMonoTriangle M.graph (Fin 2)`), `M` embeds into
AT MOST ONE block `blockGraph k` (`i ≠ j → EmbedsInto M (blockGraph i) → ¬EmbedsInto M (blockGraph j)`)! -/
lemma blockGraph_disjoint_two_ramsey {M : FiniteGraph}
    (hM : ForcesMonoTriangle M.graph (Fin 2)) {i j : ℕ} (hij : i ≠ j)
    (hi : EmbedsInto M (blockGraph i)) : ¬EmbedsInto M (blockGraph j) := by
  -- WLOG assume `i < j` (otherwise swap `i` and `j`)!
  suffices hlt_case : ∀ {a b : ℕ}, a < b → EmbedsInto M (blockGraph a) → ¬EmbedsInto M (blockGraph b) by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hlt_case hlt hi
    · intro hj
      exact hlt_case hgt hj hi
  intro a b hab ha
  cases b with
  | zero => omega
  | succ k =>
    let prev := blockList k
    let maxV : ℕ := (prev.map FiniteGraph.verts).foldr max 0
    let ℱ : Finset FiniteGraph := twoRamseyGraphsUpTo maxV
    have hℱ : ∀ M' ∈ ℱ, ForcesMonoTriangle M'.graph (Fin 2) :=
      fun _ hM' => (mem_twoRamseyGraphsUpTo.mp hM').2
    have hspec := Classical.choose_spec (exists_ramsey_avoiding_family (k + 2) (by omega) ℱ hℱ)
    have heq : blockGraph k = Classical.choose (exists_ramsey_avoiding_family (k + 2) (by omega) ℱ hℱ) := by
      unfold blockGraph blockList; rfl
    --Wait: `b = k + 1`, so `blockGraph b = blockGraph (k + 1)` uses `prev' = blockList (k + 1)`!
    let prev' := blockList (k + 1)
    let maxV' : ℕ := (prev'.map FiniteGraph.verts).foldr max 0
    let ℱ' : Finset FiniteGraph := twoRamseyGraphsUpTo maxV'
    have hℱ' : ∀ M' ∈ ℱ', ForcesMonoTriangle M'.graph (Fin 2) :=
      fun _ hM' => (mem_twoRamseyGraphsUpTo.mp hM').2
    have hspec' := Classical.choose_spec (exists_ramsey_avoiding_family (k + 3) (by omega) ℱ' hℱ')
    have heq' : blockGraph (k + 1) =
        Classical.choose (exists_ramsey_avoiding_family (k + 3) (by omega) ℱ' hℱ') := by
      unfold blockGraph blockList; rfl
    rw [heq']
    apply hspec'.2 M
    rw [mem_twoRamseyGraphsUpTo]
    refine ⟨?_, hM⟩
    -- Since `a < k + 1`, `blockGraph a ∈ prev' = blockList (k + 1)`, so `M.verts ≤ (blockGraph a).verts ≤ maxV'`!
    have hmem_prev' : blockGraph a ∈ prev' :=
      (blockList_mem_iff (k + 1) (blockGraph a)).mpr ⟨a, hab, rfl⟩
    have hle_maxV' : ∀ L : List FiniteGraph, ∀ X ∈ L,
        X.verts ≤ (L.map FiniteGraph.verts).foldr max 0 := by
      intro L
      induction L with
      | nil => simp
      | cons head tail ih =>
        intro X hX
        simp only [List.map_cons, List.foldr_cons]
        rcases List.mem_cons.mp hX with rfl | htail
        · exact le_max_left _ _
        · exact (ih X htail).trans (le_max_right _ _)
    exact ha.verts_le.trans (hle_maxV' prev' (blockGraph a) hmem_prev')

/-! ## 3. Hereditary Classes `hereditaryClassOrd` and `hereditaryClassInd` & Age Obstruction -/

/-- The ordinary-subgraph hereditary counterexample class `𝒮_ord`:
all `FiniteGraph`s that embed as ordinary subgraphs into some `blockGraph k` (`k : ℕ`). -/
def hereditaryClassOrd : Set FiniteGraph :=
  { H | ∃ k : ℕ, EmbedsInto H (blockGraph k) }

/-- The induced-subgraph hereditary counterexample class `𝒮_ind`:
all `FiniteGraph`s that embed as induced subgraphs into some `blockGraph k` (`k : ℕ`). -/
def hereditaryClassInd : Set FiniteGraph :=
  { H | ∃ k : ℕ, InducesInto H (blockGraph k) }

lemma hereditaryClassOrd_closed : ClosedUnderSubgraphs hereditaryClassOrd := by
  intro G ⟨k, hk⟩ H hHG
  exact ⟨k, hHG.trans hk⟩

lemma hereditaryClassInd_closed : ClosedUnderInducedSubgraphs hereditaryClassInd := by
  intro G ⟨k, hk⟩ H hHG
  exact ⟨k, hHG.trans hk⟩

lemma hereditaryClassInd_subset_ord : hereditaryClassInd ⊆ hereditaryClassOrd := by
  intro H ⟨k, hk⟩
  exact ⟨k, hk.toEmbeds⟩

/-- Both `hereditaryClassOrd` and `hereditaryClassInd` contain `blockGraph (n - 1)` (or `blockGraph 0`
for `n = 0, 1`), hence for EVERY `n : ℕ` (`n ≥ 1`, and even `n = 0`?! Wait: for `n = 0`, `Fin 0` is
empty, so `G.edgeSet → Fin 0` only exists when `G.edgeSet` is empty! For `n ≥ 1`, `blockGraph n`
satisfies `ForcesMonoTriangle (blockGraph n).graph (Fin (n + 2))`, hence `ForcesMonoTriangle _ (Fin n)`!). -/
lemma hereditaryClassInd_contains_n_ramsey (n : ℕ) :
    ∃ G ∈ hereditaryClassInd, ForcesMonoTriangle G.graph (Fin n) := by
  refine ⟨blockGraph n, ⟨n, InducesInto.refl (blockGraph n)⟩, ?_⟩
  have hram := blockGraph_ramsey n
  let ι : Fin n → Fin (n + 2) := fun c => ⟨c.val, by omega⟩
  have hι : Function.Injective ι := fun a b hab => by
    have hv : (ι a).val = (ι b).val := congrArg Fin.val hab
    exact Fin.ext hv
  exact forcesMonoTriangle_of_palette_inj ι hι hram

lemma hereditaryClassOrd_contains_n_ramsey (n : ℕ) :
    ∃ G ∈ hereditaryClassOrd, ForcesMonoTriangle G.graph (Fin n) := by
  obtain ⟨G, hG_ind, hG_ram⟩ := hereditaryClassInd_contains_n_ramsey n
  exact ⟨G, hereditaryClassInd_subset_ord hG_ind, hG_ram⟩

/-- **Core Age-Obstruction Theorem (Unified for Both Ordinary and Induced Ages)**:
Suppose `G : SimpleGraph V` (on ANY vertex type `V : Type*`, in ANY universe!) has the property
that every finite **induced** subgraph of `G` belongs to `hereditaryClassOrd`
(`AllFiniteInducedSubgraphsIn G hereditaryClassOrd` — note that both `AllFiniteSubgraphsIn G hereditaryClassOrd`
AND `AllFiniteInducedSubgraphsIn G hereditaryClassInd` immediately imply this!).
Then there exists a **finite positive integer `m ≥ 2`** such that `¬ForcesMonoTriangle G (Fin m)`! -/
theorem exists_finite_palette_obstruction {V : Type*} (G : SimpleGraph V)
    (hAge : AllFiniteInducedSubgraphsIn G hereditaryClassOrd) :
    ∃ m : ℕ, 2 ≤ m ∧ ¬ForcesMonoTriangle G (Fin m) := by
  by_cases h2 : ForcesMonoTriangle G (Fin 2)
  · -- `G` forces a monochromatic triangle under 2 colors!
    -- By Ultrafilter Compactness (`exists_finite_induced_two_ramsey`), some finite induced subgraph
    -- `H₀` of `G` (embedding via `φ₀ : Fin H₀.verts → V`) ALREADY satisfies `ForcesMonoTriangle H₀.graph (Fin 2)`!
    obtain ⟨H₀, φ₀, hφ₀_inj, hφ₀_adj, hH₀_2⟩ := exists_finite_induced_two_ramsey h2
    -- Since `H₀` is a finite induced subgraph of `G`, `H₀ ∈ hereditaryClassOrd`, so `EmbedsInto H₀ (blockGraph k₀)` for some `k₀`!
    obtain ⟨k₀, hk₀⟩ := hAge H₀ ⟨φ₀, hφ₀_inj, hφ₀_adj⟩
    -- NOW SHOW `V` HAS AT MOST `(blockGraph k₀).verts` ELEMENTS!!
    let B₀ : ℕ := (blockGraph k₀).verts
    have hfin_bound : ∀ S : Finset V, (Finset.univ.image φ₀ ⊆ S) → S.card ≤ B₀ := by
      intro S hS_sup
      let pack := inducedFiniteGraph G S
      let H_S := pack.1
      obtain ⟨ψ, hψ_inj, hψ_inS, hψ_surjS, hψ_adj⟩ := pack.2
      -- 1. `H₀` embeds into `H_S` because `range φ₀ ⊆ S`!
      have hH₀_in_HS : EmbedsInto H₀ H_S := by
        have hex_idx : ∀ i : Fin H₀.verts, ∃ j : Fin H_S.verts, ψ j = φ₀ i := by
          intro i
          exact hψ_surjS (φ₀ i) (hS_sup (Finset.mem_image_of_mem φ₀ (Finset.mem_univ i)))
        let g : Fin H₀.verts → Fin H_S.verts := fun i => Classical.choose (hex_idx i)
        have hg_eq : ∀ i, ψ (g i) = φ₀ i := fun i => Classical.choose_spec (hex_idx i)
        have hg_inj : Function.Injective g := by
          intro i₁ i₂ heq
          apply hφ₀_inj
          rw [← hg_eq i₁, ← hg_eq i₂, heq]
        refine ⟨g, hg_inj, ?_⟩
        intro i₁ i₂ hadj
        rw [hψ_adj, hg_eq, hg_eq, ← hφ₀_adj]
        exact hadj
      -- 2. Since `H_S` is a finite induced subgraph of `G`, `H_S ∈ hereditaryClassOrd`,
      --    so `EmbedsInto H_S (blockGraph k₁)` for some `k₁`!
      obtain ⟨k₁, hk₁⟩ := hAge H_S ⟨ψ, hψ_inj, hψ_adj⟩
      -- 3. By transitivity, `EmbedsInto H₀ (blockGraph k₁)`!
      have hH₀_k₁ : EmbedsInto H₀ (blockGraph k₁) := hH₀_in_HS.trans hk₁
      -- 4. Since `H₀` is 2-Ramsey (`hH₀_2`), `blockGraph_disjoint_two_ramsey` forces `k₁ = k₀`!
      have hk_eq : k₁ = k₀ := by
        by_contra hne
        exact blockGraph_disjoint_two_ramsey hH₀_2 hne hH₀_k₁ hk₀
      subst hk_eq
      -- 5. Hence `S.card = H_S.verts ≤ (blockGraph k₁).verts = B₀`!
      exact hk₁.verts_le
    -- Deduce `Finite V`! If `Infinite V`, we could choose `B₀ + 1` elements of `V`, union with `univ.image φ₀`,
    -- and get a `Finset V` of size `≥ B₀ + 1 > B₀` containing `univ.image φ₀`!
    have hFiniteV : Finite V := by
      by_contra hInf
      rw [not_finite_iff_infinite] at hInf
      let embN : ℕ ↪ V := Infinite.natEmbedding V
      let T : Finset V := (Finset.range (B₀ + 1)).map embN
      have hT_card : T.card = B₀ + 1 := by simp [T]
      let S_big : Finset V := Finset.univ.image φ₀ ∪ T
      have hle_B₀ := hfin_bound S_big Finset.subset_union_left
      have hge_T : B₀ + 1 ≤ S_big.card := by
        rw [← hT_card]
        exact Finset.card_le_card Finset.subset_union_right
      omega
    let _ : Fintype V := Fintype.ofFinite V
    -- Any finite graph `G` on `Fintype V` has finitely many edges `e = G.edgeFinset.card`,
    -- so with `m = max 2 (e + 1)`, `¬ForcesMonoTriangle G (Fin m)`!
    let e_cnt := G.edgeFinset.card
    let m := max 2 (e_cnt + 1)
    refine ⟨m, le_max_left _ _, ?_⟩
    intro hFm
    have hFe : ForcesMonoTriangle G (Fin (e_cnt + 1)) := by
      have hm_ge : e_cnt + 1 ≤ m := le_max_right _ _
      let ι : Fin (e_cnt + 1) → Fin m := fun c => ⟨c.val, by omega⟩
      have hι : Function.Injective ι := fun a b hab => by
        have hv : (ι a).val = (ι b).val := congrArg Fin.val hab
        exact Fin.ext hv
      exact forcesMonoTriangle_of_palette_inj ι hι hFm
    exact not_forcesMonoTriangle_of_card_edges_lt G (le_refl e_cnt) hFe
  · exact ⟨2, le_rfl, h2⟩

/-- Corollary: Under EITHER `AllFiniteSubgraphsIn G hereditaryClassOrd` OR
`AllFiniteInducedSubgraphsIn G hereditaryClassInd`, `G` cannot force a monochromatic triangle
under ANY infinite color palette `C` (`[Infinite C]`)! -/
theorem not_forcesMonoTriangle_infinite_of_ord {V : Type*} (G : SimpleGraph V)
    (hAge : AllFiniteSubgraphsIn G hereditaryClassOrd)
    (C : Type*) [Infinite C] :
    ¬ForcesMonoTriangle G C := by
  have hIndAge : AllFiniteInducedSubgraphsIn G hereditaryClassOrd := by
    intro H ⟨φ, hφ_inj, hφ_iff⟩
    exact hAge H ⟨φ, hφ_inj, fun u v h => (hφ_iff u v).mp h⟩
  obtain ⟨m, _, hnot_m⟩ := exists_finite_palette_obstruction G hIndAge
  intro hFC
  let embN : ℕ ↪ C := Infinite.natEmbedding C
  let ι : Fin m → C := fun i => embN i.val
  have hι : Function.Injective ι := fun a b hab => Fin.ext (embN.injective hab)
  exact hnot_m (forcesMonoTriangle_of_palette_inj ι hι hFC)

theorem not_forcesMonoTriangle_infinite_of_ind {V : Type*} (G : SimpleGraph V)
    (hAge : AllFiniteInducedSubgraphsIn G hereditaryClassInd)
    (C : Type*) [Infinite C] :
    ¬ForcesMonoTriangle G C := by
  have hIndOrd : AllFiniteInducedSubgraphsIn G hereditaryClassOrd := by
    intro H hH
    exact hereditaryClassInd_subset_ord (hAge H hH)
  obtain ⟨m, _, hnot_m⟩ := exists_finite_palette_obstruction G hIndOrd
  intro hFC
  let embN : ℕ ↪ C := Infinite.natEmbedding C
  let ι : Fin m → C := fun i => embN i.val
  have hι : Function.Injective ι := fun a b hab => Fin.ext (embN.injective hab)
  exact hnot_m (forcesMonoTriangle_of_palette_inj ι hι hFC)

end Erdos638

-- ============================================================================
-- Bridge to OMA.S_erdos_638.main
-- ============================================================================

theorem OMA.disproof : ¬ (type_of% @OMA.S_erdos_638.main) := by
  intro hMain
  let S : ∀ m : ℕ, Set (SimpleGraph (Fin m)) :=
    fun m => { G | (⟨m, G⟩ : Erdos638.FiniteGraph) ∈ Erdos638.hereditaryClassOrd }
  have hClosed : OMA.S_erdos_638.SubgraphClosed S := by
    intro k m G hG f hf H hH
    exact Erdos638.hereditaryClassOrd_closed ⟨m, G⟩ hG ⟨k, H⟩ ⟨f, hf, hH⟩
  have hRam : ∀ n : ℕ, ∃ m : ℕ, ∃ G ∈ S m, OMA.S_erdos_638.ArrowsTriangle G (Fin n) := by
    intro n
    obtain ⟨G, hG_mem, hG_ram⟩ := Erdos638.hereditaryClassOrd_contains_n_ramsey n
    refine ⟨G.verts, G.graph, hG_mem, ?_⟩
    intro c
    obtain ⟨x, y, z, hab, hbc, hac, h1, h2⟩ := hG_ram (fun e => c e.1)
    exact ⟨x, y, z, hab, hbc, hac, h1, h1.trans h2⟩
  obtain ⟨V, G, hFinSub, hArrows⟩ := hMain S hClosed hRam ℕ (by simp)
  have hAge : Erdos638.AllFiniteSubgraphsIn G Erdos638.hereditaryClassOrd := by
    intro H ⟨φ, hφ_inj, hφ_adj⟩
    exact hFinSub H.verts φ hφ_inj H.graph hφ_adj
  have hForces : Erdos638.ForcesMonoTriangle G ℕ := by
    classical
    intro col
    let c : Sym2 V → ℕ := fun e => if he : e ∈ G.edgeSet then col ⟨e, he⟩ else 0
    obtain ⟨a, b, d, hab, hbd, had, h1, h2⟩ := hArrows c
    have mem_ab : s(a, b) ∈ G.edgeSet := hab
    have mem_bd : s(b, d) ∈ G.edgeSet := hbd
    have mem_ad : s(a, d) ∈ G.edgeSet := had
    refine ⟨a, b, d, hab, hbd, had, ?_, ?_⟩
    · simpa [c, mem_ab, mem_bd] using h1
    · simpa [c, mem_bd, mem_ad] using h1.symm.trans h2
  exact Erdos638.not_forcesMonoTriangle_infinite_of_ord G hAge ℕ hForces
