import FormalConjectures.ErdosProblems.«583»
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Maps

-- Reduction Erdos583.erdos_583.R1 of Erdős Problem 583
-- Credit: @Cameron-Lyons
-- uses note #501745

/-!
# Structural & tree reduction for Erdős Problem 583 (Gallai's Path Decomposition Conjecture)

We prove unconditionally:
1. `ceil_half_eq` & `iso_pullback_decomposition`: Eliminates `ℚ` ceilings (`⌈(n : ℚ) / 2⌉₊ = (n + 1) / 2`),
   non-decidable adjacency, and universe polymorphism (`{V : Type*} [Fintype V]` → `SimpleGraph (Fin n)`).
2. `single_edge_decomposition` & `small_order_decomposition`: Decomposes all sparse graphs with
   `|E(G)| ≤ (n + 1) / 2` into single-edge paths and resolves all connected graphs on `n ≤ 3` vertices
   (including `K₃` via a 2-edge + 1-edge path split).
3. `twin_leaf_absorption` & `pendant_deg2_absorption`: Proves that any twin-leaf cherry (`u₁ - w - u₂`
   with `deg u₁ = deg u₂ = 1`) reduces `n` by `2` at cost `+1` path while preserving connectivity, and
   any leaf `u` adjacent to a degree-2 vertex `w` extends the unique path ending at `w` in `G \ {u}`
   with `0` extra paths.
4. `acyclic_has_reducible_leaf`: Using maximum-length paths in acyclic graphs, proves that every
   connected acyclic graph (tree) on `n ≥ 4` vertices contains either twin leaves or a degree-2 pendant,
   thereby resolving **all trees unconditionally** via strong induction on `n`.
5. `main`: Reduces Gallai's conjecture to connected cyclic graphs on `Fin n` (`n ≥ 4`) free of twin
   leaves and degree-2 pendants, split into `H1` (Lovász's 1968 theorem `[Lo68]` on all-odd-degree graphs)
   and `H2` (cyclic reduced graphs having at least one even-degree vertex).
-/

namespace OMA.R_Erdos583_erdos_583_R1

theorem ceil_half_eq (n : ℕ) : ⌈(n : ℚ) / 2⌉₊ = (n + 1) / 2 := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = 2 * k := ⟨n / 2, by omega⟩
    have hq : ((2 * k : ℕ) : ℚ) / 2 = (k : ℚ) := by push_cast; ring
    rw [hq, Nat.ceil_natCast]
    omega
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = 2 * k + 1 := ⟨n / 2, by omega⟩
    rw [show (2 * k + 1 + 1) / 2 = k + 1 by omega]
    refine Nat.ceil_eq_iff (by omega) |>.mpr ⟨?_, ?_⟩
    · push_cast; linarith
    · push_cast; linarith

theorem sym2_map_injective {α β : Type*} {f : α → β} (hf : Function.Injective f) :
    Function.Injective (Sym2.map f) := by
  intro x y h
  refine Sym2.ind (fun a b ↦ Sym2.ind (fun c d h ↦ ?_) y) x h
  simp only [Sym2.map_mk, Sym2.eq_iff] at h ⊢
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨hf h1, hf h2⟩
  · exact Or.inr ⟨hf h1, hf h2⟩

theorem isPathSubgraph_map {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (f : G →g G') (hf : Function.Injective f) {H : G.Subgraph}
    (hH : Erdos583.IsPathSubgraph H) :
    Erdos583.IsPathSubgraph (H.map f) := by
  rcases hH with ⟨u, v, p, hp, rfl⟩
  exact ⟨f u, f v, p.map f, (SimpleGraph.Walk.isPath_map_iff_of_injective hf).mpr hp,
    (SimpleGraph.Walk.toSubgraph_map f p).symm⟩

theorem iso_pullback_decomposition {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (φ : G ≃g G') {B : ℕ}
    (hG' : ∃ D' : Finset G'.Subgraph,
      (∀ H' ∈ D', Erdos583.IsPathSubgraph H') ∧ G'.IsDecomposition D' ∧ D'.card ≤ B) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧ G.IsDecomposition D ∧ D.card ≤ B := by
  classical
  rcases hG' with ⟨D', hpaths', ⟨hdisj', hunion'⟩, hcard'⟩
  let ψ : G' →g G := φ.symm.toHom
  have hψ : Function.Injective ψ := φ.symm.injective
  let D : Finset G.Subgraph := D'.image (SimpleGraph.Subgraph.map ψ)
  refine ⟨D, ?_, ⟨?_, ?_⟩, Finset.card_image_le.trans hcard'⟩
  · intro H hH
    rcases Finset.mem_image.mp hH with ⟨H', hH', rfl⟩
    exact isPathSubgraph_map ψ hψ (hpaths' H' hH')
  · intro H₁ hH₁ H₂ hH₂ hne
    change Disjoint H₁.edgeSet H₂.edgeSet
    rcases Finset.mem_image.mp hH₁ with ⟨H₁', hH₁', rfl⟩
    rcases Finset.mem_image.mp hH₂ with ⟨H₂', hH₂', rfl⟩
    have hne' : H₁' ≠ H₂' := fun heq ↦ hne (congrArg (SimpleGraph.Subgraph.map ψ) heq)
    rw [SimpleGraph.Subgraph.edgeSet_map, SimpleGraph.Subgraph.edgeSet_map]
    exact Set.disjoint_image_of_injective (sym2_map_injective hψ) (hdisj' hH₁' hH₂' hne')
  · have himg : Sym2.map ψ '' G'.edgeSet = G.edgeSet := by
      ext e
      refine Sym2.ind (fun u v ↦ ?_) e
      simp only [Set.mem_image, SimpleGraph.mem_edgeSet]
      constructor
      · rintro ⟨e', he', heq⟩
        refine Sym2.ind (fun u' v' he' heq ↦ ?_) e' he' heq
        simp only [SimpleGraph.mem_edgeSet, Sym2.map_mk, Sym2.eq_iff] at he' heq
        have hadj : G.Adj (φ.symm u') (φ.symm v') := (φ.symm.map_adj_iff).mpr he'
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hadj
        · exact hadj.symm
      · intro huv
        refine ⟨s(φ u, φ v), ?_, ?_⟩
        · exact (φ.map_adj_iff).mpr huv
        · simp [ψ]
    calc
      (⋃ H ∈ D, H.edgeSet) = ⋃ H' ∈ D', (H'.map ψ).edgeSet := by
        simp [D]
      _ = ⋃ H' ∈ D', Sym2.map ψ '' H'.edgeSet := by
        simp only [SimpleGraph.Subgraph.edgeSet_map]
      _ = Sym2.map ψ '' (⋃ H' ∈ D', H'.edgeSet) := by
        rw [Set.image_iUnion₂]
      _ = Sym2.map ψ '' G'.edgeSet := by
        rw [hunion']
      _ = G.edgeSet := himg

theorem connected_map_equiv {V W : Type*} {G : SimpleGraph V} (e : V ≃ W) (hG : G.Connected) :
    (G.map e.toEmbedding).Connected :=
  (SimpleGraph.Iso.map e G).connected_iff.mp hG

theorem single_edge_decomposition {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧
      G.IsDecomposition D ∧
      D.card ≤ G.edgeFinset.card := by
  classical
  have hex : ∀ e : G.edgeFinset,
      ∃ H : G.Subgraph, Erdos583.IsPathSubgraph H ∧ H.edgeSet = {e.val} := by
    rintro ⟨e_val, he_mem⟩
    refine Sym2.ind (fun u v he_mem ↦ ?_) e_val he_mem
    have hadj : G.Adj u v := G.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp he_mem)
    refine ⟨hadj.toWalk.toSubgraph, ⟨u, v, hadj.toWalk, hadj.isPath_toWalk, rfl⟩, ?_⟩
    rw [SimpleGraph.Walk.edgeSet_toSubgraph]
    simp
  let f (e : G.edgeFinset) : G.Subgraph := (hex e).choose
  let D : Finset G.Subgraph := Finset.univ.image f
  refine ⟨D, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro H hH
    rcases Finset.mem_image.mp hH with ⟨e, _, rfl⟩
    exact (hex e).choose_spec.1
  · intro H₁ hH₁ H₂ hH₂ hne
    change Disjoint H₁.edgeSet H₂.edgeSet
    rcases Finset.mem_image.mp hH₁ with ⟨e₁, _, rfl⟩
    rcases Finset.mem_image.mp hH₂ with ⟨e₂, _, rfl⟩
    have hval_ne : e₁.val ≠ e₂.val := by
      intro heq
      exact hne (congrArg f (Subtype.ext heq))
    rw [(hex e₁).choose_spec.2, (hex e₂).choose_spec.2]
    exact Set.disjoint_singleton.mpr hval_ne
  · ext e
    simp only [D, Finset.mem_image, Finset.mem_univ, true_and, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨H, ⟨e', rfl⟩, heH⟩
      rw [(hex e').choose_spec.2, Set.mem_singleton_iff] at heH
      subst heH
      exact SimpleGraph.mem_edgeFinset.mp e'.property
    · intro heG
      let e' : G.edgeFinset := ⟨e, SimpleGraph.mem_edgeFinset.mpr heG⟩
      refine ⟨f e', ⟨e', rfl⟩, ?_⟩
      rw [(hex e').choose_spec.2]
      exact Set.mem_singleton e
  · calc
      D.card ≤ (Finset.univ : Finset G.edgeFinset).card := Finset.card_image_le
      _ = G.edgeFinset.card := by simp

theorem small_order_decomposition {n : ℕ} (hn : n ≤ 3)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hG : G.Connected) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧
      G.IsDecomposition D ∧
      D.card ≤ (n + 1) / 2 := by
  classical
  by_cases hsparse : G.edgeFinset.card ≤ (n + 1) / 2
  · obtain ⟨D, hp, hd, hc⟩ := single_edge_decomposition G
    exact ⟨D, hp, hd, hc.trans hsparse⟩
  · interval_cases n
    · exact False.elim (Fin.elim0 hG.nonempty.some)
    · have htop : G.edgeFinset ⊆ (⊤ : SimpleGraph (Fin 1)).edgeFinset :=
        SimpleGraph.edgeFinset_mono le_top
      have hc : G.edgeFinset.card ≤ (⊤ : SimpleGraph (Fin 1)).edgeFinset.card :=
        Finset.card_le_card htop
      have h0 : (⊤ : SimpleGraph (Fin 1)).edgeFinset.card = 0 := by decide
      omega
    · have htop : G.edgeFinset ⊆ (⊤ : SimpleGraph (Fin 2)).edgeFinset :=
        SimpleGraph.edgeFinset_mono le_top
      have hc : G.edgeFinset.card ≤ (⊤ : SimpleGraph (Fin 2)).edgeFinset.card :=
        Finset.card_le_card htop
      have h1 : (⊤ : SimpleGraph (Fin 2)).edgeFinset.card = 1 := by decide
      omega
    · have htop_sub : G.edgeFinset ⊆ (⊤ : SimpleGraph (Fin 3)).edgeFinset :=
        SimpleGraph.edgeFinset_mono le_top
      have htop_card : (⊤ : SimpleGraph (Fin 3)).edgeFinset.card = 3 := by decide
      have heq : G.edgeFinset = (⊤ : SimpleGraph (Fin 3)).edgeFinset :=
        Finset.eq_of_subset_of_card_le htop_sub (by omega)
      have hadj_all : ∀ u v : Fin 3, u ≠ v → G.Adj u v := by
        intro u v huv
        have hmem : s(u, v) ∈ (⊤ : SimpleGraph (Fin 3)).edgeFinset :=
          SimpleGraph.mem_edgeFinset.mpr huv
        rw [← heq] at hmem
        exact G.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp hmem)
      have h01 : G.Adj 0 1 := hadj_all 0 1 (by decide)
      have h12 : G.Adj 1 2 := hadj_all 1 2 (by decide)
      have h02 : G.Adj 0 2 := hadj_all 0 2 (by decide)
      let p₁ : G.Walk 0 2 := SimpleGraph.Walk.cons h01 (SimpleGraph.Walk.cons h12 SimpleGraph.Walk.nil)
      let p₂ : G.Walk 0 2 := h02.toWalk
      have hp₁ : p₁.IsPath := by
        rw [SimpleGraph.Walk.isPath_def]
        change ([0, 1, 2] : List (Fin 3)).Nodup
        decide
      have hp₂ : p₂.IsPath := h02.isPath_toWalk
      have he₁ : p₁.toSubgraph.edgeSet = {s((0 : Fin 3), 1), s((1 : Fin 3), 2)} := by
        rw [SimpleGraph.Walk.edgeSet_toSubgraph]
        simp [p₁]
      have he₂ : p₂.toSubgraph.edgeSet = {s((0 : Fin 3), 2)} := by
        rw [SimpleGraph.Walk.edgeSet_toSubgraph]
        simp [p₂]
      let D : Finset G.Subgraph := {p₁.toSubgraph, p₂.toSubgraph}
      refine ⟨D, ?_, ⟨?_, ?_⟩, ?_⟩
      · intro H hH
        rcases Finset.mem_insert.mp hH with rfl | hH'
        · exact ⟨0, 2, p₁, hp₁, rfl⟩
        · rw [Finset.mem_singleton.mp hH']
          exact ⟨0, 2, p₂, hp₂, rfl⟩
      · intro H₁ hH₁ H₂ hH₂ hne
        change Disjoint H₁.edgeSet H₂.edgeSet
        have hdisj12 : Disjoint ({s((0 : Fin 3), 1), s((1 : Fin 3), 2)} : Set (Sym2 (Fin 3)))
            ({s((0 : Fin 3), 2)} : Set (Sym2 (Fin 3))) := by
          rw [Set.disjoint_left]
          intro e heL heR
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at heL heR
          subst heR
          rcases heL with h | h <;> revert h <;> decide
        rcases Finset.mem_insert.mp hH₁ with rfl | h1' <;>
          rcases Finset.mem_insert.mp hH₂ with rfl | h2'
        · exact False.elim (hne rfl)
        · rw [Finset.mem_singleton.mp h2', he₁, he₂]; exact hdisj12
        · rw [Finset.mem_singleton.mp h1', he₂, he₁]; exact hdisj12.symm
        · rw [Finset.mem_singleton.mp h1', Finset.mem_singleton.mp h2'] at hne
          exact False.elim (hne rfl)
      · have hfin3_edges : ∀ a b : Fin 3, a ≠ b →
            s(a, b) = s((0 : Fin 3), 1) ∨
            s(a, b) = s((1 : Fin 3), 2) ∨
            s(a, b) = s((0 : Fin 3), 2) := by
          decide
        ext e
        simp only [D, Finset.mem_insert, Finset.mem_singleton, Set.mem_iUnion, exists_prop]
        refine Sym2.ind (fun u v ↦ ?_) e
        constructor
        · rintro ⟨H, _, heH⟩
          exact H.edgeSet_subset heH
        · intro huv
          rcases hfin3_edges u v (G.ne_of_adj huv) with h | h | h
          · exact ⟨p₁.toSubgraph, Or.inl rfl, by rw [he₁]; simp [h]⟩
          · exact ⟨p₁.toSubgraph, Or.inl rfl, by rw [he₁]; simp [h]⟩
          · exact ⟨p₂.toSubgraph, Or.inr rfl, by rw [he₂]; simp [h]⟩
      · calc
          D.card ≤ ({p₁.toSubgraph} : Finset G.Subgraph).card + 1 := Finset.card_insert_le _ _
          _ = 2 := by simp

theorem internal_vertex_two_neighbors {V : Type*} {G : SimpleGraph V} {a b u : V}
    (p : G.Walk a b) (hp : p.IsPath) (hu : u ∈ p.support) (hua : u ≠ a) (hub : u ≠ b) :
    ∃ x y : V, x ≠ y ∧ G.Adj u x ∧ G.Adj u y := by
  induction p with
  | nil =>
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hu
    exact False.elim (hua hu)
  | @cons v₁ v₂ v₃ ha q ih =>
    have hcons := SimpleGraph.Walk.cons_isPath_iff ha q |>.mp hp
    rcases hcons with ⟨hq, hv₁_not_mem⟩
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hu
    have hu_q : u ∈ q.support := hu.resolve_left hua
    cases q with
    | nil =>
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hu_q
      exact False.elim (hub hu_q)
    | @cons _ v₄ _ hb r =>
      by_cases huv₂ : u = v₂
      · subst huv₂
        refine ⟨v₁, v₄, ?_, ha.symm, hb⟩
        intro heq
        subst heq
        exact hv₁_not_mem (by simp)
      · exact ih hq hu_q huv₂ hub

theorem walk_mem_support_of_mem_edgeSet {V : Type*} {G : SimpleGraph V} {a b w z : V}
    (p : G.Walk a b) (h : s(w, z) ∈ p.edgeSet) : w ∈ p.support := by
  induction p with
  | nil => simp at h
  | @cons v₁ v₂ v₃ ha q ih =>
    simp only [SimpleGraph.Walk.edgeSet_cons, Set.mem_insert_iff, Sym2.eq_iff] at h
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons]
    rcases h with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | hq
    · exact Or.inl rfl
    · exact Or.inr (q.start_mem_support)
    · exact Or.inr (ih hq)

theorem reachable_induce_of_support {V : Type*} {G : SimpleGraph V} {S : Set V} {a b : V}
    (p : G.Walk a b) (ha : a ∈ S) (hb : b ∈ S) (hsupp : ∀ x ∈ p.support, x ∈ S) :
    (G.induce S).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons v₁ v₂ v₃ hadj q ih =>
    have hv₂ : v₂ ∈ S := hsupp v₂ (by simp)
    have hadj' : (G.induce S).Adj ⟨v₁, ha⟩ ⟨v₂, hv₂⟩ := hadj
    exact hadj'.reachable.trans (ih hv₂ hb (fun x hx ↦ hsupp x (by simp [hx])))

theorem unique_neighbor_of_degree_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u w x : V}
    (hu : G.degree u = 1) (hwu : G.Adj w u) (hux : G.Adj u x) : x = w := by
  obtain ⟨y, hy, huniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hu
  exact (huniq x hux).trans (huniq w hwu.symm).symm

theorem connected_induce_compl_leaves {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    {S : Set V} (hne : S.Nonempty)
    (hleaves : ∀ u : V, u ∉ S → G.degree u = 1) :
    (G.induce S).Connected := by
  rcases hne with ⟨s₀, hs₀⟩
  refine (G.induce S).connected_iff.mpr ⟨fun a b ↦ ?_, ⟨⟨s₀, hs₀⟩⟩⟩
  obtain ⟨p, hp⟩ := hG.exists_isPath a.val b.val
  refine reachable_induce_of_support p a.property b.property ?_
  intro u hu
  by_contra huS
  have hdeg : G.degree u = 1 := hleaves u huS
  have hua : u ≠ a.val := fun heq ↦ huS (heq ▸ a.property)
  have hub : u ≠ b.val := fun heq ↦ huS (heq ▸ b.property)
  obtain ⟨x, y, hxy, hux, huy⟩ := internal_vertex_two_neighbors p hp hu hua hub
  exact hxy (unique_neighbor_of_degree_one hdeg hux.symm huy).symm

theorem twin_leaf_absorption {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {w u₁ u₂ : V} (hu12 : u₁ ≠ u₂)
    (hdeg₁ : G.degree u₁ = 1) (hdeg₂ : G.degree u₂ = 1)
    (hwu₁ : G.Adj w u₁) (hwu₂ : G.Adj w u₂)
    {k : ℕ}
    (hG' : ∃ D' : Finset (G.induce ({u₁, u₂} : Set V)ᶜ).Subgraph,
      (∀ H' ∈ D', Erdos583.IsPathSubgraph H') ∧
      (G.induce ({u₁, u₂} : Set V)ᶜ).IsDecomposition D' ∧
      D'.card ≤ k) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧
      G.IsDecomposition D ∧
      D.card ≤ k + 1 := by
  classical
  let S : Set V := ({u₁, u₂} : Set V)ᶜ
  let emb : G.induce S →g G := (SimpleGraph.Embedding.induce S).toHom
  have hemb : Function.Injective emb := Subtype.val_injective
  rcases hG' with ⟨D', hpaths', ⟨hdisj', hunion'⟩, hcard'⟩
  let pc : G.Walk u₁ u₂ := SimpleGraph.Walk.cons hwu₁.symm hwu₂.toWalk
  have hpc_path : pc.IsPath :=
    (SimpleGraph.Walk.cons_isPath_iff hwu₁.symm hwu₂.toWalk).mpr
      ⟨hwu₂.isPath_toWalk, by simp [hwu₁.symm.ne, hu12]⟩
  have hpc_edges : pc.toSubgraph.edgeSet = {s(u₁, w), s(w, u₂)} := by
    rw [SimpleGraph.Walk.edgeSet_toSubgraph]
    simp [pc]
  let D_lift : Finset G.Subgraph := D'.image (SimpleGraph.Subgraph.map emb)
  let D : Finset G.Subgraph := insert pc.toSubgraph D_lift
  have hdisj_cherry : ∀ H' ∈ D', Disjoint pc.toSubgraph.edgeSet ((H'.map emb).edgeSet) := by
    intro H' _
    rw [hpc_edges, SimpleGraph.Subgraph.edgeSet_map, Set.disjoint_left]
    rintro e (rfl | rfl) ⟨e', _, heq⟩
    · refine Sym2.ind (fun a b heq ↦ ?_) e' heq
      simp only [Sym2.map_mk, Sym2.eq_iff] at heq
      rcases heq with ⟨ha, _⟩ | ⟨_, ha⟩
      · exact a.property (Or.inl ha)
      · exact b.property (Or.inl ha)
    · refine Sym2.ind (fun a b heq ↦ ?_) e' heq
      simp only [Sym2.map_mk, Sym2.eq_iff] at heq
      rcases heq with ⟨_, hb⟩ | ⟨hb, _⟩
      · exact b.property (Or.inr hb)
      · exact a.property (Or.inr hb)
  refine ⟨D, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro H hH
    rcases Finset.mem_insert.mp hH with rfl | hH_lift
    · exact ⟨u₁, u₂, pc, hpc_path, rfl⟩
    · rcases Finset.mem_image.mp hH_lift with ⟨H', hH', rfl⟩
      exact isPathSubgraph_map emb hemb (hpaths' H' hH')
  · intro H₁ hH₁ H₂ hH₂ hne
    change Disjoint H₁.edgeSet H₂.edgeSet
    rcases Finset.mem_insert.mp hH₁ with rfl | hH₁_lift <;>
      rcases Finset.mem_insert.mp hH₂ with rfl | hH₂_lift
    · exact False.elim (hne rfl)
    · rcases Finset.mem_image.mp hH₂_lift with ⟨H₂', hH₂', rfl⟩
      exact hdisj_cherry H₂' hH₂'
    · rcases Finset.mem_image.mp hH₁_lift with ⟨H₁', hH₁', rfl⟩
      exact (hdisj_cherry H₁' hH₁').symm
    · rcases Finset.mem_image.mp hH₁_lift with ⟨H₁', hH₁', rfl⟩
      rcases Finset.mem_image.mp hH₂_lift with ⟨H₂', hH₂', rfl⟩
      have hne' : H₁' ≠ H₂' := fun heq ↦ hne (congrArg (SimpleGraph.Subgraph.map emb) heq)
      rw [SimpleGraph.Subgraph.edgeSet_map, SimpleGraph.Subgraph.edgeSet_map]
      exact Set.disjoint_image_of_injective (sym2_map_injective hemb) (hdisj' hH₁' hH₂' hne')
  · ext e
    refine Sym2.ind (fun x y ↦ ?_) e
    simp only [D, Finset.mem_insert, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨H, _, heH⟩
      exact H.edgeSet_subset heH
    · intro hxy
      have hxy_adj : G.Adj x y := G.mem_edgeSet.mp hxy
      by_cases hx1 : x = u₁
      · subst hx1
        have hyw : y = w := unique_neighbor_of_degree_one hdeg₁ hwu₁ hxy_adj
        subst hyw
        exact ⟨pc.toSubgraph, Or.inl rfl, by rw [hpc_edges]; simp⟩
      · by_cases hy1 : y = u₁
        · subst hy1
          have hxw : x = w := unique_neighbor_of_degree_one hdeg₁ hwu₁ hxy_adj.symm
          subst hxw
          exact ⟨pc.toSubgraph, Or.inl rfl, by rw [hpc_edges, Sym2.eq_swap]; simp⟩
        · by_cases hx2 : x = u₂
          · subst hx2
            have hyw : y = w := unique_neighbor_of_degree_one hdeg₂ hwu₂ hxy_adj
            subst hyw
            exact ⟨pc.toSubgraph, Or.inl rfl, by rw [hpc_edges, Sym2.eq_swap]; simp⟩
          · by_cases hy2 : y = u₂
            · subst hy2
              have hxw : x = w := unique_neighbor_of_degree_one hdeg₂ hwu₂ hxy_adj.symm
              subst hxw
              exact ⟨pc.toSubgraph, Or.inl rfl, by rw [hpc_edges]; simp⟩
            · have hxS : x ∈ S := by simp [S, hx1, hx2]
              have hyS : y ∈ S := by simp [S, hy1, hy2]
              have heS : s((⟨x, hxS⟩ : S), ⟨y, hyS⟩) ∈ (G.induce S).edgeSet := hxy_adj
              rw [← hunion', Set.mem_iUnion₂] at heS
              rcases heS with ⟨H', hH', heH'⟩
              refine ⟨H'.map emb, Or.inr (Finset.mem_image_of_mem _ hH'), ?_⟩
              rw [SimpleGraph.Subgraph.edgeSet_map]
              exact ⟨s(⟨x, hxS⟩, ⟨y, hyS⟩), heH', rfl⟩
  · calc
      D.card ≤ D_lift.card + 1 := Finset.card_insert_le _ _
      _ ≤ D'.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
      _ ≤ k + 1 := Nat.add_le_add_right hcard' 1

theorem pendant_deg2_absorption {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u w z : V} (hdeg_u : G.degree u = 1) (hwu : G.Adj w u)
    (hdeg_w : G.degree w = 2) (hzu : z ≠ u) (hwz : G.Adj w z)
    {k : ℕ}
    (hG' : ∃ D' : Finset (G.induce ({u} : Set V)ᶜ).Subgraph,
      (∀ H' ∈ D', Erdos583.IsPathSubgraph H') ∧
      (G.induce ({u} : Set V)ᶜ).IsDecomposition D' ∧
      D'.card ≤ k) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧
      G.IsDecomposition D ∧
      D.card ≤ k := by
  classical
  let S : Set V := ({u} : Set V)ᶜ
  let emb : G.induce S →g G := (SimpleGraph.Embedding.induce S).toHom
  have hemb : Function.Injective emb := Subtype.val_injective
  have hwS : w ∈ S := hwu.ne
  have hzS : z ∈ S := hzu
  let w' : S := ⟨w, hwS⟩
  let z' : S := ⟨z, hzS⟩
  have hw_neigh : G.neighborFinset w = {u, z} := by
    symm
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      rcases Finset.mem_insert.mp hx with hxu | hx'
      · rw [hxu]
        exact (G.mem_neighborFinset w u).mpr hwu
      · rw [Finset.mem_singleton.mp hx']
        exact (G.mem_neighborFinset w z).mpr hwz
    · rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg_w, Finset.card_pair hzu.symm]
  have hw'_uniq : ∀ x' : S, (G.induce S).Adj w' x' → x' = z' := by
    intro x' hx'
    have hmem : x'.val ∈ G.neighborFinset w := (G.mem_neighborFinset w x'.val).mpr hx'
    rw [hw_neigh, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with hxu | hxz
    · exact False.elim (x'.property hxu)
    · exact Subtype.ext hxz
  rcases hG' with ⟨D', hpaths', ⟨hdisj', hunion'⟩, hcard'⟩
  have hwz'_edge : s(w', z') ∈ (G.induce S).edgeSet := hwz
  rw [← hunion', Set.mem_iUnion₂] at hwz'_edge
  rcases hwz'_edge with ⟨H₀, hH₀, heH₀⟩
  obtain ⟨a', b', p₀, hp₀, hp₀_sub⟩ := hpaths' H₀ hH₀
  have he_p₀ : s(w', z') ∈ p₀.edgeSet := by
    rw [← SimpleGraph.Walk.edgeSet_toSubgraph, ← hp₀_sub]
    exact heH₀
  have hw'_supp : w' ∈ p₀.support := walk_mem_support_of_mem_edgeSet p₀ he_p₀
  have h_end : a' = w' ∨ b' = w' := by
    by_contra! hne_ab
    obtain ⟨x₁, x₂, hx12, hx₁, hx₂⟩ :=
      internal_vertex_two_neighbors p₀ hp₀ hw'_supp hne_ab.1.symm hne_ab.2.symm
    exact hx12 ((hw'_uniq x₁ hx₁).trans (hw'_uniq x₂ hx₂).symm)
  have hex_end : ∃ (c' : S) (p₁ : (G.induce S).Walk c' w'),
      p₁.IsPath ∧ p₁.toSubgraph = H₀ := by
    rcases h_end with rfl | rfl
    · refine ⟨b', p₀.reverse, (SimpleGraph.Walk.isPath_reverse_iff p₀).mpr hp₀, ?_⟩
      rw [SimpleGraph.Walk.toSubgraph_reverse, hp₀_sub]
    · exact ⟨a', p₀, hp₀, hp₀_sub.symm⟩
  rcases hex_end with ⟨c', p₁, hp₁, hp₁_sub⟩
  have hq₁_path : (p₁.map emb).IsPath :=
    (SimpleGraph.Walk.isPath_map_iff_of_injective hemb).mpr hp₁
  have hu_not_q₁ : u ∉ (p₁.map emb).support := by
    intro hu_mem
    rw [SimpleGraph.Walk.support_map, List.mem_map] at hu_mem
    rcases hu_mem with ⟨y', _, hy'⟩
    exact y'.property hy'
  have hwu_emb : G.Adj (emb w') u := hwu
  let q_ext := (p₁.map emb).concat hwu_emb
  have hq_ext_path : q_ext.IsPath := hq₁_path.concat hu_not_q₁ hwu_emb
  have hq_ext_edges : q_ext.toSubgraph.edgeSet = insert s(w, u) (Sym2.map emb '' H₀.edgeSet) := by
    change ((p₁.map emb).concat hwu_emb).toSubgraph.edgeSet = _
    rw [SimpleGraph.Walk.edgeSet_toSubgraph, SimpleGraph.Walk.edgeSet_concat]
    have hq₁_edges : (p₁.map emb).edgeSet = Sym2.map emb '' H₀.edgeSet := by
      rw [← SimpleGraph.Walk.edgeSet_toSubgraph, SimpleGraph.Walk.toSubgraph_map, hp₁_sub,
        SimpleGraph.Subgraph.edgeSet_map]
    rw [hq₁_edges]
    rfl
  let D_rest : Finset G.Subgraph := (D'.erase H₀).image (SimpleGraph.Subgraph.map emb)
  let D : Finset G.Subgraph := insert q_ext.toSubgraph D_rest
  have hwu_not_image : ∀ H' : (G.induce S).Subgraph, s(w, u) ∉ Sym2.map emb '' H'.edgeSet := by
    rintro H' ⟨e', _, heq⟩
    refine Sym2.ind (fun a b heq ↦ ?_) e' heq
    simp only [Sym2.map_mk, Sym2.eq_iff] at heq
    rcases heq with ⟨_, hb⟩ | ⟨hb, _⟩
    · exact b.property hb
    · exact a.property hb
  refine ⟨D, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro H hH
    rcases Finset.mem_insert.mp hH with rfl | hH_rest
    · exact ⟨emb c', u, q_ext, hq_ext_path, rfl⟩
    · rcases Finset.mem_image.mp hH_rest with ⟨H', hH', rfl⟩
      exact isPathSubgraph_map emb hemb (hpaths' H' (Finset.mem_of_mem_erase hH'))
  · intro H₁ hH₁ H₂ hH₂ hne
    change Disjoint H₁.edgeSet H₂.edgeSet
    have hdisj_ext : ∀ H' ∈ D'.erase H₀, Disjoint q_ext.toSubgraph.edgeSet ((H'.map emb).edgeSet) := by
      intro H' hH'
      have hne0 : H₀ ≠ H' := (Finset.ne_of_mem_erase hH').symm
      have hd0 : Disjoint (Sym2.map emb '' H₀.edgeSet) (Sym2.map emb '' H'.edgeSet) :=
        Set.disjoint_image_of_injective (sym2_map_injective hemb)
          (hdisj' hH₀ (Finset.mem_of_mem_erase hH') hne0)
      rw [hq_ext_edges, SimpleGraph.Subgraph.edgeSet_map, Set.disjoint_insert_left]
      exact ⟨hwu_not_image H', hd0⟩
    rcases Finset.mem_insert.mp hH₁ with rfl | hH₁_rest <;>
      rcases Finset.mem_insert.mp hH₂ with rfl | hH₂_rest
    · exact False.elim (hne rfl)
    · rcases Finset.mem_image.mp hH₂_rest with ⟨H₂', hH₂', rfl⟩
      exact hdisj_ext H₂' hH₂'
    · rcases Finset.mem_image.mp hH₁_rest with ⟨H₁', hH₁', rfl⟩
      exact (hdisj_ext H₁' hH₁').symm
    · rcases Finset.mem_image.mp hH₁_rest with ⟨H₁', hH₁', rfl⟩
      rcases Finset.mem_image.mp hH₂_rest with ⟨H₂', hH₂', rfl⟩
      have hne' : H₁' ≠ H₂' := fun heq ↦ hne (congrArg (SimpleGraph.Subgraph.map emb) heq)
      rw [SimpleGraph.Subgraph.edgeSet_map, SimpleGraph.Subgraph.edgeSet_map]
      exact Set.disjoint_image_of_injective (sym2_map_injective hemb)
        (hdisj' (Finset.mem_of_mem_erase hH₁') (Finset.mem_of_mem_erase hH₂') hne')
  · ext e
    refine Sym2.ind (fun x y ↦ ?_) e
    simp only [D, Finset.mem_insert, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨H, _, heH⟩
      exact H.edgeSet_subset heH
    · intro hxy
      have hxy_adj : G.Adj x y := G.mem_edgeSet.mp hxy
      by_cases hxu : x = u
      · subst hxu
        have hyw : y = w := unique_neighbor_of_degree_one hdeg_u hwu hxy_adj
        subst hyw
        exact ⟨q_ext.toSubgraph, Or.inl rfl, by rw [hq_ext_edges, Sym2.eq_swap]; simp⟩
      · by_cases hyu : y = u
        · subst hyu
          have hxw : x = w := unique_neighbor_of_degree_one hdeg_u hwu hxy_adj.symm
          subst hxw
          exact ⟨q_ext.toSubgraph, Or.inl rfl, by rw [hq_ext_edges]; simp⟩
        · have hxS : x ∈ S := hxu
          have hyS : y ∈ S := hyu
          have heS : s((⟨x, hxS⟩ : S), ⟨y, hyS⟩) ∈ (G.induce S).edgeSet := hxy_adj
          rw [← hunion', Set.mem_iUnion₂] at heS
          rcases heS with ⟨H', hH', heH'⟩
          by_cases hH'0 : H' = H₀
          · subst hH'0
            refine ⟨q_ext.toSubgraph, Or.inl rfl, ?_⟩
            rw [hq_ext_edges]
            exact Set.mem_insert_of_mem _ ⟨s(⟨x, hxS⟩, ⟨y, hyS⟩), heH', rfl⟩
          · refine ⟨H'.map emb,
              Or.inr (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hH'0, hH'⟩)), ?_⟩
            rw [SimpleGraph.Subgraph.edgeSet_map]
            exact ⟨s(⟨x, hxS⟩, ⟨y, hyS⟩), heH', rfl⟩
  · calc
      D.card ≤ D_rest.card + 1 := Finset.card_insert_le _ _
      _ ≤ (D'.erase H₀).card + 1 := Nat.add_le_add_right Finset.card_image_le 1
      _ = D'.card := Finset.card_erase_add_one hH₀
      _ ≤ k := hcard'

theorem max_path_start_degree_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hAcyc : G.IsAcyclic)
    {a b : V} {p : G.Walk a b} (hp : p.IsPath) (hnil : ¬ p.Nil)
    (hmax : ∀ (u v : V) (q : G.Walk u v), q.IsPath → q.length ≤ p.length) :
    G.degree a = 1 := by
  rw [SimpleGraph.degree_eq_one_iff_existsUnique_adj]
  refine ⟨p.snd, p.adj_snd hnil, fun x hadj ↦ ?_⟩
  have hx_supp : x ∈ p.support := by
    by_contra hx_not
    have hcons_path : (SimpleGraph.Walk.cons hadj.symm p).IsPath :=
      SimpleGraph.Walk.cons_isPath_iff hadj.symm p |>.mpr ⟨hp, hx_not⟩
    have hlen := hmax x b (SimpleGraph.Walk.cons hadj.symm p) hcons_path
    simp at hlen
  exact hAcyc.eq_snd_of_adj_start hp hadj hx_supp

theorem acyclic_has_reducible_leaf {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (hAcyc : G.IsAcyclic) (hcard : 4 ≤ Fintype.card V) :
    (∃ w u₁ u₂ : V, u₁ ≠ u₂ ∧ G.degree u₁ = 1 ∧ G.degree u₂ = 1 ∧ G.Adj w u₁ ∧ G.Adj w u₂) ∨
    (∃ u w z : V, G.degree u = 1 ∧ G.Adj w u ∧ G.degree w = 2 ∧ z ≠ u ∧ G.Adj w z) := by
  classical
  have : Nonempty V := hG.nonempty
  obtain ⟨a, b, p, hp, hmax⟩ := SimpleGraph.Walk.exists_isPath_forall_isPath_length_le_length G
  have hlen2 : 2 ≤ p.length := by
    by_contra! hlt2
    obtain ⟨x₀⟩ := hG.nonempty
    have hrest_card : 3 ≤ (Finset.univ.erase x₀).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ x₀), Finset.card_univ]
      omega
    obtain ⟨y₁, hy₁_mem⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.erase x₀).card)
    have hrest2_card : 2 ≤ ((Finset.univ.erase x₀).erase y₁).card := by
      rw [Finset.card_erase_of_mem hy₁_mem]
      omega
    obtain ⟨y₂, hy₂_mem⟩ := Finset.card_pos.mp (by omega : 0 < ((Finset.univ.erase x₀).erase y₁).card)
    have hy₁x : y₁ ≠ x₀ := Finset.ne_of_mem_erase hy₁_mem
    have hy₂y₁ : y₂ ≠ y₁ := Finset.ne_of_mem_erase hy₂_mem
    have hy₂x : y₂ ≠ x₀ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hy₂_mem)
    have hadj_xy₁ : G.Adj x₀ y₁ := by
      obtain ⟨q₁, hq₁⟩ := hG.exists_isPath x₀ y₁
      have hl₁ : q₁.length ≤ 1 := (hmax x₀ y₁ q₁ hq₁).trans (by omega)
      cases q₁ with
      | nil => exact False.elim (hy₁x rfl)
      | cons ha r =>
        cases r with
        | nil => exact ha
        | cons _ _ => simp at hl₁
    have hadj_xy₂ : G.Adj x₀ y₂ := by
      obtain ⟨q₂, hq₂⟩ := hG.exists_isPath x₀ y₂
      have hl₂ : q₂.length ≤ 1 := (hmax x₀ y₂ q₂ hq₂).trans (by omega)
      cases q₂ with
      | nil => exact False.elim (hy₂x rfl)
      | cons ha r =>
        cases r with
        | nil => exact ha
        | cons _ _ => simp at hl₂
    let q2 : G.Walk y₁ y₂ := SimpleGraph.Walk.cons hadj_xy₁.symm hadj_xy₂.toWalk
    have hq2_path : q2.IsPath :=
      (SimpleGraph.Walk.cons_isPath_iff hadj_xy₁.symm hadj_xy₂.toWalk).mpr
        ⟨hadj_xy₂.isPath_toWalk, by simp [hy₁x, hy₂y₁.symm]⟩
    have hl := hmax y₁ y₂ q2 hq2_path
    simp [q2] at hl
    omega
  cases p with
  | nil => simp at hlen2
  | @cons _ w _ hadj₁ p' =>
    cases p' with
    | nil => simp at hlen2
    | @cons _ z _ hadj₂ p_rest =>
      let p₀ : G.Walk a b := SimpleGraph.Walk.cons hadj₁ (SimpleGraph.Walk.cons hadj₂ p_rest)
      have hp₀ : p₀.IsPath := hp
      have hmax₀ : ∀ (u v : V) (q : G.Walk u v), q.IsPath → q.length ≤ p₀.length := hmax
      have hdeg_a : G.degree a = 1 :=
        max_path_start_degree_one hAcyc hp₀ (by simp [p₀]) hmax₀
      have hcons₁ := SimpleGraph.Walk.cons_isPath_iff hadj₁ (SimpleGraph.Walk.cons hadj₂ p_rest) |>.mp hp₀
      rcases hcons₁ with ⟨hp', ha_not⟩
      have hza : z ≠ a := by
        intro heq
        subst heq
        exact ha_not (by simp)
      have hw_ge2 : 2 ≤ G.degree w := by
        have hsub : ({a, z} : Finset V) ⊆ G.neighborFinset w := by
          intro x hx
          rcases Finset.mem_insert.mp hx with hxa | hx'
          · rw [hxa]
            exact (G.mem_neighborFinset w a).mpr hadj₁.symm
          · rw [Finset.mem_singleton.mp hx']
            exact (G.mem_neighborFinset w z).mpr hadj₂
        calc
          2 = ({a, z} : Finset V).card := (Finset.card_pair hza.symm).symm
          _ ≤ (G.neighborFinset w).card := Finset.card_le_card hsub
          _ = G.degree w := by rw [SimpleGraph.card_neighborFinset_eq_degree]
      by_cases hw2 : G.degree w = 2
      · exact Or.inr ⟨a, w, z, hdeg_a, hadj₁.symm, hw2, hza, hadj₂⟩
      · left
        have hw3 : 3 ≤ (G.neighborFinset w).card := by
          rw [SimpleGraph.card_neighborFinset_eq_degree]
          omega
        have hrem_pos : 0 < ((G.neighborFinset w \ {a, z}) : Finset V).card := by
          have hc := Finset.card_sdiff_add_card_inter (G.neighborFinset w) ({a, z} : Finset V)
          have hinter : (G.neighborFinset w ∩ {a, z}).card ≤ 2 := by
            calc
              (G.neighborFinset w ∩ {a, z}).card ≤ ({a, z} : Finset V).card :=
                Finset.card_le_card Finset.inter_subset_right
              _ = 2 := Finset.card_pair hza.symm
          omega
        obtain ⟨u', hu'_mem⟩ := Finset.card_pos.mp hrem_pos
        rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
          Finset.mem_singleton, not_or] at hu'_mem
        rcases hu'_mem with ⟨hwu', hu'a, hu'z⟩
        have hu'_not_p' : u' ∉ (SimpleGraph.Walk.cons hadj₂ p_rest).support := by
          intro hu'_supp
          have heq := hAcyc.eq_snd_of_adj_start hp' hwu' hu'_supp
          simp at heq
          exact hu'z heq
        let q₀ : G.Walk u' b := SimpleGraph.Walk.cons hwu'.symm (SimpleGraph.Walk.cons hadj₂ p_rest)
        have hq₀_path : q₀.IsPath :=
          SimpleGraph.Walk.cons_isPath_iff hwu'.symm _ |>.mpr ⟨hp', hu'_not_p'⟩
        have hq₀_len : q₀.length = p₀.length := by simp [q₀, p₀]
        have hmax_q₀ : ∀ (u v : V) (q : G.Walk u v), q.IsPath → q.length ≤ q₀.length := by
          intro u v q hq
          rw [hq₀_len]
          exact hmax₀ u v q hq
        have hdeg_u' : G.degree u' = 1 :=
          max_path_start_degree_one hAcyc hq₀_path (by simp [q₀]) hmax_q₀
        exact ⟨w, a, u', Ne.symm hu'a, hdeg_a, hdeg_u', hadj₁.symm, hwu'⟩

/-- Lovász's 1968 theorem `[Lo68]`: every connected graph on `n ≥ 4` vertices in which every vertex
has odd degree can be decomposed into at most `(n + 1) / 2` edge-disjoint paths. -/
def H1 : Prop :=
  ∀ (n : ℕ), 4 ≤ n →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.Connected →
      (∀ v : Fin n, Odd (G.degree v)) →
      ∃ D : Finset G.Subgraph,
        (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧
        G.IsDecomposition D ∧
        D.card ≤ (n + 1) / 2

/-- Cyclic reduced even-degree-vertex core of Gallai's conjecture: every connected cyclic graph on
`Fin n` (`n ≥ 4`) with more than `(n + 1) / 2` edges, no twin leaves, no leaf adjacent to a
vertex of degree `≤ 2`, and at least one vertex of even degree decomposes into at most
`(n + 1) / 2` edge-disjoint paths. -/
def H2 : Prop :=
  ∀ (n : ℕ), 4 ≤ n →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.Connected →
      ¬ G.IsAcyclic →
      (n + 1) / 2 < G.edgeFinset.card →
      (∀ w u₁ u₂ : Fin n, u₁ ≠ u₂ → G.degree u₁ = 1 → G.degree u₂ = 1 →
        ¬ (G.Adj w u₁ ∧ G.Adj w u₂)) →
      (∀ u w : Fin n, G.degree u = 1 → G.Adj w u → 3 ≤ G.degree w) →
      (∃ v : Fin n, Even (G.degree v)) →
      ∃ D : Finset G.Subgraph,
        (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧
        G.IsDecomposition D ∧
        D.card ≤ (n + 1) / 2

theorem fin_connected_decomposition (h1 : H1) (h2 : H2) :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.Connected →
      ∃ D : Finset G.Subgraph,
        (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧
        G.IsDecomposition D ∧
        D.card ≤ (n + 1) / 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G _ hG
    by_cases hn3 : n ≤ 3
    · exact small_order_decomposition hn3 G hG
    · have hn4 : 4 ≤ n := by omega
      by_cases hsparse : G.edgeFinset.card ≤ (n + 1) / 2
      · obtain ⟨D, hp, hd, hc⟩ := single_edge_decomposition G
        exact ⟨D, hp, hd, hc.trans hsparse⟩
      · have hdense : (n + 1) / 2 < G.edgeFinset.card := by omega
        by_cases htwin :
            ∃ w u₁ u₂ : Fin n, u₁ ≠ u₂ ∧ G.degree u₁ = 1 ∧ G.degree u₂ = 1 ∧
              G.Adj w u₁ ∧ G.Adj w u₂
        · rcases htwin with ⟨w, u₁, u₂, hu12, hd₁, hd₂, hwu₁, hwu₂⟩
          let S : Set (Fin n) := ({u₁, u₂} : Set (Fin n))ᶜ
          have hwS : w ∈ S := by
            simp only [S, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
            exact ⟨hwu₁.ne, hwu₂.ne⟩
          have hconnS : (G.induce S).Connected := by
            refine connected_induce_compl_leaves hG ⟨w, hwS⟩ ?_
            intro u huS
            simp only [S, Set.mem_compl_iff, not_not, Set.mem_insert_iff,
              Set.mem_singleton_iff] at huS
            rcases huS with rfl | rfl
            · exact hd₁
            · exact hd₂
          have hcardS : Fintype.card S = n - 2 := by
            dsimp only [S]
            rw [Fintype.card_compl_set, Fintype.card_fin, ← Set.toFinset_card]
            have htf : ({u₁, u₂} : Set (Fin n)).toFinset = ({u₁, u₂} : Finset (Fin n)) := by
              ext x; simp
            rw [htf, Finset.card_pair hu12]
          let eS : S ≃ Fin (n - 2) := Fintype.equivOfCardEq (by rw [hcardS, Fintype.card_fin])
          let G_small : SimpleGraph (Fin (n - 2)) := (G.induce S).map eS.toEmbedding
          let : DecidableRel G_small.Adj := Classical.decRel G_small.Adj
          have hconn_small : G_small.Connected := connected_map_equiv eS hconnS
          have hlt : n - 2 < n := by omega
          obtain ⟨D_small, hp_s, hd_s, hc_s⟩ := ih (n - 2) hlt G_small hconn_small
          have hpull := iso_pullback_decomposition (SimpleGraph.Iso.map eS (G.induce S))
            ⟨D_small, hp_s, hd_s, hc_s⟩
          obtain ⟨D, hp, hd, hc⟩ := twin_leaf_absorption hu12 hd₁ hd₂ hwu₁ hwu₂ hpull
          refine ⟨D, hp, hd, ?_⟩
          omega
        · by_cases hpendant :
              ∃ u w z : Fin n, G.degree u = 1 ∧ G.Adj w u ∧ G.degree w = 2 ∧ z ≠ u ∧ G.Adj w z
          · rcases hpendant with ⟨u, w, z, hdu, hwu, hdw, hzu, hwz⟩
            let S : Set (Fin n) := ({u} : Set (Fin n))ᶜ
            have hconnS : (G.induce S).Connected := by
              refine connected_induce_compl_leaves hG ⟨w, hwu.ne⟩ ?_
              intro x hxS
              simp only [S, Set.mem_compl_iff, not_not, Set.mem_singleton_iff] at hxS
              subst hxS
              exact hdu
            have hcardS : Fintype.card S = n - 1 := by
              dsimp only [S]
              rw [Fintype.card_compl_set, Fintype.card_fin, ← Set.toFinset_card]
              have htf : ({u} : Set (Fin n)).toFinset = ({u} : Finset (Fin n)) := by
                ext x; simp
              rw [htf, Finset.card_singleton]
            let eS : S ≃ Fin (n - 1) := Fintype.equivOfCardEq (by rw [hcardS, Fintype.card_fin])
            let G_small : SimpleGraph (Fin (n - 1)) := (G.induce S).map eS.toEmbedding
            let : DecidableRel G_small.Adj := Classical.decRel G_small.Adj
            have hconn_small : G_small.Connected := connected_map_equiv eS hconnS
            have hlt : n - 1 < n := by omega
            obtain ⟨D_small, hp_s, hd_s, hc_s⟩ := ih (n - 1) hlt G_small hconn_small
            have hpull := iso_pullback_decomposition (SimpleGraph.Iso.map eS (G.induce S))
              ⟨D_small, hp_s, hd_s, hc_s⟩
            obtain ⟨D, hp, hd, hc⟩ := pendant_deg2_absorption hdu hwu hdw hzu hwz hpull
            refine ⟨D, hp, hd, ?_⟩
            omega
          · have hnot_acyc : ¬ G.IsAcyclic := by
              intro hAcyc
              rcases acyclic_has_reducible_leaf hG hAcyc (by rw [Fintype.card_fin]; exact hn4) with
                ht | hp
              · exact htwin ht
              · exact hpendant hp
            have hno_twin : ∀ w u₁ u₂ : Fin n, u₁ ≠ u₂ → G.degree u₁ = 1 → G.degree u₂ = 1 →
                ¬ (G.Adj w u₁ ∧ G.Adj w u₂) := by
              intro w u₁ u₂ hu12 hd₁ hd₂ hboth
              exact htwin ⟨w, u₁, u₂, hu12, hd₁, hd₂, hboth.1, hboth.2⟩
            have hdeg3 : ∀ u w : Fin n, G.degree u = 1 → G.Adj w u → 3 ≤ G.degree w := by
              intro u w hdu hwu
              have hge1 : 1 ≤ G.degree w := by
                rw [← SimpleGraph.card_neighborFinset_eq_degree]
                exact Finset.card_pos.mpr ⟨u, (G.mem_neighborFinset w u).mpr hwu⟩
              by_cases hdw1 : G.degree w = 1
              · exfalso
                have hrest_pos : 0 < ((Finset.univ \ ({u, w} : Finset (Fin n))) : Finset (Fin n)).card := by
                  have hsub : ({u, w} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
                  rw [Finset.card_sdiff_of_subset hsub, Finset.card_univ, Fintype.card_fin,
                    Finset.card_pair hwu.symm.ne]
                  omega
                obtain ⟨v, hv_mem⟩ := Finset.card_pos.mp hrest_pos
                rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hv_mem
                rcases hv_mem with ⟨_, hvu, hvw⟩
                obtain ⟨q, hq⟩ := hG.exists_isPath u v
                cases q with
                | nil => exact hvu rfl
                | @cons _ x _ hux r =>
                  have hxw : x = w := unique_neighbor_of_degree_one hdu hwu hux
                  subst hxw
                  cases r with
                  | nil => exact hvw rfl
                  | @cons _ y _ hwy r' =>
                    have hyu : y = u := unique_neighbor_of_degree_one hdw1 hwu.symm hwy
                    subst hyu
                    have hcons := SimpleGraph.Walk.cons_isPath_iff hux (SimpleGraph.Walk.cons hwy r') |>.mp hq
                    exact hcons.2 (by simp)
              · by_cases hdw2 : G.degree w = 2
                · exfalso
                  have herase_pos : 0 < ((G.neighborFinset w).erase u).card := by
                    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset w u).mpr hwu),
                      SimpleGraph.card_neighborFinset_eq_degree, hdw2]
                    omega
                  obtain ⟨z, hz_mem⟩ := Finset.card_pos.mp herase_pos
                  have hzu : z ≠ u := Finset.ne_of_mem_erase hz_mem
                  have hwz : G.Adj w z :=
                    (G.mem_neighborFinset w z).mp (Finset.mem_of_mem_erase hz_mem)
                  exact hpendant ⟨u, w, z, hdu, hwu, hdw2, hzu, hwz⟩
                · omega
            by_cases hall_odd : ∀ v : Fin n, Odd (G.degree v)
            · exact h1 n hn4 G hG hall_odd
            · push Not at hall_odd
              rcases hall_odd with ⟨v, hv_not_odd⟩
              have hv_even : Even (G.degree v) := Nat.not_odd_iff_even.mp hv_not_odd
              exact h2 n hn4 G hG hnot_acyc hdense hno_twin hdeg3 ⟨v, hv_even⟩

theorem main : H1 → H2 → type_of% @Erdos583.erdos_583 := by
  classical
  intro h1 h2 V _ G hG
  let n : ℕ := Fintype.card V
  let e : V ≃ Fin n := Fintype.equivFin V
  let G' : SimpleGraph (Fin n) := G.map e.toEmbedding
  let : DecidableRel G'.Adj := Classical.decRel G'.Adj
  have hG' : G'.Connected := connected_map_equiv e hG
  obtain ⟨D', hp', hd', hc'⟩ := fin_connected_decomposition h1 h2 n G' hG'
  obtain ⟨D, hp, hd, hc⟩ := iso_pullback_decomposition (SimpleGraph.Iso.map e G) ⟨D', hp', hd', hc'⟩
  refine ⟨D, hp, hd, ?_⟩
  rw [ceil_half_eq]
  exact hc

end OMA.R_Erdos583_erdos_583_R1
