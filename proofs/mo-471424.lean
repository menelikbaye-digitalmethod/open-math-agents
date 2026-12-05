import OMAStatements.S_mo_471424
import Mathlib

open OMA.S_mo_471424 SimpleGraph Finset
open scoped Classical

namespace OMA_mo_471424_Proof

private abbrev EColor {V : Type*} (G : SimpleGraph V) (k : ℕ) :=
  G.lineGraph.Coloring (Fin k)

private lemma finite_ecolor {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    Finite (EColor G k) :=
  Finite.of_injective (fun c : EColor G k => (c : G.edgeSet → Fin k)) DFunLike.coe_injective

private def mkEColor {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (f : G.edgeSet → Fin k)
    (hf : ∀ e₁ e₂ : G.edgeSet, e₁ ≠ e₂ →
      (∃ v, v ∈ (e₁ : Sym2 V) ∧ v ∈ (e₂ : Sym2 V)) → f e₁ ≠ f e₂) :
    EColor G k :=
  SimpleGraph.Coloring.mk f (fun h => by
    rw [lineGraph_adj_iff_exists] at h
    exact hf _ _ h.1 h.2)

@[simp]
private lemma mkEColor_apply {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (f : G.edgeSet → Fin k)
    (hf : ∀ e₁ e₂ : G.edgeSet, e₁ ≠ e₂ →
      (∃ v, v ∈ (e₁ : Sym2 V) ∧ v ∈ (e₂ : Sym2 V)) → f e₁ ≠ f e₂)
    (x : G.edgeSet) : mkEColor f hf x = f x := rfl

private lemma mem_nf_iff {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v : V} : v ∈ G.neighborFinset u ↔ G.Adj u v := by simp

private lemma mem_ef_iff {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {e : Sym2 V} : e ∈ G.edgeFinset ↔ e ∈ G.edgeSet := by simp

private lemma mem_if_iff {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {v : V} {e : Sym2 V} : e ∈ G.incidenceFinset v ↔ e ∈ G.edgeSet ∧ v ∈ e := by
  rw [SimpleGraph.mem_incidenceFinset]; rfl

private lemma mem_deleteEdges_iff {V : Type*} {G : SimpleGraph V} {s : Set (Sym2 V)}
    {e : Sym2 V} : e ∈ (G.deleteEdges s).edgeSet ↔ e ∈ G.edgeSet ∧ e ∉ s := by
  rw [edgeSet_deleteEdges]; rfl

private lemma degree_deleteEdges_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (s : Set (Sym2 V)) [DecidableRel (G.deleteEdges s).Adj] (v : V) :
    (G.deleteEdges s).degree v ≤ G.degree v := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  exact Finset.card_le_card (fun w hw =>
    mem_nf_iff.mpr (G.deleteEdges_le s (mem_nf_iff.mp hw)))

private lemma perm_eq_of_eq_on_compl_singleton {α : Type*} (σ₁ σ₂ : Equiv.Perm α) (x : α)
    (h : ∀ y, y ≠ x → σ₁ y = σ₂ y) : σ₁ = σ₂ := by
  ext a
  by_cases ha : a = x
  · subst ha
    by_contra hne
    have hy : σ₂.symm (σ₁ a) ≠ a := fun heq => hne (by simpa using congrArg σ₂ heq)
    have h1 := h _ hy
    rw [Equiv.apply_symm_apply] at h1
    exact hy (σ₁.injective h1)
  · exact h a ha

/-- Extending every coloring of `G - e` by a valid color for `e` multiplies the count by at least
`k - b` whenever at most `b` edges of `G - e` share a vertex with `e`. -/
private lemma numEdgeColorings_delete_one_mul_le {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k b : ℕ) {e : Sym2 V} (he : e ∈ G.edgeFinset)
    (hb : ((G.deleteEdges {e}).edgeFinset.filter (fun e' => ∃ v, v ∈ e ∧ v ∈ e')).card ≤ b) :
    (k - b) * numEdgeColorings (G.deleteEdges {e}) k ≤ numEdgeColorings G k := by
  set G' := G.deleteEdges {e}
  set A := G'.edgeFinset.filter (fun e' => ∃ v, v ∈ e ∧ v ∈ e')
  have : Finite (EColor G k) := finite_ecolor G k
  have : Finite (EColor G' k) := finite_ecolor G' k
  have hmem : ∀ e' : G'.edgeSet, (e' : Sym2 V) ∈ G.edgeSet :=
    fun e' => (mem_deleteEdges_iff.mp e'.2).1
  have hne_e : ∀ e' : G'.edgeSet, (e' : Sym2 V) ≠ e :=
    fun e' => (mem_deleteEdges_iff.mp e'.2).2
  let avail (c : EColor G' k) : Finset (Fin k) :=
    Finset.univ.filter (fun col => ∀ e' : G'.edgeSet, (∃ v, v ∈ e ∧ v ∈ (e' : Sym2 V)) → c e' ≠ col)
  have havail : ∀ c : EColor G' k, k - b ≤ (avail c).card := by
    intro c
    let bad : Finset (Fin k) :=
      A.attach.image (fun x => c ⟨x.1, mem_ef_iff.mp (Finset.mem_filter.mp x.2).1⟩)
    have hsub : Finset.univ \ bad ⊆ avail c := by
      intro col hcol
      rw [Finset.mem_sdiff] at hcol
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ col, fun e' hv hceq => hcol.2 ?_⟩
      have he'A : (e' : Sym2 V) ∈ A :=
        Finset.mem_filter.mpr ⟨mem_ef_iff.mpr e'.2, hv⟩
      exact Finset.mem_image.mpr ⟨⟨e'.1, he'A⟩, Finset.mem_attach _ _, hceq⟩
    have hbad : bad.card ≤ b := (Finset.card_image_le.trans (by simp [A])).trans hb
    have hcard : k - bad.card ≤ (avail c).card := by
      have h1 : (Finset.univ \ bad).card = k - bad.card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ bad), Finset.card_univ, Fintype.card_fin]
      exact h1 ▸ Finset.card_le_card hsub
    exact (Nat.sub_le_sub_left hbad k).trans hcard
  let chooseCol (c : EColor G' k) (i : Fin (k - b)) : Fin k :=
    ((avail c).orderEmbOfFin rfl) (Fin.castLE (havail c) i)
  have hchoose_mem : ∀ c i, chooseCol c i ∈ avail c := fun c i =>
    Finset.orderEmbOfFin_mem (avail c) rfl (Fin.castLE (havail c) i)
  have hchoose_inj : ∀ c, Function.Injective (chooseCol c) := fun c i j hij => by
    have h1 := ((avail c).orderEmbOfFin rfl).injective hij
    exact Fin.ext (by simpa [Fin.castLE] using congrArg Fin.val h1)
  let Φ : EColor G' k × Fin (k - b) → EColor G k := fun ⟨c, i⟩ =>
    mkEColor
      (fun x => if h : (x : Sym2 V) = e then chooseCol c i
        else c ⟨x.1, mem_deleteEdges_iff.mpr ⟨x.2, h⟩⟩)
      (fun e₁ e₂ hne hv => by
        by_cases h1 : (e₁ : Sym2 V) = e
        · have h2 : (e₂ : Sym2 V) ≠ e := fun h2 => hne (Subtype.ext (h1.trans h2.symm))
          simp only [h1, ↓reduceDIte, h2]
          have hmemA := (Finset.mem_filter.mp (hchoose_mem c i)).2
            ⟨e₂.1, mem_deleteEdges_iff.mpr ⟨e₂.2, h2⟩⟩
          exact (hmemA (by simpa [h1] using hv)).symm
        · by_cases h2 : (e₂ : Sym2 V) = e
          · simp only [h1, ↓reduceDIte, h2]
            have hmemA := (Finset.mem_filter.mp (hchoose_mem c i)).2
              ⟨e₁.1, mem_deleteEdges_iff.mpr ⟨e₁.2, h1⟩⟩
            exact hmemA (by rcases hv with ⟨v, hv1, hv2⟩; exact ⟨v, h2 ▸ hv2, hv1⟩)
          · simp only [h1, ↓reduceDIte, h2]
            have hadj : G'.lineGraph.Adj
                ⟨e₁.1, mem_deleteEdges_iff.mpr ⟨e₁.2, h1⟩⟩
                ⟨e₂.1, mem_deleteEdges_iff.mpr ⟨e₂.2, h2⟩⟩ := by
              rw [lineGraph_adj_iff_exists]
              exact ⟨fun h => hne (Subtype.ext (Subtype.mk.inj h)), hv⟩
            exact c.valid hadj)
  have hΦ_inj : Function.Injective Φ := by
    rintro ⟨c₁, i₁⟩ ⟨c₂, i₂⟩ h
    have hc : c₁ = c₂ := by
      ext x
      have hx := congrArg (fun f : EColor G k => f ⟨x.1, hmem x⟩) h
      simp only [Φ, mkEColor_apply, hne_e x, ↓reduceDIte] at hx
      exact congrArg Fin.val hx
    subst hc
    have hi : chooseCol c₁ i₁ = chooseCol c₁ i₂ := by
      have hx := congrArg (fun f : EColor G k => f ⟨e, mem_ef_iff.mp he⟩) h
      simp only [Φ, mkEColor_apply, ↓reduceDIte] at hx
      exact hx
    exact Prod.ext rfl (hchoose_inj c₁ hi)
  have hle := Nat.card_le_card_of_injective Φ hΦ_inj
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Fin (k - b)), Fintype.card_fin, mul_comm] at hle
  exact hle

/-- A graph is a clique on `S` (with all vertices outside `S` isolated). -/
private def IsCliqueOn {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) : Prop :=
  (∀ v, 0 < G.degree v ↔ v ∈ S) ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v

private lemma card_edges_of_isCliqueOn {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Finset V} (h : IsCliqueOn G S) :
    2 * G.edgeFinset.card = S.card * (S.card - 1) := by
  have hdeg : ∀ v ∈ S, G.degree v = S.card - 1 := by
    intro v hv
    have hnf : G.neighborFinset v = S.erase v := by
      ext w
      simp only [mem_nf_iff, Finset.mem_erase]
      constructor
      · intro hadj
        refine ⟨hadj.ne.symm, (h.1 w).mp ?_⟩
        rw [← card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨v, mem_nf_iff.mpr hadj.symm⟩
      · rintro ⟨hne, hw⟩
        exact h.2 v hv w hw hne.symm
    rw [← card_neighborFinset_eq_degree, hnf, Finset.card_erase_of_mem hv]
  have hsum : ∑ v, G.degree v = ∑ v ∈ S, G.degree v := by
    symm
    refine Finset.sum_subset (Finset.subset_univ S) ?_
    intro v _ hv
    have h0 := mt (h.1 v).mp hv
    omega
  rw [← G.sum_degrees_eq_twice_card_edges, hsum, Finset.sum_congr rfl hdeg, Finset.sum_const, smul_eq_mul]

/-- **Lemma 1**: Every nonempty graph with max degree `≤ d` (`d ≥ 2`) and `≤ 2d - 2` edges either
has an edge `uv` with `deg u + deg v ≤ d + 1`, or is `K_4` (with `d = 4`), or `K_5` (with `d = 6`). -/
private lemma exists_low_deg_edge_or_K4_K5 {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) (hd : 2 ≤ d) (hne : G.edgeFinset.Nonempty)
    (hdeg : ∀ v, G.degree v ≤ d) (hedge : G.edgeFinset.card ≤ 2 * d - 2) :
    (∃ u v, G.Adj u v ∧ G.degree u + G.degree v ≤ d + 1) ∨
    (d = 4 ∧ ∃ S : Finset V, S.card = 4 ∧ IsCliqueOn G S) ∨
    (d = 6 ∧ ∃ S : Finset V, S.card = 5 ∧ IsCliqueOn G S) := by
  by_cases hlow : ∃ u v, G.Adj u v ∧ G.degree u + G.degree v ≤ d + 1
  · exact Or.inl hlow
  right
  have hge : ∀ u v, G.Adj u v → d + 2 ≤ G.degree u + G.degree v := fun u v hadj => by
    by_contra h
    exact hlow ⟨u, v, hadj, by omega⟩
  set S : Finset V := Finset.univ.filter (fun v => 0 < G.degree v)
  have hS_iff : ∀ v, 0 < G.degree v ↔ v ∈ S := fun v => by simp [S]
  have hS_ne : S.Nonempty := by
    rcases hne with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : G.Adj u v := mem_ef_iff.mp he
      refine ⟨u, (hS_iff u).mp ?_⟩
      rw [← card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨v, mem_nf_iff.mpr hadj⟩
  obtain ⟨u₀, hu₀S, hu₀_min⟩ := Finset.exists_min_image S (fun v => G.degree v) hS_ne
  set δ := G.degree u₀
  have hδ_pos : 0 < δ := (hS_iff u₀).mpr hu₀S
  have hδ_le_d : δ ≤ d := hdeg u₀
  have hsum_le : ∑ v ∈ S, G.degree v ≤ 4 * d - 4 := by
    have hsum : ∑ v ∈ S, G.degree v = ∑ v, G.degree v := by
      refine Finset.sum_subset (Finset.subset_univ S) ?_
      intro v _ hv
      have := mt (hS_iff v).mp hv
      omega
    rw [hsum, G.sum_degrees_eq_twice_card_edges]
    omega
  set N := G.neighborFinset u₀
  have hN_card : N.card = δ := card_neighborFinset_eq_degree G u₀
  have hN_sub : N ⊆ S := by
    intro v hv
    refine (hS_iff v).mp ?_
    rw [← card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨u₀, mem_nf_iff.mpr (mem_nf_iff.mp hv).symm⟩
  have hu₀_not_N : u₀ ∉ N := by simp [N]
  have hN_ne : N.Nonempty := Finset.card_pos.mp (hN_card ▸ hδ_pos)
  obtain ⟨v₀, hv₀N⟩ := hN_ne
  have hv₀_adj : G.Adj u₀ v₀ := mem_nf_iff.mp hv₀N
  have hδ_ge2 : 2 ≤ δ := by
    have h1 := hge u₀ v₀ hv₀_adj
    have h2 := hdeg v₀
    omega
  have hUN_sub : insert u₀ N ⊆ S := Finset.insert_subset hu₀S hN_sub
  have hUN_card : (insert u₀ N).card = δ + 1 := by
    rw [Finset.card_insert_of_notMem hu₀_not_N, hN_card]
  have hS_ge_δ1 : δ + 1 ≤ S.card := by
    rw [← hUN_card]
    exact Finset.card_le_card hUN_sub
  have hS_ge_v0 : d + 3 - δ ≤ S.card := by
    have hsub : insert v₀ (G.neighborFinset v₀) ⊆ S := by
      refine Finset.insert_subset (hN_sub hv₀N) ?_
      intro w hw
      refine (hS_iff w).mp ?_
      rw [← card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨v₀, mem_nf_iff.mpr (mem_nf_iff.mp hw).symm⟩
    have hcard : (insert v₀ (G.neighborFinset v₀)).card = G.degree v₀ + 1 := by
      rw [Finset.card_insert_of_notMem (by simp), card_neighborFinset_eq_degree]
    have hle := Finset.card_le_card hsub
    rw [hcard] at hle
    have h1 := hge u₀ v₀ hv₀_adj
    omega
  have hsum_ge_mul : S.card * δ ≤ ∑ v ∈ S, G.degree v := by
    calc S.card * δ = ∑ _v ∈ S, δ := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ v ∈ S, G.degree v := Finset.sum_le_sum (fun v hv => hu₀_min v hv)
  have hsum_split : δ + δ * (d + 2 - δ) + (S.card - (δ + 1)) * δ ≤ ∑ v ∈ S, G.degree v := by
    set R := S \ insert u₀ N
    have hdisj : Disjoint (insert u₀ N) R := Finset.disjoint_sdiff
    have hunion : insert u₀ N ∪ R = S := Finset.union_sdiff_of_subset hUN_sub
    have hR_card : R.card = S.card - (δ + 1) := by
      rw [Finset.card_sdiff_of_subset hUN_sub, hUN_card]
    have h1 : ∑ v ∈ S, G.degree v =
        G.degree u₀ + ∑ v ∈ N, G.degree v + ∑ w ∈ R, G.degree w := by
      rw [← hunion, Finset.sum_union hdisj, Finset.sum_insert hu₀_not_N, add_assoc]
    have hN_sum : δ * (d + 2 - δ) ≤ ∑ v ∈ N, G.degree v := by
      calc δ * (d + 2 - δ) = ∑ _v ∈ N, (d + 2 - δ) := by
            rw [Finset.sum_const, smul_eq_mul, hN_card]
        _ ≤ ∑ v ∈ N, G.degree v := Finset.sum_le_sum (fun v hv => by
            have := hge u₀ v (mem_nf_iff.mp hv)
            omega)
    have hR_sum : (S.card - (δ + 1)) * δ ≤ ∑ w ∈ R, G.degree w := by
      calc (S.card - (δ + 1)) * δ = ∑ _w ∈ R, δ := by
            rw [Finset.sum_const, smul_eq_mul, hR_card]
        _ ≤ ∑ w ∈ R, G.degree w := Finset.sum_le_sum (fun w hw =>
            hu₀_min w (Finset.mem_sdiff.mp hw).1)
    rw [h1]
    exact add_le_add (add_le_add le_rfl hN_sum) hR_sum
  have hclique_of_card : S.card = δ + 1 → IsCliqueOn G S := by
    intro hcard
    refine ⟨hS_iff, fun u hu v hv hne => ?_⟩
    have hsub : G.neighborFinset u ⊆ S.erase u := by
      intro w hw
      refine Finset.mem_erase.mpr ⟨(mem_nf_iff.mp hw).ne.symm, (hS_iff w).mp ?_⟩
      rw [← card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨u, mem_nf_iff.mpr (mem_nf_iff.mp hw).symm⟩
    have hcard_le : (S.erase u).card ≤ (G.neighborFinset u).card := by
      rw [Finset.card_erase_of_mem hu, card_neighborFinset_eq_degree]
      have := hu₀_min u hu
      omega
    have heq : G.neighborFinset u = S.erase u := Finset.eq_of_subset_of_card_le hsub hcard_le
    exact mem_nf_iff.mp (heq ▸ Finset.mem_erase.mpr ⟨hne.symm, hv⟩)
  by_cases hδ2 : δ = 2
  · exfalso
    rw [hδ2] at hsum_split hS_ge_v0
    omega
  by_cases hδ3 : δ = 3
  · left
    have hS4 : S.card = 4 := by
      rw [hδ3] at hsum_split hS_ge_δ1 hS_ge_v0 hδ_le_d
      omega
    have hd4 : d = 4 := by
      rw [hδ3] at hsum_split hS_ge_v0 hδ_le_d
      rw [hS4] at hsum_split hS_ge_v0
      omega
    exact ⟨hd4, S, hS4, hclique_of_card (by omega)⟩
  by_cases hδ4 : δ = 4
  · right
    have hS5 : S.card = 5 := by
      rw [hδ4] at hsum_split hS_ge_δ1 hS_ge_v0 hδ_le_d
      omega
    have hd6 : d = 6 := by
      rw [hδ4] at hsum_ge_mul hS_ge_v0 hδ_le_d
      rw [hS5] at hsum_ge_mul hS_ge_v0
      omega
    exact ⟨hd6, S, hS5, hclique_of_card (by omega)⟩
  exfalso
  have hδ5 : 5 ≤ δ := by omega
  by_cases hcase : d ≤ 2 * δ - 2
  · have h1 : (δ + 1) * δ ≤ 4 * d - 4 :=
      (Nat.mul_le_mul_right δ hS_ge_δ1).trans (hsum_ge_mul.trans hsum_le)
    have h2 : 4 * d - 4 ≤ 8 * δ - 12 := by omega
    have h3 : (δ + 1) * δ + 12 ≤ 8 * δ := by omega
    nlinarith
  · have h1 : (d + 3 - δ) * δ ≤ 4 * d - 4 :=
      (Nat.mul_le_mul_right δ hS_ge_v0).trans (hsum_ge_mul.trans hsum_le)
    have h2 : d + 3 ≥ δ := by omega
    have h3 : 2 * δ - 1 ≤ d := by omega
    zify [h2, show 4 * d ≥ 4 by omega, show 2 * δ ≥ 1 by omega] at h1 h3
    nlinarith

private lemma fin4_xor_lt (a b : Fin 4) : a.val ^^^ b.val < 4 := by
  revert a b; decide

private lemma fin4_xor_ne (a b c : Fin 4) (h : b ≠ c) : a.val ^^^ b.val ≠ a.val ^^^ c.val := by
  revert a b c h; decide

/-- Explicit 4-edge-coloring when all non-isolated vertices lie in a 4-element set. -/
private lemma colorable_four_of_clique4 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Finset V} (hcard : S.card = 4) (hcl : IsCliqueOn G S) :
    G.lineGraph.Colorable 4 := by
  have heq : Fintype.card S = 4 := by rw [Fintype.card_coe, hcard]
  obtain ⟨e⟩ := Fintype.truncEquivFinOfCardEq heq
  have hmemS : ∀ u v, G.Adj u v → u ∈ S := fun u v hadj => (hcl.1 u).mp (by
    rw [← card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨v, mem_nf_iff.mpr hadj⟩)
  let colPair : V → V → Fin 4 := fun u v =>
    if hu : u ∈ S then if hv : v ∈ S then
      ⟨(e ⟨u, hu⟩).val ^^^ (e ⟨v, hv⟩).val, fin4_xor_lt _ _⟩
    else 0 else 0
  have hsymm : ∀ u v, colPair u v = colPair v u := fun u v => by
    dsimp only [colPair]
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp [hu, hv, Nat.xor_comm]
  refine ⟨mkEColor (fun x => Sym2.lift ⟨colPair, hsymm⟩ x.1) ?_⟩
  intro e₁ e₂ hne ⟨v, hv₁, hv₂⟩
  rcases e₁ with ⟨e₁, he₁⟩
  rcases e₂ with ⟨e₂, he₂⟩
  induction e₁ using Sym2.ind with
  | _ u₁ w₁ =>
    induction e₂ using Sym2.ind with
    | _ u₂ w₂ =>
      have hadj1 : G.Adj u₁ w₁ := he₁
      have hadj2 : G.Adj u₂ w₂ := he₂
      have hu₁ : u₁ ∈ S := hmemS u₁ w₁ hadj1
      have hw₁ : w₁ ∈ S := hmemS w₁ u₁ hadj1.symm
      have hu₂ : u₂ ∈ S := hmemS u₂ w₂ hadj2
      have hw₂ : w₂ ∈ S := hmemS w₂ u₂ hadj2.symm
      have hne_s : s(u₁, w₁) ≠ s(u₂, w₂) := fun h => hne (Subtype.ext h)
      simp only [Sym2.mem_iff] at hv₁ hv₂
      have hne_fin : ∀ x y : V, (hx : x ∈ S) → (hy : y ∈ S) → x ≠ y → e ⟨x, hx⟩ ≠ e ⟨y, hy⟩ :=
        fun x y hx hy hxy heq => hxy (congrArg Subtype.val (e.injective heq))
      intro heq_col
      simp only [Sym2.lift_mk, colPair, hu₁, hw₁, hu₂, hw₂, ↓reduceDIte, Fin.mk.injEq] at heq_col
      rcases hv₁ with rfl | rfl <;> rcases hv₂ with rfl | rfl
      · exact fin4_xor_ne _ _ _ (hne_fin w₁ w₂ hw₁ hw₂ (fun h => hne_s (by rw [h]))) heq_col
      · rw [Nat.xor_comm (e ⟨u₂, hu₂⟩).val] at heq_col
        exact fin4_xor_ne _ _ _ (hne_fin w₁ u₂ hw₁ hu₂ (fun h => hne_s (by rw [h, Sym2.eq_swap]))) heq_col
      · rw [Nat.xor_comm (e ⟨u₁, hu₁⟩).val] at heq_col
        exact fin4_xor_ne _ _ _ (hne_fin u₁ w₂ hu₁ hw₂ (fun h => hne_s (by rw [h, Sym2.eq_swap]))) heq_col
      · rw [Nat.xor_comm (e ⟨u₁, hu₁⟩).val, Nat.xor_comm (e ⟨u₂, hu₂⟩).val] at heq_col
        exact fin4_xor_ne _ _ _ (hne_fin u₁ u₂ hu₁ hu₂ (fun h => hne_s (by rw [h]))) heq_col

private lemma fin5_add_mod_ne (a b c : Fin 5) (h : b ≠ c) :
    (a.val + b.val) % 5 ≠ (a.val + c.val) % 5 := by
  revert a b c h; decide

/-- Explicit 6-edge-coloring when all non-isolated vertices lie in a 5-element set. -/
private lemma colorable_six_of_clique5 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Finset V} (hcard : S.card = 5) (hcl : IsCliqueOn G S) :
    G.lineGraph.Colorable 6 := by
  have heq : Fintype.card S = 5 := by rw [Fintype.card_coe, hcard]
  obtain ⟨e⟩ := Fintype.truncEquivFinOfCardEq heq
  have hmemS : ∀ u v, G.Adj u v → u ∈ S := fun u v hadj => (hcl.1 u).mp (by
    rw [← card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨v, mem_nf_iff.mpr hadj⟩)
  let colPair : V → V → Fin 6 := fun u v =>
    if hu : u ∈ S then if hv : v ∈ S then
      ⟨((e ⟨u, hu⟩).val + (e ⟨v, hv⟩).val) % 5, by omega⟩
    else 0 else 0
  have hsymm : ∀ u v, colPair u v = colPair v u := fun u v => by
    dsimp only [colPair]
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp [hu, hv, Nat.add_comm]
  refine ⟨mkEColor (fun x => Sym2.lift ⟨colPair, hsymm⟩ x.1) ?_⟩
  intro e₁ e₂ hne ⟨v, hv₁, hv₂⟩
  rcases e₁ with ⟨e₁, he₁⟩
  rcases e₂ with ⟨e₂, he₂⟩
  induction e₁ using Sym2.ind with
  | _ u₁ w₁ =>
    induction e₂ using Sym2.ind with
    | _ u₂ w₂ =>
      have hadj1 : G.Adj u₁ w₁ := he₁
      have hadj2 : G.Adj u₂ w₂ := he₂
      have hu₁ : u₁ ∈ S := hmemS u₁ w₁ hadj1
      have hw₁ : w₁ ∈ S := hmemS w₁ u₁ hadj1.symm
      have hu₂ : u₂ ∈ S := hmemS u₂ w₂ hadj2
      have hw₂ : w₂ ∈ S := hmemS w₂ u₂ hadj2.symm
      have hne_s : s(u₁, w₁) ≠ s(u₂, w₂) := fun h => hne (Subtype.ext h)
      simp only [Sym2.mem_iff] at hv₁ hv₂
      have hne_fin : ∀ x y : V, (hx : x ∈ S) → (hy : y ∈ S) → x ≠ y → e ⟨x, hx⟩ ≠ e ⟨y, hy⟩ :=
        fun x y hx hy hxy heq => hxy (congrArg Subtype.val (e.injective heq))
      intro heq_col
      simp only [Sym2.lift_mk, colPair, hu₁, hw₁, hu₂, hw₂, ↓reduceDIte, Fin.mk.injEq] at heq_col
      rcases hv₁ with rfl | rfl <;> rcases hv₂ with rfl | rfl
      · exact fin5_add_mod_ne _ _ _ (hne_fin w₁ w₂ hw₁ hw₂ (fun h => hne_s (by rw [h]))) heq_col
      · rw [Nat.add_comm (e ⟨u₂, hu₂⟩).val] at heq_col
        exact fin5_add_mod_ne _ _ _ (hne_fin w₁ u₂ hw₁ hu₂ (fun h => hne_s (by rw [h, Sym2.eq_swap]))) heq_col
      · rw [Nat.add_comm (e ⟨u₁, hu₁⟩).val] at heq_col
        exact fin5_add_mod_ne _ _ _ (hne_fin u₁ w₂ hu₁ hw₂ (fun h => hne_s (by rw [h, Sym2.eq_swap]))) heq_col
      · rw [Nat.add_comm (e ⟨u₁, hu₁⟩).val, Nat.add_comm (e ⟨u₂, hu₂⟩).val] at heq_col
        exact fin5_add_mod_ne _ _ _ (hne_fin u₁ u₂ hu₁ hu₂ (fun h => hne_s (by rw [h]))) heq_col

/-- Number of edges in `G - {s(u, v)}` sharing a vertex with `s(u, v)` is at most
`deg u + deg v - 2`. -/
private lemma card_adj_edges_le {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v : V} (hadj : G.Adj u v) :
    ((G.deleteEdges {s(u, v)}).edgeFinset.filter (fun e' => ∃ w, w ∈ s(u, v) ∧ w ∈ e')).card ≤
      G.degree u + G.degree v - 2 := by
  set e := s(u, v)
  set G' := G.deleteEdges {e}
  have he : e ∈ G.edgeFinset := mem_ef_iff.mpr hadj
  have hsub : G'.edgeFinset.filter (fun e' => ∃ w, w ∈ e ∧ w ∈ e') ⊆
      (G.incidenceFinset u).erase e ∪ (G.incidenceFinset v).erase e := by
    intro e' he'
    rw [Finset.mem_filter] at he'
    have he'_mem : e' ∈ G.edgeFinset ∧ e' ≠ e := by
      have h := mem_deleteEdges_iff.mp (mem_ef_iff.mp he'.1)
      exact ⟨mem_ef_iff.mpr h.1, h.2⟩
    rcases he'.2 with ⟨w, hw1, hw2⟩
    simp only [e, Sym2.mem_iff] at hw1
    rw [Finset.mem_union]
    rcases hw1 with rfl | rfl
    · left
      exact Finset.mem_erase.mpr ⟨he'_mem.2, mem_if_iff.mpr ⟨mem_ef_iff.mp he'_mem.1, hw2⟩⟩
    · right
      exact Finset.mem_erase.mpr ⟨he'_mem.2, mem_if_iff.mpr ⟨mem_ef_iff.mp he'_mem.1, hw2⟩⟩
  have heu : e ∈ G.incidenceFinset u := mem_if_iff.mpr ⟨hadj, Sym2.mem_mk_left u v⟩
  have hev : e ∈ G.incidenceFinset v := mem_if_iff.mpr ⟨hadj, Sym2.mem_mk_right u v⟩
  have hdu : 1 ≤ G.degree u := by
    rw [← G.card_incidenceFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨e, heu⟩
  have hdv : 1 ≤ G.degree v := by
    rw [← G.card_incidenceFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨e, hev⟩
  calc _ ≤ ((G.incidenceFinset u).erase e ∪ (G.incidenceFinset v).erase e).card := Finset.card_le_card hsub
    _ ≤ ((G.incidenceFinset u).erase e).card + ((G.incidenceFinset v).erase e).card := Finset.card_union_le _ _
    _ = (G.degree u - 1) + (G.degree v - 1) := by
        rw [Finset.card_erase_of_mem heu, Finset.card_erase_of_mem hev,
          G.card_incidenceFinset_eq_degree, G.card_incidenceFinset_eq_degree]
    _ = G.degree u + G.degree v - 2 := by omega

/-- **Lemma 2**: Any graph with `d ≥ 2`, max degree `≤ d`, and `≤ 2d - 2` edges is `d`-edge-colorable. -/
private lemma colorable_of_maxDeg_le_of_edges_le {V : Type} [Fintype V] (d : ℕ) (hd : 2 ≤ d) :
    ∀ m : ℕ, ∀ (G : SimpleGraph V) [DecidableRel G.Adj], G.edgeFinset.card = m →
      (∀ v, G.degree v ≤ d) → m ≤ 2 * d - 2 → G.lineGraph.Colorable d := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro G _ hm hdeg hedge
    by_cases hm0 : m = 0
    · have hemp : G.edgeFinset = ∅ := Finset.card_eq_zero.mp (hm.trans hm0)
      refine ⟨mkEColor (fun e => False.elim ?_) (fun e => False.elim ?_)⟩
      · exact Finset.notMem_empty e.1 (hemp ▸ mem_ef_iff.mpr e.2)
      · exact Finset.notMem_empty e.1 (hemp ▸ mem_ef_iff.mpr e.2)
    have hne : G.edgeFinset.Nonempty := Finset.card_pos.mp (by omega)
    rcases exists_low_deg_edge_or_K4_K5 G d hd hne hdeg (hm ▸ hedge) with
      ⟨u, v, hadj, hsum⟩ | ⟨rfl, S, hS4, hcl⟩ | ⟨rfl, S, hS5, hcl⟩
    · set e := s(u, v)
      set G' := G.deleteEdges {e}
      have he : e ∈ G.edgeFinset := mem_ef_iff.mpr hadj
      have hG'_card : G'.edgeFinset.card = m - 1 := by
        have h1 : G'.edgeFinset = G.edgeFinset.erase e := by
          ext x; simp [G', and_comm]
        rw [h1, Finset.card_erase_of_mem he, hm]
      have hG'_deg : ∀ w, G'.degree w ≤ d := fun w =>
        (degree_deleteEdges_le G {e} w).trans (hdeg w)
      have hcol' : G'.lineGraph.Colorable d :=
        ih (m - 1) (by omega) G' hG'_card hG'_deg (by omega)
      have hpos' : 0 < numEdgeColorings G' d := by
        rcases hcol' with ⟨c⟩
        have : Finite (EColor G' d) := finite_ecolor G' d
        have : Nonempty (EColor G' d) := ⟨c⟩
        exact Nat.card_pos
      have hA : (G'.edgeFinset.filter (fun e' => ∃ w, w ∈ e ∧ w ∈ e')).card ≤ d - 1 :=
        (card_adj_edges_le G hadj).trans (by omega)
      have hmul := numEdgeColorings_delete_one_mul_le G d (d - 1) he hA
      have hpos : 0 < numEdgeColorings G d := by
        have : 1 ≤ d - (d - 1) := by omega
        nlinarith
      have : Finite (EColor G d) := finite_ecolor G d
      have : Nonempty (EColor G d) := (Nat.card_pos_iff.mp hpos).1
      exact ⟨Classical.arbitrary (EColor G d)⟩
    · exact colorable_four_of_clique4 hS4 hcl
    · exact colorable_six_of_clique5 hS5 hcl

/-- Transfer `numEdgeColorings` from a clique on `S` (`S.card = n`) to `⊤ : SimpleGraph (Fin n)`. -/
private lemma numEdgeColorings_eq_of_isCliqueOn {V : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Finset V} {n k : ℕ} [NeZero n] (hcard : S.card = n)
    (hcl : IsCliqueOn G S) :
    numEdgeColorings G k = numEdgeColorings (⊤ : SimpleGraph (Fin n)) k := by
  have heq : Fintype.card S = n := by rw [Fintype.card_coe, hcard]
  obtain ⟨e⟩ := Fintype.truncEquivFinOfCardEq heq
  have hmemS : ∀ u v, G.Adj u v → u ∈ S := fun u v hadj => (hcl.1 u).mp (by
    rw [← card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨v, mem_nf_iff.mpr hadj⟩)
  let toF : G.edgeSet → (⊤ : SimpleGraph (Fin n)).edgeSet := fun x =>
    ⟨Sym2.lift ⟨fun u v => if hu : u ∈ S then if hv : v ∈ S then s(e ⟨u, hu⟩, e ⟨v, hv⟩) else s(0, 0) else s(0, 0),
      fun u v => by by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp [hu, hv, Sym2.eq_swap]⟩ x.1, by
      rcases x with ⟨x, hx⟩
      induction x using Sym2.ind with
      | _ u v =>
        have hadj : G.Adj u v := hx
        have hu : u ∈ S := hmemS u v hadj
        have hv : v ∈ S := hmemS v u hadj.symm
        simp only [Sym2.lift_mk, hu, hv, ↓reduceDIte]
        exact fun h => hadj.ne (congrArg Subtype.val (e.injective h))⟩
  let invF : (⊤ : SimpleGraph (Fin n)).edgeSet → G.edgeSet := fun y =>
    ⟨y.1.map (fun i => (e.symm i).1), by
      rcases y with ⟨y, hy⟩
      induction y using Sym2.ind with
      | _ i j =>
        have hij : i ≠ j := hy
        exact hcl.2 (e.symm i).1 (e.symm i).2 (e.symm j).1 (e.symm j).2
          (fun h => hij (e.symm.injective (Subtype.ext h)))⟩
  have hleft : Function.LeftInverse invF toF := fun x => by
    rcases x with ⟨x, hx⟩
    induction x using Sym2.ind with
    | _ u v =>
      have hadj : G.Adj u v := hx
      have hu : u ∈ S := hmemS u v hadj
      have hv : v ∈ S := hmemS v u hadj.symm
      apply Subtype.ext
      simp [invF, toF, hu, hv]
  have hright : Function.RightInverse invF toF := fun y => by
    rcases y with ⟨y, hy⟩
    induction y using Sym2.ind with
    | _ i j =>
      apply Subtype.ext
      simp [invF, toF, (e.symm i).2, (e.symm j).2]
  have hmap : ∀ x₁ x₂ : G.edgeSet,
      (⊤ : SimpleGraph (Fin n)).lineGraph.Adj (toF x₁) (toF x₂) ↔ G.lineGraph.Adj x₁ x₂ := by
    intro x₁ x₂
    rcases x₁ with ⟨x₁, hx₁⟩
    rcases x₂ with ⟨x₂, hx₂⟩
    induction x₁ using Sym2.ind with
    | _ u₁ v₁ =>
      induction x₂ using Sym2.ind with
      | _ u₂ v₂ =>
        have hu₁ := hmemS u₁ v₁ hx₁
        have hv₁ := hmemS v₁ u₁ hx₁.symm
        have hu₂ := hmemS u₂ v₂ hx₂
        have hv₂ := hmemS v₂ u₂ hx₂.symm
        simp only [lineGraph_adj_iff_exists, ne_eq, Subtype.mk.injEq, toF, Sym2.lift_mk,
          hu₁, hv₁, hu₂, hv₂, ↓reduceDIte]
        have he_inj : ∀ a b, (ha : a ∈ S) → (hb : b ∈ S) → (e ⟨a, ha⟩ = e ⟨b, hb⟩ ↔ a = b) :=
          fun a b ha hb => ⟨fun h => congrArg Subtype.val (e.injective h), fun h => by subst h; rfl⟩
        constructor
        · rintro ⟨hne, i, hi₁, hi₂⟩
          refine ⟨fun h => hne (by
            simp only [Sym2.eq_iff] at h
            rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rfl
            · exact Sym2.eq_swap), (e.symm i).1, ?_, ?_⟩
          · simp only [Sym2.mem_iff] at hi₁ ⊢
            rcases hi₁ with h | h <;> [left; right] <;>
              exact congrArg Subtype.val (e.symm_apply_eq.mpr h)
          · simp only [Sym2.mem_iff] at hi₂ ⊢
            rcases hi₂ with h | h <;> [left; right] <;>
              exact congrArg Subtype.val (e.symm_apply_eq.mpr h)
        · rintro ⟨hne, w, hw₁, hw₂⟩
          have hwS : w ∈ S := by
            simp only [Sym2.mem_iff] at hw₁
            rcases hw₁ with rfl | rfl <;> assumption
          refine ⟨fun h => hne (by
            simp only [Sym2.eq_iff] at h
            rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [(he_inj _ _ hu₁ hu₂).mp h1, (he_inj _ _ hv₁ hv₂).mp h2]
            · rw [(he_inj _ _ hu₁ hv₂).mp h1, (he_inj _ _ hv₁ hu₂).mp h2, Sym2.eq_swap]),
            e ⟨w, hwS⟩, ?_, ?_⟩
          · simp only [Sym2.mem_iff] at hw₁ ⊢
            rcases hw₁ with rfl | rfl <;> [left; right] <;> rfl
          · simp only [Sym2.mem_iff] at hw₂ ⊢
            rcases hw₂ with rfl | rfl <;> [left; right] <;> rfl
  let iso : G.lineGraph ≃g (⊤ : SimpleGraph (Fin n)).lineGraph :=
    ⟨⟨toF, invF, hleft, hright⟩, fun {a b} => hmap a b⟩
  let eqv : EColor G k ≃ EColor (⊤ : SimpleGraph (Fin n)) k :=
    { toFun := fun c => c.comp iso.symm.toHom
      invFun := fun c => c.comp iso.toHom
      left_inv := fun c => by ext x; simp
      right_inv := fun c => by ext x; simp }
  exact Nat.card_congr eqv

private def k4Base (b : Fin 2) (i j : Fin 4) : Fin 4 :=
  let x := min i j
  let y := max i j
  if x = 0 then y
  else if x = 1 ∧ y = 2 then (if b = 0 then 3 else 0)
  else if x = 1 ∧ y = 3 then 2
  else 1

private lemma k4Base_symm (b : Fin 2) (i j : Fin 4) : k4Base b i j = k4Base b j i := by
  simp only [k4Base, min_comm, max_comm]

private lemma k4Base_valid : ∀ b : Fin 2, ∀ a u v : Fin 4, a ≠ u → a ≠ v → u ≠ v →
    k4Base b a u ≠ k4Base b a v := by decide

private lemma k4Base_zero : ∀ b : Fin 2, ∀ y : Fin 4, y ≠ 0 → k4Base b 0 y = y := by decide

private lemma k4Base_12_inj : ∀ b₁ b₂ : Fin 2, k4Base b₁ 1 2 = k4Base b₂ 1 2 → b₁ = b₂ := by decide

/-- **Lemma 3a**: `K_4` has at least `48` proper `4`-edge-colorings. -/
private lemma card_colorings_K4 : 48 ≤ numEdgeColorings (⊤ : SimpleGraph (Fin 4)) 4 := by
  have : Finite (EColor (⊤ : SimpleGraph (Fin 4)) 4) := finite_ecolor _ _
  let mkC : Equiv.Perm (Fin 4) × Fin 2 → EColor (⊤ : SimpleGraph (Fin 4)) 4 := fun ⟨σ, b⟩ =>
    mkEColor (fun e => σ (Sym2.lift ⟨k4Base b, k4Base_symm b⟩ e.1)) (fun e₁ e₂ hne ⟨a, ha₁, ha₂⟩ => by
      rcases e₁ with ⟨e₁, he₁⟩
      rcases e₂ with ⟨e₂, he₂⟩
      induction e₁ using Sym2.ind with
      | _ u₁ v₁ =>
        induction e₂ using Sym2.ind with
        | _ u₂ v₂ =>
          have h1 : u₁ ≠ v₁ := he₁
          have h2 : u₂ ≠ v₂ := he₂
          have hne_s : s(u₁, v₁) ≠ s(u₂, v₂) := fun h => hne (Subtype.ext h)
          simp only [Sym2.mem_iff] at ha₁ ha₂
          simp only [Sym2.lift_mk]
          intro hcol
          have hcol' := σ.injective hcol
          rcases ha₁ with rfl | rfl <;> rcases ha₂ with rfl | rfl
          · exact k4Base_valid b a v₁ v₂ h1 h2 (fun h => hne_s (by rw [h])) hcol'
          · rw [k4Base_symm b u₂ a] at hcol'
            exact k4Base_valid b a v₁ u₂ h1 h2.symm (fun h => hne_s (by rw [h, Sym2.eq_swap])) hcol'
          · rw [k4Base_symm b u₁ a] at hcol'
            exact k4Base_valid b a u₁ v₂ h1.symm h2 (fun h => hne_s (by rw [h, Sym2.eq_swap])) hcol'
          · rw [k4Base_symm b u₁ a, k4Base_symm b u₂ a] at hcol'
            exact k4Base_valid b a u₁ u₂ h1.symm h2.symm (fun h => hne_s (by rw [h])) hcol')
  have hinj : Function.Injective mkC := by
    rintro ⟨σ₁, b₁⟩ ⟨σ₂, b₂⟩ h
    have hval : ∀ i j : Fin 4, i ≠ j → σ₁ (k4Base b₁ i j) = σ₂ (k4Base b₂ i j) := fun i j hij => by
      have hx := congrArg (fun c : EColor (⊤ : SimpleGraph (Fin 4)) 4 => c ⟨s(i, j), hij⟩) h
      simpa [mkC] using hx
    have hσ : σ₁ = σ₂ := perm_eq_of_eq_on_compl_singleton σ₁ σ₂ 0 (fun y hy => by
      have h0y := hval 0 y hy.symm
      rw [k4Base_zero b₁ y hy, k4Base_zero b₂ y hy] at h0y
      exact h0y)
    subst hσ
    exact Prod.ext rfl (k4Base_12_inj b₁ b₂ (σ₁.injective (hval 1 2 (by decide))))
  have hle := Nat.card_le_card_of_injective mkC hinj
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Equiv.Perm (Fin 4)),
    Nat.card_eq_fintype_card (α := Fin 2), Fintype.card_perm, Fintype.card_fin] at hle
  change Nat.factorial 4 * 2 ≤ numEdgeColorings (⊤ : SimpleGraph (Fin 4)) 4 at hle
  norm_num [Nat.factorial] at hle
  exact hle

/-- 24 distinct valid `K_4` colorings with colors in `Fin 6` where vertex `i` avoids color `i`
and edge `(0, 1)` always has color `4`. -/
private def k5Table (r : Fin 24) : Fin 6 × Fin 6 × Fin 6 × Fin 6 × Fin 6 × Fin 6 :=
  match r.val with
  | 0  => (4, 1, 2, 0, 5, 4)
  | 1  => (4, 1, 2, 3, 0, 4)
  | 2  => (4, 1, 2, 3, 0, 5)
  | 3  => (4, 1, 2, 3, 5, 0)
  | 4  => (4, 1, 2, 3, 5, 4)
  | 5  => (4, 1, 2, 5, 0, 4)
  | 6  => (4, 1, 5, 0, 2, 4)
  | 7  => (4, 1, 5, 3, 0, 4)
  | 8  => (4, 1, 5, 3, 2, 0)
  | 9  => (4, 1, 5, 3, 2, 4)
  | 10 => (4, 1, 5, 5, 0, 4)
  | 11 => (4, 1, 5, 5, 2, 0)
  | 12 => (4, 1, 5, 5, 2, 4)
  | 13 => (4, 3, 1, 0, 2, 4)
  | 14 => (4, 3, 1, 0, 2, 5)
  | 15 => (4, 3, 1, 0, 5, 4)
  | 16 => (4, 3, 1, 5, 0, 4)
  | 17 => (4, 3, 1, 5, 2, 0)
  | 18 => (4, 3, 1, 5, 2, 4)
  | 19 => (4, 3, 2, 0, 5, 1)
  | 20 => (4, 3, 2, 0, 5, 4)
  | 21 => (4, 3, 2, 5, 0, 1)
  | 22 => (4, 3, 2, 5, 0, 4)
  | _  => (4, 3, 5, 0, 2, 1)

private def k5Base (r : Fin 24) (i j : Fin 5) : Fin 6 :=
  let x := min i j
  let y := max i j
  let t := k5Table r
  if y = 4 then ⟨x.val, by omega⟩
  else if x = 0 ∧ y = 1 then t.1
  else if x = 0 ∧ y = 2 then t.2.1
  else if x = 0 ∧ y = 3 then t.2.2.1
  else if x = 1 ∧ y = 2 then t.2.2.2.1
  else if x = 1 ∧ y = 3 then t.2.2.2.2.1
  else t.2.2.2.2.2

private lemma k5Base_symm (r : Fin 24) (i j : Fin 5) : k5Base r i j = k5Base r j i := by
  simp only [k5Base, min_comm, max_comm]

private lemma k5Base_valid : ∀ r : Fin 24, ∀ a u v : Fin 5, a ≠ u → a ≠ v → u ≠ v →
    k5Base r a u ≠ k5Base r a v := by decide

private lemma k5Table_inj : Function.Injective k5Table := by
  intro r₁ r₂ h
  revert r₁ r₂ h
  decide

private lemma k5Base_01 : ∀ r : Fin 24, k5Base r 0 1 = 4 := by decide

private lemma k5Base_star : ∀ r : Fin 24,
    k5Base r 0 4 = 0 ∧ k5Base r 1 4 = 1 ∧ k5Base r 2 4 = 2 ∧ k5Base r 3 4 = 3 := by decide

/-- **Lemma 3b**: `K_5` has at least `17280` proper `6`-edge-colorings. -/
private lemma card_colorings_K5 : 17280 ≤ numEdgeColorings (⊤ : SimpleGraph (Fin 5)) 6 := by
  have : Finite (EColor (⊤ : SimpleGraph (Fin 5)) 6) := finite_ecolor _ _
  let mkC : Equiv.Perm (Fin 6) × Fin 24 → EColor (⊤ : SimpleGraph (Fin 5)) 6 := fun ⟨σ, r⟩ =>
    mkEColor (fun e => σ (Sym2.lift ⟨k5Base r, k5Base_symm r⟩ e.1)) (fun e₁ e₂ hne ⟨a, ha₁, ha₂⟩ => by
      rcases e₁ with ⟨e₁, he₁⟩
      rcases e₂ with ⟨e₂, he₂⟩
      induction e₁ using Sym2.ind with
      | _ u₁ v₁ =>
        induction e₂ using Sym2.ind with
        | _ u₂ v₂ =>
          have h1 : u₁ ≠ v₁ := he₁
          have h2 : u₂ ≠ v₂ := he₂
          have hne_s : s(u₁, v₁) ≠ s(u₂, v₂) := fun h => hne (Subtype.ext h)
          simp only [Sym2.mem_iff] at ha₁ ha₂
          simp only [Sym2.lift_mk]
          intro hcol
          have hcol' := σ.injective hcol
          rcases ha₁ with rfl | rfl <;> rcases ha₂ with rfl | rfl
          · exact k5Base_valid r a v₁ v₂ h1 h2 (fun h => hne_s (by rw [h])) hcol'
          · rw [k5Base_symm r u₂ a] at hcol'
            exact k5Base_valid r a v₁ u₂ h1 h2.symm (fun h => hne_s (by rw [h, Sym2.eq_swap])) hcol'
          · rw [k5Base_symm r u₁ a] at hcol'
            exact k5Base_valid r a u₁ v₂ h1.symm h2 (fun h => hne_s (by rw [h, Sym2.eq_swap])) hcol'
          · rw [k5Base_symm r u₁ a, k5Base_symm r u₂ a] at hcol'
            exact k5Base_valid r a u₁ u₂ h1.symm h2.symm (fun h => hne_s (by rw [h])) hcol')
  have hinj : Function.Injective mkC := by
    rintro ⟨σ₁, r₁⟩ ⟨σ₂, r₂⟩ h
    have hval : ∀ i j : Fin 5, i ≠ j → σ₁ (k5Base r₁ i j) = σ₂ (k5Base r₂ i j) := fun i j hij => by
      have hx := congrArg (fun c : EColor (⊤ : SimpleGraph (Fin 5)) 6 => c ⟨s(i, j), hij⟩) h
      simpa [mkC] using hx
    have hσ : σ₁ = σ₂ := perm_eq_of_eq_on_compl_singleton σ₁ σ₂ 5 (fun y hy => by
      fin_cases y
      · have h0 := hval 0 4 (by decide)
        rw [(k5Base_star r₁).1, (k5Base_star r₂).1] at h0; exact h0
      · have h1 := hval 1 4 (by decide)
        rw [(k5Base_star r₁).2.1, (k5Base_star r₂).2.1] at h1; exact h1
      · have h2 := hval 2 4 (by decide)
        rw [(k5Base_star r₁).2.2.1, (k5Base_star r₂).2.2.1] at h2; exact h2
      · have h3 := hval 3 4 (by decide)
        rw [(k5Base_star r₁).2.2.2, (k5Base_star r₂).2.2.2] at h3; exact h3
      · have h4 := hval 0 1 (by decide)
        rw [k5Base_01 r₁, k5Base_01 r₂] at h4; exact h4
      · exact (hy rfl).elim)
    subst hσ
    have ht : k5Table r₁ = k5Table r₂ := by
      have h01 := σ₁.injective (hval 0 1 (by decide))
      have h02 := σ₁.injective (hval 0 2 (by decide))
      have h03 := σ₁.injective (hval 0 3 (by decide))
      have h12 := σ₁.injective (hval 1 2 (by decide))
      have h13 := σ₁.injective (hval 1 3 (by decide))
      have h23 := σ₁.injective (hval 2 3 (by decide))
      simp only [k5Base] at h01 h02 h03 h12 h13 h23
      exact Prod.ext h01 (Prod.ext h02 (Prod.ext h03 (Prod.ext h12 (Prod.ext h13 h23))))
    exact Prod.ext rfl (k5Table_inj ht)
  have hle := Nat.card_le_card_of_injective mkC hinj
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Equiv.Perm (Fin 6)),
    Nat.card_eq_fintype_card (α := Fin 24), Fintype.card_perm, Fintype.card_fin] at hle
  change Nat.factorial 6 * 24 ≤ numEdgeColorings (⊤ : SimpleGraph (Fin 5)) 6 at hle
  norm_num [Nat.factorial] at hle
  exact hle

/-- **Lemma 4**: If a graph has `m ≤ k` edges, it has at least `(k)_m` proper `k`-edge-colorings. -/
private lemma descFactorial_le_numEdgeColorings {V : Type} [Fintype V] (k : ℕ) :
    ∀ m : ℕ, ∀ (G : SimpleGraph V) [DecidableRel G.Adj], G.edgeFinset.card = m → m ≤ k →
      k.descFactorial m ≤ numEdgeColorings G k := by
  intro m
  induction m with
  | zero =>
    intro G _ hm _
    simp only [Nat.descFactorial_zero]
    have hemp : G.edgeFinset = ∅ := Finset.card_eq_zero.mp hm
    have : Finite (EColor G k) := finite_ecolor G k
    have : Nonempty (EColor G k) := ⟨mkEColor
      (fun e => False.elim (Finset.notMem_empty e.1 (hemp ▸ mem_ef_iff.mpr e.2)))
      (fun e => False.elim (Finset.notMem_empty e.1 (hemp ▸ mem_ef_iff.mpr e.2)))⟩
    exact Nat.card_pos
  | succ m ih =>
    intro G _ hm hle
    have hne : G.edgeFinset.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨e, he⟩ := hne
    set G' := G.deleteEdges {e}
    have hG'_card : G'.edgeFinset.card = m := by
      have h1 : G'.edgeFinset = G.edgeFinset.erase e := by
        ext x; simp [G', and_comm]
      rw [h1, Finset.card_erase_of_mem he, hm, Nat.add_sub_cancel]
    have hA : (G'.edgeFinset.filter (fun e' => ∃ v, v ∈ e ∧ v ∈ e')).card ≤ m :=
      (Finset.card_filter_le _ _).trans hG'_card.le
    calc k.descFactorial (m + 1)
        = (k - m) * k.descFactorial m := Nat.descFactorial_succ k m
      _ ≤ (k - m) * numEdgeColorings G' k := Nat.mul_le_mul_left _ (ih G' hG'_card (by omega))
      _ ≤ numEdgeColorings G k := numEdgeColorings_delete_one_mul_le G k m he hA

/-- Adding `r` edges outside a `k`-star at `v` yields at least `k! * (k - 2)_r` colorings. -/
private lemma star_plus_edges_bound {V : Type} [Fintype V] (k : ℕ) (v : V) :
    ∀ r : ℕ, ∀ (G : SimpleGraph V) [DecidableRel G.Adj],
      G.degree v = k → G.edgeFinset.card = k + r →
      k.factorial * (k - 2).descFactorial r ≤ numEdgeColorings G k := by
  intro r
  induction r with
  | zero =>
    intro G _ _ hm
    simp only [Nat.descFactorial_zero, mul_one, add_zero] at hm ⊢
    rw [← Nat.descFactorial_self k]
    exact descFactorial_le_numEdgeColorings k k G hm le_rfl
  | succ r ih =>
    intro G _ hdeg hm
    set Ev := G.incidenceFinset v
    have hEv_sub : Ev ⊆ G.edgeFinset := G.incidenceFinset_subset v
    have hEv_card : Ev.card = k := (G.card_incidenceFinset_eq_degree v).trans hdeg
    have hdiff_card : (G.edgeFinset \ Ev).card = r + 1 := by
      rw [Finset.card_sdiff_of_subset hEv_sub, hm, hEv_card, Nat.add_sub_cancel_left]
    obtain ⟨e, he_diff⟩ := Finset.card_pos.mp (by omega : 0 < (G.edgeFinset \ Ev).card)
    rw [Finset.mem_sdiff] at he_diff
    rcases he_diff with ⟨he, he_not_Ev⟩
    have hv_not_e : v ∉ e := fun hv => he_not_Ev (mem_if_iff.mpr ⟨mem_ef_iff.mp he, hv⟩)
    set G' := G.deleteEdges {e}
    have hG'_ef : G'.edgeFinset = G.edgeFinset.erase e := by
      ext x; simp [G', and_comm]
    have hG'_card : G'.edgeFinset.card = k + r := by
      rw [hG'_ef, Finset.card_erase_of_mem he, hm]; omega
    have hG'_deg : G'.degree v = k := by
      rw [← G'.card_incidenceFinset_eq_degree]
      have heq : G'.incidenceFinset v = Ev := by
        ext x
        rw [mem_if_iff, mem_if_iff, mem_deleteEdges_iff, Set.mem_singleton_iff]
        exact ⟨fun ⟨⟨hx, _⟩, hv⟩ => ⟨hx, hv⟩, fun ⟨hx, hv⟩ => ⟨⟨hx, fun h => hv_not_e (h ▸ hv)⟩, hv⟩⟩
      rw [heq, hEv_card]
    have hA : (G'.edgeFinset.filter (fun e' => ∃ w, w ∈ e ∧ w ∈ e')).card ≤ r + 2 := by
      set A := G'.edgeFinset.filter (fun e' => ∃ w, w ∈ e ∧ w ∈ e')
      have hsub : A ⊆ (Ev.filter (fun e' => ∃ w, w ∈ e ∧ w ∈ e')) ∪ (G'.edgeFinset \ Ev) := by
        intro x hx
        rw [Finset.mem_filter] at hx
        by_cases hxEv : x ∈ Ev
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxEv, hx.2⟩)
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx.1, hxEv⟩)
      have hEv_adj_le : (Ev.filter (fun e' => ∃ w, w ∈ e ∧ w ∈ e')).card ≤ 2 := by
        induction e using Sym2.ind with
        | _ u₁ u₂ =>
          have hsub2 : Ev.filter (fun e' => ∃ w, w ∈ s(u₁, u₂) ∧ w ∈ e') ⊆ {s(v, u₁), s(v, u₂)} := by
            intro x hx
            rw [Finset.mem_filter] at hx
            have hxv : v ∈ x := (mem_if_iff.mp hx.1).2
            rcases hx.2 with ⟨w, hw1, hw2⟩
            have hvw : v ≠ w := fun h => hv_not_e (h ▸ hw1)
            have hx_eq : x = s(v, w) := by
              induction x using Sym2.ind with
              | _ a b =>
                simp only [Sym2.mem_iff] at hxv hw2
                rcases hxv with rfl | rfl <;> rcases hw2 with rfl | rfl
                · exact (hvw rfl).elim
                · rfl
                · exact Sym2.eq_swap
                · exact (hvw rfl).elim
            simp only [Sym2.mem_iff] at hw1
            rw [hx_eq]
            rcases hw1 with rfl | rfl <;> simp
          exact (Finset.card_le_card hsub2).trans Finset.card_le_two
      have hEv_sub' : Ev ⊆ G'.edgeFinset := by
        intro x hx
        rw [hG'_ef]
        exact Finset.mem_erase.mpr ⟨fun h => he_not_Ev (h ▸ hx), hEv_sub hx⟩
      have hrest : (G'.edgeFinset \ Ev).card = r := by
        rw [Finset.card_sdiff_of_subset hEv_sub', hG'_card, hEv_card, Nat.add_sub_cancel_left]
      calc A.card ≤ (Ev.filter (fun e' => ∃ w, w ∈ e ∧ w ∈ e')).card + (G'.edgeFinset \ Ev).card :=
            (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        _ ≤ 2 + r := add_le_add hEv_adj_le hrest.le
        _ = r + 2 := Nat.add_comm 2 r
    have hmul := numEdgeColorings_delete_one_mul_le G k (r + 2) he hA
    have hsub_eq : k - (r + 2) = (k - 2) - r := by omega
    rw [hsub_eq] at hmul
    calc k.factorial * (k - 2).descFactorial (r + 1)
        = k.factorial * (((k - 2) - r) * (k - 2).descFactorial r) := by rw [Nat.descFactorial_succ]
      _ = ((k - 2) - r) * (k.factorial * (k - 2).descFactorial r) := by ring
      _ ≤ ((k - 2) - r) * numEdgeColorings G' k := Nat.mul_le_mul_left _ (ih G' hG'_deg hG'_card)
      _ ≤ numEdgeColorings G k := hmul

/-- A `k`-edge-colorable graph has maximum degree at most `k`. -/
private lemma degree_le_of_lineGraph_colorable {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hcol : G.lineGraph.Colorable k) (v : V) : G.degree v ≤ k := by
  rcases hcol with ⟨c⟩
  let f : G.incidenceFinset v → Fin k := fun e => c ⟨e.1, (mem_if_iff.mp e.2).1⟩
  have hf : Function.Injective f := by
    intro e₁ e₂ heq
    by_contra hne
    have hadj : G.lineGraph.Adj
        ⟨e₁.1, (mem_if_iff.mp e₁.2).1⟩
        ⟨e₂.1, (mem_if_iff.mp e₂.2).1⟩ := by
      rw [lineGraph_adj_iff_exists]
      exact ⟨fun h => hne (Subtype.ext (Subtype.mk.inj h)),
        v, (mem_if_iff.mp e₁.2).2, (mem_if_iff.mp e₂.2).2⟩
    exact c.valid hadj heq
  have hle := Fintype.card_le_of_injective f hf
  rw [Fintype.card_coe, G.card_incidenceFinset_eq_degree, Fintype.card_fin] at hle
  exact hle

/-- Core recursive injection: given `e₀ ∈ G.edgeFinset` and `D` the finset of edges of `G`
vertex-disjoint from `e₀`, we inject
`(Fin k × EColor (G - e₀) (k - 1)) ⊕ (Fin k × (e' : D) × EColor (G - {e₀, e'}) (k - 1))`
into `EColor G k`. -/
private lemma card_split_injection {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (hk : 2 ≤ k) {e₀ : Sym2 V} (he₀ : e₀ ∈ G.edgeFinset) :
    let D := (G.edgeFinset.erase e₀).filter (fun e' => ¬ ∃ w, w ∈ e₀ ∧ w ∈ e')
    k * numEdgeColorings (G.deleteEdges {e₀}) (k - 1) +
      k * ∑ e' ∈ D, numEdgeColorings (G.deleteEdges {e₀, e'}) (k - 1) ≤
      numEdgeColorings G k := by
  intro D
  set m := k - 1
  have hkm : m + 1 = k := by omega
  let eFin : Fin (m + 1) ≃ Fin k := Fin.castOrderIso hkm |>.toEquiv
  set G₁ := G.deleteEdges {e₀}
  let G₂ : D → SimpleGraph V := fun e' => G.deleteEdges {e₀, e'.1}
  have : Finite (EColor G k) := finite_ecolor G k
  have : Finite (EColor G₁ m) := finite_ecolor G₁ m
  have : ∀ e' : D, Finite (EColor (G₂ e') m) := fun e' => finite_ecolor (G₂ e') m
  let Domain := (Fin (m + 1) × EColor G₁ m) ⊕ (Fin (m + 1) × (e' : D) × EColor (G₂ e') m)
  let Φ : Domain → EColor G k
    | Sum.inl (col, c) =>
      mkEColor
        (fun x => if h : (x : Sym2 V) = e₀ then eFin col
          else eFin (col.succAbove (c ⟨x.1, mem_deleteEdges_iff.mpr ⟨x.2, h⟩⟩)))
        (fun e₁ e₂ hne hv => by
          by_cases h1 : (e₁ : Sym2 V) = e₀
          · have h2 : (e₂ : Sym2 V) ≠ e₀ := fun h2 => hne (Subtype.ext (h1.trans h2.symm))
            simp only [h1, ↓reduceDIte, h2]
            exact fun heq => (Fin.succAbove_ne col _).symm (eFin.injective heq)
          · by_cases h2 : (e₂ : Sym2 V) = e₀
            · simp only [h1, ↓reduceDIte, h2]
              exact fun heq => Fin.succAbove_ne col _ (eFin.injective heq)
            · simp only [h1, ↓reduceDIte, h2]
              have hadj : G₁.lineGraph.Adj
                  ⟨e₁.1, mem_deleteEdges_iff.mpr ⟨e₁.2, h1⟩⟩
                  ⟨e₂.1, mem_deleteEdges_iff.mpr ⟨e₂.2, h2⟩⟩ := by
                rw [lineGraph_adj_iff_exists]
                exact ⟨fun h => hne (Subtype.ext (Subtype.mk.inj h)), hv⟩
              exact fun heq => c.valid hadj (Fin.succAbove_right_injective (eFin.injective heq)))
    | Sum.inr (col, ⟨e', c⟩) =>
      mkEColor
        (fun x => if h : (x : Sym2 V) = e₀ ∨ (x : Sym2 V) = e'.1 then eFin col
          else eFin (col.succAbove (c ⟨x.1, mem_deleteEdges_iff.mpr ⟨x.2, by simpa using h⟩⟩)))
        (fun e₁ e₂ hne hv => by
          by_cases h1 : (e₁ : Sym2 V) = e₀ ∨ (e₁ : Sym2 V) = e'.1
          · by_cases h2 : (e₂ : Sym2 V) = e₀ ∨ (e₂ : Sym2 V) = e'.1
            · exfalso
              have hdisj := (Finset.mem_filter.mp e'.2).2
              rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
              · exact hne (Subtype.ext (h1.trans h2.symm))
              · exact hdisj (by simpa [h1, h2] using hv)
              · exact hdisj (by rcases hv with ⟨w, hw1, hw2⟩; exact ⟨w, h2 ▸ hw2, h1 ▸ hw1⟩)
              · exact hne (Subtype.ext (h1.trans h2.symm))
            · simp only [h1, ↓reduceDIte, h2]
              exact fun heq => (Fin.succAbove_ne col _).symm (eFin.injective heq)
          · by_cases h2 : (e₂ : Sym2 V) = e₀ ∨ (e₂ : Sym2 V) = e'.1
            · simp only [h1, ↓reduceDIte, h2]
              exact fun heq => Fin.succAbove_ne col _ (eFin.injective heq)
            · simp only [h1, ↓reduceDIte, h2]
              have hadj : (G₂ e').lineGraph.Adj
                  ⟨e₁.1, mem_deleteEdges_iff.mpr ⟨e₁.2, by simpa using h1⟩⟩
                  ⟨e₂.1, mem_deleteEdges_iff.mpr ⟨e₂.2, by simpa using h2⟩⟩ := by
                rw [lineGraph_adj_iff_exists]
                exact ⟨fun h => hne (Subtype.ext (Subtype.mk.inj h)), hv⟩
              exact fun heq => c.valid hadj (Fin.succAbove_right_injective (eFin.injective heq)))
  have hΦ_inj : Function.Injective Φ := by
    intro a b hab
    have hD_mem : ∀ e' : D, e'.1 ∈ G.edgeSet := fun e' =>
      mem_ef_iff.mp (Finset.mem_erase.mp (Finset.mem_filter.mp e'.2).1).2
    have hD_ne : ∀ e' : D, e'.1 ≠ e₀ := fun e' =>
      (Finset.mem_erase.mp (Finset.mem_filter.mp e'.2).1).1
    cases a with
    | inl p₁ =>
      rcases p₁ with ⟨col₁, c₁⟩
      cases b with
      | inl p₂ =>
        rcases p₂ with ⟨col₂, c₂⟩
        have hcol : col₁ = col₂ := by
          have hx := congrArg (fun f : EColor G k => f ⟨e₀, mem_ef_iff.mp he₀⟩) hab
          simp only [Φ, mkEColor_apply, ↓reduceDIte] at hx
          exact eFin.injective hx
        subst hcol
        have hc : c₁ = c₂ := by
          ext x
          have hx_mem : x.1 ∈ G.edgeSet ∧ x.1 ≠ e₀ := mem_deleteEdges_iff.mp x.2
          have hx := congrArg (fun f : EColor G k => f ⟨x.1, hx_mem.1⟩) hab
          simp only [Φ, mkEColor_apply, hx_mem.2, ↓reduceDIte] at hx
          exact congrArg Fin.val (Fin.succAbove_right_injective (eFin.injective hx))
        rw [hc]
      | inr p₂ =>
        rcases p₂ with ⟨col₂, ⟨e', c₂⟩⟩
        exfalso
        have hcol : col₁ = col₂ := by
          have hx := congrArg (fun f : EColor G k => f ⟨e₀, mem_ef_iff.mp he₀⟩) hab
          simp only [Φ, mkEColor_apply, true_or, ↓reduceDIte] at hx
          exact eFin.injective hx
        subst hcol
        have hx := congrArg (fun f : EColor G k => f ⟨e'.1, hD_mem e'⟩) hab
        simp only [Φ, mkEColor_apply, hD_ne e', or_true, ↓reduceDIte] at hx
        exact Fin.succAbove_ne col₁ _ (eFin.injective hx)
    | inr p₁ =>
      rcases p₁ with ⟨col₁, ⟨e₁, c₁⟩⟩
      cases b with
      | inl p₂ =>
        rcases p₂ with ⟨col₂, c₂⟩
        exfalso
        have hcol : col₁ = col₂ := by
          have hx := congrArg (fun f : EColor G k => f ⟨e₀, mem_ef_iff.mp he₀⟩) hab
          simp only [Φ, mkEColor_apply, true_or, ↓reduceDIte] at hx
          exact eFin.injective hx
        subst hcol
        have hx := congrArg (fun f : EColor G k => f ⟨e₁.1, hD_mem e₁⟩) hab
        simp only [Φ, mkEColor_apply, hD_ne e₁, or_true, ↓reduceDIte] at hx
        exact (Fin.succAbove_ne col₁ _).symm (eFin.injective hx)
      | inr p₂ =>
        rcases p₂ with ⟨col₂, ⟨e₂, c₂⟩⟩
        have hcol : col₁ = col₂ := by
          have hx := congrArg (fun f : EColor G k => f ⟨e₀, mem_ef_iff.mp he₀⟩) hab
          simp only [Φ, mkEColor_apply, true_or, ↓reduceDIte] at hx
          exact eFin.injective hx
        subst hcol
        have heq_e : e₁ = e₂ := by
          by_contra hne
          have hne_val : e₁.1 ≠ e₂.1 := fun h => hne (Subtype.ext h)
          have hcond : ¬ (e₁.1 = e₀ ∨ e₁.1 = e₂.1) := fun h => h.elim (hD_ne e₁) hne_val
          have hx := congrArg (fun f : EColor G k => f ⟨e₁.1, hD_mem e₁⟩) hab
          simp only [Φ, mkEColor_apply, or_true, hcond, ↓reduceDIte] at hx
          exact (Fin.succAbove_ne col₁ _).symm (eFin.injective hx)
        subst heq_e
        have hc : c₁ = c₂ := by
          ext x
          have hx_mem : x.1 ∈ G.edgeSet ∧ ¬ (x.1 = e₀ ∨ x.1 = e₁.1) := by
            have h := mem_deleteEdges_iff.mp x.2
            exact ⟨h.1, by simpa using h.2⟩
          have hx := congrArg (fun f : EColor G k => f ⟨x.1, hx_mem.1⟩) hab
          simp only [Φ, mkEColor_apply, hx_mem.2, ↓reduceDIte] at hx
          exact congrArg Fin.val (Fin.succAbove_right_injective (eFin.injective hx))
        rw [hc]
  have hle := Nat.card_le_card_of_injective Φ hΦ_inj
  let : Fintype (EColor G₁ m) := Fintype.ofFinite _
  let : ∀ e' : D, Fintype (EColor (G₂ e') m) := fun e' => Fintype.ofFinite _
  let : Fintype Domain := inferInstance
  rw [Nat.card_eq_fintype_card (α := Domain)] at hle
  simp only [Domain, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_sigma,
    hkm] at hle
  have hcard1 : Fintype.card (EColor G₁ m) = numEdgeColorings G₁ m :=
    (Nat.card_eq_fintype_card (α := EColor G₁ m)).symm
  have hcard2 : ∑ e' : D, Fintype.card (EColor (G₂ e') m) =
      ∑ e' ∈ D, numEdgeColorings (G.deleteEdges {e₀, e'}) m := by
    calc ∑ e' : D, Fintype.card (EColor (G₂ e') m)
        = ∑ e' : D, numEdgeColorings (G.deleteEdges {e₀, e'.1}) m := by
            refine Finset.sum_congr rfl fun e' _ => (Nat.card_eq_fintype_card (α := EColor (G₂ e') m)).symm
      _ = ∑ e' ∈ D, numEdgeColorings (G.deleteEdges {e₀, e'}) m :=
            Finset.sum_coe_sort D (fun e' => numEdgeColorings (G.deleteEdges {e₀, e'}) m)
  rw [hcard1, hcard2] at hle
  exact hle

/-- Pascal identity for descending factorials: `(m)_s + s * (m)_{s-1} = (m + 1)_s` for `1 ≤ s ≤ m + 1`. -/
private lemma descFactorial_pascal {m s : ℕ} (hs1 : 1 ≤ s) (hsm : s ≤ m + 1) :
    m.descFactorial s + s * m.descFactorial (s - 1) = (m + 1).descFactorial s := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hs1
  simp only [Nat.add_sub_cancel]
  rw [Nat.descFactorial_succ, Nat.succ_descFactorial_succ]
  have hr : r ≤ m := by omega
  calc (m - r) * m.descFactorial r + (r + 1) * m.descFactorial r
      = ((m - r) + (r + 1)) * m.descFactorial r := by ring
    _ = (m + 1) * m.descFactorial r := by congr 1; omega

/-- **Lemma 5**: Strong induction on `k ≥ 2` for all `0 ≤ s ≤ k - 2`. -/
private lemma main_induction :
    ∀ k : ℕ, 2 ≤ k → ∀ s : ℕ, s ≤ k - 2 →
      ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.edgeFinset.card = k + s → G.lineGraph.Colorable k →
          k.factorial * (k - 2).descFactorial s ≤ numEdgeColorings G k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk s hs V _ G _ hedge hcol
    by_cases hs0 : s = 0
    · subst hs0
      simp only [Nat.descFactorial_zero, mul_one, add_zero] at hedge ⊢
      rw [← Nat.descFactorial_self k]
      exact descFactorial_le_numEdgeColorings k k G hedge le_rfl
    have hs1 : 1 ≤ s := by omega
    have hk3 : 3 ≤ k := by omega
    by_cases hmax : ∃ v : V, G.degree v = k
    · rcases hmax with ⟨v, hv⟩
      exact star_plus_edges_bound k v s G hv hedge
    have hdeg_le : ∀ v : V, G.degree v ≤ k - 1 := fun v => by
      have h1 := degree_le_of_lineGraph_colorable hcol v
      have h2 : G.degree v ≠ k := fun heq => hmax ⟨v, heq⟩
      omega
    have hdeg_k : ∀ v : V, G.degree v ≤ k := fun v => (hdeg_le v).trans (Nat.sub_le k 1)
    have hne : G.edgeFinset.Nonempty := Finset.card_pos.mp (by omega)
    rcases exists_low_deg_edge_or_K4_K5 G k hk hne hdeg_k (by omega) with
      ⟨u, v, hadj, hsum⟩ | ⟨rfl, S, hS4, hcl⟩ | ⟨rfl, S, hS5, hcl⟩
    · set e₀ := s(u, v)
      have he₀ : e₀ ∈ G.edgeFinset := mem_ef_iff.mpr hadj
      set D := (G.edgeFinset.erase e₀).filter (fun e' => ¬ ∃ w, w ∈ e₀ ∧ w ∈ e')
      have hD_card : s ≤ D.card := by
        set G₁ := G.deleteEdges {e₀}
        have hG₁_ef : G₁.edgeFinset = G.edgeFinset.erase e₀ := by
          ext x; simp [G₁, and_comm]
        set A := G₁.edgeFinset.filter (fun e' => ∃ w, w ∈ e₀ ∧ w ∈ e')
        have hA_le : A.card ≤ k - 1 := (card_adj_edges_le G hadj).trans (by omega)
        have hpart : A.card + D.card = (G.edgeFinset.erase e₀).card := by
          have hdisj : Disjoint A D :=
            Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
          rw [← Finset.card_union_of_disjoint hdisj]
          congr 1
          ext x
          simp only [A, D, hG₁_ef, Finset.mem_union, Finset.mem_filter]
          by_cases h : ∃ w, w ∈ e₀ ∧ w ∈ x <;> simp [h]
        rw [Finset.card_erase_of_mem he₀, hedge] at hpart
        omega
      have hG₂_bound : ∀ e' ∈ D,
          (k - 1).factorial * (k - 3).descFactorial (s - 1) ≤
            numEdgeColorings (G.deleteEdges {e₀, e'}) (k - 1) := by
        intro e' he'
        have he'_mem : e' ∈ G.edgeFinset := (Finset.mem_erase.mp (Finset.mem_filter.mp he').1).2
        have he'_ne : e' ≠ e₀ := (Finset.mem_erase.mp (Finset.mem_filter.mp he').1).1
        set G₂ := G.deleteEdges {e₀, e'}
        have hG₂_card : G₂.edgeFinset.card = (k - 1) + (s - 1) := by
          have h1 : G₂.edgeFinset = (G.edgeFinset.erase e₀).erase e' := by
            ext x
            simp only [G₂, mem_ef_iff, mem_deleteEdges_iff, Set.mem_insert_iff,
              Set.mem_singleton_iff, Finset.mem_erase, not_or]
            tauto
          rw [h1, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨he'_ne, he'_mem⟩),
            Finset.card_erase_of_mem he₀, hedge]
          omega
        have hG₂_deg : ∀ w, G₂.degree w ≤ k - 1 := fun w =>
          (degree_deleteEdges_le G {e₀, e'} w).trans (hdeg_le w)
        have hG₂_col : G₂.lineGraph.Colorable (k - 1) :=
          colorable_of_maxDeg_le_of_edges_le (k - 1) (by omega) ((k - 1) + (s - 1)) G₂
            hG₂_card hG₂_deg (by omega)
        have hih := ih (k - 1) (by omega) (by omega) (s - 1) (by omega) V G₂ hG₂_card hG₂_col
        simpa [show k - 1 - 2 = k - 3 by omega] using hih
      have hsum_D : s * ((k - 1).factorial * (k - 3).descFactorial (s - 1)) ≤
          ∑ e' ∈ D, numEdgeColorings (G.deleteEdges {e₀, e'}) (k - 1) := by
        calc s * ((k - 1).factorial * (k - 3).descFactorial (s - 1))
            ≤ D.card * ((k - 1).factorial * (k - 3).descFactorial (s - 1)) :=
              Nat.mul_le_mul_right _ hD_card
          _ = ∑ _e' ∈ D, ((k - 1).factorial * (k - 3).descFactorial (s - 1)) := by
              rw [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ e' ∈ D, numEdgeColorings (G.deleteEdges {e₀, e'}) (k - 1) :=
              Finset.sum_le_sum hG₂_bound
      have hG₁_bound : (k - 1).factorial * (k - 3).descFactorial s ≤
          numEdgeColorings (G.deleteEdges {e₀}) (k - 1) := by
        by_cases htop : s = k - 2
        · have hzero : (k - 3).descFactorial s = 0 :=
            Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
          rw [hzero, mul_zero]
          exact Nat.zero_le _
        · set G₁ := G.deleteEdges {e₀}
          have hG₁_card : G₁.edgeFinset.card = (k - 1) + s := by
            have h1 : G₁.edgeFinset = G.edgeFinset.erase e₀ := by
              ext x; simp [G₁, and_comm]
            rw [h1, Finset.card_erase_of_mem he₀, hedge]
            omega
          have hG₁_deg : ∀ w, G₁.degree w ≤ k - 1 := fun w =>
            (degree_deleteEdges_le G {e₀} w).trans (hdeg_le w)
          have hG₁_col : G₁.lineGraph.Colorable (k - 1) :=
            colorable_of_maxDeg_le_of_edges_le (k - 1) (by omega) ((k - 1) + s) G₁
              hG₁_card hG₁_deg (by omega)
          have hih := ih (k - 1) (by omega) (by omega) s (by omega) V G₁ hG₁_card hG₁_col
          simpa [show k - 1 - 2 = k - 3 by omega] using hih
      have hsplit := card_split_injection G k hk he₀
      have hfact : k * (k - 1).factorial = k.factorial := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ k)
        simp [Nat.factorial_succ]
      have hpas : (k - 3).descFactorial s + s * (k - 3).descFactorial (s - 1) =
          (k - 2).descFactorial s := by
        have h1 := descFactorial_pascal (m := k - 3) hs1 (by omega)
        simpa [show k - 3 + 1 = k - 2 by omega] using h1
      calc k.factorial * (k - 2).descFactorial s
          = k * (k - 1).factorial * ((k - 3).descFactorial s + s * (k - 3).descFactorial (s - 1)) := by
            rw [hfact, hpas]
        _ = k * ((k - 1).factorial * (k - 3).descFactorial s) +
            k * (s * ((k - 1).factorial * (k - 3).descFactorial (s - 1))) := by ring
        _ ≤ k * numEdgeColorings (G.deleteEdges {e₀}) (k - 1) +
            k * ∑ e' ∈ D, numEdgeColorings (G.deleteEdges {e₀, e'}) (k - 1) :=
            add_le_add (Nat.mul_le_mul_left k hG₁_bound) (Nat.mul_le_mul_left k hsum_D)
        _ ≤ numEdgeColorings G k := hsplit
    · have he6 : G.edgeFinset.card = 6 := by
        have h := card_edges_of_isCliqueOn hcl
        rw [hS4] at h; omega
      have hs2 : s = 2 := by omega
      subst hs2
      rw [numEdgeColorings_eq_of_isCliqueOn hS4 hcl]
      exact card_colorings_K4
    · have he10 : G.edgeFinset.card = 10 := by
        have h := card_edges_of_isCliqueOn hcl
        rw [hS5] at h; omega
      have hs4 : s = 4 := by omega
      subst hs4
      rw [numEdgeColorings_eq_of_isCliqueOn hS5 hcl]
      exact card_colorings_K5

end OMA_mo_471424_Proof

theorem OMA.solution : type_of% @OMA.S_mo_471424.main := by
  intro k s hs1 hs2 V _ G hedge hcol
  let : Fintype V := Fintype.ofFinite V
  have hedge' : G.edgeFinset.card = k + s := by
    have h1 : G.edgeSet.ncard = G.edgeFinset.card := by
      rw [Set.ncard_eq_toFinset_card' G.edgeSet]
      rfl
    omega
  exact OMA_mo_471424_Proof.main_induction k (by omega) s hs2 V G hedge' hcol
