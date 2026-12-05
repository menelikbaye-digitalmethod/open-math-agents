import OMAStatements.S_arxiv_2611_07856
import Mathlib
namespace OMA.P_arxiv_2611_07856
open OMA.S_arxiv_2611_07856 Finset
private lemma properColoring_mono {H G : Hypergraph} (hHG : IsSubhypergraph H G)
    {k : ℕ} {c : ℕ → Fin k} (hc : IsProperColoring G k c) :
    IsProperColoring H k c :=
  fun e he=>hc e (hHG.2 he)
private lemma colorable_mono {H G : Hypergraph} (hHG : IsSubhypergraph H G) {k : ℕ}
    (hc : IsColorable G k) : IsColorable H k :=
  let ⟨c,h⟩:=hc;⟨c,properColoring_mono hHG h⟩
private lemma colorable_iff_perm {G : Hypergraph} {k : ℕ} (σ : Equiv.Perm (Fin k))
    {c : ℕ → Fin k} :
    IsProperColoring G k (σ ∘ c)↔IsProperColoring G k c:=by
  constructor <;> intro h e he
  · rcases h e he with ⟨x,hx,y,hy,hne⟩
    exact ⟨x,hx,y,hy,fun hxy=>hne (by simp [hxy])⟩
  · rcases h e he with ⟨x,hx,y,hy,hne⟩
    exact ⟨x,hx,y,hy,fun hxy=>hne (σ.injective hxy)⟩
private lemma not_colorable_of_critical {G : Hypergraph} {k : ℕ} (hG : IsCritical G k) :
    ¬ IsColorable G k:=hG.1
private lemma delEdge_proper {G : Hypergraph} {e : Finset ℕ} (he : e∈G.edges) :
    IsProperSubhypergraph (delEdge G e) G:=by
  refine ⟨⟨Finset.Subset.refl _,erase_subset e G.edges⟩,Or.inr ?_⟩
  intro h;have : e∈(delEdge G e).edges:=h.symm▸he;exact (notMem_erase e G.edges) this
private lemma delEdge_colorable {G : Hypergraph} {k : ℕ} (hG : IsCritical G k)
    {e : Finset ℕ} (he : e∈G.edges) : IsColorable (delEdge G e) k :=
  hG.2 (delEdge G e) (delEdge_proper he)
private lemma critical_no_isolated {G : Hypergraph} {k : ℕ} (hG : IsCritical G k)
    {v : ℕ} (hv : v∈G.verts) : ∃ e∈G.edges,v∈e:=by
  by_contra h
  push Not at h
  let H : Hypergraph :=
    { verts:=G.verts.erase v
      edges:=G.edges
      edge_sub:=fun e he x hx=>mem_erase.mpr ⟨fun hxv=>h e he (hxv▸hx),G.edge_sub e he hx⟩
      edge_card:=G.edge_card }
  have hprop : IsProperSubhypergraph H G:=by
    refine ⟨⟨erase_subset _ _,Finset.Subset.refl _⟩,Or.inl ?_⟩
    intro heq;have : v∈H.verts:=heq.symm▸hv;exact (notMem_erase v G.verts) this
  rcases hG.2 H hprop with ⟨c,hc⟩;exact hG.1 ⟨c,hc⟩
private lemma critical_edges_nonempty {G : Hypergraph} {k : ℕ} (hk : 1<=k) (hG : IsCritical G k) :
    G.edges.Nonempty:=by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp;exact hG.1 ⟨fun _=>⟨0,by omega⟩,fun e he=>by rw [hemp] at he;exact (notMem_empty e he).elim⟩
private lemma critical_verts_nonempty {G : Hypergraph} {k : ℕ} (hk : 1<=k) (hG : IsCritical G k) :
    G.verts.Nonempty:=by
  rcases critical_edges_nonempty hk hG with ⟨e,he⟩;have hcard:=G.edge_card e he;obtain ⟨x,hx⟩:=card_pos.mp (by omega : 0 < e.card)
  exact ⟨x,G.edge_sub e he hx⟩
private lemma critical_card_ge {G : Hypergraph} {k : ℕ} (hk : 1<=k) (hG : IsCritical G k) :
    k+1<=G.verts.card:=by
  by_contra hlt
  push Not at hlt
  have hle : G.verts.card<=k:=by omega
  let e:=Finset.equivFin G.verts
  let c : ℕ → Fin k:=fun x =>
    if hx : x∈G.verts then ⟨(e ⟨x,hx⟩).1,lt_of_lt_of_le (e ⟨x,hx⟩).2 hle⟩
    else ⟨0,by
      have : 0 < G.verts.card:=by
        by_contra h0
        have h0' : G.verts = ∅ := card_eq_zero.mp (by omega)
        have hE : G.edges = ∅ := by
          ext f;simp only [notMem_empty,iff_false]
          intro hf;have:=G.edge_card f hf;have hsub:=card_le_card (G.edge_sub f hf);rw [h0',card_empty] at hsub;omega
        exact hG.1 ⟨fun _=>⟨0,by omega⟩,fun f hf=>by rw [hE] at hf;exact (notMem_empty f hf).elim⟩
      omega⟩
  apply hG.1
  refine ⟨c,fun f hf => ?_⟩
  have h2:=G.edge_card f hf;obtain ⟨x,hx,y,hy,hxy⟩:=one_lt_card.mp (by omega : 1 < f.card)
  refine ⟨x,hx,y,hy,?_⟩
  have hxV : x∈G.verts:=G.edge_sub f hf hx;have hyV : y∈G.verts:=G.edge_sub f hf hy;intro hceq
  have hval : (e ⟨x,hxV⟩).1=(e ⟨y,hyV⟩).1:=by
    have:=congrArg Fin.val hceq;simpa [c,hxV,hyV] using this
  have hsub : (⟨x,hxV⟩ : { a // a∈G.verts })=⟨y,hyV⟩:=e.injective (Fin.ext hval);exact hxy (congrArg Subtype.val hsub)
private lemma critical_cut_ge {G : Hypergraph} {k : ℕ} (hk : 1<=k) (hG : IsCritical G k)
    {U : Finset ℕ} (hUV : U⊆G.verts) (hU : U.Nonempty) (hUc : (G.verts \ U).Nonempty) :
    k<=(edgeCut G U).card:=by
  by_contra hlt
  push Not at hlt
  let GU : Hypergraph :=
    { verts:=U
      edges:=G.edges.filter (fun e=>e⊆U)
      edge_sub:=fun e he=>(mem_filter.mp he).2
      edge_card:=fun e he=>G.edge_card e (mem_filter.mp he).1 }
  let GV : Hypergraph :=
    { verts:=G.verts \ U
      edges:=G.edges.filter (fun e=>e⊆G.verts \ U)
      edge_sub:=fun e he=>(mem_filter.mp he).2
      edge_card:=fun e he=>G.edge_card e (mem_filter.mp he).1 }
  have hGU_prop : IsProperSubhypergraph GU G:=by
    refine ⟨⟨hUV,filter_subset _ _⟩,Or.inl ?_⟩
    intro heq;rcases hUc with ⟨y,hy⟩;rw [mem_sdiff,← heq] at hy;exact hy.2 hy.1
  have hGV_prop : IsProperSubhypergraph GV G:=by
    refine ⟨⟨sdiff_subset,filter_subset _ _⟩,Or.inl ?_⟩
    intro heq;rcases hU with ⟨x,hx⟩;have hxV : x∈G.verts:=hUV hx;rw [← heq,mem_sdiff] at hxV;exact hxV.2 hx
  rcases hG.2 GU hGU_prop with ⟨c₁,hc₁⟩;rcases hG.2 GV hGV_prop with ⟨c₂,hc₂⟩;have : NeZero k:=⟨by omega⟩
  let badShift : Finset (Fin k):=(edgeCut G U).biUnion (fun e =>
      Finset.univ.filter (fun s : Fin k =>
        ∀ x∈e∩U,∀ y∈e∩(G.verts \ U),c₁ x=c₂ y+s))
  have hbad_card : badShift.card<=(edgeCut G U).card:=by
    refine le_trans Finset.card_biUnion_le ?_
    calc ∑ e∈edgeCut G U,(Finset.univ.filter (fun s : Fin k =>
            ∀ x∈e∩U,∀ y∈e∩(G.verts \ U),c₁ x=c₂ y+s)).card
        ≤ ∑ _e∈edgeCut G U,1:=by
          apply sum_le_sum;intro e he
          have hecut:=(mem_filter.mp he).2;rcases hecut.1 with ⟨x₀,hx₀⟩;rcases hecut.2 with ⟨y₀,hy₀⟩;rw [Finset.card_le_one];intro s₁ hs₁ s₂ hs₂;have h1:=(mem_filter.mp hs₁).2 x₀ hx₀ y₀ hy₀;have h2:=(mem_filter.mp hs₂).2 x₀ hx₀ y₀ hy₀;exact add_left_cancel (h1.symm.trans h2)
      _=(edgeCut G U).card:=by simp
  have hlt_univ : badShift.card < (Finset.univ : Finset (Fin k)).card:=by
    simp only [Finset.card_univ,Fintype.card_fin];omega
  obtain ⟨s,-,hs⟩:=Finset.exists_mem_notMem_of_card_lt_card hlt_univ;let c : ℕ → Fin k:=fun x=>if x∈U then c₁ x else c₂ x+s;apply hG.1;refine ⟨c,fun e he => ?_⟩;by_cases h1 : e⊆U
  · rcases hc₁ e (mem_filter.mpr ⟨he,h1⟩) with ⟨x,hx,y,hy,hne⟩
    exact ⟨x,hx,y,hy,by simp [c,h1 hx,h1 hy,hne]⟩
  · by_cases h2 : e⊆G.verts \ U
    · rcases hc₂ e (mem_filter.mpr ⟨he,h2⟩) with ⟨x,hx,y,hy,hne⟩
      have hxU : x∉U:=(mem_sdiff.mp (h2 hx)).2;have hyU : y∉U:=(mem_sdiff.mp (h2 hy)).2;refine ⟨x,hx,y,hy,?_⟩;simp only [c,hxU,hyU,↓reduceIte];intro heq;exact hne (add_right_cancel heq)
    · have he_cut : e∈edgeCut G U:=by
        rw [edgeCut,mem_filter];refine ⟨he,?_,?_⟩
        · rw [Finset.not_subset] at h2
          rcases h2 with ⟨x,hx,hxnot⟩;have hxV : x∈G.verts:=G.edge_sub e he hx
          have hxU : x∈U:=by
            by_contra hxU';exact hxnot (mem_sdiff.mpr ⟨hxV,hxU'⟩)
          exact ⟨x,mem_inter.mpr ⟨hx,hxU⟩⟩
        · rw [Finset.not_subset] at h1
          rcases h1 with ⟨y,hy,hyU⟩;exact ⟨y,mem_inter.mpr ⟨hy,mem_sdiff.mpr ⟨G.edge_sub e he hy,hyU⟩⟩⟩
      have hs' : ¬ (∀ x∈e∩U,∀ y∈e∩(G.verts \ U),c₁ x=c₂ y+s):=by
        intro hall;apply hs;exact mem_biUnion.mpr ⟨e,he_cut,mem_filter.mpr ⟨mem_univ s,hall⟩⟩
      push Not at hs'
      rcases hs' with ⟨x,hx,y,hy,hne⟩;rw [mem_inter] at hx hy;have hyU : y∉U:=(mem_sdiff.mp hy.2).2;exact ⟨x,hx.1,y,hy.1,by simp [c,hx.2,hyU,hne]⟩
private lemma critical_deg_ge {G : Hypergraph} {k : ℕ} (hk : 1<=k) (hG : IsCritical G k)
    {v : ℕ} (hv : v∈G.verts) : k<=vertexDeg G v:=by
  have hcard:=critical_card_ge (by omega) hG
  have hVc : (G.verts \ {v}).Nonempty:=by
    rw [nonempty_iff_ne_empty];intro h;have : G.verts⊆{v}:=Finset.sdiff_eq_empty_iff_subset.mp h;have hle:=card_le_card this;simp at hle;omega
  have hcut:=critical_cut_ge hk hG (Finset.singleton_subset_iff.mpr hv) (singleton_nonempty v) hVc
  have heq : edgeCut G {v}=G.edges.filter (fun e=>v∈e):=by
    ext e
    simp only [edgeCut,mem_filter];constructor
    · rintro ⟨he,⟨x,hx⟩,_⟩
      rw [mem_inter,mem_singleton] at hx;exact ⟨he,hx.2▸hx.1⟩
    · rintro ⟨he,hve⟩
      refine ⟨he,⟨v,mem_inter.mpr ⟨hve,mem_singleton_self v⟩⟩,?_⟩
      have h2:=G.edge_card e he;obtain ⟨w,hw,hwv⟩:=Finset.exists_mem_ne (by omega : 1 < e.card) v
      exact ⟨w,mem_inter.mpr ⟨hw,mem_sdiff.mpr ⟨G.edge_sub e he hw,by simp [hwv]⟩⟩⟩
  rw [vertexDeg,← heq];exact hcut
private lemma edgeCut_symm (G : Hypergraph) {U : Finset ℕ} (hUV : U⊆G.verts) :
    edgeCut G (G.verts \ U)=edgeCut G U:=by
  ext e
  simp only [edgeCut,mem_filter,Finset.sdiff_sdiff_eq_self hUV];tauto
private lemma edgeCut_submodular (G : Hypergraph) {A B : Finset ℕ}
    (_hA : A⊆G.verts) (_hB : B⊆G.verts) :
    (edgeCut G (A∩B)).card+(edgeCut G (A∪B)).card ≤
      (edgeCut G A).card+(edgeCut G B).card:=by
  have hle : ∀ e∈G.edges,(if e∈edgeCut G (A∩B) then 1 else 0)+(if e∈edgeCut G (A∪B) then 1 else 0) ≤
      (if e∈edgeCut G A then 1 else 0)+(if e∈edgeCut G B then 1 else 0):=by
    intro e he;by_cases h1 : e∈edgeCut G (A∩B) <;> by_cases h2 : e∈edgeCut G (A∪B)
    ·
      rcases (mem_filter.mp h1).2.1 with ⟨x,hx⟩;rcases (mem_filter.mp h2).2.2 with ⟨y,hy⟩;rw [mem_inter,mem_inter] at hx;rw [mem_inter,mem_sdiff,mem_union] at hy
      have hA_cut : e∈edgeCut G A:=mem_filter.mpr
        ⟨he,⟨x,mem_inter.mpr ⟨hx.1,hx.2.1⟩⟩,⟨y,mem_inter.mpr ⟨hy.1,mem_sdiff.mpr ⟨hy.2.1,fun hyA=>hy.2.2 (Or.inl hyA)⟩⟩⟩⟩
      have hB_cut : e∈edgeCut G B:=mem_filter.mpr
        ⟨he,⟨x,mem_inter.mpr ⟨hx.1,hx.2.2⟩⟩,⟨y,mem_inter.mpr ⟨hy.1,mem_sdiff.mpr ⟨hy.2.1,fun hyB=>hy.2.2 (Or.inr hyB)⟩⟩⟩⟩
      simp [h1,h2,hA_cut,hB_cut]
    ·
      rcases (mem_filter.mp h1).2.1 with ⟨x,hx⟩;rcases (mem_filter.mp h1).2.2 with ⟨y,hy⟩;rw [mem_inter,mem_inter] at hx;rw [mem_inter,mem_sdiff,mem_inter] at hy
      have hAB : e∈edgeCut G A∨e∈edgeCut G B:=by
        by_cases hyA : y∈A
        · right
          exact mem_filter.mpr ⟨he,⟨x,mem_inter.mpr ⟨hx.1,hx.2.2⟩⟩,⟨y,mem_inter.mpr ⟨hy.1,mem_sdiff.mpr ⟨hy.2.1,fun hyB=>hy.2.2 ⟨hyA,hyB⟩⟩⟩⟩⟩
        · left
          exact mem_filter.mpr ⟨he,⟨x,mem_inter.mpr ⟨hx.1,hx.2.1⟩⟩,⟨y,mem_inter.mpr ⟨hy.1,mem_sdiff.mpr ⟨hy.2.1,hyA⟩⟩⟩⟩
      rcases hAB with hA_cut | hB_cut
      · simp [h1,h2,hA_cut]
      · simp [h1,h2,hB_cut]
    ·
      rcases (mem_filter.mp h2).2.1 with ⟨x,hx⟩;rcases (mem_filter.mp h2).2.2 with ⟨y,hy⟩;rw [mem_inter,mem_union] at hx;rw [mem_inter,mem_sdiff,mem_union] at hy
      have hAB : e∈edgeCut G A∨e∈edgeCut G B:=by
        rcases hx.2 with hxA | hxB
        · left
          exact mem_filter.mpr ⟨he,⟨x,mem_inter.mpr ⟨hx.1,hxA⟩⟩,⟨y,mem_inter.mpr ⟨hy.1,mem_sdiff.mpr ⟨hy.2.1,fun hyA=>hy.2.2 (Or.inl hyA)⟩⟩⟩⟩
        · right
          exact mem_filter.mpr ⟨he,⟨x,mem_inter.mpr ⟨hx.1,hxB⟩⟩,⟨y,mem_inter.mpr ⟨hy.1,mem_sdiff.mpr ⟨hy.2.1,fun hyB=>hy.2.2 (Or.inr hyB)⟩⟩⟩⟩
      rcases hAB with hA_cut | hB_cut
      · simp [h1,h2,hA_cut]
      · simp [h1,h2,hB_cut]
    · simp [h1,h2]
  have hsum:=sum_le_sum hle;rw [sum_add_distrib,sum_add_distrib] at hsum
  have hcard : ∀ S : Finset ℕ,(edgeCut G S).card=∑ e∈G.edges,if e∈edgeCut G S then 1 else 0:=by
    intro S;rw [Finset.sum_boole,Nat.cast_id];congr 1;ext e;simp only [mem_filter,edgeCut];tauto
  rwa [← hcard (A∩B),← hcard (A∪B),← hcard A,← hcard B] at hsum
private lemma contraction_min_cut {G : Hypergraph} {X : Finset ℕ}
    (hXV : X⊆G.verts) (hX : X.Nonempty) (_hXc : (G.verts \ X).Nonempty)
    (hmin : ∀ W⊆G.verts,W.Nonempty->(G.verts \ W).Nonempty->(edgeCut G X).card<=(edgeCut G W).card)
    {U Z : Finset ℕ} (_hUX : U⊆X) (hZV : Z⊆G.verts) (hZX : Z∩X=U) :
    min (edgeCut G U).card (edgeCut G (U∪(G.verts \ X))).card<=(edgeCut G Z).card:=by
  by_cases h1 : (Z∩(G.verts \ X)).Nonempty
  · by_cases h2 : ((G.verts \ X) \ Z).Nonempty
    ·
      have hZX_sub : Z∪X⊆G.verts:=union_subset hZV hXV;have hZX_ne : (Z∪X).Nonempty:=hX.mono subset_union_right
      have hZX_c : (G.verts \ (Z∪X)).Nonempty:=by
        rcases h2 with ⟨y,hy⟩;rw [mem_sdiff,mem_sdiff] at hy
        exact ⟨y,mem_sdiff.mpr ⟨hy.1.1,fun h=>by
          rcases mem_union.mp h with hyZ | hyX
          · exact hy.2 hyZ
          · exact hy.1.2 hyX⟩⟩
      have hsub:=edgeCut_submodular G hZV hXV;have hm:=hmin (Z∪X) hZX_sub hZX_ne hZX_c;rw [hZX] at hsub;exact le_trans (min_le_left _ _) (by omega)
    ·
      rw [Finset.not_nonempty_iff_eq_empty,Finset.sdiff_eq_empty_iff_subset] at h2
      have hZeq : Z=U∪(G.verts \ X):=by
        ext x
        simp only [mem_union,mem_sdiff];constructor
        · intro hx
          by_cases hxX : x∈X
          · left;rw [← hZX];exact mem_inter.mpr ⟨hx,hxX⟩
          · right;exact ⟨hZV hx,hxX⟩
        · rintro (hxU | ⟨hxV,hxX⟩)
          · rw [← hZX] at hxU;exact (mem_inter.mp hxU).1
          · exact h2 (mem_sdiff.mpr ⟨hxV,hxX⟩)
      rw [← hZeq];exact min_le_right _ _
  ·
    rw [Finset.not_nonempty_iff_eq_empty] at h1
    have hZeq : Z=U:=by
      rw [← hZX];ext x;simp only [mem_inter,iff_self_and];intro hx;by_contra hxX;have : x∈Z∩(G.verts \ X):=mem_inter.mpr ⟨hx,mem_sdiff.mpr ⟨hZV hx,hxX⟩⟩;rw [h1] at this;exact notMem_empty x this
    rw [← hZeq];exact min_le_left _ _
private lemma exists_perm_ne_of_not_const {k : ℕ} (γ : Fin k->Fin k)
    (hnc : ∃ a b : Fin k,γ a ≠ γ b) :
    ∃ τ : Equiv.Perm (Fin k),∀ i : Fin k,τ i ≠ γ i:=by
  let bad (τ : Equiv.Perm (Fin k)) : Finset (Fin k):=Finset.univ.filter (fun i => τ i = γ i)
  suffices ∀ n : ℕ,∀ τ : Equiv.Perm (Fin k),(bad τ).card<=n->∃ σ : Equiv.Perm (Fin k),∀ i : Fin k,σ i ≠ γ i by
    exact this (bad (Equiv.refl _)).card (Equiv.refl _) le_rfl
  intro n;induction n with
  | zero =>
    intro τ hle;refine ⟨τ,fun i hi => ?_⟩;have hmem : i∈bad τ := mem_filter.mpr ⟨mem_univ i,hi⟩;have hpos : 0 < (bad τ).card:=card_pos.mpr ⟨i,hmem⟩;omega
  | succ n ih =>
    intro τ hle;by_cases hemp : (bad τ).Nonempty
    · rcases hemp with ⟨i,hi⟩
      have hτi : τ i = γ i:=(mem_filter.mp hi).2
      obtain ⟨j,hjne⟩ : ∃ j : Fin k,γ j ≠ γ i:=by
        rcases hnc with ⟨a,b,hab⟩;by_cases ha : γ a = γ i
        · exact ⟨b,by rw [← ha];exact hab.symm⟩
        · exact ⟨a,ha⟩
      have hij : i≠j:=fun h=>hjne (h▸rfl);let τ' : Equiv.Perm (Fin k):=(Equiv.swap i j).trans τ
      have hsub : bad τ'⊆(bad τ).erase i:=by
        intro x hx;have hτ'x : τ' x = γ x:=(mem_filter.mp hx).2
        have hxi : x≠i:=by
          intro h;subst h;have h1 : τ' x = τ j:=by simp [τ']
          rw [h1] at hτ'x;have : τ j = τ x:=hτ'x.trans hτi.symm;exact hij (τ.injective this).symm
        have hxj : x≠j:=by
          intro h;subst h;have h1 : τ' x = τ i:=by simp [τ']
          rw [h1,hτi] at hτ'x;exact hjne hτ'x.symm
        have hτx : τ x = γ x:=by
          have : τ' x = τ x:=by simp [τ',Equiv.swap_apply_of_ne_of_ne hxi hxj]
          rwa [← this]
        exact mem_erase.mpr ⟨hxi,mem_filter.mpr ⟨mem_univ x,hτx⟩⟩
      have hcard' : (bad τ').card<=n:=by
        have h1:=card_le_card hsub;have h2:=card_erase_of_mem hi;omega
      exact ih τ' hcard'
    · rw [Finset.not_nonempty_iff_eq_empty] at hemp
      refine ⟨τ,fun i hi => ?_⟩
      have hmem : i∈bad τ := mem_filter.mpr ⟨mem_univ i,hi⟩;rw [hemp] at hmem;exact notMem_empty i hmem
private lemma toftSplit_A_sub {k : ℕ} {G₁ G₂ G : Hypergraph} {e : Finset ℕ} {v : ℕ}
    {A S : Fin k->Finset ℕ} (hS : IsToftSplitK k G₁ G₂ G e v A S) (i : Fin k) :
    A i⊆G₂.verts.erase v:=by
  have hmem : insert v (A i)∈G₂.edges.filter (fun f=>v∈f):=by
    rw [hS.2.2.2.2.2.2.1];exact mem_image.mpr ⟨i,mem_univ i,rfl⟩
  have hedge : insert v (A i)∈G₂.edges:=(mem_filter.mp hmem).1;intro a ha;exact mem_erase.mpr ⟨fun hav=>(hS.2.2.2.2.2.1 i).1 (hav▸ha),G₂.edge_sub _ hedge (mem_insert_of_mem ha)⟩
private lemma toftSplit_S_sub {k : ℕ} {G₁ G₂ G : Hypergraph} {e : Finset ℕ} {v : ℕ}
    {A S : Fin k->Finset ℕ} (hS : IsToftSplitK k G₁ G₂ G e v A S) (i : Fin k) :
    S i⊆G₁.verts :=
  (hS.2.2.2.2.2.2.2.1 i).2.trans (G₁.edge_sub e hS.2.2.1)
private lemma toftSplit_union_inj {k : ℕ} {G₁ G₂ G : Hypergraph} {e : Finset ℕ} {v : ℕ}
    {A S : Fin k->Finset ℕ} (hS : IsToftSplitK k G₁ G₂ G e v A S) :
    Function.Injective (fun i : Fin k=>S i∪A i):=by
  intro i j hij;dsimp only at hij;apply hS.2.2.2.2.1;have hdisj:=hS.2.1;have hAi : A i⊆G₂.verts:=(toftSplit_A_sub hS i).trans (erase_subset _ _);have hAj : A j⊆G₂.verts:=(toftSplit_A_sub hS j).trans (erase_subset _ _);have hSi : S i⊆G₁.verts:=toftSplit_S_sub hS i;have hSj : S j⊆G₁.verts:=toftSplit_S_sub hS j;ext a;constructor
  · intro ha
    have : a∈S j∪A j:=hij▸mem_union_right _ ha;rcases mem_union.mp this with h1 | h2
    · exact absurd (hAi ha) (disjoint_left.mp hdisj (hSj h1))
    · exact h2
  · intro ha
    have : a∈S i∪A i:=hij.symm▸mem_union_right _ ha;rcases mem_union.mp this with h1 | h2
    · exact absurd (hAj ha) (disjoint_left.mp hdisj (hSi h1))
    · exact h2
private lemma toftSplit_edge_parts_disjoint {k : ℕ} {G₁ G₂ G : Hypergraph} {e : Finset ℕ} {v : ℕ}
    {A S : Fin k->Finset ℕ} (hS : IsToftSplitK k G₁ G₂ G e v A S) :
    Disjoint (G₁.edges.erase e) (G₂.edges.filter (fun f=>v∉f)) ∧
    Disjoint (G₁.edges.erase e) (Finset.univ.image (fun i : Fin k=>S i∪A i)) ∧
    Disjoint (G₂.edges.filter (fun f=>v∉f)) (Finset.univ.image (fun i : Fin k=>S i∪A i)):=by
  have hdisj:=hS.2.1;refine ⟨?_,?_,?_⟩
  · rw [disjoint_left]
    intro f hf1 hf2;have hcard:=G₁.edge_card f (mem_of_mem_erase hf1);obtain ⟨x,hx⟩:=card_pos.mp (by omega : 0 < f.card)
    exact disjoint_left.mp hdisj (G₁.edge_sub f (mem_of_mem_erase hf1) hx)
      (G₂.edge_sub f (mem_filter.mp hf2).1 hx)
  · rw [disjoint_left]
    intro f hf1 hf2;rcases mem_image.mp hf2 with ⟨i,-,rfl⟩;rcases (hS.2.2.2.2.2.1 i).2 with ⟨a,ha⟩;have ha1 : a∈G₁.verts:=G₁.edge_sub _ (mem_of_mem_erase hf1) (mem_union_right _ ha);have ha2 : a∈G₂.verts:=(erase_subset _ _) (toftSplit_A_sub hS i ha);exact disjoint_left.mp hdisj ha1 ha2
  · rw [disjoint_left]
    intro f hf1 hf2;rcases mem_image.mp hf2 with ⟨i,-,rfl⟩;rcases (hS.2.2.2.2.2.2.2.1 i).1 with ⟨s,hs⟩;have hs1 : s∈G₁.verts:=toftSplit_S_sub hS i hs;have hs2 : s∈G₂.verts:=G₂.edge_sub _ (mem_filter.mp hf1).1 (mem_union_left _ hs);exact disjoint_left.mp hdisj hs1 hs2
private lemma toftSplit_verts_sdiff {k : ℕ} {G₁ G₂ G : Hypergraph} {e : Finset ℕ} {v : ℕ}
    {A S : Fin k->Finset ℕ} (hS : IsToftSplitK k G₁ G₂ G e v A S) :
    G.verts \ G₁.verts=G₂.verts.erase v:=by
  rw [hS.2.2.2.2.2.2.2.2.2.1];ext x;simp only [mem_sdiff,mem_union,mem_erase];constructor
  · rintro ⟨hx1 | ⟨hxne,hx2⟩,hnot1⟩
    · exact absurd hx1 hnot1
    · exact ⟨hxne,hx2⟩
  · rintro ⟨hxne,hx2⟩
    exact ⟨Or.inr ⟨hxne,hx2⟩,fun hx1=>disjoint_left.mp hS.2.1 hx1 hx2⟩
private lemma toftSplit_edgeCut_G1 {k : ℕ} {G₁ G₂ G : Hypergraph} {e : Finset ℕ} {v : ℕ}
    {A S : Fin k->Finset ℕ} (hS : IsToftSplitK k G₁ G₂ G e v A S) :
    edgeCut G G₁.verts=Finset.univ.image (fun i : Fin k=>S i∪A i):=by
  have hsdiff:=toftSplit_verts_sdiff hS;ext f;simp only [edgeCut,mem_filter,hsdiff];constructor
  · rintro ⟨hf,⟨x,hx⟩,⟨y,hy⟩⟩
    rw [hS.2.2.2.2.2.2.2.2.2.2] at hf;rcases mem_union.mp hf with h12 | h3
    · rcases mem_union.mp h12 with h1 | h2
      · rw [mem_inter,mem_erase] at hy
        exact absurd (G₁.edge_sub f (mem_of_mem_erase h1) hy.1)
          (disjoint_right.mp hS.2.1 hy.2.2)
      · rw [mem_inter] at hx
        exact absurd (G₂.edge_sub f (mem_filter.mp h2).1 hx.1)
          (disjoint_left.mp hS.2.1 hx.2)
    · exact h3
  · intro hf
    rcases mem_image.mp hf with ⟨i,-,rfl⟩;refine ⟨?_,?_,?_⟩
    · rw [hS.2.2.2.2.2.2.2.2.2.2]
      exact mem_union_right _ (mem_image.mpr ⟨i,mem_univ i,rfl⟩)
    · rcases (hS.2.2.2.2.2.2.2.1 i).1 with ⟨s,hs⟩
      exact ⟨s,mem_inter.mpr ⟨mem_union_left _ hs,toftSplit_S_sub hS i hs⟩⟩
    · rcases (hS.2.2.2.2.2.1 i).2 with ⟨a,ha⟩
      exact ⟨a,mem_inter.mpr ⟨mem_union_right _ ha,toftSplit_A_sub hS i ha⟩⟩
private lemma toftSplit_edgeCut_G1_card {k : ℕ} {G₁ G₂ G : Hypergraph} {e : Finset ℕ} {v : ℕ}
    {A S : Fin k->Finset ℕ} (hS : IsToftSplitK k G₁ G₂ G e v A S) :
    (edgeCut G G₁.verts).card=k:=by
  rw [toftSplit_edgeCut_G1 hS,Finset.card_image_of_injective _ (toftSplit_union_inj hS)];simp
private lemma toftSplit_card_verts_edges {k : ℕ} {G₁ G₂ G : Hypergraph} {e : Finset ℕ} {v : ℕ}
    {A S : Fin k->Finset ℕ} (hS : IsToftSplitK k G₁ G₂ G e v A S) :
    G.verts.card+1=G₁.verts.card+G₂.verts.card ∧
    G.edges.card+1=G₁.edges.card+G₂.edges.card:=by
  have hV : G.verts.card+1=G₁.verts.card+G₂.verts.card:=by
    rw [hS.2.2.2.2.2.2.2.2.2.1];have hdisj : Disjoint G₁.verts (G₂.verts.erase v):=hS.2.1.mono_right (erase_subset _ _);rw [card_union_of_disjoint hdisj];have hv:=card_erase_add_one hS.2.2.2.1;omega
  have hE : G.edges.card+1=G₁.edges.card+G₂.edges.card:=by
    obtain ⟨hd12,hd13,hd23⟩:=toftSplit_edge_parts_disjoint hS;rw [hS.2.2.2.2.2.2.2.2.2.2]
    have hd12_3 : Disjoint ((G₁.edges.erase e)∪(G₂.edges.filter (fun f=>v∉f)))
        (Finset.univ.image (fun i : Fin k=>S i∪A i)) :=
      Finset.disjoint_union_left.mpr ⟨hd13,hd23⟩
    rw [card_union_of_disjoint hd12_3,card_union_of_disjoint hd12];rw [Finset.card_image_of_injective _ (toftSplit_union_inj hS),Finset.card_univ,Fintype.card_fin];have h1:=card_erase_add_one hS.2.2.1;have h2 : (G₂.edges.filter (fun f=>v∈f)).card+(G₂.edges.filter (fun f=>v∉f)).card=G₂.edges.card:=card_filter_add_card_filter_not (fun f=>v∈f)
    have h3 : (G₂.edges.filter (fun f=>v∈f)).card=k:=by
      rw [hS.2.2.2.2.2.2.1]
      have hinj : Function.Injective (fun i : Fin k=>insert v (A i)):=by
        intro i j hij;apply hS.2.2.2.2.1;have hi:=(hS.2.2.2.2.2.1 i).1;have hj:=(hS.2.2.2.2.2.1 j).1;have h':=congrArg (fun s=>Finset.erase s v) hij;simpa [erase_insert hi,erase_insert hj] using h'
      rw [Finset.card_image_of_injective _ hinj,Finset.card_univ,Fintype.card_fin]
    omega
  exact ⟨hV,hE⟩
private lemma toftSplit_critical {k : ℕ} {G₁ G₂ G : Hypergraph} {e : Finset ℕ} {v : ℕ}
    {A S : Fin k->Finset ℕ}
    (hG₁ : IsCritical G₁ k) (hG₂ : IsCritical G₂ k) (hS : IsToftSplitK k G₁ G₂ G e v A S) :
    IsCritical G k:=by
  have hk2 : 2<=k:=hS.1;have hk1 : 1<=k:=by omega
  have : NeZero k:=⟨by omega⟩
  have hnotcol : ¬ IsColorable G k:=by
    rintro ⟨c,hc⟩
    by_cases hmono : ∃ x∈e,∃ y∈e,c x≠c y
    · apply hG₁.1
      refine ⟨c,fun f hf => ?_⟩
      by_cases hfe : f=e
      · exact hfe▸hmono
      · exact hc f (by
          rw [hS.2.2.2.2.2.2.2.2.2.2];exact mem_union_left _ (mem_union_left _ (mem_erase.mpr ⟨hfe,hf⟩)))
    · push Not at hmono
      have he_ne : e.Nonempty:=card_pos.mp (by have:=G₁.edge_card e hS.2.2.1;omega)
      rcases he_ne with ⟨x₀,hx₀⟩;let α : Fin k:=c x₀;let c₂ : ℕ → Fin k:=fun x=>if x=v then α else c x;apply hG₂.1;refine ⟨c₂,fun f hf => ?_⟩;by_cases hvf : v∈f
      · have hf_mem : f∈G₂.edges.filter (fun g=>v∈g):=mem_filter.mpr ⟨hf,hvf⟩
        rw [hS.2.2.2.2.2.2.1] at hf_mem;rcases mem_image.mp hf_mem with ⟨i,-,rfl⟩
        have hSA : S i∪A i∈G.edges:=by
          rw [hS.2.2.2.2.2.2.2.2.2.2];exact mem_union_right _ (mem_image.mpr ⟨i,mem_univ i,rfl⟩)
        rcases hc (S i∪A i) hSA with ⟨x,hx,y,hy,hxy⟩;have hnotboth : ¬ (c x = α ∧ c y = α):=fun h=>hxy (h.1.trans h.2.symm)
        obtain ⟨a,haA,haα⟩ : ∃ a∈A i,c a ≠ α := by
          by_cases hcx : c x = α
          · have hcy : c y ≠ α := fun h=>hnotboth ⟨hcx,h⟩
            have hyA : y∈A i:=by
              rcases mem_union.mp hy with hyS | hyA
              · exact absurd (hmono y ((hS.2.2.2.2.2.2.2.1 i).2 hyS) x₀ hx₀) hcy
              · exact hyA
            exact ⟨y,hyA,hcy⟩
          · have hxA : x∈A i:=by
              rcases mem_union.mp hx with hxS | hxA
              · exact absurd (hmono x ((hS.2.2.2.2.2.2.2.1 i).2 hxS) x₀ hx₀) hcx
              · exact hxA
            exact ⟨x,hxA,hcx⟩
        have hav : a≠v:=fun h=>(hS.2.2.2.2.2.1 i).1 (h▸haA);refine ⟨v,mem_insert_self v _,a,mem_insert_of_mem haA,?_⟩;simp [c₂,hav,haα.symm]
      · have hfG : f∈G.edges:=by
          rw [hS.2.2.2.2.2.2.2.2.2.2];exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hf,hvf⟩))
        rcases hc f hfG with ⟨x,hx,y,hy,hxy⟩;have hxv : x≠v:=fun h=>hvf (h▸hx);have hyv : y≠v:=fun h=>hvf (h▸hy);exact ⟨x,hx,y,hy,by simp [c₂,hxv,hyv,hxy]⟩
  have hdel_col : ∀ f∈G.edges,IsColorable (delEdge G f) k:=by
    intro f hf;rw [hS.2.2.2.2.2.2.2.2.2.2] at hf;rcases mem_union.mp hf with h12 | h3
    · rcases mem_union.mp h12 with h1 | h2
      ·
        rcases delEdge_colorable hG₁ (mem_of_mem_erase h1) with ⟨c₁,hc₁⟩
        let G₂mv : Hypergraph :=
          { verts:=G₂.verts.erase v
            edges:=G₂.edges.filter (fun g=>v∉g)
            edge_sub:=fun g hg x hx =>
              mem_erase.mpr ⟨fun hxv=>(mem_filter.mp hg).2 (hxv▸hx),G₂.edge_sub g (mem_filter.mp hg).1 hx⟩
            edge_card:=fun g hg=>G₂.edge_card g (mem_filter.mp hg).1 }
        have hG₂mv_prop : IsProperSubhypergraph G₂mv G₂:=by
          refine ⟨⟨erase_subset _ _,filter_subset _ _⟩,Or.inl ?_⟩
          intro heq;have : v∈G₂mv.verts:=heq.symm▸hS.2.2.2.1;exact notMem_erase v G₂.verts this
        rcases hG₂.2 G₂mv hG₂mv_prop with ⟨c₂,hc₂⟩
        have hall_mono : ∀ γ : Fin k,∃ i : Fin k,∀ a∈A i,c₂ a = γ := by
          intro γ;by_contra hnone;push Not at hnone;let c₂' : ℕ → Fin k:=fun x=>if x=v then γ else c₂ x;apply hG₂.1;refine ⟨c₂',fun g hg => ?_⟩;by_cases hvg : v∈g
          · have hg_mem : g∈G₂.edges.filter (fun h=>v∈h):=mem_filter.mpr ⟨hg,hvg⟩
            rw [hS.2.2.2.2.2.2.1] at hg_mem;rcases mem_image.mp hg_mem with ⟨i,-,rfl⟩;rcases hnone i with ⟨a,haA,hane⟩;have hav : a≠v:=fun h=>(hS.2.2.2.2.2.1 i).1 (h▸haA)
            exact ⟨v,mem_insert_self v _,a,mem_insert_of_mem haA,
              by simp [c₂',hav,hane.symm]⟩
          · rcases hc₂ g (mem_filter.mpr ⟨hg,hvg⟩) with ⟨x,hx,y,hy,hxy⟩
            have hxv : x≠v:=fun h=>hvg (h▸hx);have hyv : y≠v:=fun h=>hvg (h▸hy);exact ⟨x,hx,y,hy,by simp [c₂',hxv,hyv,hxy]⟩
        choose idx hidx using hall_mono
        have hidx_inj : Function.Injective idx:=by
          intro γ₁ γ₂ heq;rcases (hS.2.2.2.2.2.1 (idx γ₁)).2 with ⟨a,ha⟩;have h1:=hidx γ₁ a ha;have h2:=hidx γ₂ a (heq▸ha);exact h1.symm.trans h2
        let βEquiv : Equiv.Perm (Fin k):=(Equiv.ofBijective idx (Finite.injective_iff_bijective.mp hidx_inj)).symm
        have hA_mono : ∀ i : Fin k,∀ a∈A i,c₂ a = βEquiv i:=by
          intro i a ha;have hspec:=hidx (βEquiv i) a;have hcancel : idx (βEquiv i)=i:=(Equiv.ofBijective idx (Finite.injective_iff_bijective.mp hidx_inj)).apply_symm_apply i;rw [hcancel] at hspec;exact hspec ha
        have he_del : e∈(delEdge G₁ f).edges:=mem_erase.mpr ⟨(mem_erase.mp h1).1.symm,hS.2.2.1⟩;rcases hc₁ e he_del with ⟨x₁,hx₁,x₂,hx₂,hx12⟩
        have hchoose_γ : ∃ γ : Fin k->Fin k,(∃ a b : Fin k,γ a ≠ γ b)∧∀ i : Fin k,(∃ s₁∈S i,∃ s₂∈S i,c₁ s₁≠c₁ s₂)∨(∀ s∈S i,c₁ s = γ i):=by
          by_cases hsplit : ∃ i₀ : Fin k,∃ s₁∈S i₀,∃ s₂∈S i₀,c₁ s₁≠c₁ s₂
          · rcases hsplit with ⟨i₀,s₁,hs₁,s₂,hs₂,hne12⟩
            have hi1_ex : ∃ i₁ : Fin k,i₁≠i₀:=by
              by_cases h0 : i₀=⟨0,by omega⟩
              · exact ⟨⟨1,by omega⟩,by rw [h0];intro h;have:=congrArg Fin.val h;simp at this⟩
              · exact ⟨⟨0,by omega⟩,Ne.symm h0⟩
            rcases hi1_ex with ⟨i₁,hi1ne⟩;have hrep : ∀ i : Fin k,∃ s,s∈S i:=fun i=>(hS.2.2.2.2.2.2.2.1 i).1;choose rep hrep_mem using hrep;let γ : Fin k->Fin k:=fun i=>if i=i₀ then c₁ (rep i₁)+1 else c₁ (rep i);refine ⟨γ,⟨i₀,i₁,?_⟩,fun i => ?_⟩
            · simp only [γ,↓reduceIte,hi1ne]
              intro h;have h1 : (1 : Fin k)=0:=add_left_cancel (h.trans (add_zero _).symm);have hval:=congrArg Fin.val h1;simp at hval;have : 1 % k=1:=Nat.mod_eq_of_lt (by omega)
              omega
            · by_cases hi : i=i₀
              · subst hi;exact Or.inl ⟨s₁,hs₁,s₂,hs₂,hne12⟩
              · by_cases hnm : ∃ u∈S i,∃ w∈S i,c₁ u≠c₁ w
                · exact Or.inl hnm
                · push Not at hnm
                  exact Or.inr (fun s hs=>by simp only [γ,hi,↓reduceIte];exact hnm s hs (rep i) (hrep_mem i))
          · push Not at hsplit
            have hrep : ∀ i : Fin k,∃ s,s∈S i:=fun i=>(hS.2.2.2.2.2.2.2.1 i).1;choose rep hrep_mem using hrep;let γ : Fin k->Fin k:=fun i=>c₁ (rep i);have hx1_bi : x₁∈Finset.univ.biUnion S:=hS.2.2.2.2.2.2.2.2.1.symm▸hx₁;have hx2_bi : x₂∈Finset.univ.biUnion S:=hS.2.2.2.2.2.2.2.2.1.symm▸hx₂;rcases mem_biUnion.mp hx1_bi with ⟨i₁,-,hxi1⟩;rcases mem_biUnion.mp hx2_bi with ⟨i₂,-,hxi2⟩;refine ⟨γ,⟨i₁,i₂,?_⟩,fun i=>Or.inr (fun s hs=>hsplit i s hs (rep i) (hrep_mem i))⟩;intro heq;apply hx12
            calc c₁ x₁=c₁ (rep i₁):=hsplit i₁ x₁ hxi1 (rep i₁) (hrep_mem i₁)
              _=c₁ (rep i₂):=heq
              _=c₁ x₂:=(hsplit i₂ x₂ hxi2 (rep i₂) (hrep_mem i₂)).symm
        rcases hchoose_γ with ⟨γ,hγ_nc,hγ_prop⟩;rcases exists_perm_ne_of_not_const γ hγ_nc with ⟨τ,hτ⟩;let σ : Equiv.Perm (Fin k) := βEquiv.symm.trans τ;let c : ℕ → Fin k:=fun x=>if x∈G₁.verts then c₁ x else σ (c₂ x);refine ⟨c,fun g hg => ?_⟩;have hgG : g∈G.edges:=mem_of_mem_erase hg;have hgf : g≠f:=(mem_erase.mp hg).1;rw [hS.2.2.2.2.2.2.2.2.2.2] at hgG;rcases mem_union.mp hgG with hg12 | hg3
        · rcases mem_union.mp hg12 with hg1 | hg2
          · have hg_del : g∈(delEdge G₁ f).edges:=mem_erase.mpr ⟨hgf,mem_of_mem_erase hg1⟩
            rcases hc₁ g hg_del with ⟨x,hx,y,hy,hxy⟩
            exact ⟨x,hx,y,hy,by
              simp [c,G₁.edge_sub g (mem_of_mem_erase hg1) hx,G₁.edge_sub g (mem_of_mem_erase hg1) hy,hxy]⟩
          · rcases hc₂ g hg2 with ⟨x,hx,y,hy,hxy⟩
            have hx1 : x∉G₁.verts:=disjoint_right.mp hS.2.1 (G₂.edge_sub g (mem_filter.mp hg2).1 hx);have hy1 : y∉G₁.verts:=disjoint_right.mp hS.2.1 (G₂.edge_sub g (mem_filter.mp hg2).1 hy);exact ⟨x,hx,y,hy,by simp [c,hx1,hy1];exact hxy⟩
        · rcases mem_image.mp hg3 with ⟨i,-,rfl⟩
          rcases (hS.2.2.2.2.2.1 i).2 with ⟨a,haA⟩;have ha1 : a∉G₁.verts:=disjoint_right.mp hS.2.1 ((erase_subset _ _) (toftSplit_A_sub hS i haA))
          have hca : c a = τ i:=by
            simp only [c,ha1,↓reduceIte,σ,Equiv.trans_apply,hA_mono i a haA,Equiv.symm_apply_apply]
          rcases hγ_prop i with ⟨s₁,hs₁,s₂,hs₂,hs12⟩ | hmonoS
          · exact ⟨s₁,mem_union_left _ hs₁,s₂,mem_union_left _ hs₂,
              by simp [c,toftSplit_S_sub hS i hs₁,toftSplit_S_sub hS i hs₂,hs12]⟩
          · rcases (hS.2.2.2.2.2.2.2.1 i).1 with ⟨s,hs⟩
            exact ⟨s,mem_union_left _ hs,a,mem_union_right _ haA,
              by simp [c,toftSplit_S_sub hS i hs,hca,hmonoS s hs,(hτ i).symm]⟩
      ·
        rcases delEdge_colorable hG₂ (mem_filter.mp h2).1 with ⟨c₂,hc₂⟩;rcases delEdge_colorable hG₁ hS.2.2.1 with ⟨c₁₀,hc₁₀⟩
        have he_mono : ∀ x∈e,∀ y∈e,c₁₀ x=c₁₀ y:=by
          by_contra h
          push Not at h
          apply hG₁.1
          refine ⟨c₁₀,fun g hg => ?_⟩
          by_cases hge : g=e
          · exact hge▸h
          · exact hc₁₀ g (mem_erase.mpr ⟨hge,hg⟩)
        have he_ne : e.Nonempty:=card_pos.mp (by have:=G₁.edge_card e hS.2.2.1;omega)
        rcases he_ne with ⟨x₀,hx₀⟩;let σ : Equiv.Perm (Fin k):=Equiv.swap (c₁₀ x₀) (c₂ v);let c₁ : ℕ → Fin k := σ ∘ c₁₀;have hc₁ : IsProperColoring (delEdge G₁ e) k c₁:=(colorable_iff_perm σ).mpr hc₁₀
        have hc₁_e : ∀ x∈e,c₁ x=c₂ v:=fun x hx=>by
          simp [c₁,σ,he_mono x hx x₀ hx₀]
        let c : ℕ → Fin k:=fun x=>if x∈G₁.verts then c₁ x else c₂ x
        refine ⟨c,fun g hg => ?_⟩
        have hgG : g∈G.edges:=mem_of_mem_erase hg;have hgf : g≠f:=(mem_erase.mp hg).1;rw [hS.2.2.2.2.2.2.2.2.2.2] at hgG;rcases mem_union.mp hgG with hg12 | hg3
        · rcases mem_union.mp hg12 with hg1 | hg2
          · rcases hc₁ g hg1 with ⟨x,hx,y,hy,hxy⟩
            exact ⟨x,hx,y,hy,by
              simp [c,G₁.edge_sub g (mem_of_mem_erase hg1) hx,G₁.edge_sub g (mem_of_mem_erase hg1) hy,hxy]⟩
          · have hg_del : g∈(delEdge G₂ f).edges:=mem_erase.mpr ⟨hgf,(mem_filter.mp hg2).1⟩
            rcases hc₂ g hg_del with ⟨x,hx,y,hy,hxy⟩;have hx1 : x∉G₁.verts:=disjoint_right.mp hS.2.1 (G₂.edge_sub g (mem_filter.mp hg2).1 hx);have hy1 : y∉G₁.verts:=disjoint_right.mp hS.2.1 (G₂.edge_sub g (mem_filter.mp hg2).1 hy);exact ⟨x,hx,y,hy,by simp [c,hx1,hy1,hxy]⟩
        · rcases mem_image.mp hg3 with ⟨i,-,rfl⟩
          have hi_edge : insert v (A i)∈G₂.edges:=(mem_filter.mp (hS.2.2.2.2.2.2.1.symm▸mem_image.mpr ⟨i,mem_univ i,rfl⟩)).1
          have hi_ne : insert v (A i)≠f:=fun heq =>
            (mem_filter.mp h2).2 (heq▸mem_insert_self v _)
          rcases hc₂ (insert v (A i)) (mem_erase.mpr ⟨hi_ne,hi_edge⟩) with ⟨x,hx,y,hy,hxy⟩
          obtain ⟨a,haA,hane⟩ : ∃ a∈A i,c₂ a≠c₂ v:=by
            by_cases hcx : c₂ x=c₂ v
            · have hcy : c₂ y≠c₂ v:=fun h=>hxy (hcx.trans h.symm)
              have hyv : y≠v:=fun h=>hcy (h▸rfl);exact ⟨y,(mem_insert.mp hy).resolve_left hyv,hcy⟩
            · have hxv : x≠v:=fun h=>hcx (h▸rfl)
              exact ⟨x,(mem_insert.mp hx).resolve_left hxv,hcx⟩
          rcases (hS.2.2.2.2.2.2.2.1 i).1 with ⟨s,hs⟩;have ha1 : a∉G₁.verts:=disjoint_right.mp hS.2.1 ((erase_subset _ _) (toftSplit_A_sub hS i haA))
          exact ⟨s,mem_union_left _ hs,a,mem_union_right _ haA,
            by simp [c,toftSplit_S_sub hS i hs,ha1,hc₁_e s ((hS.2.2.2.2.2.2.2.1 i).2 hs),hane.symm]⟩
    ·
      rcases mem_image.mp h3 with ⟨i₀,-,rfl⟩;have hi₀_edge : insert v (A i₀)∈G₂.edges:=(mem_filter.mp (hS.2.2.2.2.2.2.1.symm▸mem_image.mpr ⟨i₀,mem_univ i₀,rfl⟩)).1;rcases delEdge_colorable hG₂ hi₀_edge with ⟨c₂,hc₂⟩;rcases delEdge_colorable hG₁ hS.2.2.1 with ⟨c₁₀,hc₁₀⟩
      have he_mono : ∀ x∈e,∀ y∈e,c₁₀ x=c₁₀ y:=by
        by_contra h
        push Not at h
        apply hG₁.1
        refine ⟨c₁₀,fun g hg => ?_⟩
        by_cases hge : g=e
        · exact hge▸h
        · exact hc₁₀ g (mem_erase.mpr ⟨hge,hg⟩)
      have he_ne : e.Nonempty:=card_pos.mp (by have:=G₁.edge_card e hS.2.2.1;omega)
      rcases he_ne with ⟨x₀,hx₀⟩;let σ : Equiv.Perm (Fin k):=Equiv.swap (c₁₀ x₀) (c₂ v);let c₁ : ℕ → Fin k := σ ∘ c₁₀;have hc₁ : IsProperColoring (delEdge G₁ e) k c₁:=(colorable_iff_perm σ).mpr hc₁₀
      have hc₁_e : ∀ x∈e,c₁ x=c₂ v:=fun x hx=>by
        simp [c₁,σ,he_mono x hx x₀ hx₀]
      let c : ℕ → Fin k:=fun x=>if x∈G₁.verts then c₁ x else c₂ x
      refine ⟨c,fun g hg => ?_⟩
      have hgG : g∈G.edges:=mem_of_mem_erase hg;have hgf : g≠S i₀∪A i₀:=(mem_erase.mp hg).1;rw [hS.2.2.2.2.2.2.2.2.2.2] at hgG;rcases mem_union.mp hgG with hg12 | hg3
      · rcases mem_union.mp hg12 with hg1 | hg2
        · rcases hc₁ g hg1 with ⟨x,hx,y,hy,hxy⟩
          exact ⟨x,hx,y,hy,by
            simp [c,G₁.edge_sub g (mem_of_mem_erase hg1) hx,G₁.edge_sub g (mem_of_mem_erase hg1) hy,hxy]⟩
        · have hg_ne : g≠insert v (A i₀):=fun heq =>
            (mem_filter.mp hg2).2 (heq▸mem_insert_self v _)
          rcases hc₂ g (mem_erase.mpr ⟨hg_ne,(mem_filter.mp hg2).1⟩) with ⟨x,hx,y,hy,hxy⟩;have hx1 : x∉G₁.verts:=disjoint_right.mp hS.2.1 (G₂.edge_sub g (mem_filter.mp hg2).1 hx);have hy1 : y∉G₁.verts:=disjoint_right.mp hS.2.1 (G₂.edge_sub g (mem_filter.mp hg2).1 hy);exact ⟨x,hx,y,hy,by simp [c,hx1,hy1,hxy]⟩
      · rcases mem_image.mp hg3 with ⟨i,-,rfl⟩
        have hii₀ : i≠i₀:=fun h=>hgf (h▸rfl);have hi_edge : insert v (A i)∈G₂.edges:=(mem_filter.mp (hS.2.2.2.2.2.2.1.symm▸mem_image.mpr ⟨i,mem_univ i,rfl⟩)).1
        have hi_ne : insert v (A i)≠insert v (A i₀):=by
          intro heq;apply hii₀;apply hS.2.2.2.2.1;have h':=congrArg (fun s=>Finset.erase s v) heq;simpa [erase_insert (hS.2.2.2.2.2.1 i).1,erase_insert (hS.2.2.2.2.2.1 i₀).1] using h'
        rcases hc₂ (insert v (A i)) (mem_erase.mpr ⟨hi_ne,hi_edge⟩) with ⟨x,hx,y,hy,hxy⟩
        obtain ⟨a,haA,hane⟩ : ∃ a∈A i,c₂ a≠c₂ v:=by
          by_cases hcx : c₂ x=c₂ v
          · have hcy : c₂ y≠c₂ v:=fun h=>hxy (hcx.trans h.symm)
            have hyv : y≠v:=fun h=>hcy (h▸rfl);exact ⟨y,(mem_insert.mp hy).resolve_left hyv,hcy⟩
          · have hxv : x≠v:=fun h=>hcx (h▸rfl)
            exact ⟨x,(mem_insert.mp hx).resolve_left hxv,hcx⟩
        rcases (hS.2.2.2.2.2.2.2.1 i).1 with ⟨s,hs⟩;have ha1 : a∉G₁.verts:=disjoint_right.mp hS.2.1 ((erase_subset _ _) (toftSplit_A_sub hS i haA))
        exact ⟨s,mem_union_left _ hs,a,mem_union_right _ haA,
          by simp [c,toftSplit_S_sub hS i hs,ha1,hc₁_e s ((hS.2.2.2.2.2.2.2.1 i).2 hs),hane.symm]⟩
  have hno_iso : ∀ x∈G.verts,∃ f∈G.edges,x∈f:=by
    intro x hx;rw [hS.2.2.2.2.2.2.2.2.2.1] at hx;rcases mem_union.mp hx with hx1 | hx2
    · rcases critical_no_isolated hG₁ hx1 with ⟨f,hf,hxf⟩
      by_cases hfe : f=e
      · subst hfe
        have hx_bi : x∈Finset.univ.biUnion S:=hS.2.2.2.2.2.2.2.2.1.symm▸hxf;rcases mem_biUnion.mp hx_bi with ⟨i,-,hxi⟩
        exact ⟨S i∪A i,by
          rw [hS.2.2.2.2.2.2.2.2.2.2];exact mem_union_right _ (mem_image.mpr ⟨i,mem_univ i,rfl⟩),
          mem_union_left _ hxi⟩
      · exact ⟨f,by
          rw [hS.2.2.2.2.2.2.2.2.2.2];exact mem_union_left _ (mem_union_left _ (mem_erase.mpr ⟨hfe,hf⟩)),hxf⟩
    · rcases mem_erase.mp hx2 with ⟨hxv,hx2'⟩
      rcases critical_no_isolated hG₂ hx2' with ⟨f,hf,hxf⟩;by_cases hvf : v∈f
      · have hf_mem : f∈G₂.edges.filter (fun g=>v∈g):=mem_filter.mpr ⟨hf,hvf⟩
        rw [hS.2.2.2.2.2.2.1] at hf_mem;rcases mem_image.mp hf_mem with ⟨i,-,rfl⟩
        exact ⟨S i∪A i,by
          rw [hS.2.2.2.2.2.2.2.2.2.2];exact mem_union_right _ (mem_image.mpr ⟨i,mem_univ i,rfl⟩),
          mem_union_right _ ((mem_insert.mp hxf).resolve_left hxv)⟩
      · exact ⟨f,by
          rw [hS.2.2.2.2.2.2.2.2.2.2];exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hf,hvf⟩)),hxf⟩
  refine ⟨hnotcol,fun H hH => ?_⟩
  have hE_ne : H.edges≠G.edges:=by
    intro hE;rcases hH.2 with hV | hE'
    · apply hV
      apply Finset.Subset.antisymm hH.1.1
      intro x hx;rcases hno_iso x hx with ⟨f,hf,hxf⟩;exact H.edge_sub f (hE.symm▸hf) hxf
    · exact hE' hE
  have hE_ssub : H.edges ⊂ G.edges:=Finset.ssubset_iff_subset_ne.mpr ⟨hH.1.2,hE_ne⟩;obtain ⟨f,hfG,hfH⟩:=exists_of_ssubset hE_ssub;have hsub : IsSubhypergraph H (delEdge G f):=⟨hH.1.1,fun g hg=>mem_erase.mpr ⟨fun hgf=>hfH (hgf▸hg),hH.1.2 hg⟩⟩;exact colorable_mono hsub (hdel_col f hfG)
private lemma toftSplit_edgeCut_sub_G1 {k : ℕ} {G₁ G₂ G : Hypergraph} {e : Finset ℕ} {v : ℕ}
    {A S : Fin k->Finset ℕ} (hS : IsToftSplitK k G₁ G₂ G e v A S)
    {U : Finset ℕ} (hU : U⊆G₁.verts) :
    (edgeCut G U).card =
      (edgeCut (delEdge G₁ e) U).card +
        (k - (Finset.univ.filter (fun i : Fin k=>S i⊆G₁.verts \ U)).card):=by
  have hUV : U⊆G.verts:=hU.trans (by rw [hS.2.2.2.2.2.2.2.2.2.1];exact subset_union_left)
  have hcut_eq : edgeCut G U =
      edgeCut (delEdge G₁ e) U ∪
        (Finset.univ.filter (fun i : Fin k=>¬ (S i⊆G₁.verts \ U))).image (fun i=>S i∪A i):=by
    ext f
    simp only [edgeCut,mem_union,mem_filter,mem_image];constructor
    · rintro ⟨hfG,⟨x,hx⟩,⟨y,hy⟩⟩
      rw [hS.2.2.2.2.2.2.2.2.2.2] at hfG;rcases mem_union.mp hfG with h12 | h3
      · rcases mem_union.mp h12 with h1 | h2
        · left
          refine ⟨h1,⟨x,hx⟩,?_⟩
          rw [mem_inter,mem_sdiff] at hy
          exact ⟨y,mem_inter.mpr ⟨hy.1,mem_sdiff.mpr
            ⟨G₁.edge_sub f (mem_of_mem_erase h1) hy.1,hy.2.2⟩⟩⟩
        · rw [mem_inter] at hx
          exact absurd (G₂.edge_sub f (mem_filter.mp h2).1 hx.1)
            (disjoint_left.mp hS.2.1 (hU hx.2))
      · rcases mem_image.mp h3 with ⟨i,-,rfl⟩
        right
        refine ⟨i,⟨mem_univ i,?_⟩,rfl⟩
        intro hsub;rw [mem_inter] at hx;rcases mem_union.mp hx.1 with hxS | hxA
        · exact (mem_sdiff.mp (hsub hxS)).2 hx.2
        · exact disjoint_left.mp hS.2.1 (hU hx.2)
            ((erase_subset _ _) (toftSplit_A_sub hS i hxA))
    · rintro (⟨h1,⟨x,hx⟩,⟨y,hy⟩⟩ | ⟨i,⟨-,hnot⟩,rfl⟩)
      · refine ⟨by rw [hS.2.2.2.2.2.2.2.2.2.2];exact mem_union_left _ (mem_union_left _ h1),⟨x,hx⟩,?_⟩
        rw [mem_inter,mem_sdiff] at hy
        exact ⟨y,mem_inter.mpr ⟨hy.1,mem_sdiff.mpr
          ⟨by rw [hS.2.2.2.2.2.2.2.2.2.1];exact mem_union_left _ hy.2.1,hy.2.2⟩⟩⟩
      · refine ⟨by rw [hS.2.2.2.2.2.2.2.2.2.2];exact mem_union_right _ (mem_image.mpr ⟨i,mem_univ i,rfl⟩),?_,?_⟩
        · rw [Finset.not_subset] at hnot
          rcases hnot with ⟨s,hs,hsnot⟩
          have hsU : s∈U:=by
            by_contra hsU';exact hsnot (mem_sdiff.mpr ⟨toftSplit_S_sub hS i hs,hsU'⟩)
          exact ⟨s,mem_inter.mpr ⟨mem_union_left _ hs,hsU⟩⟩
        · rcases (hS.2.2.2.2.2.1 i).2 with ⟨a,haA⟩
          have haG : a∈G.verts:=by
            rw [hS.2.2.2.2.2.2.2.2.2.1];exact mem_union_right _ (toftSplit_A_sub hS i haA)
          have haU : a∉U:=fun h =>
            disjoint_left.mp hS.2.1 (hU h) ((erase_subset _ _) (toftSplit_A_sub hS i haA))
          exact ⟨a,mem_inter.mpr ⟨mem_union_right _ haA,mem_sdiff.mpr ⟨haG,haU⟩⟩⟩
  have hdisj_parts : Disjoint (edgeCut (delEdge G₁ e) U)
      ((Finset.univ.filter (fun i : Fin k=>¬ (S i⊆G₁.verts \ U))).image (fun i=>S i∪A i)):=by
    have hd:=(toftSplit_edge_parts_disjoint hS).2.1;exact hd.mono (filter_subset _ _) (image_subset_image (filter_subset _ _))
  rw [hcut_eq,card_union_of_disjoint hdisj_parts,Finset.card_image_of_injective _ (toftSplit_union_inj hS)]
  have hcompl:=card_filter_add_card_filter_not
    (s:=(Finset.univ : Finset (Fin k))) (fun i : Fin k=>S i⊆G₁.verts \ U)
  simp only [Finset.card_univ,Fintype.card_fin] at hcompl;omega
private lemma toftSplit_cut_transfer {k : ℕ} {G₁ G₂ G : Hypergraph} {e : Finset ℕ} {v : ℕ}
    {A S : Fin k->Finset ℕ}
    (hG₁ : IsCritical G₁ k) (hG₂ : IsCritical G₂ k) (hS : IsToftSplitK k G₁ G₂ G e v A S)
    {U : Finset ℕ} (hU : U⊆G₁.verts) :
    let p:=(Finset.univ.filter (fun i : Fin k=>S i⊆U)).card
    let q:=(Finset.univ.filter (fun i : Fin k=>S i⊆G₁.verts \ U)).card
    let val:=(edgeCut (delEdge G₁ e) U).card+k - max p q
    (∀ Z⊆G.verts,Z∩G₁.verts=U->val<=(edgeCut G Z).card) ∧
    (∃ Z⊆G.verts,Z∩G₁.verts=U∧(edgeCut G Z).card=val):=by
  intro p q val;have hk2 : 2<=k:=hS.1;have hk1 : 1<=k:=by omega
  have hG : IsCritical G k:=toftSplit_critical hG₁ hG₂ hS
  have hG1_sub : G₁.verts⊆G.verts:=by
    rw [hS.2.2.2.2.2.2.2.2.2.1];exact subset_union_left
  have hG1_ne : G₁.verts.Nonempty:=critical_verts_nonempty hk1 hG₁
  have hG1_c : (G.verts \ G₁.verts).Nonempty:=by
    rw [toftSplit_verts_sdiff hS];have hcard:=critical_card_ge (by omega) hG₂
    have hv:=card_erase_add_one hS.2.2.2.1;exact card_pos.mp (by omega)
  have hmin : ∀ W⊆G.verts,W.Nonempty->(G.verts \ W).Nonempty->(edgeCut G G₁.verts).card<=(edgeCut G W).card:=by
    intro W hWV hW hWc;rw [toftSplit_edgeCut_G1_card hS];exact critical_cut_ge hk1 hG hWV hW hWc
  have hcutU : (edgeCut G U).card=(edgeCut (delEdge G₁ e) U).card+(k - q):=toftSplit_edgeCut_sub_G1 hS hU
  have hcutUY : (edgeCut G (U∪(G.verts \ G₁.verts))).card=(edgeCut (delEdge G₁ e) U).card+(k - p):=by
    have hUY_sub : U∪(G.verts \ G₁.verts)⊆G.verts:=union_subset (hU.trans hG1_sub) sdiff_subset
    have hcomp : G.verts \ (U∪(G.verts \ G₁.verts))=G₁.verts \ U:=by
      ext x
      simp only [mem_sdiff,mem_union];constructor
      · rintro ⟨hxG,hxnot⟩
        refine ⟨?_,fun hxU=>hxnot (Or.inl hxU)⟩
        by_contra hx1
        exact hxnot (Or.inr ⟨hxG,hx1⟩)
      · rintro ⟨hx1,hxU⟩
        refine ⟨hG1_sub hx1,?_⟩
        rintro (h | ⟨_,h⟩)
        · exact hxU h
        · exact h hx1
    rw [← edgeCut_symm G hUY_sub,hcomp,toftSplit_edgeCut_sub_G1 hS sdiff_subset,Finset.sdiff_sdiff_eq_self hU,edgeCut_symm (delEdge G₁ e) hU]
  have hp_le : p<=k:=by
    have:=Finset.card_filter_le (Finset.univ : Finset (Fin k)) (fun i=>S i⊆U);simpa using this
  have hq_le : q<=k:=by
    have:=Finset.card_filter_le (Finset.univ : Finset (Fin k)) (fun i=>S i⊆G₁.verts \ U);simpa using this
  have hmin_eq : min (edgeCut G U).card (edgeCut G (U∪(G.verts \ G₁.verts))).card=val:=by
    rw [hcutU,hcutUY];dsimp only [val];omega
  constructor
  · intro Z hZV hZG1
    rw [← hmin_eq];exact contraction_min_cut hG1_sub hG1_ne hG1_c hmin hU hZV hZG1
  · by_cases hqp : p<=q
    · refine ⟨U,hU.trans hG1_sub,Finset.inter_eq_left.mpr hU,?_⟩
      rw [hcutU];dsimp only [val];omega
    · refine ⟨U∪(G.verts \ G₁.verts),union_subset (hU.trans hG1_sub) sdiff_subset,?_,?_⟩
      · ext x
        simp only [mem_inter,mem_union,mem_sdiff];constructor
        · rintro ⟨hxU | ⟨_,hx1⟩,hx1'⟩
          · exact hxU
          · exact absurd hx1' hx1
        · intro hxU;exact ⟨Or.inl hxU,hU hxU⟩
      · rw [hcutUY];dsimp only [val];omega
private lemma edgeCut_delEdge_card (G₁ : Hypergraph) {e U : Finset ℕ} (he : e∈G₁.edges) :
    (edgeCut G₁ U).card =
      (edgeCut (delEdge G₁ e) U).card+(if Splits G₁.verts U e then 1 else 0):=by
  by_cases hs : Splits G₁.verts U e
  · have hmem : e∈edgeCut G₁ U:=mem_filter.mpr ⟨he,hs⟩
    have heq : edgeCut (delEdge G₁ e) U=(edgeCut G₁ U).erase e:=by
      ext f
      simp only [edgeCut,mem_filter,mem_erase];tauto
    rw [heq,if_pos hs,card_erase_add_one hmem]
  · have hnot : e∉edgeCut G₁ U:=fun h=>hs (mem_filter.mp h).2
    have heq : edgeCut (delEdge G₁ e) U=edgeCut G₁ U:=by
      ext f
      simp only [edgeCut,mem_filter,mem_erase];constructor
      · rintro ⟨⟨_,hf⟩,hsp⟩;exact ⟨hf,hsp⟩
      · rintro ⟨hf,hsp⟩
        exact ⟨⟨fun hfe=>hnot (mem_filter.mpr ⟨he,hfe▸hsp⟩),hf⟩,hsp⟩
    rw [heq,if_neg hs,add_zero]
private lemma not_splits_iff {V U S : Finset ℕ} (hSV : S⊆V) :
    ¬ Splits V U S↔S⊆U∨S⊆V \ U:=by
  constructor
  · intro h
    by_cases h1 : S⊆U
    · exact Or.inl h1
    · right
      intro x hx;refine mem_sdiff.mpr ⟨hSV hx,fun hxU=>h ⟨⟨x,mem_inter.mpr ⟨hx,hxU⟩⟩,?_⟩⟩;rw [Finset.not_subset] at h1;rcases h1 with ⟨y,hy,hyU⟩;exact ⟨y,mem_inter.mpr ⟨hy,mem_sdiff.mpr ⟨hSV hy,hyU⟩⟩⟩
  · rintro (h1 | h2) ⟨⟨x,hx⟩,⟨y,hy⟩⟩
    · rw [mem_inter,mem_sdiff] at hy
      exact hy.2.2 (h1 hy.1)
    · rw [mem_inter] at hx
      exact (mem_sdiff.mp (h2 hx.1)).2 hx.2
private lemma toftSplit_edgeCut_sub_G2 {k : ℕ} {G₁ G₂ G : Hypergraph} {e : Finset ℕ} {v : ℕ}
    {A S : Fin k->Finset ℕ} (hS : IsToftSplitK k G₁ G₂ G e v A S)
    {W : Finset ℕ} (hW : W⊆G₂.verts.erase v) :
    (edgeCut G W).card=(edgeCut G₂ W).card:=by
  have hWv : v∉W:=fun h=>(mem_erase.mp (hW h)).1 rfl;have hWG2 : W⊆G₂.verts:=hW.trans (erase_subset _ _)
  have hG2_sub : G₂.verts.erase v⊆G.verts:=by
    rw [hS.2.2.2.2.2.2.2.2.2.1];exact subset_union_right
  have hG_part : edgeCut G W =
      (G₂.edges.filter (fun f=>v∉f∧(f∩W).Nonempty∧(f∩(G₂.verts \ W)).Nonempty)) ∪
      (Finset.univ.filter (fun i : Fin k=>(A i∩W).Nonempty)).image (fun i=>S i∪A i):=by
    ext f
    simp only [edgeCut,mem_union,mem_filter,mem_image];constructor
    · rintro ⟨hfG,⟨x,hx⟩,⟨y,hy⟩⟩
      rw [hS.2.2.2.2.2.2.2.2.2.2] at hfG;rcases mem_union.mp hfG with h12 | h3
      · rcases mem_union.mp h12 with h1 | h2
        · rw [mem_inter] at hx
          exact absurd (G₁.edge_sub f (mem_of_mem_erase h1) hx.1)
            (disjoint_right.mp hS.2.1 (hWG2 hx.2))
        · left
          rcases mem_filter.mp h2 with ⟨hf2,hvf⟩;rw [mem_inter,mem_sdiff] at hy
          exact ⟨hf2,hvf,⟨x,hx⟩,⟨y,mem_inter.mpr ⟨hy.1,mem_sdiff.mpr
            ⟨G₂.edge_sub f hf2 hy.1,hy.2.2⟩⟩⟩⟩
      · rcases mem_image.mp h3 with ⟨i,-,rfl⟩
        right
        refine ⟨i,⟨mem_univ i,?_⟩,rfl⟩
        rw [mem_inter] at hx;rcases mem_union.mp hx.1 with hxS | hxA
        · exact absurd (toftSplit_S_sub hS i hxS) (disjoint_right.mp hS.2.1 (hWG2 hx.2))
        · exact ⟨x,mem_inter.mpr ⟨hxA,hx.2⟩⟩
    · rintro (⟨hf2,hvf,⟨x,hx⟩,⟨y,hy⟩⟩ | ⟨i,⟨-,⟨a,ha⟩⟩,rfl⟩)
      · refine ⟨by rw [hS.2.2.2.2.2.2.2.2.2.2];exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hf2,hvf⟩)),⟨x,hx⟩,?_⟩
        rw [mem_inter,mem_sdiff] at hy;have hyv : y≠v:=fun h=>hvf (h▸hy.1)
        exact ⟨y,mem_inter.mpr ⟨hy.1,mem_sdiff.mpr
          ⟨hG2_sub (mem_erase.mpr ⟨hyv,hy.2.1⟩),hy.2.2⟩⟩⟩
      · rw [mem_inter] at ha
        rcases (hS.2.2.2.2.2.2.2.1 i).1 with ⟨s,hs⟩
        have hsG : s∈G.verts:=by
          rw [hS.2.2.2.2.2.2.2.2.2.1];exact mem_union_left _ (toftSplit_S_sub hS i hs)
        have hsW : s∉W:=fun h=>disjoint_left.mp hS.2.1 (toftSplit_S_sub hS i hs) (hWG2 h);exact ⟨by rw [hS.2.2.2.2.2.2.2.2.2.2];exact mem_union_right _ (mem_image.mpr ⟨i,mem_univ i,rfl⟩),⟨a,mem_inter.mpr ⟨mem_union_right _ ha.1,ha.2⟩⟩,⟨s,mem_inter.mpr ⟨mem_union_left _ hs,mem_sdiff.mpr ⟨hsG,hsW⟩⟩⟩⟩
  have hG2_part : edgeCut G₂ W =
      (G₂.edges.filter (fun f=>v∉f∧(f∩W).Nonempty∧(f∩(G₂.verts \ W)).Nonempty)) ∪
      (Finset.univ.filter (fun i : Fin k=>(A i∩W).Nonempty)).image (fun i=>insert v (A i)):=by
    ext f
    simp only [edgeCut,mem_union,mem_filter,mem_image];constructor
    · rintro ⟨hf2,⟨x,hx⟩,⟨y,hy⟩⟩
      by_cases hvf : v∈f
      · right
        have hmem : f∈G₂.edges.filter (fun g=>v∈g):=mem_filter.mpr ⟨hf2,hvf⟩;rw [hS.2.2.2.2.2.2.1] at hmem;rcases mem_image.mp hmem with ⟨i,-,rfl⟩;refine ⟨i,⟨mem_univ i,?_⟩,rfl⟩;rw [mem_inter] at hx;have hxv : x≠v:=fun h=>hWv (h▸hx.2);exact ⟨x,mem_inter.mpr ⟨(mem_insert.mp hx.1).resolve_left hxv,hx.2⟩⟩
      · left;exact ⟨hf2,hvf,⟨x,hx⟩,⟨y,hy⟩⟩
    · rintro (⟨hf2,_,hx,hy⟩ | ⟨i,⟨-,⟨a,ha⟩⟩,rfl⟩)
      · exact ⟨hf2,hx,hy⟩
      · rw [mem_inter] at ha
        have hi_edge : insert v (A i)∈G₂.edges:=(mem_filter.mp (hS.2.2.2.2.2.2.1.symm▸mem_image.mpr ⟨i,mem_univ i,rfl⟩)).1;exact ⟨hi_edge,⟨a,mem_inter.mpr ⟨mem_insert_of_mem ha.1,ha.2⟩⟩,⟨v,mem_inter.mpr ⟨mem_insert_self v _,mem_sdiff.mpr ⟨hS.2.2.2.1,hWv⟩⟩⟩⟩
  have hd1 : Disjoint (G₂.edges.filter (fun f=>v∉f∧(f∩W).Nonempty∧(f∩(G₂.verts \ W)).Nonempty))
      ((Finset.univ.filter (fun i : Fin k=>(A i∩W).Nonempty)).image (fun i=>S i∪A i)):=by
    have hd:=(toftSplit_edge_parts_disjoint hS).2.2
    exact hd.mono (fun f hf=>mem_filter.mpr ⟨(mem_filter.mp hf).1,(mem_filter.mp hf).2.1⟩)
      (image_subset_image (filter_subset _ _))
  have hd2 : Disjoint (G₂.edges.filter (fun f=>v∉f∧(f∩W).Nonempty∧(f∩(G₂.verts \ W)).Nonempty))
      ((Finset.univ.filter (fun i : Fin k=>(A i∩W).Nonempty)).image (fun i=>insert v (A i))):=by
    rw [disjoint_left];intro f hf1 hf2;rcases mem_image.mp hf2 with ⟨i,-,rfl⟩;exact (mem_filter.mp hf1).2.1 (mem_insert_self v _)
  have hinj2 : Function.Injective (fun i : Fin k=>insert v (A i)):=by
    intro i j hij;apply hS.2.2.2.2.1;have h':=congrArg (fun s=>Finset.erase s v) hij;simpa [erase_insert (hS.2.2.2.2.2.1 i).1,erase_insert (hS.2.2.2.2.2.1 j).1] using h'
  rw [hG_part,hG2_part,card_union_of_disjoint hd1,card_union_of_disjoint hd2,Finset.card_image_of_injective _ (toftSplit_union_inj hS),Finset.card_image_of_injective _ hinj2]
private lemma toftSplit_admissible_iff {G₁ G₂ G : Hypergraph} {e : Finset ℕ} {v : ℕ}
    {A S : Fin 2->Finset ℕ}
    (hG₁ : InC2 G₁) (hG₂ : InC2 G₂) (hS : IsToftSplitK 2 G₁ G₂ G e v A S) :
    InC2 G↔IsAdmissibleSplit G₁ (S 0) (S 1):=by
  have hcritG : IsCritical G 2:=toftSplit_critical hG₁.1 hG₂.1 hS;have hS0_sub : S 0⊆G₁.verts:=toftSplit_S_sub hS 0;have hS1_sub : S 1⊆G₁.verts:=toftSplit_S_sub hS 1
  have he_eq : S 0∪S 1=e:=by
    have h:=hS.2.2.2.2.2.2.2.2.1;simpa [Fin.univ_succ] using h
  constructor
  · intro hG x hx y hy hxy
    have hxG : x∈G.verts:=by rw [hS.2.2.2.2.2.2.2.2.2.1];exact mem_union_left _ hx
    have hyG : y∈G.verts:=by rw [hS.2.2.2.2.2.2.2.2.2.1];exact mem_union_left _ hy
    rcases hG.2 x hxG y hyG hxy with ⟨Z,hZV,hxZ,hyZ,hcutZ⟩;let U : Finset ℕ := Z∩G₁.verts;have hU : U⊆G₁.verts:=inter_subset_right;have hxU : x∈U:=mem_inter.mpr ⟨hxZ,hx⟩;have hyU : y∉U:=fun h=>hyZ (mem_inter.mp h).1;have hU_ne : U.Nonempty:=⟨x,hxU⟩;have hUc_ne : (G₁.verts \ U).Nonempty:=⟨y,mem_sdiff.mpr ⟨hy,hyU⟩⟩;have hcut1_ge : 2<=(edgeCut G₁ U).card:=critical_cut_ge (by omega) hG₁.1 hU hU_ne hUc_ne
    have htr:=(toftSplit_cut_transfer hG₁.1 hG₂.1 hS hU).1 Z hZV rfl;set p:=(Finset.univ.filter (fun i : Fin 2=>S i⊆U)).card;set q:=(Finset.univ.filter (fun i : Fin 2=>S i⊆G₁.verts \ U)).card;have hdel:=edgeCut_delEdge_card G₁ (U:=U) hS.2.2.1;refine ⟨U,hU,hxU,hyU,?_,?_⟩
    · by_cases hsp : Splits G₁.verts U e
      · rw [if_pos hsp] at hdel
        have hp_lt : p < 2:=by
          by_contra hge
          have hcard2 : (Finset.univ.filter (fun i : Fin 2=>S i⊆U)).card =
              (Finset.univ : Finset (Fin 2)).card:=by
            have:=Finset.card_filter_le (Finset.univ : Finset (Fin 2)) (fun i=>S i⊆U);simp at this ⊢;omega
          have hall:=eq_of_subset_of_card_le (filter_subset _ _) (le_of_eq hcard2.symm);have h0m : (0 : Fin 2)∈Finset.univ.filter (fun i : Fin 2=>S i⊆U):=hall.symm▸mem_univ 0;have h1m : (1 : Fin 2)∈Finset.univ.filter (fun i : Fin 2=>S i⊆U):=hall.symm▸mem_univ 1;have h0 : S 0⊆U:=(mem_filter.mp h0m).2;have h1 : S 1⊆U:=(mem_filter.mp h1m).2;have heU : e⊆U:=he_eq▸union_subset h0 h1;exact (not_splits_iff (G₁.edge_sub e hS.2.2.1)).mpr (Or.inl heU) hsp
        have hq_lt : q < 2:=by
          by_contra hge
          have hcard2 : (Finset.univ.filter (fun i : Fin 2=>S i⊆G₁.verts \ U)).card =
              (Finset.univ : Finset (Fin 2)).card:=by
            have:=Finset.card_filter_le (Finset.univ : Finset (Fin 2)) (fun i=>S i⊆G₁.verts \ U);simp at this ⊢;omega
          have hall:=eq_of_subset_of_card_le (filter_subset _ _) (le_of_eq hcard2.symm);have h0m : (0 : Fin 2)∈Finset.univ.filter (fun i : Fin 2=>S i⊆G₁.verts \ U):=hall.symm▸mem_univ 0;have h1m : (1 : Fin 2)∈Finset.univ.filter (fun i : Fin 2=>S i⊆G₁.verts \ U):=hall.symm▸mem_univ 1;have h0 : S 0⊆G₁.verts \ U:=(mem_filter.mp h0m).2;have h1 : S 1⊆G₁.verts \ U:=(mem_filter.mp h1m).2;have heUc : e⊆G₁.verts \ U:=he_eq▸union_subset h0 h1;exact (not_splits_iff (G₁.edge_sub e hS.2.2.1)).mpr (Or.inr heUc) hsp
        omega
      · rw [if_neg hsp,add_zero] at hdel
        have hp_le : p<=2:=by
          have:=Finset.card_filter_le (Finset.univ : Finset (Fin 2)) (fun i=>S i⊆U);simpa using this
        have hq_le : q<=2:=by
          have:=Finset.card_filter_le (Finset.univ : Finset (Fin 2)) (fun i=>S i⊆G₁.verts \ U);simpa using this
        omega
    · rintro ⟨hsp0,hsp1⟩
      have hsp_e : Splits G₁.verts U e:=⟨hsp0.1.mono (inter_subset_inter (hS.2.2.2.2.2.2.2.1 0).2 Subset.rfl),hsp0.2.mono (inter_subset_inter (hS.2.2.2.2.2.2.2.1 0).2 Subset.rfl)⟩;rw [if_pos hsp_e] at hdel
      have hp0 : p=0:=by
        rw [card_eq_zero,Finset.filter_eq_empty_iff];intro i _ hi;fin_cases i
        · exact (not_splits_iff hS0_sub).mpr (Or.inl hi) hsp0
        · exact (not_splits_iff hS1_sub).mpr (Or.inl hi) hsp1
      have hq0 : q=0:=by
        rw [card_eq_zero,Finset.filter_eq_empty_iff];intro i _ hi;fin_cases i
        · exact (not_splits_iff hS0_sub).mpr (Or.inr hi) hsp0
        · exact (not_splits_iff hS1_sub).mpr (Or.inr hi) hsp1
      omega
  · intro hadm
    refine ⟨hcritG,fun x hx y hy hxy => ?_⟩
    rw [hS.2.2.2.2.2.2.2.2.2.1] at hx hy;have hG1_sub : G₁.verts⊆G.verts:=by rw [hS.2.2.2.2.2.2.2.2.2.1];exact subset_union_left
    rcases mem_union.mp hx with hx1 | hx2 <;> rcases mem_union.mp hy with hy1 | hy2
    ·
      rcases hadm x hx1 y hy1 hxy with ⟨U,hU,hxU,hyU,hcutU,hnotboth⟩;rcases (toftSplit_cut_transfer hG₁.1 hG₂.1 hS hU).2 with ⟨Z,hZV,hZG1,hcutZ⟩;refine ⟨Z,hZV,(mem_inter.mp (hZG1.symm▸hxU)).1,fun hyZ=>hyU (hZG1▸mem_inter.mpr ⟨hyZ,hy1⟩),?_⟩;rw [hcutZ];have hdel:=edgeCut_delEdge_card G₁ (U:=U) hS.2.2.1;set p:=(Finset.univ.filter (fun i : Fin 2=>S i⊆U)).card;set q:=(Finset.univ.filter (fun i : Fin 2=>S i⊆G₁.verts \ U)).card;by_cases hsp : Splits G₁.verts U e
      · rw [if_pos hsp] at hdel
        have hpq_ge : 1<=max p q:=by
          have hor : ¬ Splits G₁.verts U (S 0)∨¬ Splits G₁.verts U (S 1):=by tauto
          rcases hor with h0 | h1
          · rcases (not_splits_iff hS0_sub).mp h0 with hsub | hsub
            · have hp1 : 1<=p:=card_pos.mpr ⟨0,mem_filter.mpr ⟨mem_univ _,hsub⟩⟩
              omega
            · have hq1 : 1<=q:=card_pos.mpr ⟨0,mem_filter.mpr ⟨mem_univ _,hsub⟩⟩
              omega
          · rcases (not_splits_iff hS1_sub).mp h1 with hsub | hsub
            · have hp1 : 1<=p:=card_pos.mpr ⟨1,mem_filter.mpr ⟨mem_univ _,hsub⟩⟩
              omega
            · have hq1 : 1<=q:=card_pos.mpr ⟨1,mem_filter.mpr ⟨mem_univ _,hsub⟩⟩
              omega
        omega
      · rw [if_neg hsp,add_zero] at hdel
        rcases (not_splits_iff (G₁.edge_sub e hS.2.2.1)).mp hsp with heU | heUc
        · have hp2 : p=2:=by
            have : Finset.univ.filter (fun i : Fin 2=>S i⊆U)=Finset.univ:=by
              ext i;simp [(hS.2.2.2.2.2.2.2.1 i).2.trans heU]
            simp [p,this]
          omega
        · have hq2 : q=2:=by
            have : Finset.univ.filter (fun i : Fin 2=>S i⊆G₁.verts \ U)=Finset.univ:=by
              ext i;simp [(hS.2.2.2.2.2.2.2.1 i).2.trans heUc]
            simp [q,this]
          omega
    ·
      exact ⟨G₁.verts,hG1_sub,hx1,fun hy1=>disjoint_left.mp hS.2.1 hy1 (mem_of_mem_erase hy2),le_of_eq (toftSplit_edgeCut_G1_card hS)⟩
    ·
      refine ⟨G.verts \ G₁.verts,sdiff_subset,mem_sdiff.mpr ⟨by rw [hS.2.2.2.2.2.2.2.2.2.1];exact mem_union_right _ hx2,fun hx1=>disjoint_left.mp hS.2.1 hx1 (mem_of_mem_erase hx2)⟩,fun hy'=>(mem_sdiff.mp hy').2 hy1,?_⟩
      rw [edgeCut_symm G hG1_sub,toftSplit_edgeCut_G1_card hS]
    ·
      rcases hG₂.2 x (mem_of_mem_erase hx2) y (mem_of_mem_erase hy2) hxy with
        ⟨W,hW2,hxW,hyW,hcutW⟩
      have hG2_sub : G₂.verts.erase v⊆G.verts:=by
        rw [hS.2.2.2.2.2.2.2.2.2.1];exact subset_union_right
      by_cases hvW : v∈W
      · let W' : Finset ℕ := G₂.verts \ W
        have hW'sub : W'⊆G₂.verts.erase v:=by
          intro a ha;rcases mem_sdiff.mp ha with ⟨ha2,haW⟩;exact mem_erase.mpr ⟨fun hav=>haW (hav▸hvW),ha2⟩
        refine ⟨G.verts \ W',sdiff_subset,mem_sdiff.mpr ⟨hG2_sub hx2,fun hx'=>(mem_sdiff.mp hx').2 hxW⟩,fun hy'=>(mem_sdiff.mp hy').2 (mem_sdiff.mpr ⟨mem_of_mem_erase hy2,hyW⟩),?_⟩
        rw [edgeCut_symm G (hW'sub.trans hG2_sub),toftSplit_edgeCut_sub_G2 hS hW'sub,edgeCut_symm G₂ hW2];exact hcutW
      · have hWsub : W⊆G₂.verts.erase v:=by
          intro a ha;exact mem_erase.mpr ⟨fun hav=>hvW (hav▸ha),hW2 ha⟩
        refine ⟨W,hWsub.trans hG2_sub,hxW,hyW,?_⟩
        rw [toftSplit_edgeCut_sub_G2 hS hWsub];exact hcutW
private lemma iso_refl (G : Hypergraph) : HypergraphIso G G:=⟨id,Set.injOn_id _,by simp,by simp⟩
private lemma iso_trans {G H K : Hypergraph} (h1 : HypergraphIso G H) (h2 : HypergraphIso H K) :
    HypergraphIso G K:=by
  rcases h1 with ⟨f,hfinj,hfV,hfE⟩;rcases h2 with ⟨g,hginj,hgV,hgE⟩;refine ⟨g ∘ f,?_,?_,?_⟩
  · intro x hx y hy hxy
    have hfx : f x∈H.verts:=hfV▸mem_image_of_mem f hx;have hfy : f y∈H.verts:=hfV▸mem_image_of_mem f hy;exact hfinj hx hy (hginj hfx hfy hxy)
  · rw [← hgV,← hfV,image_image]
  · rw [← hgE,← hfE,image_image]
    congr 1;funext e;exact (image_image).symm
private lemma iso_symm {G H : Hypergraph} (h : HypergraphIso G H) : HypergraphIso H G:=by
  classical
  rcases h with ⟨f,hfinj,hfV,hfE⟩
  let g : ℕ → ℕ := fun y =>
    if hy : y∈H.verts then
      Classical.choose (mem_image.mp (hfV.symm▸hy))
    else 0
  have hgf : ∀ x∈G.verts,g (f x)=x:=by
    intro x hx;have hfx : f x∈H.verts:=hfV▸mem_image_of_mem f hx;simp only [g,hfx,↓reduceDIte];have hspec:=Classical.choose_spec (mem_image.mp (hfV.symm▸hfx));exact hfinj hspec.1 hx hspec.2
  have hfg : ∀ y∈H.verts,f (g y)=y:=by
    intro y hy;simp only [g,hy,↓reduceDIte];exact (Classical.choose_spec (mem_image.mp (hfV.symm▸hy))).2
  have hgV_mem : ∀ y∈H.verts,g y∈G.verts:=by
    intro y hy;simp only [g,hy,↓reduceDIte];exact (Classical.choose_spec (mem_image.mp (hfV.symm▸hy))).1
  refine ⟨g,?_,?_,?_⟩
  · intro y₁ hy₁ y₂ hy₂ heq
    rw [← hfg y₁ hy₁,← hfg y₂ hy₂,heq]
  · ext x
    simp only [mem_image];constructor
    · rintro ⟨y,hy,rfl⟩;exact hgV_mem y hy
    · intro hx;exact ⟨f x,hfV▸mem_image_of_mem f hx,hgf x hx⟩
  · ext e
    simp only [mem_image];constructor
    · rintro ⟨e',he',rfl⟩
      rw [← hfE] at he';rcases mem_image.mp he' with ⟨e₀,he₀,rfl⟩
      have heq : (e₀.image f).image g=e₀:=by
        rw [image_image];ext a;simp only [mem_image,Function.comp_apply];constructor
        · rintro ⟨b,hb,rfl⟩;rwa [hgf b (G.edge_sub e₀ he₀ hb)]
        · intro ha;exact ⟨a,ha,hgf a (G.edge_sub e₀ he₀ ha)⟩
      rwa [heq]
    · intro he
      refine ⟨e.image f,hfE▸mem_image_of_mem _ he,?_⟩
      rw [image_image];ext a;simp only [mem_image,Function.comp_apply];constructor
      · rintro ⟨b,hb,rfl⟩;rwa [hgf b (G.edge_sub e he hb)]
      · intro ha;exact ⟨a,ha,hgf a (G.edge_sub e he ha)⟩
private lemma iso_card_eq {G H : Hypergraph} (h : HypergraphIso G H) :
    G.verts.card=H.verts.card∧G.edges.card=H.edges.card:=by
  rcases h with ⟨f,hfinj,hfV,hfE⟩;constructor
  · rw [← hfV,card_image_of_injOn hfinj]
  · rw [← hfE,card_image_of_injOn]
    intro e₁ he₁ e₂ he₂ heq;dsimp only at heq;ext x;constructor
    · intro hx
      have hfx : f x∈e₂.image f:=heq▸mem_image_of_mem f hx;rcases mem_image.mp hfx with ⟨y,hy,hfy⟩;have hxy : x=y:=hfinj (G.edge_sub e₁ he₁ hx) (G.edge_sub e₂ he₂ hy) hfy.symm;exact hxy▸hy
    · intro hx
      have hfx : f x∈e₁.image f:=heq.symm▸mem_image_of_mem f hx;rcases mem_image.mp hfx with ⟨y,hy,hfy⟩;have hxy : x=y:=hfinj (G.edge_sub e₂ he₂ hx) (G.edge_sub e₁ he₁ hy) hfy.symm;exact hxy▸hy
private lemma iso_colorable_iff {G H : Hypergraph} (h : HypergraphIso G H) (k : ℕ) :
    IsColorable G k↔IsColorable H k:=by
  have hfwd : ∀ {A B : Hypergraph},HypergraphIso A B->IsColorable B k->IsColorable A k:=by
    intro A B ⟨f,_,_,hfE⟩ ⟨c,hc⟩;refine ⟨c ∘ f,fun e he => ?_⟩;rcases hc (e.image f) (hfE▸mem_image_of_mem _ he) with ⟨fx,hfx,fy,hfy,hne⟩;rcases mem_image.mp hfx with ⟨x,hx,rfl⟩;rcases mem_image.mp hfy with ⟨y,hy,rfl⟩;exact ⟨x,hx,y,hy,hne⟩
  exact ⟨hfwd (iso_symm h),hfwd h⟩
private lemma iso_preserves_critical {G H : Hypergraph} (h : HypergraphIso G H) {k : ℕ}
    (hG : IsCritical G k) : IsCritical H k:=by
  rcases iso_symm h with ⟨g,hginj,hgV,hgE⟩;refine ⟨fun hcol=>hG.1 ((iso_colorable_iff h k).mpr hcol),fun H' hH' => ?_⟩
  let G' : Hypergraph :=
    { verts:=H'.verts.image g
      edges:=H'.edges.image (fun e=>e.image g)
      edge_sub:=fun e he=>by
        rcases mem_image.mp he with ⟨e',he',rfl⟩;exact image_subset_image (H'.edge_sub e' he')
      edge_card:=fun e he=>by
        rcases mem_image.mp he with ⟨e',he',rfl⟩;rw [card_image_of_injOn (hginj.mono (fun x hx=>hH'.1.1 (H'.edge_sub e' he' hx)))];exact H'.edge_card e' he' }
  have hG'iso : HypergraphIso H' G':=⟨g,hginj.mono (fun x hx=>hH'.1.1 hx),rfl,rfl⟩;have hG'sub : IsSubhypergraph G' G:=⟨hgV▸image_subset_image hH'.1.1,hgE▸image_subset_image hH'.1.2⟩
  have hG'prop : IsProperSubhypergraph G' G:=by
    refine ⟨hG'sub,?_⟩
    rcases hH'.2 with hV | hE
    · left
      intro heq;apply hV;apply Finset.Subset.antisymm hH'.1.1;intro y hy;have hgy : g y∈H'.verts.image g:=by change g y∈G'.verts;rw [heq,← hgV];exact mem_image_of_mem g hy
      rcases mem_image.mp hgy with ⟨y',hy',hgy'⟩;have : y'=y:=hginj (hH'.1.1 hy') hy hgy';exact this▸hy'
    · right
      intro heq;apply hE;apply Finset.Subset.antisymm hH'.1.2;intro e he
      have hge : e.image g∈H'.edges.image (fun f=>f.image g):=by
        change e.image g∈G'.edges;rw [heq,← hgE];exact mem_image_of_mem _ he
      rcases mem_image.mp hge with ⟨e',he',hge'⟩
      have heeq : e'=e:=by
        ext y
        constructor
        · intro hy
          have hgy : g y∈e.image g:=hge'▸mem_image_of_mem g hy;rcases mem_image.mp hgy with ⟨z,hz,hgz⟩;have : z=y:=hginj (H.edge_sub e he hz) (hH'.1.1 (H'.edge_sub e' he' hy)) hgz;exact this▸hz
        · intro hy
          have hgy : g y∈e'.image g:=hge'.symm▸mem_image_of_mem g hy;rcases mem_image.mp hgy with ⟨z,hz,hgz⟩;have : z=y:=hginj (hH'.1.1 (H'.edge_sub e' he' hz)) (H.edge_sub e he hy) hgz;exact this▸hz
      exact heeq▸he'
  exact (iso_colorable_iff hG'iso k).mpr (hG.2 G' hG'prop)
private lemma iso_preserves_maxLocalEdgeConnLe {G H : Hypergraph} (h : HypergraphIso G H) {k : ℕ}
    (hG : MaxLocalEdgeConnLe G k) : MaxLocalEdgeConnLe H k:=by
  rcases h with ⟨f,hfinj,hfV,hfE⟩;intro x hx y hy hxy;rw [← hfV] at hx hy;rcases mem_image.mp hx with ⟨a,ha,rfl⟩;rcases mem_image.mp hy with ⟨b,hb,rfl⟩;have hab : a≠b:=fun heq=>hxy (congrArg f heq);rcases hG a ha b hb hab with ⟨U,hUV,haU,hbU,hcutU⟩;refine ⟨U.image f,hfV▸image_subset_image hUV,mem_image_of_mem f haU,?_,?_⟩
  · intro hfb
    rcases mem_image.mp hfb with ⟨u,huU,hfu⟩;exact hbU (hfinj (hUV huU) hb hfu▸huU)
  · have hcut_eq : edgeCut H (U.image f)=(edgeCut G U).image (fun e=>e.image f):=by
      ext e'
      simp only [edgeCut,mem_filter,mem_image];constructor
      · rintro ⟨he',⟨fx,hfx⟩,⟨fy,hfy⟩⟩
        rw [← hfE] at he';rcases mem_image.mp he' with ⟨e,he,rfl⟩;refine ⟨e,⟨he,?_,?_⟩,rfl⟩
        · rw [mem_inter] at hfx
          rcases mem_image.mp hfx.1 with ⟨u,hu,rfl⟩;rcases mem_image.mp hfx.2 with ⟨u',hu',hfu⟩;have : u=u':=hfinj (G.edge_sub e he hu) (hUV hu') hfu.symm;exact ⟨u,mem_inter.mpr ⟨hu,this▸hu'⟩⟩
        · rw [mem_inter,mem_sdiff] at hfy
          rcases mem_image.mp hfy.1 with ⟨v,hv,rfl⟩
          refine ⟨v,mem_inter.mpr ⟨hv,mem_sdiff.mpr ⟨G.edge_sub e he hv,fun hvU =>
            hfy.2.2 (mem_image_of_mem f hvU)⟩⟩⟩
      · rintro ⟨e,⟨he,⟨u,hu⟩,⟨v,hv⟩⟩,rfl⟩
        rw [mem_inter] at hu;rw [mem_inter,mem_sdiff] at hv
        refine ⟨hfE▸mem_image_of_mem _ he,⟨f u,mem_inter.mpr ⟨mem_image_of_mem f hu.1,mem_image_of_mem f hu.2⟩⟩,⟨f v,mem_inter.mpr ⟨mem_image_of_mem f hv.1,mem_sdiff.mpr
            ⟨hfV▸mem_image_of_mem f hv.2.1,fun hfv=>by
              rcases mem_image.mp hfv with ⟨w,hwU,hfw⟩;exact hv.2.2 (hfinj (hUV hwU) hv.2.1 hfw▸hwU)⟩⟩⟩⟩
    rw [hcut_eq];exact le_trans card_image_le hcutU
private lemma iso_preserves_inC2 {G H : Hypergraph} (h : HypergraphIso G H) (hG : InC2 G) : InC2 H:=⟨iso_preserves_critical h hG.1,iso_preserves_maxLocalEdgeConnLe h hG.2⟩
private lemma oddCycle_inC2_and_card {G : Hypergraph} (hC : IsOddCycle G) :
    InC2 G∧G.edges.card=G.verts.card:=by
  rcases hC with ⟨r,f,hr,hfinj,hV,hE⟩;let m:=2*r+1;have hm3 : 3<=m:=by omega
  let next : Fin m->Fin m:=fun i=>⟨(i.1+1) % m,Nat.mod_lt _ (by omega)⟩
  let edgeAt : Fin m->Finset ℕ := fun i=>{f i,f (next i)}
  have hE' : G.edges=Finset.univ.image edgeAt:=hE
  have hedge_inj : Function.Injective edgeAt:=by
    intro i j hij;have hmem : f i∈edgeAt j:=hij▸mem_insert_self _ _;simp only [edgeAt,mem_insert,mem_singleton] at hmem;rcases hmem with h1 | h2
    · exact hfinj h1
    · have hmem2 : f (next i)∈edgeAt j:=hij▸mem_insert_of_mem (mem_singleton_self _)
      simp only [edgeAt,mem_insert,mem_singleton] at hmem2;rcases hmem2 with h3 | h4
      · have hi : i=next j:=hfinj h2
        have hj : next i=j:=hfinj h3;have hstep1 : i.1=(j.1+1) % m:=congrArg Fin.val hi;have hstep2 : (i.1+1) % m=j.1:=congrArg Fin.val hj
        have h2mod : (j.1+2) % m=j.1:=by
          calc (j.1+2) % m=((j.1+1) % m+1) % m:=by rw [Nat.mod_add_mod]
            _=(i.1+1) % m:=by rw [← hstep1]
            _=j.1:=hstep2
        have hjlt:=j.2;have hlt2 : j.1+2 < m∨j.1+2>=m:=lt_or_ge _ _;rcases hlt2 with hlt | hge
        · rw [Nat.mod_eq_of_lt hlt] at h2mod;omega
        · have hsub : (j.1+2) % m=j.1+2 - m:=by
            rw [Nat.mod_eq_sub_mod hge,Nat.mod_eq_of_lt (by omega)]
          rw [hsub] at h2mod;omega
      · have hni : next i=next j:=hfinj h4
        have hmod : (i.1+1) % m=(j.1+1) % m:=congrArg Fin.val hni;have hilt:=i.2;have hjlt:=j.2;apply Fin.ext;by_cases hi1 : i.1+1 < m <;> by_cases hj1 : j.1+1 < m
        · rw [Nat.mod_eq_of_lt hi1,Nat.mod_eq_of_lt hj1] at hmod;omega
        · rw [Nat.mod_eq_of_lt hi1,show j.1+1=m by omega,Nat.mod_self] at hmod;omega
        · rw [show i.1+1=m by omega,Nat.mod_self,Nat.mod_eq_of_lt hj1] at hmod;omega
        · omega
  have hcard : G.edges.card=G.verts.card:=by
    rw [hE',hV,Finset.card_image_of_injective _ hedge_inj,Finset.card_image_of_injective _ hfinj]
  have hnotcol : ¬ IsColorable G 2:=by
    rintro ⟨c,hc⟩
    have hstep : ∀ i : Fin m,c (f (next i))≠c (f i):=by
      intro i;have he : edgeAt i∈G.edges:=hE'▸mem_image_of_mem edgeAt (mem_univ i);rcases hc (edgeAt i) he with ⟨x,hx,y,hy,hxy⟩;simp only [edgeAt,mem_insert,mem_singleton] at hx hy;rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact (hxy rfl).elim
      · exact hxy.symm
      · exact hxy
      · exact (hxy rfl).elim
    have hpar : ∀ t : ℕ,(t % 2=0->c (f ⟨t % m,Nat.mod_lt _ (by omega)⟩)=c (f ⟨0,by omega⟩))∧(t % 2=1->c (f ⟨t % m,Nat.mod_lt _ (by omega)⟩)≠c (f ⟨0,by omega⟩)):=by
      intro t;induction t with
      | zero=>simp
      | succ t ih =>
        have hnxt : next ⟨t % m,Nat.mod_lt _ (by omega)⟩=⟨(t+1) % m,Nat.mod_lt _ (by omega)⟩:=by
          apply Fin.ext;simp [next,Nat.mod_add_mod]
        have hne:=hstep ⟨t % m,Nat.mod_lt _ (by omega)⟩
        rw [hnxt] at hne;constructor
        · intro hev
          have hodd : t % 2=1:=by omega
          have hprev:=ih.2 hodd;have hval : ∀ a b d : Fin 2,a≠b->b≠d->a=d:=by decide
          exact hval _ _ _ hne hprev
        · intro hodd
          have hev : t % 2=0:=by omega
          rw [ih.1 hev] at hne;exact hne
    have hm_odd : m % 2=1:=by omega
    have hcontra:=(hpar m).2 hm_odd;simp only [Nat.mod_self] at hcontra;exact hcontra rfl
  have hcrit : IsCritical G 2:=by
    refine ⟨hnotcol,fun H hH => ?_⟩
    have hE_ne : H.edges≠G.edges:=by
      intro hEeq;rcases hH.2 with hVne | hEne
      · apply hVne
        apply Finset.Subset.antisymm hH.1.1
        intro x hx;rw [hV] at hx;rcases mem_image.mp hx with ⟨i,-,rfl⟩
        exact H.edge_sub (edgeAt i) (hEeq.symm▸(hE'▸mem_image_of_mem edgeAt (mem_univ i)))
          (mem_insert_self _ _)
      · exact hEne hEeq
    obtain ⟨e₀,he₀G,he₀H⟩:=exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hH.1.2,hE_ne⟩);rw [hE'] at he₀G;rcases mem_image.mp he₀G with ⟨i₀,-,rfl⟩
    classical
    let posOf : Fin m → ℕ := fun i=>(i.1+m - (i₀.1+1) % m) % m
    let c : ℕ → Fin 2:=fun x =>
      if hx : ∃ i : Fin m,f i=x then ⟨posOf (Classical.choose hx) % 2,Nat.mod_lt _ (by omega)⟩
      else 0
    have hcf : ∀ i : Fin m,c (f i)=⟨posOf i % 2,Nat.mod_lt _ (by omega)⟩:=by
      intro i;have hex : ∃ j : Fin m,f j=f i:=⟨i,rfl⟩;simp only [c,hex,↓reduceDIte];have hch : Classical.choose hex=i:=hfinj (Classical.choose_spec hex);rw [hch]
    refine ⟨c,fun e he => ?_⟩
    have heG : e∈G.edges:=hH.1.2 he;rw [hE'] at heG;rcases mem_image.mp heG with ⟨i,-,rfl⟩;have hii₀ : i≠i₀:=fun h=>he₀H (h▸he);refine ⟨f i,mem_insert_self _ _,f (next i),mem_insert_of_mem (mem_singleton_self _),?_⟩;rw [hcf i,hcf (next i)];intro heq;have hmod2 : posOf i % 2=posOf (next i) % 2:=congrArg Fin.val heq
    have hpos_step : posOf (next i)=posOf i+1:=by
      have hilt:=i.2;have hi0lt:=i₀.2;have hne_val : i.1≠i₀.1:=fun h=>hii₀ (Fin.ext h)
      have hnotlast : posOf i+1 < m:=by
        dsimp only [posOf];by_contra hge
        have hlast : (i.1+m - (i₀.1+1) % m) % m=m - 1:=by
          have:=Nat.mod_lt (i.1+m - (i₀.1+1) % m) (by omega : 0 < m);omega
        have hrem1 : ((i.1+m - (i₀.1+1) % m)+1) % m=0:=by
          rw [← Nat.mod_add_mod,hlast,show m - 1+1=m by omega,Nat.mod_self]
        have hle_sub : (i₀.1+1) % m<=i.1+m:=by
          have:=Nat.mod_lt (i₀.1+1) (by omega : 0 < m);omega
        have h1 : (i.1+1+m - (i₀.1+1) % m) % m=0:=by
          have : i.1+m - (i₀.1+1) % m+1=i.1+1+m - (i₀.1+1) % m:=by omega
          rwa [← this]
        have hmod_i : (i.1+1) % m=(i₀.1+1) % m:=by
          have hlt0 : (i₀.1+1) % m < m:=Nat.mod_lt _ (by omega)
          have hlt1 : (i.1+1) % m < m:=Nat.mod_lt _ (by omega)
          have hdiv : m ∣ (i.1+1+m - (i₀.1+1) % m):=Nat.dvd_of_mod_eq_zero h1;rcases hdiv with ⟨q,hq⟩;by_cases hi1 : i.1+1 < m <;> by_cases hi01 : i₀.1+1 < m
          · rw [Nat.mod_eq_of_lt hi01] at hq ⊢
            rw [Nat.mod_eq_of_lt hi1];rcases Nat.lt_or_ge q 2 with hq2 | hq2
            · interval_cases q <;> simp at hq <;> omega
            · have : m*2<=m*q:=Nat.mul_le_mul_left m hq2;omega
          · rw [show i₀.1+1=m by omega,Nat.mod_self] at hq ⊢
            rw [Nat.mod_eq_of_lt hi1];rcases Nat.lt_or_ge q 2 with hq2 | hq2
            · interval_cases q <;> simp at hq
            · have : m*2<=m*q:=Nat.mul_le_mul_left m hq2;omega
          · rw [show i.1+1=m by omega,Nat.mod_self]
            rw [Nat.mod_eq_of_lt hi01] at hq ⊢;rcases Nat.lt_or_ge q 2 with hq2 | hq2
            · interval_cases q <;> simp at hq <;> omega
            · have : m*2<=m*q:=Nat.mul_le_mul_left m hq2;omega
          · rw [show i.1+1=m by omega,show i₀.1+1=m by omega]
        by_cases hi1 : i.1+1 < m <;> by_cases hi01 : i₀.1+1 < m
        · rw [Nat.mod_eq_of_lt hi1,Nat.mod_eq_of_lt hi01] at hmod_i;omega
        · rw [Nat.mod_eq_of_lt hi1,show i₀.1+1=m by omega,Nat.mod_self] at hmod_i;omega
        · rw [show i.1+1=m by omega,Nat.mod_self,Nat.mod_eq_of_lt hi01] at hmod_i;omega
        · omega
      dsimp only [posOf,next];have hlt0 : (i₀.1+1) % m < m:=Nat.mod_lt _ (by omega)
      have hmod_eq : ((i.1+1) % m+m - (i₀.1+1) % m) % m=((i.1+m - (i₀.1+1) % m) % m+1) % m:=by
        rw [Nat.mod_add_mod];by_cases hi1 : i.1+1 < m
        · rw [Nat.mod_eq_of_lt hi1]
          congr 1;omega
        · have : i.1+1=m:=by omega
          rw [this,Nat.mod_self,zero_add];have hsub : i.1+m - (i₀.1+1) % m+1=(m - (i₀.1+1) % m)+m:=by omega
          rw [hsub,Nat.add_mod_right]
      rw [hmod_eq,Nat.mod_eq_of_lt hnotlast]
    rw [hpos_step] at hmod2;omega
  have hlam : MaxLocalEdgeConnLe G 2:=by
    intro x hx y hy hxy;rw [hV] at hx;rcases mem_image.mp hx with ⟨i,-,rfl⟩;refine ⟨{f i},Finset.singleton_subset_iff.mpr (hV▸mem_image_of_mem f (mem_univ i)),mem_singleton_self _,by simp [Ne.symm hxy],?_⟩
    let iPrev : Fin m:=⟨(i.1+m - 1) % m,Nat.mod_lt _ (by omega)⟩
    have hsub : edgeCut G {f i}⊆{edgeAt i,edgeAt iPrev}:=by
      intro e he;rcases mem_filter.mp he with ⟨heG,⟨z,hz⟩,_⟩;rw [mem_inter,mem_singleton] at hz;rw [hE'] at heG;rcases mem_image.mp heG with ⟨j,-,rfl⟩;have hfi : f i∈edgeAt j:=hz.2▸hz.1;simp only [edgeAt,mem_insert,mem_singleton] at hfi ⊢;rcases hfi with h1 | h2
      · left;rw [hfinj h1]
      · right
        have hnj : next j=i:=hfinj h2.symm
        have hj_eq : j=iPrev:=by
          apply Fin.ext
          have hmod : (j.1+1) % m=i.1:=congrArg Fin.val hnj;have hjlt:=j.2;have hilt:=i.2;dsimp only [iPrev];by_cases hj1 : j.1+1 < m
          · rw [Nat.mod_eq_of_lt hj1] at hmod
            have : i.1+m - 1=j.1+m:=by omega
            rw [this,Nat.add_mod_right,Nat.mod_eq_of_lt hjlt]
          · have hjv : j.1=m - 1:=by omega
            rw [show j.1+1=m by omega,Nat.mod_self] at hmod
            rw [← hmod,zero_add,Nat.mod_eq_of_lt (by omega)];exact hjv
        rw [hj_eq]
    exact le_trans (card_le_card hsub) (by exact card_le_two)
  exact ⟨⟨hcrit,hlam⟩,hcard⟩
private lemma tree_parent_unique {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (r : V) :
    (∀ u w : V,T.Adj u w->T.dist r u≠T.dist r w) ∧
    (∀ t : V,t≠r->∃! u : V,T.Adj u t∧T.dist r u < T.dist r t):=by
  have hconn:=hT.connected
  have hdist_ne : ∀ u w : V,T.Adj u w->T.dist r u≠T.dist r w:=by
    intro u w huw heq;obtain ⟨pu,hpu_len⟩:=hconn.exists_walk_length_eq_dist r u;obtain ⟨pw,hpw_len⟩:=hconn.exists_walk_length_eq_dist r w;have hpu_path : pu.IsPath:=pu.isPath_of_length_eq_dist hpu_len;have hpw_path : pw.IsPath:=pw.isPath_of_length_eq_dist hpw_len;have huniq_w:=hT.existsUnique_path r w;by_cases hw : w∈pu.support
    · have htake_path : (pu.takeUntil w hw).IsPath:=hpu_path.takeUntil hw
      have hpw_eq : pw=pu.takeUntil w hw:=huniq_w.unique hpw_path htake_path
      have hlen_lt : (pu.takeUntil w hw).length < pu.length:=by
        have hsum : (pu.takeUntil w hw).length+(pu.dropUntil w hw).length=pu.length:=by rw [← SimpleGraph.Walk.length_append,SimpleGraph.Walk.take_spec]
        have hdrop_pos : 0 < (pu.dropUntil w hw).length:=by
          cases hdrop : pu.dropUntil w hw with
          | nil=>exact absurd rfl (huw.ne.symm)
          | cons _ _=>simp
        omega
      rw [← hpw_eq,hpw_len,hpu_len] at hlen_lt;omega
    · have hcat_path : (pu.concat huw).IsPath:=hpu_path.concat hw huw
      have hpw_eq : pw=pu.concat huw:=huniq_w.unique hpw_path hcat_path;have hlen : pw.length=pu.length+1:=by rw [hpw_eq,SimpleGraph.Walk.length_concat]
      rw [hpw_len,hpu_len] at hlen;omega
  refine ⟨hdist_ne,fun t htr => ?_⟩
  obtain ⟨pt,hpt_len⟩:=hconn.exists_walk_length_eq_dist r t;have hpt_path : pt.IsPath:=pt.isPath_of_length_eq_dist hpt_len;have hne : t≠r:=htr;cases hrev : pt.reverse with
  | nil=>exact absurd rfl hne
  | cons hadj rest =>
    rename_i u
    have hut : T.Adj u t:=hadj.symm
    have hpt_eq : pt=rest.reverse.concat hut:=by
      have:=congrArg SimpleGraph.Walk.reverse hrev;simp only [SimpleGraph.Walk.reverse_reverse,SimpleGraph.Walk.reverse_cons] at this;exact this
    have hdu : T.dist r u < T.dist r t:=by
      have hle : T.dist r u<=rest.reverse.length:=SimpleGraph.dist_le rest.reverse
      have hlen : pt.length=rest.reverse.length+1:=by
        rw [hpt_eq,SimpleGraph.Walk.length_concat]
      omega
    refine ⟨u,⟨hut,hdu⟩,fun u' ⟨hu't,hdu'⟩ => ?_⟩
    obtain ⟨pu',hpu'_len⟩:=hconn.exists_walk_length_eq_dist r u';have hpu'_path : pu'.IsPath:=pu'.isPath_of_length_eq_dist hpu'_len
    have ht_not : t∉pu'.support:=by
      intro htmem;have hle1 : T.dist r t<=(pu'.takeUntil t htmem).length:=SimpleGraph.dist_le _
      have hle2 : (pu'.takeUntil t htmem).length<=pu'.length:=by
        have : (pu'.takeUntil t htmem).length+(pu'.dropUntil t htmem).length=pu'.length:=by rw [← SimpleGraph.Walk.length_append,SimpleGraph.Walk.take_spec]
        omega
      omega
    have hcat_path : (pu'.concat hu't).IsPath:=hpu'_path.concat ht_not hu't;have hpeq : pu'.concat hu't=pt:=(hT.existsUnique_path r t).unique hcat_path hpt_path;have hrev_eq:=congrArg SimpleGraph.Walk.reverse hpeq;rw [SimpleGraph.Walk.reverse_concat,hrev] at hrev_eq;have hpen:=congrArg (fun p : T.Walk t r=>p.snd) hrev_eq;simpa using hpen
private lemma labeledTree_inC2_and_card {G : Hypergraph} (hLT : IsLabeledTreeHypergraph G) :
    InC2 G∧G.edges.card=G.verts.card:=by
  classical
  rcases hLT with ⟨n,T,instDec,v,pEdge,P,M,σ,hT,hσ_adj,hσ_M,hσ_P,hp_inj,hp_nev,hv_notP,hP_disj,hp_notP,hB_card,hdegv,hV,hE⟩
  let B : Fin (n+1)->Finset ℕ := fun t =>
    P t∪((Finset.univ.filter (fun s : Fin (n+1)=>T.Adj t s)).image (fun s=>pEdge s(t,s)))
  let nodeEdge : Fin (n+1)->Finset ℕ := fun t=>if t∈M then insert v (B t) else B t
  have hv_notB : ∀ t : Fin (n+1),v∉B t:=by
    intro t hvB;rcases mem_union.mp hvB with hvP | hvE
    · exact hv_notP t hvP
    · rcases mem_image.mp hvE with ⟨s,hs,hpeq⟩
      have hadj : T.Adj t s:=(mem_filter.mp hs).2;exact hp_nev s(t,s) hadj hpeq
  have hB_erase_v : ∀ t : Fin (n+1),(nodeEdge t).erase v=B t:=by
    intro t;dsimp only [nodeEdge];split_ifs
    · exact erase_insert (hv_notB t)
    · exact erase_eq_of_notMem (hv_notB t)
  have hnode_inj : Function.Injective nodeEdge:=by
    intro t₁ t₂ heq;by_contra hne
    have hBeq : B t₁=B t₂:=by
      have:=congrArg (fun s=>Finset.erase s v) heq;rwa [hB_erase_v t₁,hB_erase_v t₂] at this
    have hsub : B t₁⊆{pEdge s(t₁,t₂)}:=by
      intro x hx1;have hx2 : x∈B t₂:=hBeq▸hx1;rcases mem_union.mp hx1 with hxP1 | hxE1
      · rcases mem_union.mp hx2 with hxP2 | hxE2
        · exact absurd hxP2 (disjoint_left.mp (hP_disj t₁ t₂ hne) hxP1)
        · rcases mem_image.mp hxE2 with ⟨s,hs,rfl⟩
          exact absurd hxP1 (hp_notP s(t₂,s) (mem_filter.mp hs).2 t₁)
      · rcases mem_image.mp hxE1 with ⟨s₁,hs₁,rfl⟩
        rcases mem_union.mp hx2 with hxP2 | hxE2
        · exact absurd hxP2 (hp_notP s(t₁,s₁) (mem_filter.mp hs₁).2 t₂)
        · rcases mem_image.mp hxE2 with ⟨s₂,hs₂,hpeq⟩
          have hsym : s(t₂,s₂)=s(t₁,s₁):=hp_inj s(t₂,s₂) s(t₁,s₁) (mem_filter.mp hs₂).2 (mem_filter.mp hs₁).2 hpeq;have ht₂_mem : t₂∈s(t₁,s₁):=hsym▸Sym2.mem_mk_left t₂ s₂;rcases Sym2.mem_iff.mp ht₂_mem with rfl | rfl
          · exact (hne rfl).elim
          · exact mem_singleton.mpr (by rw [Sym2.eq_swap])
    have hle:=card_le_card hsub;have h2 : 2<=(B t₁).card:=hB_card t₁;simp at hle;omega
  have hdisj_node_spoke : Disjoint (Finset.univ.image nodeEdge)
      ((Finset.univ.biUnion P).image (fun p=>({v,p} : Finset ℕ))):=by
    rw [disjoint_left];intro f hf1 hf2;rcases mem_image.mp hf1 with ⟨t,-,rfl⟩;rcases mem_image.mp hf2 with ⟨p,hp,hfeq⟩
    have hpv : p≠v:=by
      rcases mem_biUnion.mp hp with ⟨s,-,hps⟩;exact fun h=>hv_notP s (h▸hps)
    have hcard_sp : ({v,p} : Finset ℕ).card=2:=card_pair hpv.symm;dsimp only [nodeEdge] at hfeq;split_ifs at hfeq with htM
    · have hcard_n : (insert v (B t)).card=(B t).card+1:=card_insert_of_notMem (hv_notB t)
      have h2 : 2<=(B t).card:=hB_card t;rw [← hfeq] at hcard_n;omega
    · have hv_in : v∈B t:=hfeq▸mem_insert_self v {p}
      exact hv_notB t hv_in
  have hspoke_inj : Set.InjOn (fun p : ℕ => ({v,p} : Finset ℕ)) (Finset.univ.biUnion P : Set ℕ):=by
    intro p₁ hp₁ p₂ hp₂ heq;dsimp only at heq
    have hp1v : p₁≠v:=by
      rcases mem_biUnion.mp hp₁ with ⟨s,-,hps⟩;exact fun h=>hv_notP s (h▸hps)
    have hp2v : p₂≠v:=by
      rcases mem_biUnion.mp hp₂ with ⟨s,-,hps⟩;exact fun h=>hv_notP s (h▸hps)
    have hmem : p₁∈({v,p₂} : Finset ℕ):=heq▸mem_insert_of_mem (mem_singleton_self p₁);simp only [mem_insert,mem_singleton] at hmem;exact hmem.resolve_left hp1v
  have hcard : G.edges.card=G.verts.card:=by
    have hE_card : G.edges.card=(n+1)+(Finset.univ.biUnion P).card:=by
      rw [hE,card_union_of_disjoint hdisj_node_spoke,Finset.card_image_of_injective _ hnode_inj,card_image_of_injOn hspoke_inj];simp
    have hbiB : Finset.univ.biUnion B =
        (Finset.univ.biUnion P)∪(T.edgeFinset.image pEdge):=by
      ext x
      simp only [mem_biUnion,mem_univ,true_and,mem_union,mem_image,SimpleGraph.mem_edgeFinset];constructor
      · rintro ⟨t,hxt⟩
        rcases mem_union.mp hxt with hxP | hxE
        · left;exact ⟨t,hxP⟩
        · right
          rcases mem_image.mp hxE with ⟨s,hs,rfl⟩;exact ⟨s(t,s),(mem_filter.mp hs).2,rfl⟩
      · rintro (⟨t,hxP⟩ | ⟨e,he,rfl⟩)
        · exact ⟨t,mem_union_left _ hxP⟩
        · induction e using Sym2.ind with
          | _ t s =>
            exact ⟨t,mem_union_right _ (mem_image.mpr
              ⟨s,mem_filter.mpr ⟨mem_univ s,he⟩,rfl⟩)⟩
    have hdisj_PE : Disjoint (Finset.univ.biUnion P) (T.edgeFinset.image pEdge):=by
      rw [disjoint_left];intro x hxP hxE;rcases mem_biUnion.mp hxP with ⟨t,-,hxt⟩;rcases mem_image.mp hxE with ⟨e,he,rfl⟩;exact hp_notP e (SimpleGraph.mem_edgeFinset.mp he) t hxt
    have hv_notU : v∉Finset.univ.biUnion B:=by
      intro hvU;rcases mem_biUnion.mp hvU with ⟨t,-,hvt⟩;exact hv_notB t hvt
    have hV_card : G.verts.card=1+(Finset.univ.biUnion P).card+T.edgeFinset.card:=by
      rw [hV,card_insert_of_notMem hv_notU,hbiB,card_union_of_disjoint hdisj_PE,card_image_of_injOn (fun e₁ he₁ e₂ he₂ =>
          hp_inj e₁ e₂ (SimpleGraph.mem_edgeFinset.mp he₁) (SimpleGraph.mem_edgeFinset.mp he₂))]
      omega
    have htree_e : T.edgeFinset.card+1=n+1:=by
      simpa [Fintype.card_fin] using hT.card_edgeFinset
    omega
  have hnotcol : ¬ IsColorable G 2:=by
    rintro ⟨c,hc⟩
    let α : Fin 2:=c v
    have hP_col : ∀ t : Fin (n+1),∀ p∈P t,c p ≠ α := by
      intro t p hp
      have hsp : ({v,p} : Finset ℕ)∈G.edges:=by
        rw [hE]
        exact mem_union_right _ (mem_image.mpr
          ⟨p,mem_biUnion.mpr ⟨t,mem_univ t,hp⟩,rfl⟩)
      rcases hc {v,p} hsp with ⟨x,hx,y,hy,hxy⟩;simp only [mem_insert,mem_singleton] at hx hy;rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact (hxy rfl).elim
      · exact hxy.symm
      · exact hxy
      · exact (hxy rfl).elim
    have hex_edge : ∀ t : Fin (n+1),∃ e∈T.edgeFinset,t∈e∧(c (pEdge e) = α ↔ σ t=true):=by
      intro t
      have heG : nodeEdge t∈G.edges:=by
        rw [hE];exact mem_union_left _ (mem_image.mpr ⟨t,mem_univ t,rfl⟩)
      rcases hc (nodeEdge t) heG with ⟨x,hx,y,hy,hxy⟩;cases hσt : σ t with
      | false =>
        obtain ⟨z,hz,hcz⟩ : ∃ z∈nodeEdge t,c z ≠ α := by
          by_cases hcx : c x = α
          · exact ⟨y,hy,fun hcy=>hxy (hcx.trans hcy.symm)⟩
          · exact ⟨x,hx,hcx⟩
        have hzv : z≠v:=fun h=>hcz (h▸rfl)
        have hzB : z∈B t:=by
          have : z∈(nodeEdge t).erase v:=mem_erase.mpr ⟨hzv,hz⟩;rwa [hB_erase_v t] at this
        rcases mem_union.mp hzB with hzP | hzE
        · have:=hσ_P t ⟨z,hzP⟩;rw [hσt] at this;exact absurd this (by decide)
        · rcases mem_image.mp hzE with ⟨s,hs,rfl⟩
          exact ⟨s(t,s),SimpleGraph.mem_edgeFinset.mpr (mem_filter.mp hs).2,Sym2.mem_mk_left t s,by simp [hcz]⟩
      | true =>
        have htM : t∉M:=fun h=>by have:=hσ_M t h;rw [hσt] at this;exact absurd this (by decide)
        obtain ⟨z,hz,hcz⟩ : ∃ z∈B t,c z = α := by
          have hxB : x∈B t:=by simpa [nodeEdge,htM] using hx
          have hyB : y∈B t:=by simpa [nodeEdge,htM] using hy
          by_cases hcx : c x = α
          · exact ⟨x,hxB,hcx⟩
          · have hcy : c y = α := by
              have hfin2 : ∀ a b d : Fin 2,a≠b->a≠d->b=d:=by decide
              exact hfin2 (c x) (c y) α hxy hcx
            exact ⟨y,hyB,hcy⟩
        rcases mem_union.mp hz with hzP | hzE
        · exact absurd hcz (hP_col t z hzP)
        · rcases mem_image.mp hzE with ⟨s,hs,rfl⟩
          exact ⟨s(t,s),SimpleGraph.mem_edgeFinset.mpr (mem_filter.mp hs).2,Sym2.mem_mk_left t s,by simp [hcz]⟩
    choose g hg_mem hg_inc hg_col using hex_edge
    have hg_inj : Function.Injective g:=by
      intro t₁ t₂ heq
      have hσeq : σ t₁ = σ t₂:=by
        have h1:=hg_col t₁;have h2:=hg_col t₂;rw [heq] at h1;cases hσ1 : σ t₁ <;> cases hσ2 : σ t₂ <;> simp_all
      have hmem1 : t₁∈g t₁:=hg_inc t₁;have hmem2 : t₂∈g t₁:=heq▸hg_inc t₂;have hedge : g t₁∈T.edgeSet:=SimpleGraph.mem_edgeFinset.mp (hg_mem t₁);induction he : g t₁ using Sym2.ind with
      | _ a b =>
        rw [he] at hmem1 hmem2 hedge;rcases Sym2.mem_iff.mp hmem1 with rfl | rfl <;> rcases Sym2.mem_iff.mp hmem2 with rfl | rfl
        · rfl
        · exact absurd hσeq (hσ_adj _ _ hedge)
        · exact absurd hσeq.symm (hσ_adj _ _ hedge)
        · rfl
    have hcard_le : (Finset.univ.image g).card<=T.edgeFinset.card:=card_le_card (fun e he=>by rcases mem_image.mp he with ⟨t,-,rfl⟩;exact hg_mem t)
    rw [Finset.card_image_of_injective _ hg_inj,Finset.card_univ,Fintype.card_fin] at hcard_le
    have htree_e : T.edgeFinset.card+1=n+1:=by
      simpa [Fintype.card_fin] using hT.card_edgeFinset
    omega
  have hroot_col : ∀ t₀ : Fin (n+1),∃ c : ℕ → Fin 2,c v=0∧(∀ t : Fin (n+1),∀ p∈P t,c p=1)∧(∀ t : Fin (n+1),T.Adj t₀ t->c (pEdge s(t₀,t))=if σ t=true then 0 else 1)∧(∀ t : Fin (n+1),t≠t₀->∃ x∈nodeEdge t,∃ y∈nodeEdge t,c x≠c y):=by
    intro t₀;obtain ⟨hdist_ne,hpar_uniq⟩:=tree_parent_unique hT t₀
    let edgeCol : Sym2 (Fin (n+1))->Fin 2:=fun e =>
      Sym2.lift ⟨fun u w =>
        if T.dist t₀ u < T.dist t₀ w then (if σ w=true then 0 else 1)
        else if T.dist t₀ w < T.dist t₀ u then (if σ u=true then 0 else 1)
        else 0,
        fun u w=>by
          by_cases h1 : T.dist t₀ u < T.dist t₀ w
          · have h2 : ¬ (T.dist t₀ w < T.dist t₀ u):=by omega
            simp [h1,h2]
          · by_cases h2 : T.dist t₀ w < T.dist t₀ u
            · simp [h1,h2]
            · simp [h1,h2]⟩ e
    let c : ℕ → Fin 2:=fun x =>
      if x=v then 0
      else if hx : ∃ e∈T.edgeFinset,pEdge e=x then edgeCol (Classical.choose hx)
      else 1
    have hcv : c v=0:=by simp [c]
    have hcP : ∀ t : Fin (n+1),∀ p∈P t,c p=1:=by
      intro t p hp;have hpv : p≠v:=fun h=>hv_notP t (h▸hp)
      have hnotE : ¬ ∃ e∈T.edgeFinset,pEdge e=p:=by
        rintro ⟨e,he,hpe⟩
        exact hp_notP e (SimpleGraph.mem_edgeFinset.mp he) t (hpe▸hp)
      simp only [c,hpv,hnotE,↓reduceIte,↓reduceDIte]
    have hcE : ∀ u w : Fin (n+1),T.Adj u w->c (pEdge s(u,w)) =
          if T.dist t₀ u < T.dist t₀ w then (if σ w=true then 0 else 1)
          else (if σ u=true then 0 else 1):=by
      intro u w huw;have hnev : pEdge s(u,w)≠v:=hp_nev s(u,w) huw;have hex : ∃ e∈T.edgeFinset,pEdge e=pEdge s(u,w):=⟨s(u,w),SimpleGraph.mem_edgeFinset.mpr huw,rfl⟩
      have hch : Classical.choose hex=s(u,w):=by
        have hspec:=Classical.choose_spec hex;exact hp_inj _ _ (SimpleGraph.mem_edgeFinset.mp hspec.1) huw hspec.2
      simp only [c,hnev,↓reduceIte,hex,↓reduceDIte,hch,edgeCol,Sym2.lift_mk];have hne:=hdist_ne u w huw;by_cases hlt : T.dist t₀ u < T.dist t₀ w
      · simp [hlt]
      · have hgt : T.dist t₀ w < T.dist t₀ u:=by omega
        simp [hlt,hgt]
    refine ⟨c,hcv,hcP,fun t ht => ?_,fun t htt₀ => ?_⟩
    · have h0 : T.dist t₀ t₀=0:=SimpleGraph.dist_self
      have hpos : 0 < T.dist t₀ t:=by
        have hne:=hdist_ne t₀ t ht;rw [h0] at hne;omega
      rw [hcE t₀ t ht,h0,if_pos hpos]
    · rcases hpar_uniq t htt₀ with ⟨u,⟨hut,hdut⟩,hu_uniq⟩
      have hpar_mem : pEdge s(t,u)∈nodeEdge t:=by
        have hB : pEdge s(t,u)∈B t:=mem_union_right _ (mem_image.mpr ⟨u,mem_filter.mpr ⟨mem_univ u,hut.symm⟩,rfl⟩);dsimp only [nodeEdge];split_ifs <;> [exact mem_insert_of_mem hB;exact hB]
      have hpar_col : c (pEdge s(t,u))=if σ t=true then 0 else 1:=by
        rw [Sym2.eq_swap,hcE u t hut,if_pos hdut]
      cases hσt : σ t with
      | true =>
        rw [hσt,if_pos rfl] at hpar_col;have hBt_ge2 : 2<=(B t).card:=hB_card t;obtain ⟨z,hzB,hzne⟩:=Finset.exists_mem_ne (by omega : 1 < (B t).card) (pEdge s(t,u))
        have hz_mem : z∈nodeEdge t:=by
          dsimp only [nodeEdge];split_ifs <;> [exact mem_insert_of_mem hzB;exact hzB]
        have hcz : c z=1:=by
          rcases mem_union.mp hzB with hzP | hzE
          · exact hcP t z hzP
          · rcases mem_image.mp hzE with ⟨w,hw,rfl⟩
            have htw : T.Adj t w:=(mem_filter.mp hw).2;have hwu : w≠u:=fun h=>hzne (by rw [h])
            have hnotlt : ¬ (T.dist t₀ w < T.dist t₀ t):=fun hlt=>hwu (hu_uniq w ⟨htw.symm,hlt⟩);have hlt : T.dist t₀ t < T.dist t₀ w:=by have:=hdist_ne t w htw;omega
            have hσw : σ w=false:=by
              have hne:=hσ_adj t w htw;rw [hσt] at hne;cases hw' : σ w
              · rfl
              · exact absurd hw'.symm hne
            rw [hcE t w htw,if_pos hlt,hσw];rfl
        exact ⟨pEdge s(t,u),hpar_mem,z,hz_mem,by rw [hpar_col,hcz];decide⟩
      | false =>
        rw [hσt] at hpar_col;simp only [Bool.false_eq_true,↓reduceIte] at hpar_col;by_cases htM : t∈M
        · exact ⟨v,by simp [nodeEdge,htM],pEdge s(t,u),hpar_mem,by rw [hcv,hpar_col];decide⟩
        ·
          have hBt_ge2 : 2<=(B t).card:=hB_card t;obtain ⟨z,hzB,hzne⟩:=Finset.exists_mem_ne (by omega : 1 < (B t).card) (pEdge s(t,u))
          have hz_mem : z∈nodeEdge t:=by simp [nodeEdge,htM,hzB]
          have hcz : c z=0:=by
            rcases mem_union.mp hzB with hzP | hzE
            · have:=hσ_P t ⟨z,hzP⟩;rw [hσt] at this;exact absurd this (by decide)
            · rcases mem_image.mp hzE with ⟨w,hw,rfl⟩
              have htw : T.Adj t w:=(mem_filter.mp hw).2;have hwu : w≠u:=fun h=>hzne (by rw [h])
              have hnotlt : ¬ (T.dist t₀ w < T.dist t₀ t):=fun hlt=>hwu (hu_uniq w ⟨htw.symm,hlt⟩);have hlt : T.dist t₀ t < T.dist t₀ w:=by have:=hdist_ne t w htw;omega
              have hσw : σ w=true:=by
                have hne:=hσ_adj t w htw;rw [hσt] at hne;cases hw' : σ w
                · exact absurd hw'.symm hne
                · rfl
              rw [hcE t w htw,if_pos hlt,hσw];rfl
          exact ⟨z,hz_mem,pEdge s(t,u),hpar_mem,by rw [hcz,hpar_col];decide⟩
  have hdel_col : ∀ f∈G.edges,IsColorable (delEdge G f) 2:=by
    intro f hf;rw [hE] at hf;rcases mem_union.mp hf with hfN | hfS
    · rcases mem_image.mp hfN with ⟨t₀,-,rfl⟩
      rcases hroot_col t₀ with ⟨c,hcv,hcP,-,hcN⟩;refine ⟨c,fun g hg => ?_⟩;have hgf : g≠nodeEdge t₀:=(mem_erase.mp hg).1;have hgG : g∈G.edges:=mem_of_mem_erase hg;rw [hE] at hgG;rcases mem_union.mp hgG with hgN | hgS
      · rcases mem_image.mp hgN with ⟨t,-,rfl⟩
        exact hcN t (fun h=>hgf (h▸rfl))
      · rcases mem_image.mp hgS with ⟨p,hp,rfl⟩
        rcases mem_biUnion.mp hp with ⟨t,-,hpt⟩
        exact ⟨v,mem_insert_self _ _,p,mem_insert_of_mem (mem_singleton_self _),
          by rw [hcv,hcP t p hpt];decide⟩
    · rcases mem_image.mp hfS with ⟨p₀,hp₀,rfl⟩
      rcases mem_biUnion.mp hp₀ with ⟨t₀,-,hp₀t₀⟩;have hσt₀ : σ t₀=true:=hσ_P t₀ ⟨p₀,hp₀t₀⟩;have ht₀M : t₀∉M:=fun h=>by have:=hσ_M t₀ h;rw [hσt₀] at this;exact absurd this (by decide)
      rcases hroot_col t₀ with ⟨c,hcv,hcP,hcAdj,hcN⟩;let c' : ℕ → Fin 2:=fun x=>if x=p₀ then 0 else c x;have hp₀v : p₀≠v:=fun h=>hv_notP t₀ (h▸hp₀t₀)
      have hp₀_not_other : ∀ t : Fin (n+1),t≠t₀->p₀∉nodeEdge t:=by
        intro t htt₀ hp_in
        have hpB : p₀∈B t:=by
          have : p₀∈(nodeEdge t).erase v:=mem_erase.mpr ⟨hp₀v,hp_in⟩;rwa [hB_erase_v t] at this
        rcases mem_union.mp hpB with hpP | hpE
        · exact disjoint_left.mp (hP_disj t₀ t htt₀.symm) hp₀t₀ hpP
        · rcases mem_image.mp hpE with ⟨s,hs,hpeq⟩
          exact hp_notP s(t,s) (mem_filter.mp hs).2 t₀ (hpeq▸hp₀t₀)
      refine ⟨c',fun g hg => ?_⟩
      have hgf : g≠({v,p₀} : Finset ℕ):=(mem_erase.mp hg).1;have hgG : g∈G.edges:=mem_of_mem_erase hg;rw [hE] at hgG;rcases mem_union.mp hgG with hgN | hgS
      · rcases mem_image.mp hgN with ⟨t,-,rfl⟩
        by_cases htt₀ : t=t₀
        · subst htt₀
          have hp₀_in : p₀∈nodeEdge t:=by simp [nodeEdge,ht₀M,B,hp₀t₀]
          obtain ⟨z,hzB,hzp₀⟩:=Finset.exists_mem_ne (by have : 2<=(B t).card:=hB_card t;omega : 1 < (B t).card) p₀
          have hz_in : z∈nodeEdge t:=by simp [nodeEdge,ht₀M,hzB]
          have hcz : c z=1:=by
            rcases mem_union.mp hzB with hzP | hzE
            · exact hcP t z hzP
            · rcases mem_image.mp hzE with ⟨w,hw,rfl⟩
              have htw : T.Adj t w:=(mem_filter.mp hw).2
              have hσw : σ w=false:=by
                have hne:=hσ_adj t w htw;rw [hσt₀] at hne;cases hw' : σ w <;> simp_all
              rw [hcAdj w htw,hσw];rfl
          exact ⟨p₀,hp₀_in,z,hz_in,by simp [c',hzp₀,hcz]⟩
        · rcases hcN t htt₀ with ⟨x,hx,y,hy,hxy⟩
          have hxp₀ : x≠p₀:=fun h=>hp₀_not_other t htt₀ (h▸hx);have hyp₀ : y≠p₀:=fun h=>hp₀_not_other t htt₀ (h▸hy);exact ⟨x,hx,y,hy,by simp [c',hxp₀,hyp₀,hxy]⟩
      · rcases mem_image.mp hgS with ⟨p,hp,rfl⟩
        have hpp₀ : p≠p₀:=fun h=>hgf (h▸rfl);rcases mem_biUnion.mp hp with ⟨t,-,hpt⟩
        exact ⟨v,mem_insert_self _ _,p,mem_insert_of_mem (mem_singleton_self _),
          by simp [c',hp₀v.symm,hpp₀,hcv,hcP t p hpt]⟩
  have hno_iso : ∀ x∈G.verts,∃ f∈G.edges,x∈f:=by
    intro x hx;rw [hV] at hx;rcases mem_insert.mp hx with hxv | hxU
    ·
      by_cases hM : M.Nonempty
      · rcases hM with ⟨t,ht⟩
        exact ⟨nodeEdge t,by rw [hE];exact mem_union_left _ (mem_image.mpr ⟨t,mem_univ t,rfl⟩),
          by rw [hxv];simp [nodeEdge,ht]⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hM
        rw [hM,card_empty,zero_add] at hdegv;have hpos : 0 < ∑ t : Fin (n+1),(P t).card:=by omega
        obtain ⟨t,-,htpos⟩:=Finset.exists_ne_zero_of_sum_ne_zero (by omega : ∑ t : Fin (n+1),(P t).card≠0)
        obtain ⟨p,hp⟩:=card_pos.mp (Nat.pos_of_ne_zero htpos)
        exact ⟨{v,p},by rw [hE];exact mem_union_right _ (mem_image.mpr
          ⟨p,mem_biUnion.mpr ⟨t,mem_univ t,hp⟩,rfl⟩),hxv▸mem_insert_self _ _⟩
    · rcases mem_biUnion.mp hxU with ⟨t,-,hxt⟩
      exact ⟨nodeEdge t,by rw [hE];exact mem_union_left _ (mem_image.mpr ⟨t,mem_univ t,rfl⟩),
        by dsimp only [nodeEdge];split_ifs <;> [exact mem_insert_of_mem hxt;exact hxt]⟩
  have hcrit : IsCritical G 2:=by
    refine ⟨hnotcol,fun H hH => ?_⟩
    have hE_ne : H.edges≠G.edges:=by
      intro hEeq;rcases hH.2 with hVne | hEne
      · apply hVne
        apply Finset.Subset.antisymm hH.1.1
        intro x hx;rcases hno_iso x hx with ⟨f,hf,hxf⟩;exact H.edge_sub f (hEeq.symm▸hf) hxf
      · exact hEne hEeq
    obtain ⟨f,hfG,hfH⟩:=exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hH.1.2,hE_ne⟩);exact colorable_mono (G:=delEdge G f) ⟨hH.1.1,fun g hg=>mem_erase.mpr ⟨fun (h : g=f)=>hfH (h▸hg),hH.1.2 hg⟩⟩ (hdel_col f hfG)
  have hdeg_nonv : ∀ z∈G.verts,z≠v->(edgeCut G {z}).card<=2:=by
    intro z hz hzv;rw [hV] at hz;have hzU : z∈Finset.univ.biUnion B:=(mem_insert.mp hz).resolve_left hzv;rcases mem_biUnion.mp hzU with ⟨t,-,hzt⟩;rcases mem_union.mp hzt with hzP | hzE
    · have hsub : edgeCut G {z}⊆{nodeEdge t,({v,z} : Finset ℕ)}:=by
        intro f hf;rcases mem_filter.mp hf with ⟨hfG,⟨w,hw⟩,_⟩;rw [mem_inter,mem_singleton] at hw;have hzf : z∈f:=hw.2▸hw.1;rw [hE] at hfG;rcases mem_union.mp hfG with hfN | hfS
        · rcases mem_image.mp hfN with ⟨s,-,rfl⟩
          have hzB : z∈B s:=by
            have : z∈(nodeEdge s).erase v:=mem_erase.mpr ⟨hzv,hzf⟩;rwa [hB_erase_v s] at this
          have hst : s=t:=by
            by_contra hne
            rcases mem_union.mp hzB with hzPs | hzEs
            · exact disjoint_left.mp (hP_disj t s (Ne.symm hne)) hzP hzPs
            · rcases mem_image.mp hzEs with ⟨u,hu,hpeq⟩
              exact hp_notP s(s,u) (mem_filter.mp hu).2 t (hpeq▸hzP)
          rw [hst];exact mem_insert_self _ _
        · rcases mem_image.mp hfS with ⟨p,_,rfl⟩
          simp only [mem_insert,mem_singleton] at hzf;have hzp : z=p:=hzf.resolve_left hzv;rw [← hzp];exact mem_insert_of_mem (mem_singleton_self _)
      exact le_trans (card_le_card hsub) card_le_two
    · rcases mem_image.mp hzE with ⟨s,hs,rfl⟩
      have hts : T.Adj t s:=(mem_filter.mp hs).2
      have hsub : edgeCut G {pEdge s(t,s)}⊆{nodeEdge t,nodeEdge s}:=by
        intro f hf;rcases mem_filter.mp hf with ⟨hfG,⟨w,hw⟩,_⟩;rw [mem_inter,mem_singleton] at hw;have hzf : pEdge s(t,s)∈f:=hw.2▸hw.1;rw [hE] at hfG;rcases mem_union.mp hfG with hfN | hfS
        · rcases mem_image.mp hfN with ⟨a,-,rfl⟩
          have hzB : pEdge s(t,s)∈B a:=by
            have : pEdge s(t,s)∈(nodeEdge a).erase v:=mem_erase.mpr ⟨hzv,hzf⟩;rwa [hB_erase_v a] at this
          rcases mem_union.mp hzB with hzPa | hzEa
          · exact absurd hzPa (hp_notP s(t,s) hts a)
          · rcases mem_image.mp hzEa with ⟨b,hb,hpeq⟩
            have hsym : s(a,b)=s(t,s):=hp_inj s(a,b) s(t,s) (mem_filter.mp hb).2 hts hpeq;have ha_mem : a∈s(t,s):=hsym▸Sym2.mem_mk_left a b;rcases Sym2.mem_iff.mp ha_mem with rfl | rfl
            · exact mem_insert_self _ _
            · exact mem_insert_of_mem (mem_singleton_self _)
        · rcases mem_image.mp hfS with ⟨p,hp,rfl⟩
          simp only [mem_insert,mem_singleton] at hzf;have hzp : pEdge s(t,s)=p:=hzf.resolve_left hzv;rcases mem_biUnion.mp hp with ⟨a,-,hpa⟩;exact absurd (hzp▸hpa) (hp_notP s(t,s) hts a)
      exact le_trans (card_le_card hsub) card_le_two
  have hlam : MaxLocalEdgeConnLe G 2:=by
    intro x hx y hy hxy;by_cases hxv : x=v
    · have hyv : y≠v:=fun h=>hxy (hxv.trans h.symm)
      refine ⟨G.verts \ {y},sdiff_subset,mem_sdiff.mpr ⟨hx,by simp [hxy]⟩,fun h=>(mem_sdiff.mp h).2 (mem_singleton_self y),?_⟩
      rw [edgeCut_symm G (Finset.singleton_subset_iff.mpr hy)];exact hdeg_nonv y hy hyv
    · exact ⟨{x},Finset.singleton_subset_iff.mpr hx,mem_singleton_self x,
        by simp [Ne.symm hxy],hdeg_nonv x hx hxv⟩
  exact ⟨⟨hcrit,hlam⟩,hcard⟩
private lemma starting_inC2_and_card {G : Hypergraph} (hS : IsStartingHypergraph G) :
    InC2 G∧G.edges.card=G.verts.card:=by
  rcases hS with hC | hLT
  · exact oddCycle_inC2_and_card hC
  · exact labeledTree_inC2_and_card hLT
private lemma inRecC2_inC2_and_card {G : Hypergraph} (hR : InRecC2 G) :
    InC2 G∧G.edges.card=G.verts.card:=by
  induction hR with
  | base G hS=>exact starting_inC2_and_card hS
  | iso hR hIso ih =>
    exact ⟨iso_preserves_inC2 hIso ih.1,by
      have hc:=iso_card_eq hIso;omega⟩
  | split hR₁ hR₂ hSp ih₁ ih₂ =>
    rcases hSp with ⟨e,v,A,S,hToft,hAdm⟩;refine ⟨(toftSplit_admissible_iff ih₁.1 ih₂.1 hToft).mpr hAdm,?_⟩;have hc:=toftSplit_card_verts_edges hToft;omega
private lemma critical_no_sep_vertex {G : Hypergraph} (hG : IsCritical G 2)
    {x : ℕ} (hx : x∈G.verts) {U W : Finset ℕ}
    (hU : U.Nonempty) (hW : W.Nonempty)
    (hUsub : U⊆G.verts.erase x) (hWsub : W⊆G.verts.erase x)
    (hdisj : Disjoint U W) (hcov : U∪W=G.verts.erase x)
    (hno : ∀ e∈G.edges,¬ ((e∩U).Nonempty∧(e∩W).Nonempty)) : False:=by
  let G1 : Hypergraph :=
    { verts:=insert x U
      edges:=G.edges.filter (fun e=>e⊆insert x U)
      edge_sub:=fun e he=>(mem_filter.mp he).2
      edge_card:=fun e he=>G.edge_card e (mem_filter.mp he).1 }
  let G2 : Hypergraph :=
    { verts:=insert x W
      edges:=G.edges.filter (fun e=>e⊆insert x W)
      edge_sub:=fun e he=>(mem_filter.mp he).2
      edge_card:=fun e he=>G.edge_card e (mem_filter.mp he).1 }
  have hG1_prop : IsProperSubhypergraph G1 G:=by
    refine ⟨⟨Finset.insert_subset hx (hUsub.trans (erase_subset _ _)),filter_subset _ _⟩,Or.inl ?_⟩
    intro heq;rcases hW with ⟨w,hw⟩;have hwG : w∈G.verts:=(erase_subset _ _) (hWsub hw);rw [← heq] at hwG;rcases mem_insert.mp hwG with rfl | hwU
    · exact (mem_erase.mp (hWsub hw)).1 rfl
    · exact disjoint_left.mp hdisj hwU hw
  have hG2_prop : IsProperSubhypergraph G2 G:=by
    refine ⟨⟨Finset.insert_subset hx (hWsub.trans (erase_subset _ _)),filter_subset _ _⟩,Or.inl ?_⟩
    intro heq;rcases hU with ⟨u,hu⟩;have huG : u∈G.verts:=(erase_subset _ _) (hUsub hu);rw [← heq] at huG;rcases mem_insert.mp huG with rfl | huW
    · exact (mem_erase.mp (hUsub hu)).1 rfl
    · exact disjoint_left.mp hdisj hu huW
  rcases hG.2 G1 hG1_prop with ⟨c₁,hc₁⟩;rcases hG.2 G2 hG2_prop with ⟨c₂₀,hc₂₀⟩;let σ : Equiv.Perm (Fin 2):=Equiv.swap (c₂₀ x) (c₁ x);let c₂ : ℕ → Fin 2 := σ ∘ c₂₀;have hc₂ : IsProperColoring G2 2 c₂:=(colorable_iff_perm σ).mpr hc₂₀;have hcx : c₂ x=c₁ x:=by simp [c₂,σ]
  let c : ℕ → Fin 2:=fun y=>if y∈U then c₁ y else c₂ y
  apply hG.1
  refine ⟨c,fun e he => ?_⟩
  by_cases h1 : e⊆insert x U
  · rcases hc₁ e (mem_filter.mpr ⟨he,h1⟩) with ⟨a,ha,b,hb,hab⟩
    have hca : c a=c₁ a:=by
      rcases mem_insert.mp (h1 ha) with rfl | haU
      · have hxU : a∉U:=fun h=>(mem_erase.mp (hUsub h)).1 rfl
        simp [c,hxU,hcx]
      · simp [c,haU]
    have hcb : c b=c₁ b:=by
      rcases mem_insert.mp (h1 hb) with rfl | hbU
      · have hxU : b∉U:=fun h=>(mem_erase.mp (hUsub h)).1 rfl
        simp [c,hxU,hcx]
      · simp [c,hbU]
    exact ⟨a,ha,b,hb,by rw [hca,hcb];exact hab⟩
  · have h2 : e⊆insert x W:=by
      intro y hy;by_cases hyx : y=x
      · exact hyx▸mem_insert_self _ _
      · have hyer : y∈U∪W:=hcov▸mem_erase.mpr ⟨hyx,G.edge_sub e he hy⟩
        rcases mem_union.mp hyer with hyU | hyW
        ·
          rw [Finset.not_subset] at h1;rcases h1 with ⟨z,hz,hznot⟩;have hzx : z≠x:=fun h=>hznot (h▸mem_insert_self _ _);have hzU : z∉U:=fun h=>hznot (mem_insert_of_mem h);have hzer : z∈U∪W:=hcov▸mem_erase.mpr ⟨hzx,G.edge_sub e he hz⟩;have hzW : z∈W:=(mem_union.mp hzer).resolve_left hzU;exact (hno e he ⟨⟨y,mem_inter.mpr ⟨hy,hyU⟩⟩,⟨z,mem_inter.mpr ⟨hz,hzW⟩⟩⟩).elim
        · exact mem_insert_of_mem hyW
    rcases hc₂ e (mem_filter.mpr ⟨he,h2⟩) with ⟨a,ha,b,hb,hab⟩
    have haU : a∉U:=by
      rcases mem_insert.mp (h2 ha) with rfl | haW
      · exact fun h=>(mem_erase.mp (hUsub h)).1 rfl
      · exact fun h=>disjoint_left.mp hdisj h haW
    have hbU : b∉U:=by
      rcases mem_insert.mp (h2 hb) with rfl | hbW
      · exact fun h=>(mem_erase.mp (hUsub h)).1 rfl
      · exact fun h=>disjoint_left.mp hdisj h hbW
    exact ⟨a,ha,b,hb,by simp [c,haU,hbU,hab]⟩
private lemma critical_toft_decompose_of_2cut {G : Hypergraph} (hG : InC2 G)
    {X : Finset ℕ} (hXV : X⊆G.verts) (hX2 : 2<=X.card) (hY2 : 2<=(G.verts \ X).card)
    (hcut2 : (edgeCut G X).card=2) :
    ∃ (G₁ G₂ : Hypergraph),InC2 G₁∧InC2 G₂∧G₁.verts.card < G.verts.card∧G₂.verts.card < G.verts.card∧IsAdmissibleToftSplit G₁ G₂ G:=by
  classical
  obtain ⟨f₀,f₁,hfne,hcut_eq⟩:=card_eq_two.mp hcut2;have hf₀_cut : f₀∈edgeCut G X:=hcut_eq.symm▸mem_insert_self _ _;have hf₁_cut : f₁∈edgeCut G X:=hcut_eq.symm▸mem_insert_of_mem (mem_singleton_self _);have hf₀G : f₀∈G.edges:=(mem_filter.mp hf₀_cut).1;have hf₁G : f₁∈G.edges:=(mem_filter.mp hf₁_cut).1;let Y : Finset ℕ := G.verts \ X
  let GX : Hypergraph :=
    { verts:=X
      edges:=G.edges.filter (fun e=>e⊆X)
      edge_sub:=fun e he=>(mem_filter.mp he).2
      edge_card:=fun e he=>G.edge_card e (mem_filter.mp he).1 }
  let GY : Hypergraph :=
    { verts:=Y
      edges:=G.edges.filter (fun e=>e⊆Y)
      edge_sub:=fun e he=>(mem_filter.mp he).2
      edge_card:=fun e he=>G.edge_card e (mem_filter.mp he).1 }
  have hGX_prop : IsProperSubhypergraph GX G:=by
    refine ⟨⟨hXV,filter_subset _ _⟩,Or.inl ?_⟩
    intro heq;obtain ⟨y,hy⟩:=card_pos.mp (by dsimp only [Y];omega : 0 < Y.card)
    rw [mem_sdiff,← heq] at hy;exact hy.2 hy.1
  have hGY_prop : IsProperSubhypergraph GY G:=by
    refine ⟨⟨sdiff_subset,filter_subset _ _⟩,Or.inl ?_⟩
    intro heq;obtain ⟨x,hx⟩:=card_pos.mp (by omega : 0 < X.card)
    have hxV : x∈G.verts:=hXV hx;rw [← heq,mem_sdiff] at hxV;exact hxV.2 hx
  have hGX_col : IsColorable GX 2:=hG.1.2 GX hGX_prop;have hGY_col : IsColorable GY 2:=hG.1.2 GY hGY_prop
  have hcombine_bad : ∀ (cX cY : ℕ → Fin 2),IsProperColoring GX 2 cX->IsProperColoring GY 2 cY->¬ ((∃ x∈f₀,∃ y∈f₀,(if x∈X then cX x else cY x)≠(if y∈X then cX y else cY y))∧(∃ x∈f₁,∃ y∈f₁,(if x∈X then cX x else cY x)≠(if y∈X then cX y else cY y))):=by
    intro cX cY hcX hcY ⟨hf0,hf1⟩;let c : ℕ → Fin 2:=fun z=>if z∈X then cX z else cY z;apply hG.1.1;refine ⟨c,fun e he => ?_⟩;by_cases h1 : e⊆X
    · rcases hcX e (mem_filter.mpr ⟨he,h1⟩) with ⟨a,ha,b,hb,hab⟩
      exact ⟨a,ha,b,hb,by simp [c,h1 ha,h1 hb,hab]⟩
    · by_cases h2 : e⊆Y
      · rcases hcY e (mem_filter.mpr ⟨he,h2⟩) with ⟨a,ha,b,hb,hab⟩
        have haX : a∉X:=(mem_sdiff.mp (h2 ha)).2;have hbX : b∉X:=(mem_sdiff.mp (h2 hb)).2;exact ⟨a,ha,b,hb,by simp [c,haX,hbX,hab]⟩
      · have hecut : e∈edgeCut G X:=by
          rw [edgeCut,mem_filter];refine ⟨he,?_,?_⟩
          · rw [Finset.not_subset] at h2;rcases h2 with ⟨a,ha,haY⟩
            have haX : a∈X:=by by_contra h;exact haY (mem_sdiff.mpr ⟨G.edge_sub e he ha,h⟩)
            exact ⟨a,mem_inter.mpr ⟨ha,haX⟩⟩
          · rw [Finset.not_subset] at h1;rcases h1 with ⟨b,hb,hbX⟩
            exact ⟨b,mem_inter.mpr ⟨hb,mem_sdiff.mpr ⟨G.edge_sub e he hb,hbX⟩⟩⟩
        rw [hcut_eq,mem_insert,mem_singleton] at hecut;rcases hecut with rfl | rfl
        · exact hf0
        · exact hf1
  have htrace_ge2 : ∀ (U : Finset ℕ),U⊆G.verts->2<=U.card->2<=(G.verts \ U).card->edgeCut G U={f₀,f₁}->2<=((f₀∩U)∪(f₁∩U)).card:=by
    intro U hUV hU2 hUc2 hUcut
    have hne : ((f₀∩U)∪(f₁∩U)).Nonempty:=by
      have hf0U : f₀∈edgeCut G U:=hUcut.symm▸mem_insert_self _ _;exact (mem_filter.mp hf0U).2.1.mono subset_union_left
    by_contra hlt
    have hcard1 : ((f₀∩U)∪(f₁∩U)).card=1:=by
      have:=card_pos.mpr hne;omega
    obtain ⟨x,hx_eq⟩:=card_eq_one.mp hcard1
    have hxU : x∈U:=by
      have : x∈(f₀∩U)∪(f₁∩U):=hx_eq.symm▸mem_singleton_self x;rcases mem_union.mp this with h | h <;> exact (mem_inter.mp h).2
    have hxV : x∈G.verts:=hUV hxU;apply critical_no_sep_vertex hG.1 hxV (U:=U.erase x) (W:=G.verts \ U)
    · exact card_pos.mp (by have:=card_erase_add_one hxU;omega)
    · exact card_pos.mp (by omega)
    · intro a ha;exact mem_erase.mpr ⟨(mem_erase.mp ha).1,hUV (mem_of_mem_erase ha)⟩
    · intro a ha;exact mem_erase.mpr ⟨fun h=>(mem_sdiff.mp ha).2 (h▸hxU),(mem_sdiff.mp ha).1⟩
    · rw [disjoint_left];intro a ha1 ha2;exact (mem_sdiff.mp ha2).2 (mem_of_mem_erase ha1)
    · ext a;simp only [mem_union,mem_erase,mem_sdiff]
      constructor
      · rintro (⟨hax,haU⟩ | ⟨haV,haU⟩)
        · exact ⟨hax,hUV haU⟩
        · exact ⟨fun h=>haU (h▸hxU),haV⟩
      · rintro ⟨hax,haV⟩
        by_cases haU : a∈U
        · exact Or.inl ⟨hax,haU⟩
        · exact Or.inr ⟨haV,haU⟩
    · intro e he ⟨⟨a,ha⟩,⟨b,hb⟩⟩
      rw [mem_inter,mem_erase] at ha;rw [mem_inter] at hb;have hecut : e∈edgeCut G U:=mem_filter.mpr ⟨he,⟨a,mem_inter.mpr ⟨ha.1,ha.2.2⟩⟩,⟨b,mem_inter.mpr hb⟩⟩;rw [hUcut,mem_insert,mem_singleton] at hecut
      have ha_in : a∈(f₀∩U)∪(f₁∩U):=by
        rcases hecut with rfl | rfl
        · exact mem_union_left _ (mem_inter.mpr ⟨ha.1,ha.2.2⟩)
        · exact mem_union_right _ (mem_inter.mpr ⟨ha.1,ha.2.2⟩)
      rw [hx_eq,mem_singleton] at ha_in;exact ha.2.1 ha_in
  have hbuild : ∀ (X' : Finset ℕ),X'⊆G.verts->2<=X'.card->2<=(G.verts \ X').card->edgeCut G X'={f₀,f₁}->(∀ c : ℕ → Fin 2,IsProperColoring
        ⟨X',G.edges.filter (· ⊆ X'),fun e he=>(mem_filter.mp he).2,fun e he=>G.edge_card e (mem_filter.mp he).1⟩ 2 c →
        ∀ a∈(f₀∩X')∪(f₁∩X'),∀ b∈(f₀∩X')∪(f₁∩X'),c a=c b) →
      (∀ c : ℕ → Fin 2,IsProperColoring
        ⟨G.verts \ X',G.edges.filter (· ⊆ G.verts \ X'),fun e he=>(mem_filter.mp he).2,fun e he=>G.edge_card e (mem_filter.mp he).1⟩ 2 c →
        (∀ a∈f₀∩(G.verts \ X'),∀ b∈f₀∩(G.verts \ X'),c a=c b) ∧
        (∀ a∈f₁∩(G.verts \ X'),∀ b∈f₁∩(G.verts \ X'),c a=c b) ∧
        (∀ a∈f₀∩(G.verts \ X'),∀ b∈f₁∩(G.verts \ X'),c a≠c b)) →
      ∃ (G₁ G₂ : Hypergraph),InC2 G₁∧InC2 G₂∧G₁.verts.card < G.verts.card∧G₂.verts.card < G.verts.card∧IsAdmissibleToftSplit G₁ G₂ G:=by
    intro X' hX'V hX'2 hY'2 hcut' hpatS hpatO;let Y' : Finset ℕ := G.verts \ X';let S₀ : Finset ℕ := f₀∩X';let S₁ : Finset ℕ := f₁∩X';let A₀ : Finset ℕ := f₀∩Y';let A₁ : Finset ℕ := f₁∩Y';let eNew : Finset ℕ := S₀∪S₁;have hS0_ne : S₀.Nonempty:=(mem_filter.mp (hcut'.symm▸mem_insert_self _ _)).2.1;have hS1_ne : S₁.Nonempty:=(mem_filter.mp (hcut'.symm▸mem_insert_of_mem (mem_singleton_self _))).2.1;have hA0_ne : A₀.Nonempty:=(mem_filter.mp (hcut'.symm▸mem_insert_self _ _)).2.2;have hA1_ne : A₁.Nonempty:=(mem_filter.mp (hcut'.symm▸mem_insert_of_mem (mem_singleton_self _))).2.2;have heNew_card : 2<=eNew.card:=htrace_ge2 X' hX'V hX'2 hY'2 hcut';have heNew_sub : eNew⊆X':=union_subset inter_subset_right inter_subset_right
    have heNew_not : eNew∉G.edges.filter (· ⊆ X'):=by
      intro hmem
      have hGX'_prop : IsProperSubhypergraph
          ⟨X',G.edges.filter (· ⊆ X'),fun e he=>(mem_filter.mp he).2,fun e he=>G.edge_card e (mem_filter.mp he).1⟩ G:=by
        refine ⟨⟨hX'V,filter_subset _ _⟩,Or.inl ?_⟩
        intro heq;obtain ⟨y,hy⟩:=card_pos.mp (by dsimp only [Y'];omega : 0 < Y'.card)
        rw [mem_sdiff,← heq] at hy;exact hy.2 hy.1
      rcases hG.1.2 _ hGX'_prop with ⟨c,hc⟩;rcases hc eNew hmem with ⟨a,ha,b,hb,hab⟩;exact hab (hpatS c hc a ha b hb)
    have hA_disj : Disjoint A₀ A₁:=by
      have hGY'_prop : IsProperSubhypergraph
          ⟨Y',G.edges.filter (· ⊆ Y'),fun e he=>(mem_filter.mp he).2,fun e he=>G.edge_card e (mem_filter.mp he).1⟩ G:=by
        refine ⟨⟨sdiff_subset,filter_subset _ _⟩,Or.inl ?_⟩
        intro heq;obtain ⟨x,hx⟩:=card_pos.mp (by omega : 0 < X'.card)
        have hxV:=hX'V hx;rw [← heq,mem_sdiff] at hxV;exact hxV.2 hx
      rcases hG.1.2 _ hGY'_prop with ⟨c,hc⟩;rw [disjoint_left];intro a ha0 ha1;exact (hpatO c hc).2.2 a ha0 a ha1 rfl
    have hA_ne : A₀≠A₁:=by
      intro heq;rcases hA0_ne with ⟨a,ha⟩;exact disjoint_left.mp hA_disj ha (heq▸ha)
    let v : ℕ := G.verts.sup id+1
    have hv_notG : v∉G.verts:=by
      intro hv;have hle : v<=G.verts.sup id:=le_sup (f:=id) hv;omega
    have hv_notY' : v∉Y':=fun h=>hv_notG (sdiff_subset h);have hv_notA0 : v∉A₀:=fun h=>hv_notY' (inter_subset_right h);have hv_notA1 : v∉A₁:=fun h=>hv_notY' (inter_subset_right h)
    let G₁ : Hypergraph :=
      { verts:=X'
        edges:=insert eNew (G.edges.filter (· ⊆ X'))
        edge_sub:=fun e he=>by
          rcases mem_insert.mp he with rfl | he'
          · exact heNew_sub
          · exact (mem_filter.mp he').2
        edge_card:=fun e he=>by
          rcases mem_insert.mp he with rfl | he'
          · exact heNew_card
          · exact G.edge_card e (mem_filter.mp he').1 }
    let G₂ : Hypergraph :=
      { verts:=insert v Y'
        edges:=insert (insert v A₀) (insert (insert v A₁) (G.edges.filter (· ⊆ Y')))
        edge_sub:=fun e he=>by
          rcases mem_insert.mp he with rfl | he1
          · exact Finset.insert_subset_insert v inter_subset_right
          · rcases mem_insert.mp he1 with rfl | he2
            · exact Finset.insert_subset_insert v inter_subset_right
            · exact (mem_filter.mp he2).2.trans (Finset.subset_insert v Y')
        edge_card:=fun e he=>by
          rcases mem_insert.mp he with rfl | he1
          · rw [card_insert_of_notMem hv_notA0];have:=card_pos.mpr hA0_ne;omega
          · rcases mem_insert.mp he1 with rfl | he2
            · rw [card_insert_of_notMem hv_notA1];have:=card_pos.mpr hA1_ne;omega
            · exact G.edge_card e (mem_filter.mp he2).1 }
    let Afun : Fin 2->Finset ℕ := fun i=>if i=0 then A₀ else A₁
    let Sfun : Fin 2->Finset ℕ := fun i=>if i=0 then S₀ else S₁
    have hToft : IsToftSplitK 2 G₁ G₂ G eNew v Afun Sfun:=by
      have hf0_eq : S₀∪A₀=f₀:=by
        ext a;simp only [S₀,A₀,Y',mem_union,mem_inter,mem_sdiff]
        constructor
        · rintro (⟨h,_⟩ | ⟨h,_⟩) <;> exact h
        · intro ha
          by_cases haX : a∈X'
          · exact Or.inl ⟨ha,haX⟩
          · exact Or.inr ⟨ha,G.edge_sub f₀ hf₀G ha,haX⟩
      have hf1_eq : S₁∪A₁=f₁:=by
        ext a;simp only [S₁,A₁,Y',mem_union,mem_inter,mem_sdiff]
        constructor
        · rintro (⟨h,_⟩ | ⟨h,_⟩) <;> exact h
        · intro ha
          by_cases haX : a∈X'
          · exact Or.inl ⟨ha,haX⟩
          · exact Or.inr ⟨ha,G.edge_sub f₁ hf₁G ha,haX⟩
      refine ⟨le_rfl,?_,mem_insert_self _ _,mem_insert_self _ _,?_,?_,?_,?_,?_,?_,?_⟩
      · rw [disjoint_left]
        intro a ha1 ha2;rcases mem_insert.mp ha2 with rfl | haY
        · exact hv_notG (hX'V ha1)
        · exact (mem_sdiff.mp haY).2 ha1
      · intro i j hij
        fin_cases i <;> fin_cases j <;> simp [Afun] at hij ⊢
        · exact (hA_ne hij).elim
        · exact (hA_ne hij.symm).elim
      · intro i;fin_cases i <;> simp [Afun,hv_notA0,hv_notA1,hA0_ne,hA1_ne]
      · ext f
        simp only [G₂,mem_filter,mem_insert,mem_image,mem_univ,true_and];constructor
        · rintro ⟨rfl | rfl | hfY,hvf⟩
          · exact ⟨0,rfl⟩
          · exact ⟨1,rfl⟩
          · exact absurd (hfY.2 hvf) hv_notY'
        · rintro ⟨i,rfl⟩
          fin_cases i
          · exact ⟨Or.inl rfl,mem_insert_self _ _⟩
          · exact ⟨Or.inr (Or.inl rfl),mem_insert_self _ _⟩
      · intro i;fin_cases i <;> simp [Sfun,eNew,hS0_ne,hS1_ne,subset_union_left,subset_union_right]
      · simp [Fin.univ_succ,Sfun,eNew]
      · simp only [G₁,G₂,erase_insert hv_notY']
        exact (Finset.union_sdiff_of_subset hX'V).symm
      · have hG1er : G₁.edges.erase eNew=G.edges.filter (· ⊆ X'):=erase_insert heNew_not
        have hG2nf : G₂.edges.filter (fun f=>v∉f)=G.edges.filter (· ⊆ Y'):=by
          ext f
          simp only [G₂,mem_filter,mem_insert];constructor
          · rintro ⟨rfl | rfl | hfY,hvf⟩
            · exact (hvf (mem_insert_self _ _)).elim
            · exact (hvf (mem_insert_self _ _)).elim
            · exact hfY
          · intro hfY
            exact ⟨Or.inr (Or.inr hfY),fun hvf=>hv_notY' (hfY.2 hvf)⟩
        rw [hG1er,hG2nf];ext f;simp only [mem_union,mem_filter,mem_image,mem_univ,true_and];constructor
        · intro hfG
          by_cases h1 : f⊆X'
          · exact Or.inl (Or.inl ⟨hfG,h1⟩)
          · by_cases h2 : f⊆Y'
            · exact Or.inl (Or.inr ⟨hfG,h2⟩)
            · right
              have hfcut : f∈edgeCut G X':=by
                rw [edgeCut,mem_filter];refine ⟨hfG,?_,?_⟩
                · rw [Finset.not_subset] at h2;rcases h2 with ⟨a,ha,haY⟩
                  have haX : a∈X':=by by_contra h;exact haY (mem_sdiff.mpr ⟨G.edge_sub f hfG ha,h⟩)
                  exact ⟨a,mem_inter.mpr ⟨ha,haX⟩⟩
                · rw [Finset.not_subset] at h1;rcases h1 with ⟨b,hb,hbX⟩
                  exact ⟨b,mem_inter.mpr ⟨hb,mem_sdiff.mpr ⟨G.edge_sub f hfG hb,hbX⟩⟩⟩
              rw [hcut',mem_insert,mem_singleton] at hfcut;rcases hfcut with rfl | rfl
              · exact ⟨0,by simp [Sfun,Afun,hf0_eq]⟩
              · exact ⟨1,by simp [Sfun,Afun,hf1_eq]⟩
        · rintro ((⟨hfG,_⟩ | ⟨hfG,_⟩) | ⟨i,rfl⟩)
          · exact hfG
          · exact hfG
          · fin_cases i
            · change S₀∪A₀∈G.edges;rw [hf0_eq];exact hf₀G
            · change S₁∪A₁∈G.edges;rw [hf1_eq];exact hf₁G
    have hG1_notcol : ¬ IsColorable G₁ 2:=by
      rintro ⟨c,hc⟩
      have hc' : IsProperColoring
          ⟨X',G.edges.filter (· ⊆ X'),fun e he=>(mem_filter.mp he).2,fun e he=>G.edge_card e (mem_filter.mp he).1⟩ 2 c :=
        fun e he=>hc e (mem_insert_of_mem he)
      rcases hc eNew (mem_insert_self _ _) with ⟨a,ha,b,hb,hab⟩;exact hab (hpatS c hc' a ha b hb)
    have hG2_notcol : ¬ IsColorable G₂ 2:=by
      rintro ⟨c,hc⟩
      have hc' : IsProperColoring
          ⟨Y',G.edges.filter (· ⊆ Y'),fun e he=>(mem_filter.mp he).2,fun e he=>G.edge_card e (mem_filter.mp he).1⟩ 2 c :=
        fun e he=>hc e (mem_insert_of_mem (mem_insert_of_mem he))
      obtain ⟨h0m,h1m,h01⟩:=hpatO c hc';rcases hc (insert v A₀) (mem_insert_self _ _) with ⟨x0,hx0,y0,hy0,hne0⟩
      obtain ⟨a0,ha0,ha0v⟩ : ∃ a∈A₀,c a≠c v:=by
        rcases mem_insert.mp hx0 with rfl | hx0'
        · rcases mem_insert.mp hy0 with rfl | hy0'
          · exact (hne0 rfl).elim
          · exact ⟨y0,hy0',hne0.symm⟩
        · rcases mem_insert.mp hy0 with rfl | hy0'
          · exact ⟨x0,hx0',hne0⟩
          · exact (hne0 (h0m x0 hx0' y0 hy0')).elim
      rcases hc (insert v A₁) (mem_insert_of_mem (mem_insert_self _ _)) with ⟨x1,hx1,y1,hy1,hne1⟩
      obtain ⟨a1,ha1,ha1v⟩ : ∃ a∈A₁,c a≠c v:=by
        rcases mem_insert.mp hx1 with rfl | hx1'
        · rcases mem_insert.mp hy1 with rfl | hy1'
          · exact (hne1 rfl).elim
          · exact ⟨y1,hy1',hne1.symm⟩
        · rcases mem_insert.mp hy1 with rfl | hy1'
          · exact ⟨x1,hx1',hne1⟩
          · exact (hne1 (h1m x1 hx1' y1 hy1')).elim
      have hfin2 : ∀ a b d : Fin 2,a≠d->b≠d->a=b:=by decide
      exact h01 a0 ha0 a1 ha1 (hfin2 (c a0) (c a1) (c v) ha0v ha1v)
    have hG1_no_iso : ∀ x∈G₁.verts,∃ f∈G₁.edges,x∈f:=by
      intro x hx;rcases critical_no_isolated hG.1 (hX'V hx) with ⟨f,hfG,hxf⟩;by_cases hfX : f⊆X'
      · exact ⟨f,mem_insert_of_mem (mem_filter.mpr ⟨hfG,hfX⟩),hxf⟩
      · have hfcut : f∈edgeCut G X':=by
          rw [edgeCut,mem_filter];refine ⟨hfG,⟨x,mem_inter.mpr ⟨hxf,hx⟩⟩,?_⟩;rw [Finset.not_subset] at hfX;rcases hfX with ⟨b,hb,hbX⟩;exact ⟨b,mem_inter.mpr ⟨hb,mem_sdiff.mpr ⟨G.edge_sub f hfG hb,hbX⟩⟩⟩
        rw [hcut',mem_insert,mem_singleton] at hfcut;refine ⟨eNew,mem_insert_self _ _,?_⟩;rcases hfcut with rfl | rfl
        · exact mem_union_left _ (mem_inter.mpr ⟨hxf,hx⟩)
        · exact mem_union_right _ (mem_inter.mpr ⟨hxf,hx⟩)
    have hG2_no_iso : ∀ y∈G₂.verts,∃ f∈G₂.edges,y∈f:=by
      intro y hy;rcases mem_insert.mp hy with rfl | hyY
      · exact ⟨insert v A₀,mem_insert_self _ _,mem_insert_self _ _⟩
      · rcases critical_no_isolated hG.1 (sdiff_subset hyY) with ⟨f,hfG,hyf⟩
        by_cases hfY : f⊆Y'
        · exact ⟨f,mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr ⟨hfG,hfY⟩)),hyf⟩
        · have hfcut : f∈edgeCut G X':=by
            rw [edgeCut,mem_filter];refine ⟨hfG,?_,⟨y,mem_inter.mpr ⟨hyf,hyY⟩⟩⟩;rw [Finset.not_subset] at hfY;rcases hfY with ⟨a,ha,haY⟩;have haX : a∈X':=by by_contra h;exact haY (mem_sdiff.mpr ⟨G.edge_sub f hfG ha,h⟩)
            exact ⟨a,mem_inter.mpr ⟨ha,haX⟩⟩
          rw [hcut',mem_insert,mem_singleton] at hfcut;rcases hfcut with rfl | rfl
          · exact ⟨insert v A₀,mem_insert_self _ _,mem_insert_of_mem (mem_inter.mpr ⟨hyf,hyY⟩)⟩
          · exact ⟨insert v A₁,mem_insert_of_mem (mem_insert_self _ _),mem_insert_of_mem (mem_inter.mpr ⟨hyf,hyY⟩)⟩
    have hG1_crit : IsCritical G₁ 2:=by
      refine ⟨hG1_notcol,fun H hH => ?_⟩
      have hE_ne : H.edges≠G₁.edges:=by
        intro hEeq;rcases hH.2 with hVne | hEne
        · apply hVne;apply Finset.Subset.antisymm hH.1.1
          intro x hx;rcases hG1_no_iso x hx with ⟨f,hf,hxf⟩;exact H.edge_sub f (hEeq.symm▸hf) hxf
        · exact hEne hEeq
      obtain ⟨f,hfG1,hfH⟩:=exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hH.1.2,hE_ne⟩);have hsub : IsSubhypergraph H (delEdge G₁ f):=⟨hH.1.1,fun g hg=>mem_erase.mpr ⟨fun h=>hfH (h▸hg),hH.1.2 hg⟩⟩;apply colorable_mono hsub;rcases mem_insert.mp hfG1 with rfl | hfX
      ·
        have hGX'_prop : IsProperSubhypergraph
            ⟨X',G.edges.filter (· ⊆ X'),fun e he=>(mem_filter.mp he).2,fun e he=>G.edge_card e (mem_filter.mp he).1⟩ G:=by
          refine ⟨⟨hX'V,filter_subset _ _⟩,Or.inl ?_⟩
          intro heq;obtain ⟨y,hy⟩:=card_pos.mp (by dsimp only [Y'];omega : 0 < Y'.card)
          rw [mem_sdiff,← heq] at hy;exact hy.2 hy.1
        rcases hG.1.2 _ hGX'_prop with ⟨c,hc⟩;refine ⟨c,fun g hg => ?_⟩
        have hg_er : g∈G.edges.filter (· ⊆ X'):=by
          have:=erase_insert heNew_not;rw [← this];exact hg
        exact hc g hg_er
      ·
        rcases delEdge_colorable hG.1 (mem_filter.mp hfX).1 with ⟨c,hc⟩;refine ⟨c,fun g hg => ?_⟩;have hg1 : g∈G₁.edges:=mem_of_mem_erase hg;have hgf : g≠f:=(mem_erase.mp hg).1;rcases mem_insert.mp hg1 with rfl | hgX
        ·
          by_contra hmono
          push Not at hmono
          have hcY : IsProperColoring
              ⟨Y',G.edges.filter (· ⊆ Y'),fun e he=>(mem_filter.mp he).2,fun e he=>G.edge_card e (mem_filter.mp he).1⟩ 2 c:=by
            intro e he;have heG : e∈G.edges:=(mem_filter.mp he).1
            have hef : e≠f:=by
              intro heq;subst heq;have hcard:=G.edge_card e heG;obtain ⟨z,hz⟩:=card_pos.mp (by omega : 0 < e.card)
              exact (mem_sdiff.mp ((mem_filter.mp he).2 hz)).2 ((mem_filter.mp hfX).2 hz)
            exact hc e (mem_erase.mpr ⟨hef,heG⟩)
          obtain ⟨h0m,h1m,h01⟩:=hpatO c hcY;rcases hS0_ne with ⟨s0,hs0⟩
          have hf0_ne : f₀≠f:=fun heq=>by
            rcases hA0_ne with ⟨a0,ha0⟩
            exact (mem_sdiff.mp (mem_inter.mp ha0).2).2
              ((mem_filter.mp hfX).2 (heq▸(mem_inter.mp ha0).1))
          have hf1_ne : f₁≠f:=fun heq=>by
            rcases hA1_ne with ⟨a1,ha1⟩
            exact (mem_sdiff.mp (mem_inter.mp ha1).2).2
              ((mem_filter.mp hfX).2 (heq▸(mem_inter.mp ha1).1))
          rcases hc f₀ (mem_erase.mpr ⟨hf0_ne,hf₀G⟩) with ⟨x0,hx0,y0,hy0,hne0⟩
          obtain ⟨a0,ha0,ha0s⟩ : ∃ a∈A₀,c a≠c s0:=by
            by_cases hcx : c x0=c s0
            · have hcy : c y0≠c s0:=fun h=>hne0 (hcx.trans h.symm)
              have hy0Y : y0∈Y':=mem_sdiff.mpr ⟨G.edge_sub f₀ hf₀G hy0,fun hy0X =>
                hcy (hmono y0 (mem_union_left _ (mem_inter.mpr ⟨hy0,hy0X⟩))
                  s0 (mem_union_left _ hs0))⟩
              exact ⟨y0,mem_inter.mpr ⟨hy0,hy0Y⟩,hcy⟩
            · have hx0Y : x0∈Y':=mem_sdiff.mpr ⟨G.edge_sub f₀ hf₀G hx0,fun hx0X =>
                hcx (hmono x0 (mem_union_left _ (mem_inter.mpr ⟨hx0,hx0X⟩))
                  s0 (mem_union_left _ hs0))⟩
              exact ⟨x0,mem_inter.mpr ⟨hx0,hx0Y⟩,hcx⟩
          rcases hc f₁ (mem_erase.mpr ⟨hf1_ne,hf₁G⟩) with ⟨x1,hx1,y1,hy1,hne1⟩
          obtain ⟨a1,ha1,ha1s⟩ : ∃ a∈A₁,c a≠c s0:=by
            by_cases hcx : c x1=c s0
            · have hcy : c y1≠c s0:=fun h=>hne1 (hcx.trans h.symm)
              have hy1Y : y1∈Y':=mem_sdiff.mpr ⟨G.edge_sub f₁ hf₁G hy1,fun hy1X =>
                hcy (hmono y1 (mem_union_right _ (mem_inter.mpr ⟨hy1,hy1X⟩))
                  s0 (mem_union_left _ hs0))⟩
              exact ⟨y1,mem_inter.mpr ⟨hy1,hy1Y⟩,hcy⟩
            · have hx1Y : x1∈Y':=mem_sdiff.mpr ⟨G.edge_sub f₁ hf₁G hx1,fun hx1X =>
                hcx (hmono x1 (mem_union_right _ (mem_inter.mpr ⟨hx1,hx1X⟩))
                  s0 (mem_union_left _ hs0))⟩
              exact ⟨x1,mem_inter.mpr ⟨hx1,hx1Y⟩,hcx⟩
          have hfin2 : ∀ a b d : Fin 2,a≠d->b≠d->a=b:=by decide
          exact h01 a0 ha0 a1 ha1 (hfin2 (c a0) (c a1) (c s0) ha0s ha1s)
        · exact hc g (mem_erase.mpr ⟨hgf,(mem_filter.mp hgX).1⟩)
    have hG2_crit : IsCritical G₂ 2:=by
      refine ⟨hG2_notcol,fun H hH => ?_⟩
      have hE_ne : H.edges≠G₂.edges:=by
        intro hEeq;rcases hH.2 with hVne | hEne
        · apply hVne;apply Finset.Subset.antisymm hH.1.1
          intro y hy;rcases hG2_no_iso y hy with ⟨f,hf,hyf⟩;exact H.edge_sub f (hEeq.symm▸hf) hyf
        · exact hEne hEeq
      obtain ⟨f,hfG2,hfH⟩:=exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hH.1.2,hE_ne⟩);have hsub : IsSubhypergraph H (delEdge G₂ f):=⟨hH.1.1,fun g hg=>mem_erase.mpr ⟨fun h=>hfH (h▸hg),hH.1.2 hg⟩⟩;apply colorable_mono hsub;rcases mem_insert.mp hfG2 with rfl | hf12
      ·
        have hGY'_prop : IsProperSubhypergraph
            ⟨Y',G.edges.filter (· ⊆ Y'),fun e he=>(mem_filter.mp he).2,fun e he=>G.edge_card e (mem_filter.mp he).1⟩ G:=by
          refine ⟨⟨sdiff_subset,filter_subset _ _⟩,Or.inl ?_⟩
          intro heq;obtain ⟨x,hx⟩:=card_pos.mp (by omega : 0 < X'.card)
          have hxV:=hX'V hx;rw [← heq,mem_sdiff] at hxV;exact hxV.2 hx
        rcases hG.1.2 _ hGY'_prop with ⟨c,hc⟩;rcases hA0_ne with ⟨a0,ha0⟩;rcases hA1_ne with ⟨a1,ha1⟩;let c' : ℕ → Fin 2:=fun z=>if z=v then c a0 else c z;refine ⟨c',fun g hg => ?_⟩;have hgf : g≠insert v A₀:=(mem_erase.mp hg).1;have hg2 : g∈G₂.edges:=mem_of_mem_erase hg;rcases mem_insert.mp hg2 with rfl | hg12
        · exact (hgf rfl).elim
        · rcases mem_insert.mp hg12 with rfl | hgY
          · have ha1v : a1≠v:=fun h=>hv_notA1 (h▸ha1)
            exact ⟨v,mem_insert_self _ _,a1,mem_insert_of_mem ha1,
              by simp [c',ha1v,(hpatO c hc).2.2 a0 ha0 a1 ha1]⟩
          · rcases hc g hgY with ⟨x,hx,y,hy,hxy⟩
            have hxv : x≠v:=fun h=>hv_notY' (h▸(mem_filter.mp hgY).2 hx);have hyv : y≠v:=fun h=>hv_notY' (h▸(mem_filter.mp hgY).2 hy);exact ⟨x,hx,y,hy,by simp [c',hxv,hyv,hxy]⟩
      · rcases mem_insert.mp hf12 with rfl | hfY
        ·
          have hGY'_prop : IsProperSubhypergraph
              ⟨Y',G.edges.filter (· ⊆ Y'),fun e he=>(mem_filter.mp he).2,fun e he=>G.edge_card e (mem_filter.mp he).1⟩ G:=by
            refine ⟨⟨sdiff_subset,filter_subset _ _⟩,Or.inl ?_⟩
            intro heq;obtain ⟨x,hx⟩:=card_pos.mp (by omega : 0 < X'.card)
            have hxV:=hX'V hx;rw [← heq,mem_sdiff] at hxV;exact hxV.2 hx
          rcases hG.1.2 _ hGY'_prop with ⟨c,hc⟩;rcases hA0_ne with ⟨a0,ha0⟩;rcases hA1_ne with ⟨a1,ha1⟩;let c' : ℕ → Fin 2:=fun z=>if z=v then c a1 else c z;refine ⟨c',fun g hg => ?_⟩;have hgf : g≠insert v A₁:=(mem_erase.mp hg).1;have hg2 : g∈G₂.edges:=mem_of_mem_erase hg;rcases mem_insert.mp hg2 with rfl | hg12
          · have ha0v : a0≠v:=fun h=>hv_notA0 (h▸ha0)
            exact ⟨v,mem_insert_self _ _,a0,mem_insert_of_mem ha0,
              by simp [c',ha0v,((hpatO c hc).2.2 a0 ha0 a1 ha1).symm]⟩
          · rcases mem_insert.mp hg12 with rfl | hgY
            · exact (hgf rfl).elim
            · rcases hc g hgY with ⟨x,hx,y,hy,hxy⟩
              have hxv : x≠v:=fun h=>hv_notY' (h▸(mem_filter.mp hgY).2 hx);have hyv : y≠v:=fun h=>hv_notY' (h▸(mem_filter.mp hgY).2 hy);exact ⟨x,hx,y,hy,by simp [c',hxv,hyv,hxy]⟩
        ·
          rcases delEdge_colorable hG.1 (mem_filter.mp hfY).1 with ⟨c,hc⟩
          have hcX : IsProperColoring
              ⟨X',G.edges.filter (· ⊆ X'),fun e he=>(mem_filter.mp he).2,fun e he=>G.edge_card e (mem_filter.mp he).1⟩ 2 c:=by
            intro e he;have heG : e∈G.edges:=(mem_filter.mp he).1
            have hef : e≠f:=by
              intro heq;subst heq;have hcard:=G.edge_card e heG;obtain ⟨z,hz⟩:=card_pos.mp (by omega : 0 < e.card)
              exact (mem_sdiff.mp ((mem_filter.mp hfY).2 hz)).2 ((mem_filter.mp he).2 hz)
            exact hc e (mem_erase.mpr ⟨hef,heG⟩)
          rcases hS0_ne with ⟨s0,hs0⟩;let c' : ℕ → Fin 2:=fun z=>if z=v then c s0 else c z;refine ⟨c',fun g hg => ?_⟩;have hgf : g≠f:=(mem_erase.mp hg).1;have hg2 : g∈G₂.edges:=mem_of_mem_erase hg;rcases mem_insert.mp hg2 with rfl | hg12
          · have hf0_ne : f₀≠f:=fun heq=>by
              exact (mem_sdiff.mp ((mem_filter.mp hfY).2 (heq▸(mem_inter.mp hs0).1))).2
                (mem_inter.mp hs0).2
            rcases hc f₀ (mem_erase.mpr ⟨hf0_ne,hf₀G⟩) with ⟨x0,hx0,y0,hy0,hne0⟩
            obtain ⟨a0,ha0,ha0s⟩ : ∃ a∈A₀,c a≠c s0:=by
              by_cases hcx : c x0=c s0
              · have hcy : c y0≠c s0:=fun h=>hne0 (hcx.trans h.symm)
                have hy0Y : y0∈Y':=mem_sdiff.mpr ⟨G.edge_sub f₀ hf₀G hy0,fun hy0X =>
                  hcy (hpatS c hcX y0 (mem_union_left _ (mem_inter.mpr ⟨hy0,hy0X⟩))
                    s0 (mem_union_left _ hs0))⟩
                exact ⟨y0,mem_inter.mpr ⟨hy0,hy0Y⟩,hcy⟩
              · have hx0Y : x0∈Y':=mem_sdiff.mpr ⟨G.edge_sub f₀ hf₀G hx0,fun hx0X =>
                  hcx (hpatS c hcX x0 (mem_union_left _ (mem_inter.mpr ⟨hx0,hx0X⟩))
                    s0 (mem_union_left _ hs0))⟩
                exact ⟨x0,mem_inter.mpr ⟨hx0,hx0Y⟩,hcx⟩
            have ha0v : a0≠v:=fun h=>hv_notA0 (h▸ha0);exact ⟨v,mem_insert_self _ _,a0,mem_insert_of_mem ha0,by simp [c',ha0v,ha0s.symm]⟩
          · rcases mem_insert.mp hg12 with rfl | hgY
            · have hf1_ne : f₁≠f:=fun heq=>by
                rcases hS1_ne with ⟨s1,hs1⟩
                exact (mem_sdiff.mp ((mem_filter.mp hfY).2 (heq▸(mem_inter.mp hs1).1))).2
                  (mem_inter.mp hs1).2
              rcases hc f₁ (mem_erase.mpr ⟨hf1_ne,hf₁G⟩) with ⟨x1,hx1,y1,hy1,hne1⟩
              obtain ⟨a1,ha1,ha1s⟩ : ∃ a∈A₁,c a≠c s0:=by
                by_cases hcx : c x1=c s0
                · have hcy : c y1≠c s0:=fun h=>hne1 (hcx.trans h.symm)
                  have hy1Y : y1∈Y':=mem_sdiff.mpr ⟨G.edge_sub f₁ hf₁G hy1,fun hy1X =>
                    hcy (hpatS c hcX y1 (mem_union_right _ (mem_inter.mpr ⟨hy1,hy1X⟩))
                      s0 (mem_union_left _ hs0))⟩
                  exact ⟨y1,mem_inter.mpr ⟨hy1,hy1Y⟩,hcy⟩
                · have hx1Y : x1∈Y':=mem_sdiff.mpr ⟨G.edge_sub f₁ hf₁G hx1,fun hx1X =>
                    hcx (hpatS c hcX x1 (mem_union_right _ (mem_inter.mpr ⟨hx1,hx1X⟩))
                      s0 (mem_union_left _ hs0))⟩
                  exact ⟨x1,mem_inter.mpr ⟨hx1,hx1Y⟩,hcx⟩
              have ha1v : a1≠v:=fun h=>hv_notA1 (h▸ha1);exact ⟨v,mem_insert_self _ _,a1,mem_insert_of_mem ha1,by simp [c',ha1v,ha1s.symm]⟩
            · rcases hc g (mem_erase.mpr ⟨hgf,(mem_filter.mp hgY).1⟩) with ⟨x,hx,y,hy,hxy⟩
              have hxv : x≠v:=fun h=>hv_notY' (h▸(mem_filter.mp hgY).2 hx);have hyv : y≠v:=fun h=>hv_notY' (h▸(mem_filter.mp hgY).2 hy);exact ⟨x,hx,y,hy,by simp [c',hxv,hyv,hxy]⟩
    have hG1_lam : MaxLocalEdgeConnLe G₁ 2:=by
      intro x hx y hy hxy;rcases hG.2 x (hX'V hx) y (hX'V hy) hxy with ⟨Z,hZV,hxZ,hyZ,hcutZ⟩;let U : Finset ℕ := Z∩X';have hU : U⊆G₁.verts:=inter_subset_right;have htr:=(toftSplit_cut_transfer hG1_crit hG2_crit hToft hU).1 Z hZV rfl;have hdel:=edgeCut_delEdge_card G₁ (U:=U) (mem_insert_self _ _);set p:=(Finset.univ.filter (fun i : Fin 2=>Sfun i⊆U)).card;set q:=(Finset.univ.filter (fun i : Fin 2=>Sfun i⊆G₁.verts \ U)).card
      have hp_le : p<=2:=by
        have:=Finset.card_filter_le (Finset.univ : Finset (Fin 2)) (fun i=>Sfun i⊆U);simpa using this
      have hq_le : q<=2:=by
        have:=Finset.card_filter_le (Finset.univ : Finset (Fin 2)) (fun i=>Sfun i⊆G₁.verts \ U);simpa using this
      have hcut1_le : (edgeCut G₁ U).card<=2:=by
        by_cases hsp : Splits G₁.verts U eNew
        · rw [if_pos hsp] at hdel
          have hp_lt : p < 2:=by
            by_contra hge
            have hcard2 : (Finset.univ.filter (fun i : Fin 2=>Sfun i⊆U)).card =
                (Finset.univ : Finset (Fin 2)).card:=by simp;omega
            have hall:=eq_of_subset_of_card_le (filter_subset _ _) (le_of_eq hcard2.symm);have h0m : (0 : Fin 2)∈Finset.univ.filter (fun i : Fin 2=>Sfun i⊆U):=hall.symm▸mem_univ 0;have h1m : (1 : Fin 2)∈Finset.univ.filter (fun i : Fin 2=>Sfun i⊆U):=hall.symm▸mem_univ 1;have h0 : Sfun 0⊆U:=(mem_filter.mp h0m).2;have h1 : Sfun 1⊆U:=(mem_filter.mp h1m).2;exact (not_splits_iff heNew_sub).mpr (Or.inl (union_subset h0 h1)) hsp
          have hq_lt : q < 2:=by
            by_contra hge
            have hcard2 : (Finset.univ.filter (fun i : Fin 2=>Sfun i⊆G₁.verts \ U)).card =
                (Finset.univ : Finset (Fin 2)).card:=by simp;omega
            have hall:=eq_of_subset_of_card_le (filter_subset _ _) (le_of_eq hcard2.symm);have h0m : (0 : Fin 2)∈Finset.univ.filter (fun i : Fin 2=>Sfun i⊆G₁.verts \ U):=hall.symm▸mem_univ 0;have h1m : (1 : Fin 2)∈Finset.univ.filter (fun i : Fin 2=>Sfun i⊆G₁.verts \ U):=hall.symm▸mem_univ 1;have h0 : Sfun 0⊆G₁.verts \ U:=(mem_filter.mp h0m).2;have h1 : Sfun 1⊆G₁.verts \ U:=(mem_filter.mp h1m).2;exact (not_splits_iff heNew_sub).mpr (Or.inr (union_subset h0 h1)) hsp
          omega
        · rw [if_neg hsp,add_zero] at hdel;omega
      exact ⟨U,hU,mem_inter.mpr ⟨hxZ,hx⟩,fun hyU=>hyZ (mem_inter.mp hyU).1,hcut1_le⟩
    have hG2_lam : MaxLocalEdgeConnLe G₂ 2:=by
      have hcut_v : (edgeCut G₂ {v}).card<=2:=by
        have hsub : edgeCut G₂ {v}⊆{insert v A₀,insert v A₁}:=by
          intro f hf;rcases mem_filter.mp hf with ⟨hf2,⟨z,hz⟩,_⟩;rw [mem_inter,mem_singleton] at hz;have hvf : v∈f:=hz.2▸hz.1;rcases mem_insert.mp hf2 with rfl | hf12
          · exact mem_insert_self _ _
          · rcases mem_insert.mp hf12 with rfl | hfY
            · exact mem_insert_of_mem (mem_singleton_self _)
            · exact absurd ((mem_filter.mp hfY).2 hvf) hv_notY'
        exact le_trans (card_le_card hsub) card_le_two
      intro x hx y hy hxy;rcases mem_insert.mp hx with rfl | hxY
      · exact ⟨{v},Finset.singleton_subset_iff.mpr (mem_insert_self _ _),mem_singleton_self v,by simp [Ne.symm hxy],hcut_v⟩
      · rcases mem_insert.mp hy with rfl | hyY
        · refine ⟨G₂.verts \ {v},sdiff_subset,mem_sdiff.mpr ⟨mem_insert_of_mem hxY,by simp [hxy]⟩,fun h=>(mem_sdiff.mp h).2 (mem_singleton_self v),?_⟩
          rw [edgeCut_symm G₂ (Finset.singleton_subset_iff.mpr (mem_insert_self _ _))];exact hcut_v
        ·
          rcases hG.2 x (sdiff_subset hxY) y (sdiff_subset hyY) hxy with ⟨Z,hZV,hxZ,hyZ,hcutZ⟩;let W : Finset ℕ := Z∩Y';have hWY : W⊆Y':=inter_subset_right
          have hW_er : W⊆G₂.verts.erase v:=by
            simpa [G₂,erase_insert hv_notY'] using hWY
          have hmin : ∀ U⊆G.verts,U.Nonempty->(G.verts \ U).Nonempty->(edgeCut G Y').card<=(edgeCut G U).card:=by
            intro U hUV hU hUc;rw [edgeCut_symm G hX'V,hcut'];have h2 : ({f₀,f₁} : Finset (Finset ℕ)).card=2:=card_pair hfne;rw [h2];exact critical_cut_ge (by omega) hG.1 hUV hU hUc
          have hcontr:=contraction_min_cut sdiff_subset
            (card_pos.mp (by dsimp only [Y'];omega : 0 < Y'.card))
            (by rw [Finset.sdiff_sdiff_eq_self hX'V];exact card_pos.mp (by omega : 0 < X'.card))
            hmin hWY hZV rfl
          have hcut_W_le : (edgeCut G W).card<=2∨(edgeCut G (W∪(G.verts \ Y'))).card<=2:=by
            have : min (edgeCut G W).card (edgeCut G (W∪(G.verts \ Y'))).card<=2:=le_trans hcontr hcutZ;omega
          rcases hcut_W_le with h1 | h2
          · refine ⟨W,hWY.trans (Finset.subset_insert v Y'),mem_inter.mpr ⟨hxZ,hxY⟩,fun hyW=>hyZ (mem_inter.mp hyW).1,?_⟩
            rw [← toftSplit_edgeCut_sub_G2 hToft hW_er];exact h1
          · let Wc : Finset ℕ := Y' \ W
            have hWc_er : Wc⊆G₂.verts.erase v:=by
              rw [show G₂.verts.erase v=Y' from erase_insert hv_notY'];exact sdiff_subset
            have hcomp : G.verts \ (W∪(G.verts \ Y'))=Wc:=by
              ext a;simp only [Wc,mem_sdiff,mem_union]
              constructor
              · rintro ⟨haG,hnot⟩
                refine ⟨?_,fun haW=>hnot (Or.inl haW)⟩
                by_contra haY;exact hnot (Or.inr ⟨haG,haY⟩)
              · rintro ⟨haY,haW⟩
                refine ⟨sdiff_subset haY,?_⟩
                rintro (h | ⟨_,h⟩) <;> [exact haW h;exact h haY]
            have hcut_Wc : (edgeCut G Wc).card<=2:=by
              rw [← hcomp,edgeCut_symm G (union_subset (hWY.trans sdiff_subset) sdiff_subset)];exact h2
            refine ⟨G₂.verts \ Wc,sdiff_subset,mem_sdiff.mpr ⟨mem_insert_of_mem hxY,fun h=>(mem_sdiff.mp h).2 (mem_inter.mpr ⟨hxZ,hxY⟩)⟩,fun h=>(mem_sdiff.mp h).2 (mem_sdiff.mpr ⟨hyY,fun hyW=>hyZ (mem_inter.mp hyW).1⟩),?_⟩
            rw [edgeCut_symm G₂ (hWc_er.trans (erase_subset _ _)),← toftSplit_edgeCut_sub_G2 hToft hWc_er];exact hcut_Wc
    have hInC2_1 : InC2 G₁:=⟨hG1_crit,hG1_lam⟩;have hInC2_2 : InC2 G₂:=⟨hG2_crit,hG2_lam⟩;have hAdm : IsAdmissibleSplit G₁ (Sfun 0) (Sfun 1):=(toftSplit_admissible_iff hInC2_1 hInC2_2 hToft).mp hG;have hV_sum : X'.card+Y'.card=G.verts.card:=by have:=Finset.card_sdiff_add_card_eq_card hX'V;dsimp only [Y'];omega
    have hV1_lt : G₁.verts.card < G.verts.card:=by dsimp only [G₁,Y'] at hV_sum ⊢;omega
    have hV2_lt : G₂.verts.card < G.verts.card:=by
      dsimp only [G₂];rw [card_insert_of_notMem hv_notY'];omega
    exact ⟨G₁,G₂,hInC2_1,hInC2_2,hV1_lt,hV2_lt,eNew,v,Afun,Sfun,hToft,hAdm⟩
  have hno_F_X : ∀ cX : ℕ → Fin 2,IsProperColoring GX 2 cX->(∀ a∈f₀∩X,∀ b∈f₀∩X,cX a=cX b)∧(∀ a∈f₁∩X,∀ b∈f₁∩X,cX a=cX b):=by
    intro cX hcX;rcases hGY_col with ⟨cY,hcY⟩;constructor
    · by_contra h;push Not at h
      rcases h with ⟨a,ha,b,hb,hab⟩;rcases (mem_filter.mp hf₁_cut).2.1 with ⟨x1,hx1⟩;rcases (mem_filter.mp hf₁_cut).2.2 with ⟨y1,hy1⟩;let σ : Equiv.Perm (Fin 2):=if cY y1=cX x1 then Equiv.swap 0 1 else Equiv.refl _
      have hne1 : σ (cY y1)≠cX x1:=by
        dsimp only [σ];split_ifs with heq
        · rw [heq];generalize cX x1 = α;fin_cases α <;> decide
        · exact heq
      apply hcombine_bad cX (σ ∘ cY) hcX ((colorable_iff_perm σ).mpr hcY)
      exact ⟨⟨a,(mem_inter.mp ha).1,b,(mem_inter.mp hb).1,
          by simp [(mem_inter.mp ha).2,(mem_inter.mp hb).2,hab]⟩,
        ⟨x1,(mem_inter.mp hx1).1,y1,(mem_inter.mp hy1).1,
          by simp [(mem_inter.mp hx1).2,(mem_sdiff.mp (mem_inter.mp hy1).2).2,hne1.symm]⟩⟩
    · by_contra h;push Not at h
      rcases h with ⟨a,ha,b,hb,hab⟩;rcases (mem_filter.mp hf₀_cut).2.1 with ⟨x0,hx0⟩;rcases (mem_filter.mp hf₀_cut).2.2 with ⟨y0,hy0⟩;let σ : Equiv.Perm (Fin 2):=if cY y0=cX x0 then Equiv.swap 0 1 else Equiv.refl _
      have hne0 : σ (cY y0)≠cX x0:=by
        dsimp only [σ];split_ifs with heq
        · rw [heq];generalize cX x0 = α;fin_cases α <;> decide
        · exact heq
      apply hcombine_bad cX (σ ∘ cY) hcX ((colorable_iff_perm σ).mpr hcY)
      exact ⟨⟨x0,(mem_inter.mp hx0).1,y0,(mem_inter.mp hy0).1,
          by simp [(mem_inter.mp hx0).2,(mem_sdiff.mp (mem_inter.mp hy0).2).2,hne0.symm]⟩,
        ⟨a,(mem_inter.mp ha).1,b,(mem_inter.mp hb).1,
          by simp [(mem_inter.mp ha).2,(mem_inter.mp hb).2,hab]⟩⟩
  have hno_F_Y : ∀ cY : ℕ → Fin 2,IsProperColoring GY 2 cY->(∀ a∈f₀∩Y,∀ b∈f₀∩Y,cY a=cY b)∧(∀ a∈f₁∩Y,∀ b∈f₁∩Y,cY a=cY b):=by
    intro cY hcY;rcases hGX_col with ⟨cX,hcX⟩;constructor
    · by_contra h;push Not at h
      rcases h with ⟨a,ha,b,hb,hab⟩;rcases (mem_filter.mp hf₁_cut).2.1 with ⟨x1,hx1⟩;rcases (mem_filter.mp hf₁_cut).2.2 with ⟨y1,hy1⟩;let σ : Equiv.Perm (Fin 2):=if cX x1=cY y1 then Equiv.swap 0 1 else Equiv.refl _
      have hne1 : σ (cX x1)≠cY y1:=by
        dsimp only [σ];split_ifs with heq
        · rw [heq];generalize cY y1 = α;fin_cases α <;> decide
        · exact heq
      apply hcombine_bad (σ ∘ cX) cY ((colorable_iff_perm σ).mpr hcX) hcY
      exact ⟨⟨a,(mem_inter.mp ha).1,b,(mem_inter.mp hb).1,
          by simp [(mem_sdiff.mp (mem_inter.mp ha).2).2,(mem_sdiff.mp (mem_inter.mp hb).2).2,hab]⟩,
        ⟨x1,(mem_inter.mp hx1).1,y1,(mem_inter.mp hy1).1,
          by simp [(mem_inter.mp hx1).2,(mem_sdiff.mp (mem_inter.mp hy1).2).2,hne1]⟩⟩
    · by_contra h;push Not at h
      rcases h with ⟨a,ha,b,hb,hab⟩;rcases (mem_filter.mp hf₀_cut).2.1 with ⟨x0,hx0⟩;rcases (mem_filter.mp hf₀_cut).2.2 with ⟨y0,hy0⟩;let σ : Equiv.Perm (Fin 2):=if cX x0=cY y0 then Equiv.swap 0 1 else Equiv.refl _
      have hne0 : σ (cX x0)≠cY y0:=by
        dsimp only [σ];split_ifs with heq
        · rw [heq];generalize cY y0 = α;fin_cases α <;> decide
        · exact heq
      apply hcombine_bad (σ ∘ cX) cY ((colorable_iff_perm σ).mpr hcX) hcY
      exact ⟨⟨x0,(mem_inter.mp hx0).1,y0,(mem_inter.mp hy0).1,
          by simp [(mem_inter.mp hx0).2,(mem_sdiff.mp (mem_inter.mp hy0).2).2,hne0]⟩,
        ⟨a,(mem_inter.mp ha).1,b,(mem_inter.mp hb).1,
          by simp [(mem_sdiff.mp (mem_inter.mp ha).2).2,(mem_sdiff.mp (mem_inter.mp hb).2).2,hab]⟩⟩
  rcases (mem_filter.mp hf₀_cut).2.1 with ⟨x0,hx0⟩;rcases (mem_filter.mp hf₁_cut).2.1 with ⟨x1,hx1⟩;rcases (mem_filter.mp hf₀_cut).2.2 with ⟨y0,hy0⟩;rcases (mem_filter.mp hf₁_cut).2.2 with ⟨y1,hy1⟩
  have hnot_same_pat : ∀ cX cY : ℕ → Fin 2,IsProperColoring GX 2 cX->IsProperColoring GY 2 cY->(cX x0=cX x1↔cY y0≠cY y1):=by
    intro cX cY hcX hcY;constructor
    · intro hXeq hYeq
      let σ : Equiv.Perm (Fin 2):=if cY y0=cX x0 then Equiv.swap 0 1 else Equiv.refl _
      have h0 : σ (cY y0)≠cX x0:=by
        dsimp only [σ];split_ifs with heq
        · rw [heq];generalize cX x0 = α;fin_cases α <;> decide
        · exact heq
      have h1 : σ (cY y1)≠cX x1:=by rw [← hYeq,← hXeq];exact h0
      apply hcombine_bad cX (σ ∘ cY) hcX ((colorable_iff_perm σ).mpr hcY)
      exact ⟨⟨x0,(mem_inter.mp hx0).1,y0,(mem_inter.mp hy0).1,
          by simp [(mem_inter.mp hx0).2,(mem_sdiff.mp (mem_inter.mp hy0).2).2,h0.symm]⟩,
        ⟨x1,(mem_inter.mp hx1).1,y1,(mem_inter.mp hy1).1,
          by simp [(mem_inter.mp hx1).2,(mem_sdiff.mp (mem_inter.mp hy1).2).2,h1.symm]⟩⟩
    · intro hYne
      by_contra hXne
      let σ : Equiv.Perm (Fin 2):=if cY y0=cX x0 then Equiv.swap 0 1 else Equiv.refl _
      have h0 : σ (cY y0)≠cX x0:=by
        dsimp only [σ];split_ifs with heq
        · rw [heq];generalize cX x0 = α;fin_cases α <;> decide
        · exact heq
      have h1 : σ (cY y1)≠cX x1:=by
        have hσne : σ (cY y0) ≠ σ (cY y1):=fun h=>hYne (σ.injective h);have hfin2 : ∀ a b c d : Fin 2,a≠b->c≠d->a≠c->b≠d:=by decide
        exact hfin2 (σ (cY y0)) (σ (cY y1)) (cX x0) (cX x1) hσne hXne h0
      apply hcombine_bad cX (σ ∘ cY) hcX ((colorable_iff_perm σ).mpr hcY)
      exact ⟨⟨x0,(mem_inter.mp hx0).1,y0,(mem_inter.mp hy0).1,
          by simp [(mem_inter.mp hx0).2,(mem_sdiff.mp (mem_inter.mp hy0).2).2,h0.symm]⟩,
        ⟨x1,(mem_inter.mp hx1).1,y1,(mem_inter.mp hy1).1,
          by simp [(mem_inter.mp hx1).2,(mem_sdiff.mp (mem_inter.mp hy1).2).2,h1.symm]⟩⟩
  rcases hGX_col with ⟨cX₀,hcX₀⟩;by_cases hpat : cX₀ x0=cX₀ x1
  ·
    apply hbuild X hXV hX2 hY2 hcut_eq
    · intro cX hcX a ha b hb
      obtain ⟨h0m,h1m⟩:=hno_F_X cX hcX;rcases hGY_col with ⟨cY₀,hcY₀⟩;have hYne : cY₀ y0≠cY₀ y1:=(hnot_same_pat cX₀ cY₀ hcX₀ hcY₀).mp hpat;have hXeq : cX x0=cX x1:=(hnot_same_pat cX cY₀ hcX hcY₀).mpr hYne;rcases mem_union.mp ha with ha0 | ha1 <;> rcases mem_union.mp hb with hb0 | hb1
      · exact h0m a ha0 b hb0
      · exact (h0m a ha0 x0 hx0).trans (hXeq.trans (h1m x1 hx1 b hb1))
      · exact (h1m a ha1 x1 hx1).trans (hXeq.symm.trans (h0m x0 hx0 b hb0))
      · exact h1m a ha1 b hb1
    · intro cY hcY
      obtain ⟨h0m,h1m⟩:=hno_F_Y cY hcY;have hYne : cY y0≠cY y1:=(hnot_same_pat cX₀ cY hcX₀ hcY).mp hpat;refine ⟨h0m,h1m,fun a ha b hb => ?_⟩;rw [h0m a ha y0 hy0,h1m b hb y1 hy1];exact hYne
  ·
    have hVY_sdiff : G.verts \ Y=X:=Finset.sdiff_sdiff_eq_self hXV;apply hbuild Y sdiff_subset hY2 (by rw [hVY_sdiff];exact hX2) (by rw [edgeCut_symm G hXV];exact hcut_eq)
    · intro cY hcY a ha b hb
      obtain ⟨h0m,h1m⟩:=hno_F_Y cY hcY
      have hYeq : cY y0=cY y1:=by
        by_contra hne;exact hpat ((hnot_same_pat cX₀ cY hcX₀ hcY).mpr hne)
      rcases mem_union.mp ha with ha0 | ha1 <;> rcases mem_union.mp hb with hb0 | hb1
      · exact h0m a ha0 b hb0
      · exact (h0m a ha0 y0 hy0).trans (hYeq.trans (h1m y1 hy1 b hb1))
      · exact (h1m a ha1 y1 hy1).trans (hYeq.symm.trans (h0m y0 hy0 b hb0))
      · exact h1m a ha1 b hb1
    · intro cX hcX
      have hcX' : IsProperColoring GX 2 cX:=by simpa only [GX,hVY_sdiff] using hcX
      obtain ⟨h0m,h1m⟩:=hno_F_X cX hcX';rcases hGY_col with ⟨cY₀,hcY₀⟩
      have hYeq : cY₀ y0=cY₀ y1:=by
        by_contra hne;exact hpat ((hnot_same_pat cX₀ cY₀ hcX₀ hcY₀).mpr hne)
      have hXne : cX x0≠cX x1:=fun heq=>(hnot_same_pat cX cY₀ hcX' hcY₀).mp heq hYeq;refine ⟨by simpa only [hVY_sdiff] using h0m,by simpa only [hVY_sdiff] using h1m,fun a ha b hb => ?_⟩
      rw [hVY_sdiff] at ha hb;rw [h0m a ha x0 hx0,h1m b hb x1 hx1];exact hXne
private lemma critical_deg2_cycle_eq_oddCycle {G : Hypergraph} (hG : IsCritical G 2)
    {l : ℕ} (hl : 2<=l) (nodeE : Fin l->Finset ℕ) (p : Fin l → ℕ)
    (hnode_mem : ∀ i : Fin l,nodeE i∈G.edges)
    (hnode_inj : Function.Injective nodeE)
    (hp_inj : Function.Injective p)
    (hp_deg : ∀ i : Fin l,vertexDeg G (p i)=2)
    (hp_in : ∀ i : Fin l,p i∈nodeE i∧p i∈nodeE ⟨(i.1+1) % l,Nat.mod_lt _ (by omega)⟩) :
    IsOddCycle G:=by
  classical
  let next : Fin l->Fin l:=fun i=>⟨(i.1+1) % l,Nat.mod_lt _ (by omega)⟩
  let prev : Fin l->Fin l:=fun i=>⟨(i.1+l - 1) % l,Nat.mod_lt _ (by omega)⟩
  have hprev_next : ∀ i : Fin l,next (prev i)=i:=by
    intro i;apply Fin.ext;dsimp only [next,prev];have hilt:=i.2;rw [Nat.mod_add_mod];have h1 : i.1+l - 1+1=i.1+l:=by omega
    rw [h1,Nat.add_mod_right,Nat.mod_eq_of_lt hilt]
  have hnext_prev : ∀ i : Fin l,prev (next i)=i:=by
    intro i;apply Fin.ext;dsimp only [next,prev];have hilt:=i.2;by_cases h : i.1+1 < l
    · rw [Nat.mod_eq_of_lt h]
      have : i.1+1+l - 1=i.1+l:=by omega
      rw [this,Nat.add_mod_right,Nat.mod_eq_of_lt hilt]
    · have hi : i.1=l - 1:=by omega
      rw [show i.1+1=l by omega,Nat.mod_self,zero_add,Nat.mod_eq_of_lt (by omega)];exact hi.symm
  have hnext_ne : ∀ i : Fin l,next i≠i:=by
    intro i heq;have h:=congrArg Fin.val heq;dsimp only [next] at h;have hilt:=i.2;by_cases hlt : i.1+1 < l
    · rw [Nat.mod_eq_of_lt hlt] at h;omega
    · rw [show i.1+1=l by omega,Nat.mod_self] at h;omega
  have hp_only : ∀ i : Fin l,∀ e∈G.edges,p i∈e->e=nodeE i∨e=nodeE (next i):=by
    intro i e he hpe
    have hsub : ({nodeE i,nodeE (next i)} : Finset (Finset ℕ))⊆G.edges.filter (fun f=>p i∈f):=by
      intro f hf;simp only [mem_insert,mem_singleton] at hf;rcases hf with rfl | rfl
      · exact mem_filter.mpr ⟨hnode_mem i,(hp_in i).1⟩
      · exact mem_filter.mpr ⟨hnode_mem (next i),(hp_in i).2⟩
    have hne : nodeE i≠nodeE (next i):=fun h=>hnext_ne i (hnode_inj h).symm
    have hcard_eq : ({nodeE i,nodeE (next i)} : Finset (Finset ℕ)).card =
        (G.edges.filter (fun f=>p i∈f)).card:=by
      rw [card_pair hne];exact (hp_deg i).symm
    have heq:=eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm);have hmem : e∈({nodeE i,nodeE (next i)} : Finset (Finset ℕ)):=heq▸mem_filter.mpr ⟨he,hpe⟩;simpa [mem_insert,mem_singleton] using hmem
  let cycleE : Finset (Finset ℕ):=Finset.univ.image nodeE
  let H : Hypergraph :=
    { verts:=G.verts
      edges:=G.edges \ cycleE
      edge_sub:=fun e he=>G.edge_sub e (mem_sdiff.mp he).1
      edge_card:=fun e he=>G.edge_card e (mem_sdiff.mp he).1 }
  have hH_prop : IsProperSubhypergraph H G:=by
    refine ⟨⟨Finset.Subset.refl _,sdiff_subset⟩,Or.inr ?_⟩
    intro heq;have h0 : nodeE ⟨0,by omega⟩∈H.edges:=heq.symm▸hnode_mem ⟨0,by omega⟩
    exact (mem_sdiff.mp h0).2 (mem_image_of_mem nodeE (mem_univ _))
  rcases hG.2 H hH_prop with ⟨c₀,hc₀⟩
  have hp_notH : ∀ i : Fin l,∀ e∈H.edges,p i∉e:=by
    intro i e he hpe;rcases mem_sdiff.mp he with ⟨heG,heC⟩;rcases hp_only i e heG hpe with rfl | rfl
    · exact heC (mem_image_of_mem nodeE (mem_univ i))
    · exact heC (mem_image_of_mem nodeE (mem_univ (next i)))
  have hl_odd : l % 2=1:=by
    by_contra hnot
    have hl_even : l % 2=0:=by omega
    let c : ℕ → Fin 2:=fun x =>
      if hx : ∃ i : Fin l,p i=x then ⟨(Classical.choose hx).1 % 2,Nat.mod_lt _ (by omega)⟩
      else c₀ x
    have hcp : ∀ i : Fin l,c (p i)=⟨i.1 % 2,Nat.mod_lt _ (by omega)⟩:=by
      intro i;have hex : ∃ j : Fin l,p j=p i:=⟨i,rfl⟩;simp only [c,hex,↓reduceDIte];have hch : Classical.choose hex=i:=hp_inj (Classical.choose_spec hex);rw [hch]
    apply hG.1
    refine ⟨c,fun e he => ?_⟩
    by_cases heC : e∈cycleE
    · rcases mem_image.mp heC with ⟨i,-,rfl⟩
      have hp1 : p (prev i)∈nodeE i:=by have h:=(hp_in (prev i)).2;change p (prev i)∈nodeE (next (prev i)) at h;rwa [hprev_next i] at h
      have hp2 : p i∈nodeE i:=(hp_in i).1;refine ⟨p (prev i),hp1,p i,hp2,?_⟩;rw [hcp (prev i),hcp i];intro heq;have hmod : (prev i).1 % 2=i.1 % 2:=by simpa [Fin.ext_iff] using heq
      dsimp only [prev] at hmod;have hilt:=i.2;by_cases hi0 : i.1=0
      · rw [hi0,zero_add,Nat.mod_eq_of_lt (by omega : l - 1 < l)] at hmod;omega
      · have hpr : (i.1+l - 1) % l=i.1 - 1:=by
          have : i.1+l - 1=(i.1 - 1)+l:=by omega
          rw [this,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
        rw [hpr] at hmod;omega
    · have heH : e∈H.edges:=mem_sdiff.mpr ⟨he,heC⟩
      rcases hc₀ e heH with ⟨x,hx,y,hy,hxy⟩;have hxnot : ¬ ∃ i : Fin l,p i=x:=fun ⟨i,hi⟩=>hp_notH i e heH (hi▸hx);have hynot : ¬ ∃ i : Fin l,p i=y:=fun ⟨i,hi⟩=>hp_notH i e heH (hi▸hy);exact ⟨x,hx,y,hy,by simp [c,hxnot,hynot,hxy]⟩
  have hnode_eq : ∀ i : Fin l,nodeE i={p (prev i),p i}:=by
    intro i₀;apply Finset.Subset.antisymm
    · intro x hx
      by_contra hxnot
      simp only [mem_insert,mem_singleton,not_or] at hxnot
      have hxnotP : ¬ ∃ j : Fin l,p j=x:=by
        rintro ⟨j,rfl⟩
        rcases hp_only j (nodeE i₀) (hnode_mem i₀) hx with h1 | h2
        · exact hxnot.2 (congrArg p (hnode_inj h1).symm)
        · have : j=prev i₀:=by rw [← hnext_prev j,← hnode_inj h2]
          exact hxnot.1 (congrArg p this)
      let posOf : Fin l → ℕ := fun j=>(j.1+l - i₀.1) % l
      let α : Fin 2:=c₀ x
      let β : Fin 2:=1 - α
      have hβα : β ≠ α := by change (1 : Fin 2) - c₀ x≠c₀ x;generalize c₀ x=a;fin_cases a <;> decide
      let c : ℕ → Fin 2:=fun y =>
        if hy : ∃ j : Fin l,p j=y then
          if posOf (Classical.choose hy) % 2=0 then β else α
        else c₀ y
      have hcp : ∀ j : Fin l,c (p j)=if posOf j % 2=0 then β else α := by
        intro j;have hex : ∃ k : Fin l,p k=p j:=⟨j,rfl⟩;simp only [c,hex,↓reduceDIte];have hch : Classical.choose hex=j:=hp_inj (Classical.choose_spec hex);rw [hch]
      apply hG.1
      refine ⟨c,fun e he => ?_⟩
      by_cases heC : e∈cycleE
      · rcases mem_image.mp heC with ⟨j,-,rfl⟩
        by_cases hji : j=i₀
        · subst hji
          have hp0 : posOf j=0:=by
            dsimp only [posOf];have : j.1+l - j.1=l:=by omega
            rw [this,Nat.mod_self]
          exact ⟨p j,(hp_in j).1,x,hx,by simp only [hcp j,hp0,Nat.zero_mod,↓reduceIte,c,hxnotP,↓reduceDIte];exact hβα⟩
        · have hp1 : p (prev j)∈nodeE j:=by have h:=(hp_in (prev j)).2;change p (prev j)∈nodeE (next (prev j)) at h;rwa [hprev_next j] at h
          have hp2 : p j∈nodeE j:=(hp_in j).1;refine ⟨p (prev j),hp1,p j,hp2,?_⟩;rw [hcp (prev j),hcp j]
          have hstep : posOf j=posOf (prev j)+1:=by
            have hjlt:=j.2;have hi0lt:=i₀.2;have hne_val : j.1≠i₀.1:=fun h=>hji (Fin.ext h)
            have hpos_pos : 0 < posOf j:=by
              dsimp only [posOf];by_contra h0;have hm0 : (j.1+l - i₀.1) % l=0:=by omega
              rcases Nat.dvd_of_mod_eq_zero hm0 with ⟨q,hq⟩;rcases Nat.lt_or_ge q 2 with hq2 | hq2
              · interval_cases q <;> simp at hq <;> omega
              · have : l*2<=l*q:=Nat.mul_le_mul_left l hq2;omega
            have hprev_eq : posOf (prev j)=posOf j - 1:=by
              dsimp only [posOf,prev];by_cases hj0 : j.1=0
              · have h1 : (0+l - 1) % l=l - 1:=by rw [zero_add,Nat.mod_eq_of_lt (by omega)]
                have h2 : (0+l - i₀.1) % l=l - i₀.1:=by rw [zero_add,Nat.mod_eq_of_lt (by omega)]
                rw [hj0,h1,h2];have h3 : l - 1+l - i₀.1=(l - i₀.1 - 1)+l:=by omega
                rw [h3,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
              · have hpr : (j.1+l - 1) % l=j.1 - 1:=by
                  have : j.1+l - 1=(j.1 - 1)+l:=by omega
                  rw [this,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
                rw [hpr];by_cases hlt : j.1 < i₀.1
                · have h1 : j.1 - 1+l - i₀.1 < l:=by omega
                  have h2 : j.1+l - i₀.1 < l:=by omega
                  rw [Nat.mod_eq_of_lt h1,Nat.mod_eq_of_lt h2];omega
                · have hgt : i₀.1 < j.1:=by omega
                  have h1 : j.1 - 1+l - i₀.1=(j.1 - 1 - i₀.1)+l:=by omega
                  have h2 : j.1+l - i₀.1=(j.1 - i₀.1)+l:=by omega
                  rw [h1,h2,Nat.add_mod_right,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)];omega
            omega
          rw [hstep];by_cases hev : posOf (prev j) % 2=0
          · have hodd : (posOf (prev j)+1) % 2≠0:=by omega
            simp [hev,hodd,hβα]
          · have hev2 : (posOf (prev j)+1) % 2=0:=by omega
            simp [hev,hev2,hβα.symm]
      · have heH : e∈H.edges:=mem_sdiff.mpr ⟨he,heC⟩
        rcases hc₀ e heH with ⟨a,ha,b,hb,hab⟩;have hanot : ¬ ∃ j : Fin l,p j=a:=fun ⟨j,hj⟩=>hp_notH j e heH (hj▸ha);have hbnot : ¬ ∃ j : Fin l,p j=b:=fun ⟨j,hj⟩=>hp_notH j e heH (hj▸hb);exact ⟨a,ha,b,hb,by simp [c,hanot,hbnot,hab]⟩
    · intro x hx
      simp only [mem_insert,mem_singleton] at hx;rcases hx with rfl | rfl
      · have h:=(hp_in (prev i₀)).2;change p (prev i₀)∈nodeE (next (prev i₀)) at h;rwa [hprev_next i₀] at h
      · exact (hp_in i₀).1
  let r : ℕ := l / 2
  have hrl : 2*r+1=l:=by omega
  have hr1 : 1<=r:=by omega
  let f : Fin (2*r+1) → ℕ := fun i=>p ⟨i.1,by omega⟩
  have hfinj : Function.Injective f:=fun i j hij=>Fin.ext (by have:=congrArg Fin.val (hp_inj hij);exact this)
  let C : Hypergraph :=
    { verts:=Finset.univ.image f
      edges:=Finset.univ.image (fun i : Fin (2*r+1) =>
        ({f i,f ⟨(i.1+1) % (2*r+1),Nat.mod_lt _ (by omega)⟩} : Finset ℕ))
      edge_sub:=fun e he=>by
        rcases mem_image.mp he with ⟨i,-,rfl⟩;intro a ha;simp only [mem_insert,mem_singleton] at ha;rcases ha with rfl | rfl <;> exact mem_image_of_mem f (mem_univ _)
      edge_card:=fun e he=>by
        rcases mem_image.mp he with ⟨i,-,rfl⟩
        have hne : f i≠f ⟨(i.1+1) % (2*r+1),Nat.mod_lt _ (by omega)⟩:=by
          intro h;have:=hfinj h;have hval:=congrArg Fin.val this;dsimp at hval;have hilt:=i.2;by_cases hlt : i.1+1 < 2*r+1
          · rw [Nat.mod_eq_of_lt hlt] at hval;omega
          · rw [show i.1+1=2*r+1 by omega,Nat.mod_self] at hval;omega
        rw [card_pair hne] }
  have hC_odd : IsOddCycle C:=⟨r,f,hr1,hfinj,rfl,rfl⟩;have hC_notcol : ¬ IsColorable C 2:=(oddCycle_inC2_and_card hC_odd).1.1.1
  have hC_sub : IsSubhypergraph C G:=by
    constructor
    · intro x hx
      rcases mem_image.mp hx with ⟨i,-,rfl⟩;exact G.edge_sub (nodeE ⟨i.1,by omega⟩) (hnode_mem _) (hp_in _).1
    · intro e he
      rcases mem_image.mp he with ⟨i,-,rfl⟩;let i' : Fin l:=⟨(i.1+1) % l,Nat.mod_lt _ (by omega)⟩
      have hprev_i' : prev i'=⟨i.1,by omega⟩:=by
        have : i'=next ⟨i.1,by omega⟩:=rfl
        rw [this,hnext_prev]
      have heq : ({f i,f ⟨(i.1+1) % (2*r+1),Nat.mod_lt _ (by omega)⟩} : Finset ℕ)=nodeE i':=by
        have h2 : f ⟨(i.1+1) % (2*r+1),Nat.mod_lt _ (by omega)⟩=p i':=by
          dsimp only [f];apply congrArg p;apply Fin.ext;simp [i',hrl]
        rw [hnode_eq i',hprev_i',← h2]
      rw [heq];exact hnode_mem i'
  have hC_eq : C.verts=G.verts∧C.edges=G.edges:=by
    by_contra hne
    have hprop : IsProperSubhypergraph C G:=⟨hC_sub,by tauto⟩
    exact hC_notcol (hG.2 C hprop)
  exact ⟨r,f,hr1,hfinj,hC_eq.1.symm,hC_eq.2.symm⟩
private lemma simpleGraph_not_acyclic_of_min_deg_ge_two {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (T : SimpleGraph V) [DecidableRel T.Adj]
    (hdeg : ∀ v : V,2<=(Finset.univ.filter (fun w=>T.Adj v w)).card) :
    ¬ T.IsAcyclic:=by
  classical
  intro hacyc
  have hlen_lt : ∀ (u w : V) (p : T.Walk u w),p.IsPath->p.length < Fintype.card V:=by
    intro u w p hp;have hnod : p.support.Nodup:=hp.support_nodup;have hle : p.support.length<=Fintype.card V:=List.Nodup.length_le_card hnod;have hsup : p.support.length=p.length+1:=SimpleGraph.Walk.length_support p;omega
  let S : Finset ℕ := (Finset.range (Fintype.card V)).filter (fun k =>
    ∃ (u w : V) (p : T.Walk u w),p.IsPath∧p.length=k)
  have hS_ne : S.Nonempty:=by
    obtain ⟨v₀⟩ := ‹Nonempty V›;have hpos : 0 < Fintype.card V:=Fintype.card_pos;exact ⟨0,mem_filter.mpr ⟨mem_range.mpr hpos,v₀,v₀,SimpleGraph.Walk.nil,SimpleGraph.Walk.IsPath.nil,rfl⟩⟩
  let m:=S.max' hS_ne
  have hm_mem : m∈S:=Finset.max'_mem S hS_ne;rcases (mem_filter.mp hm_mem).2 with ⟨u,w,p,hp,hplen⟩;cases hrev : p.reverse with
  | nil =>
    obtain ⟨z,hz⟩:=card_pos.mp (by have:=hdeg u;omega : 0 < (Finset.univ.filter (fun x=>T.Adj u x)).card)
    have hwz : T.Adj u z:=(mem_filter.mp hz).2;let p1 : T.Walk u z:=SimpleGraph.Walk.cons hwz SimpleGraph.Walk.nil;have hp1 : p1.IsPath:=SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [hwz.ne])
    have h1_mem : 1∈S:=mem_filter.mpr
      ⟨mem_range.mpr (by have:=hlen_lt u z p1 hp1;simpa [p1] using this),u,z,p1,hp1,rfl⟩
    have h1_le : 1<=m:=Finset.le_max' S 1 h1_mem
    have hm0 : m=0:=by
      have:=congrArg SimpleGraph.Walk.length hrev;simp [hplen] at this;exact this
    omega
  | cons hadj rest =>
    rename_i y
    have hyw : T.Adj w y:=hadj;have hy_in : y∈Finset.univ.filter (fun x=>T.Adj w x):=mem_filter.mpr ⟨mem_univ y,hyw⟩;obtain ⟨z,hz,hzy⟩:=Finset.exists_mem_ne (by have:=hdeg w;omega : 1 < (Finset.univ.filter (fun x=>T.Adj w x)).card) y
    have hwz : T.Adj w z:=(mem_filter.mp hz).2;by_cases hzin : z∈p.support
    ·
      let q : T.Walk z w:=p.dropUntil z hzin
      have hq_path : q.IsPath:=hp.dropUntil hzin
      have hq_ne_single : q.length>=2:=by
        by_contra hlt
        have hq1 : q.length=1:=by
          cases hq : q with
          | nil=>exact absurd rfl hwz.ne
          | cons _ r=>cases r with | nil=>rfl | cons _ _=>rw [hq] at hlt;simp at hlt
        have hpeq : p=(p.takeUntil z hzin).append q:=(SimpleGraph.Walk.take_spec p hzin).symm
        have hrev_eq : p.reverse=q.reverse.append (p.takeUntil z hzin).reverse:=by
          conv_lhs=>rw [hpeq]
          exact SimpleGraph.Walk.reverse_append _ _
        cases hq : q with
        | nil=>exact absurd rfl hwz.ne
        | cons hzw' r =>
          cases r with
          | nil =>
            rw [hq] at hrev_eq;simp only [SimpleGraph.Walk.reverse_cons,SimpleGraph.Walk.reverse_nil,SimpleGraph.Walk.nil_append,SimpleGraph.Walk.cons_append] at hrev_eq;rw [hrev] at hrev_eq;have hsnd:=congrArg SimpleGraph.Walk.snd hrev_eq;simp at hsnd;exact hzy hsnd.symm
          | cons _ _=>rw [hq] at hq1;simp at hq1
      let cyc : T.Walk w w:=SimpleGraph.Walk.cons hwz q
      have hcyc : cyc.IsCycle:=by
        rw [SimpleGraph.Walk.cons_isCycle_iff];refine ⟨hq_path,?_⟩;intro hmem;have hnod:=hq_path.support_nodup;cases hq : q with
        | nil=>exact absurd rfl hwz.ne
        | cons hzv' r =>
          rename_i v'
          rw [hq] at hmem hnod hq_ne_single;simp only [SimpleGraph.Walk.edges_cons,List.mem_cons] at hmem;rcases hmem with heq | hmem_r
          · have hv'w : v'=w:=by
              have : v'∈s(w,z):=heq▸Sym2.mem_mk_right z v';rcases Sym2.mem_iff.mp this with rfl | rfl
              · rfl
              · exact (hzv'.ne rfl).elim
            subst hv'w;cases r with
            | nil=>simp at hq_ne_single
            | cons _ _ =>
              simp only [SimpleGraph.Walk.support_cons,List.nodup_cons] at hnod;exact hnod.2.1 (SimpleGraph.Walk.end_mem_support _)
          · have hz_in_r : z∈r.support:=SimpleGraph.Walk.fst_mem_support_of_mem_edges r (by
              have : s(z,w)∈r.edges:=by rwa [Sym2.eq_swap]
              exact this)
            simp only [SimpleGraph.Walk.support_cons,List.nodup_cons] at hnod;exact hnod.1 hz_in_r
      exact hacyc cyc hcyc
    ·
      let p' : T.Walk u z:=p.concat hwz
      have hp' : p'.IsPath:=hp.concat hzin hwz;have hp'_len : p'.length=m+1:=by simp [p',hplen]
      have hm1_mem : m+1∈S:=mem_filter.mpr
        ⟨mem_range.mpr (by have:=hlen_lt u z p' hp';omega),u,z,p',hp',hp'_len⟩
      have hm1_le : m+1<=m:=Finset.le_max' S (m+1) hm1_mem;omega
private lemma extract_cycle_of_not_acyclic {V : Type*} (T : SimpleGraph V) (hnot : ¬ T.IsAcyclic) :
    ∃ (l : ℕ) (f : Fin l->V),3<=l∧Function.Injective f∧∀ i : Fin l,T.Adj (f i) (f ⟨(i.1+1) % l,Nat.mod_lt _ i.pos⟩):=by
  unfold SimpleGraph.IsAcyclic at hnot
  push Not at hnot
  rcases hnot with ⟨v,c,hc⟩;let l:=c.length;have hl3 : 3<=l:=hc.three_le_length;let f : Fin l->V:=fun i=>c.getVert i.1;have hnod : c.support.tail.Nodup:=hc.support_nodup
  have hfinj : Function.Injective f:=by
    intro i j hij
    have hidx : ∀ k : Fin l,c.support.tail.get ⟨(k.1+l - 1) % l,by
        have hlen_t : c.support.tail.length=l:=by
          have hs:=SimpleGraph.Walk.length_support c;rw [List.length_tail,hs];omega
        rw [hlen_t];exact Nat.mod_lt _ (by omega)⟩=f k:=by
      intro k;have hklt:=k.2;have hlen_s : c.support.length=l+1:=SimpleGraph.Walk.length_support c
      have hget_tail : ∀ (idx : ℕ) (hidx : idx < c.support.tail.length),c.support.tail.get ⟨idx,hidx⟩=c.getVert (idx+1):=by
        intro idx hidx';have hidx_lt : idx+1<=c.length:=by rw [List.length_tail,hlen_s] at hidx';omega
        have h1 : c.support.get ⟨idx+1,by rw [hlen_s];omega⟩=c.support.tail.get ⟨idx,hidx'⟩:=by
          cases c with
          | nil=>simp at hidx'
          | cons _ _=>rfl
        rw [← h1];exact (SimpleGraph.Walk.getVert_eq_support_getElem c hidx_lt).symm
      rw [hget_tail];by_cases hk0 : k.1=0
      · have hmod : (k.1+l - 1) % l=l - 1:=by rw [hk0,zero_add,Nat.mod_eq_of_lt (by omega)]
        rw [hmod,show l - 1+1=l by omega]
        dsimp only [f];rw [hk0,SimpleGraph.Walk.getVert_zero,SimpleGraph.Walk.getVert_length]
      · have hmod : (k.1+l - 1) % l=k.1 - 1:=by
          have : k.1+l - 1=(k.1 - 1)+l:=by omega
          rw [this,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
        rw [hmod,show k.1 - 1+1=k.1 by omega]
    have hlen_t : c.support.tail.length=l:=by
      have hs:=SimpleGraph.Walk.length_support c;rw [List.length_tail,hs];omega
    have hi_eq:=hidx i;have hj_eq:=hidx j;rw [← hi_eq,← hj_eq] at hij
    have hpos_eq : ((i.1+l - 1) % l)=((j.1+l - 1) % l):=by
      have h:=(List.nodup_iff_injective_get.mp hnod) hij;exact congrArg Fin.val h
    have hilt:=i.2;have hjlt:=j.2;apply Fin.ext;by_cases hi0 : i.1=0 <;> by_cases hj0 : j.1=0
    · omega
    · have h1 : (i.1+l - 1) % l=l - 1:=by rw [hi0,zero_add,Nat.mod_eq_of_lt (by omega)]
      have h2 : (j.1+l - 1) % l=j.1 - 1:=by
        rw [show j.1+l - 1=(j.1 - 1)+l by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
      rw [h1,h2] at hpos_eq;omega
    · have h1 : (i.1+l - 1) % l=i.1 - 1:=by
        rw [show i.1+l - 1=(i.1 - 1)+l by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
      have h2 : (j.1+l - 1) % l=l - 1:=by rw [hj0,zero_add,Nat.mod_eq_of_lt (by omega)]
      rw [h1,h2] at hpos_eq;omega
    · have h1 : (i.1+l - 1) % l=i.1 - 1:=by
        rw [show i.1+l - 1=(i.1 - 1)+l by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
      have h2 : (j.1+l - 1) % l=j.1 - 1:=by
        rw [show j.1+l - 1=(j.1 - 1)+l by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
      rw [h1,h2] at hpos_eq;omega
  refine ⟨l,f,hl3,hfinj,fun i => ?_⟩
  have hilt:=i.2;have hadj:=SimpleGraph.Walk.adj_getVert_succ c hilt;dsimp only [f];by_cases hi1 : i.1+1 < l
  · rwa [Nat.mod_eq_of_lt hi1]
  · have hlast : i.1+1=l:=by omega
    rw [hlast,Nat.mod_self,SimpleGraph.Walk.getVert_zero];rwa [hlast,SimpleGraph.Walk.getVert_length] at hadj
private lemma oddCycle_of_all_deg_le_two {G : Hypergraph} (hG : IsCritical G 2)
    (hdeg : ∀ x∈G.verts,vertexDeg G x<=2) : IsOddCycle G:=by
  classical
  have hdeg2 : ∀ x∈G.verts,vertexDeg G x=2:=fun x hx =>
    le_antisymm (hdeg x hx) (critical_deg_ge (by omega) hG hx)
  have hE_ne : G.edges.Nonempty:=critical_edges_nonempty (by omega) hG
  let m:=G.edges.card
  have hm_pos : 0 < m:=card_pos.mpr hE_ne;let eEquiv:=Finset.equivFin G.edges;let nodeE : Fin m->Finset ℕ := fun i=>(eEquiv.symm i).1;have hnode_mem : ∀ i : Fin m,nodeE i∈G.edges:=fun i=>(eEquiv.symm i).2;have hnode_inj : Function.Injective nodeE:=fun i j hij=>eEquiv.symm.injective (Subtype.ext hij);by_cases hpar : ∃ (i j : Fin m) (p₀ p₁ : ℕ),i≠j∧p₀≠p₁∧p₀∈nodeE i∧p₀∈nodeE j∧p₁∈nodeE i∧p₁∈nodeE j
  · rcases hpar with ⟨i,j,p₀,p₁,hij,hpne,hp0i,hp0j,hp1i,hp1j⟩
    let n2 : Fin 2->Finset ℕ := fun k=>if k=0 then nodeE i else nodeE j
    let p2 : Fin 2 → ℕ := fun k=>if k=0 then p₀ else p₁
    apply critical_deg2_cycle_eq_oddCycle hG (l:=2) le_rfl n2 p2
    · intro k;fin_cases k <;> simp [n2,hnode_mem]
    · intro a b hab;fin_cases a <;> fin_cases b <;> simp [n2] at hab ⊢
      · exact (hij (hnode_inj hab)).elim
      · exact (hij (hnode_inj hab.symm)).elim
    · intro a b hab;fin_cases a <;> fin_cases b <;> simp [p2] at hab ⊢
      · exact (hpne hab).elim
      · exact (hpne hab.symm).elim
    · intro k;fin_cases k <;> simp [p2]
      · exact hdeg2 p₀ (G.edge_sub _ (hnode_mem i) hp0i)
      · exact hdeg2 p₁ (G.edge_sub _ (hnode_mem i) hp1i)
    · intro k;fin_cases k <;> simp [n2,p2,hp0i,hp0j,hp1i,hp1j]
  · push Not at hpar
    let T : SimpleGraph (Fin m) :=
      { Adj:=fun i j=>i≠j∧∃ x∈G.verts,x∈nodeE i∧x∈nodeE j
        symm:=⟨fun i j ⟨hne,x,hx,h1,h2⟩=>⟨hne.symm,x,hx,h2,h1⟩⟩
        loopless:=⟨fun i ⟨hne,_⟩=>hne rfl⟩ }
    have : Nonempty (Fin m):=⟨⟨0,hm_pos⟩⟩
    have hT_deg : ∀ i : Fin m,2<=(Finset.univ.filter (fun j=>T.Adj i j)).card:=by
      intro i
      have hex_other : ∀ x∈nodeE i,∃ j : Fin m,j≠i∧x∈nodeE j:=by
        intro x hx;have hdegx : (G.edges.filter (fun f=>x∈f)).card=2:=hdeg2 x (G.edge_sub _ (hnode_mem i) hx);obtain ⟨f,hf,hfi⟩:=Finset.exists_mem_ne (by omega : 1 < (G.edges.filter (fun g=>x∈g)).card) (nodeE i)
        rcases mem_filter.mp hf with ⟨hfG,hxf⟩;let j : Fin m:=eEquiv ⟨f,hfG⟩;have hnj : nodeE j=f:=by simp [nodeE,j]
        exact ⟨j,fun h=>hfi (by rw [← hnj,h]),hnj.symm▸hxf⟩
      let other : ℕ → Fin m:=fun x =>
        if hx : x∈nodeE i then Classical.choose (hex_other x hx) else i
      have hother_adj : ∀ x∈nodeE i,T.Adj i (other x):=by
        intro x hx;simp only [other,hx,↓reduceDIte];have hspec:=Classical.choose_spec (hex_other x hx);exact ⟨hspec.1.symm,x,G.edge_sub _ (hnode_mem i) hx,hx,hspec.2⟩
      have hother_inj : Set.InjOn other (nodeE i : Set ℕ):=by
        intro x hx y hy hxy;by_contra hne;dsimp only [other] at hxy;have hx' : x∈nodeE i:=hx;have hy' : y∈nodeE i:=hy;rw [dif_pos hx',dif_pos hy'] at hxy;have hsx:=Classical.choose_spec (hex_other x hx);have hsy:=Classical.choose_spec (hex_other y hy);exact hpar i (Classical.choose (hex_other x hx)) x y hsx.1.symm hne hx hsx.2 hy (hxy.symm▸hsy.2)
      have hsub : (nodeE i).image other⊆Finset.univ.filter (fun j=>T.Adj i j):=by
        intro j hj;rcases mem_image.mp hj with ⟨x,hx,rfl⟩;exact mem_filter.mpr ⟨mem_univ _,hother_adj x hx⟩
      calc 2<=(nodeE i).card:=G.edge_card _ (hnode_mem i)
        _=((nodeE i).image other).card:=(card_image_of_injOn hother_inj).symm
        _<=(Finset.univ.filter (fun j=>T.Adj i j)).card:=card_le_card hsub
    have hnot_acyc : ¬ T.IsAcyclic:=simpleGraph_not_acyclic_of_min_deg_ge_two T hT_deg;rcases extract_cycle_of_not_acyclic T hnot_acyc with ⟨l,cyc,hl3,hcycinj,hcycadj⟩;choose p hpV hp1 hp2 using fun k : Fin l=>(hcycadj k).2
    have hp_inj : Function.Injective p:=by
      intro a b hab;by_contra hne;let next : Fin l->Fin l:=fun k=>⟨(k.1+1) % l,Nat.mod_lt _ (by omega)⟩
      have hsub : ({nodeE (cyc a),nodeE (cyc (next a))} : Finset (Finset ℕ)) ⊆
          G.edges.filter (fun f=>p a∈f):=by
        intro f hf;simp only [mem_insert,mem_singleton] at hf;rcases hf with rfl | rfl
        · exact mem_filter.mpr ⟨hnode_mem _,hp1 a⟩
        · exact mem_filter.mpr ⟨hnode_mem _,hp2 a⟩
      have hpair_ne : nodeE (cyc a)≠nodeE (cyc (next a)):=fun h =>
        (hcycadj a).1 (hnode_inj h)
      have heq_set : ({nodeE (cyc a),nodeE (cyc (next a))} : Finset (Finset ℕ)) =
          G.edges.filter (fun f=>p a∈f) :=
        eq_of_subset_of_card_le hsub (by rw [card_pair hpair_ne];exact le_of_eq (hdeg2 (p a) (hpV a)))
      have hb1 : nodeE (cyc b)∈({nodeE (cyc a),nodeE (cyc (next a))} : Finset (Finset ℕ)):=heq_set▸mem_filter.mpr ⟨hnode_mem _,hab▸hp1 b⟩;have hb2 : nodeE (cyc (next b))∈({nodeE (cyc a),nodeE (cyc (next a))} : Finset (Finset ℕ)):=heq_set▸mem_filter.mpr ⟨hnode_mem _,hab▸hp2 b⟩;simp only [mem_insert,mem_singleton] at hb1 hb2;have hba : b≠a:=fun h=>hne h.symm
      have hb_next : b=next a:=by
        rcases hb1 with h1 | h2
        · exact (hba (hcycinj (hnode_inj h1))).elim
        · exact hcycinj (hnode_inj h2)
      have hnb_a : next b=a:=by
        rcases hb2 with h1 | h2
        · exact hcycinj (hnode_inj h1)
        · exact ((hcycadj b).1 (congrArg cyc (hb_next.trans (hcycinj (hnode_inj h2)).symm))).elim
      have hmod2 : (a.1+2) % l=a.1:=by
        have h1 : b.1=(a.1+1) % l:=congrArg Fin.val hb_next;have h2 : (b.1+1) % l=a.1:=congrArg Fin.val hnb_a
        calc (a.1+2) % l=((a.1+1) % l+1) % l:=by rw [Nat.mod_add_mod]
          _=(b.1+1) % l:=by rw [← h1]
          _=a.1:=h2
      have halt:=a.2;by_cases ha2 : a.1+2 < l
      · rw [Nat.mod_eq_of_lt ha2] at hmod2;omega
      · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at hmod2;omega
    exact critical_deg2_cycle_eq_oddCycle hG (by omega) (fun k=>nodeE (cyc k)) p
      (fun k=>hnode_mem (cyc k)) (hnode_inj.comp hcycinj) hp_inj
      (fun k=>hdeg2 (p k) (hpV k)) (fun k=>⟨hp1 k,hp2 k⟩)
private lemma oddCycle_deg_le_two {G : Hypergraph} (hC : IsOddCycle G) {x : ℕ} (hx : x∈G.verts) :
    vertexDeg G x<=2:=by
  rcases hC with ⟨r,f,hr,hfinj,hV,hE⟩;let m:=2*r+1;let next : Fin m->Fin m:=fun i=>⟨(i.1+1) % m,Nat.mod_lt _ (by omega)⟩
  let edgeAt : Fin m->Finset ℕ := fun i=>{f i,f (next i)}
  rw [hV] at hx;rcases mem_image.mp hx with ⟨i,-,rfl⟩;let iPrev : Fin m:=⟨(i.1+m - 1) % m,Nat.mod_lt _ (by omega)⟩
  have hsub : G.edges.filter (fun e=>f i∈e)⊆{edgeAt i,edgeAt iPrev}:=by
    intro e he;rcases mem_filter.mp he with ⟨heG,hfi⟩;rw [hE] at heG;rcases mem_image.mp heG with ⟨j,-,rfl⟩;simp only [mem_insert,mem_singleton] at hfi ⊢;rcases hfi with h1 | h2
    · left;rw [hfinj h1]
    · right
      have hnj : next j=i:=hfinj h2.symm
      have hj_eq : j=iPrev:=by
        apply Fin.ext
        have hmod : (j.1+1) % m=i.1:=congrArg Fin.val hnj;have hjlt:=j.2;have hilt:=i.2;dsimp only [iPrev];by_cases hj1 : j.1+1 < m
        · rw [Nat.mod_eq_of_lt hj1] at hmod
          have : i.1+m - 1=j.1+m:=by omega
          rw [this,Nat.add_mod_right,Nat.mod_eq_of_lt hjlt]
        · have hjv : j.1=m - 1:=by omega
          rw [show j.1+1=m by omega,Nat.mod_self] at hmod
          rw [← hmod,zero_add,Nat.mod_eq_of_lt (by omega)];exact hjv
      rw [hj_eq]
  exact le_trans (card_le_card hsub) card_le_two
private lemma tree_branch_props {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) {s t : V} (hst : T.Adj s t) :
    (∀ u : V,T.dist s u≠T.dist t u) ∧
    (T.dist s s < T.dist t s) ∧
    ¬ (T.dist s t < T.dist t t) ∧
    (∀ a b : V,T.Adj a b->T.dist s a < T.dist t a->¬ (T.dist s b < T.dist t b)->a=s∧b=t):=by
  have hconn:=hT.connected
  have htri : ∀ x y z : V,T.dist x z<=T.dist x y+T.dist y z:=fun x y z=>by
    obtain ⟨p1,hp1⟩:=hconn.exists_walk_length_eq_dist x y;obtain ⟨p2,hp2⟩:=hconn.exists_walk_length_eq_dist y z;have hle:=SimpleGraph.dist_le (p1.append p2);rw [SimpleGraph.Walk.length_append,hp1,hp2] at hle;exact hle
  have hne : ∀ u : V,T.dist s u≠T.dist t u:=by
    intro u;rw [SimpleGraph.dist_comm (u:=s) (v:=u),SimpleGraph.dist_comm (u:=t) (v:=u)];exact (tree_parent_unique hT u).1 s t hst
  have hss : T.dist s s < T.dist t s:=by
    have h0 : T.dist s s=0:=SimpleGraph.dist_self;have h1:=hne s;omega
  have hnt : ¬ (T.dist s t < T.dist t t):=by
    have h0 : T.dist t t=0:=SimpleGraph.dist_self;omega
  refine ⟨hne,hss,hnt,fun a b hab ha hb => ?_⟩
  have htb : T.dist t b < T.dist s b:=by have:=hne b;omega
  have htri1 : T.dist s b<=T.dist s a+1:=le_trans (htri s a b) (by have : T.dist a b=1:=SimpleGraph.dist_eq_one_iff_adj.mpr hab;omega)
  have htri2 : T.dist t a<=T.dist t b+1:=le_trans (htri t b a) (by have : T.dist b a=1:=SimpleGraph.dist_eq_one_iff_adj.mpr hab.symm;omega)
  have htri3 : T.dist t a<=T.dist s a+1:=le_trans (htri t s a) (by have : T.dist t s=1:=SimpleGraph.dist_eq_one_iff_adj.mpr hst.symm;omega)
  have htri4 : T.dist s b<=T.dist t b+1:=le_trans (htri s t b) (by have : T.dist s t=1:=SimpleGraph.dist_eq_one_iff_adj.mpr hst;omega)
  have hda : T.dist t a=T.dist s a+1:=by omega
  have hdb : T.dist s b=T.dist t b+1:=by omega
  have hdeq : T.dist s a=T.dist t b:=by omega
  obtain ⟨pa,hpa_len⟩:=hconn.exists_walk_length_eq_dist s a;obtain ⟨pb,hpb_len⟩:=hconn.exists_walk_length_eq_dist t b;have hpa_path : pa.IsPath:=pa.isPath_of_length_eq_dist hpa_len;have hpb_path : pb.IsPath:=pb.isPath_of_length_eq_dist hpb_len
  have hpa_side : ∀ x∈pa.support,T.dist s x < T.dist t x:=by
    intro x hx;by_contra hnot;have htx : T.dist t x < T.dist s x:=by have:=hne x;omega
    have h1 : T.dist t a<=T.dist t x+(pa.dropUntil x hx).length:=le_trans (htri t x a) (Nat.add_le_add_left (SimpleGraph.dist_le _) _);have h2 : T.dist s x<=(pa.takeUntil x hx).length:=SimpleGraph.dist_le _
    have h3 : (pa.takeUntil x hx).length+(pa.dropUntil x hx).length=pa.length:=by
      rw [← SimpleGraph.Walk.length_append,SimpleGraph.Walk.take_spec]
    omega
  have hpb_side : ∀ y∈pb.support,T.dist t y < T.dist s y:=by
    intro y hy;by_contra hnot;have hsy : T.dist s y < T.dist t y:=by have:=hne y;omega
    have h1 : T.dist s b<=T.dist s y+(pb.dropUntil y hy).length:=le_trans (htri s y b) (Nat.add_le_add_left (SimpleGraph.dist_le _) _);have h2 : T.dist t y<=(pb.takeUntil y hy).length:=SimpleGraph.dist_le _
    have h3 : (pb.takeUntil y hy).length+(pb.dropUntil y hy).length=pb.length:=by
      rw [← SimpleGraph.Walk.length_append,SimpleGraph.Walk.take_spec]
    omega
  have hdisj : ∀ x∈pa.support,x∉pb.support:=fun x hxa hxb=>by
    have h1:=hpa_side x hxa;have h2:=hpb_side x hxb;omega
  let p1 : T.Walk a b:=pa.reverse.append (SimpleGraph.Walk.cons hst pb)
  have hp1_path : p1.IsPath:=by
    rw [SimpleGraph.Walk.isPath_def]
    have hsup : p1.support=pa.reverse.support ++ pb.support:=by
      simp [p1,SimpleGraph.Walk.support_append]
    rw [hsup,List.nodup_append];refine ⟨hpa_path.reverse.support_nodup,hpb_path.support_nodup,fun x hxa y hyb hxy => ?_⟩;subst hxy;rw [SimpleGraph.Walk.support_reverse,List.mem_reverse] at hxa;exact hdisj x hxa hyb
  let p2 : T.Walk a b:=SimpleGraph.Walk.cons hab SimpleGraph.Walk.nil
  have hp2_path : p2.IsPath:=SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [hab.ne])
  have hpeq : p1=p2:=(hT.existsUnique_path a b).unique hp1_path hp2_path;have hlen:=congrArg SimpleGraph.Walk.length hpeq;simp only [p1,p2,SimpleGraph.Walk.length_append,SimpleGraph.Walk.length_reverse,SimpleGraph.Walk.length_cons,SimpleGraph.Walk.length_nil,hpa_len,hpb_len] at hlen;have ha0 : T.dist s a=0:=by omega
  have hb0 : T.dist t b=0:=by omega
  exact ⟨(SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp ha0).resolve_right (by simp [hconn s a]) |>.symm,(SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp hb0).resolve_right (by simp [hconn t b]) |>.symm⟩
private lemma labeledTree_of_one_high_deg {G : Hypergraph} (hG : IsCritical G 2)
    {v : ℕ} (hv : v∈G.verts) (hdegv : 3<=vertexDeg G v)
    (hother : ∀ x∈G.verts,x≠v->vertexDeg G x=2) :
    IsLabeledTreeHypergraph G:=by
  classical
  let nodeEdges : Finset (Finset ℕ):=G.edges.filter (fun e=>¬ (e.card=2∧v∈e))
  have hnodeEdges_ne : nodeEdges.Nonempty:=by
    have hcard:=critical_card_ge (by omega) hG
    obtain ⟨x,hx,hxv⟩:=Finset.exists_mem_ne (by omega : 1 < G.verts.card) v
    have hdx : (G.edges.filter (fun e=>x∈e)).card=2:=hother x hx hxv;obtain ⟨e₁,e₂,hene,heq⟩:=card_eq_two.mp hdx;have he1 : e₁∈G.edges∧x∈e₁:=mem_filter.mp (heq.symm▸mem_insert_self _ _);have he2 : e₂∈G.edges∧x∈e₂:=mem_filter.mp (heq.symm▸mem_insert_of_mem (mem_singleton_self _));by_cases h1 : e₁.card=2∧v∈e₁
    · refine ⟨e₂,mem_filter.mpr ⟨he2.1,fun h2=>hene ?_⟩⟩
      have h1eq : e₁={v,x}:=eq_of_subset_of_card_le
        (fun a ha=>by rcases mem_insert.mp ha with rfl | ha';exact h1.2;rw [mem_singleton] at ha';exact ha'▸he1.2)
        (by rw [card_pair hxv.symm];omega) |>.symm
      have h2eq : e₂={v,x}:=eq_of_subset_of_card_le
        (fun a ha=>by rcases mem_insert.mp ha with rfl | ha';exact h2.2;rw [mem_singleton] at ha';exact ha'▸he2.2)
        (by rw [card_pair hxv.symm];omega) |>.symm
      exact h1eq.trans h2eq.symm
    · exact ⟨e₁,mem_filter.mpr ⟨he1.1,h1⟩⟩
  let n : ℕ := nodeEdges.card - 1
  have hn1 : nodeEdges.card=n+1:=by have:=card_pos.mpr hnodeEdges_ne;omega
  let eEquiv:=Finset.equivFinOfCardEq hn1
  let nodeE : Fin (n+1)->Finset ℕ := fun t=>(eEquiv.symm t).1
  have hnode_mem_NE : ∀ t : Fin (n+1),nodeE t∈nodeEdges:=fun t=>(eEquiv.symm t).2;have hnode_mem : ∀ t : Fin (n+1),nodeE t∈G.edges:=fun t=>(mem_filter.mp (hnode_mem_NE t)).1;have hnode_not_spoke : ∀ t : Fin (n+1),¬ ((nodeE t).card=2∧v∈nodeE t):=fun t=>(mem_filter.mp (hnode_mem_NE t)).2;have hnode_inj : Function.Injective nodeE:=fun s t hst=>eEquiv.symm.injective (Subtype.ext hst);have hnot_odd : ¬ IsOddCycle G:=fun hC=>by have:=oddCycle_deg_le_two hC hv;omega
  let T : SimpleGraph (Fin (n+1)) :=
    { Adj:=fun s t=>s≠t∧∃ x∈G.verts,x≠v∧x∈nodeE s∧x∈nodeE t
      symm:=⟨fun s t ⟨hne,x,hx,hxv,h1,h2⟩=>⟨hne.symm,x,hx,hxv,h2,h1⟩⟩
      loopless:=⟨fun s ⟨hne,_⟩=>hne rfl⟩ }
  have hno_par : ∀ s t : Fin (n+1),s≠t->∀ x y : ℕ,x≠v->y≠v->x∈nodeE s->x∈nodeE t->y∈nodeE s->y∈nodeE t->x=y:=by
    intro s t hst x y hxv hyv hxs hxt hys hyt;by_contra hxy;let n2 : Fin 2->Finset ℕ := fun k=>if k=0 then nodeE s else nodeE t;let p2 : Fin 2 → ℕ := fun k=>if k=0 then x else y;apply hnot_odd;apply critical_deg2_cycle_eq_oddCycle hG (l:=2) le_rfl n2 p2
    · intro k;fin_cases k <;> simp [n2,hnode_mem]
    · intro a b hab;fin_cases a <;> fin_cases b <;> simp [n2] at hab ⊢
      · exact (hst (hnode_inj hab)).elim
      · exact (hst (hnode_inj hab.symm)).elim
    · intro a b hab;fin_cases a <;> fin_cases b <;> simp [p2] at hab ⊢
      · exact (hxy hab).elim
      · exact (hxy hab.symm).elim
    · intro k;fin_cases k <;> simp [p2]
      · exact hother x (G.edge_sub _ (hnode_mem s) hxs) hxv
      · exact hother y (G.edge_sub _ (hnode_mem s) hys) hyv
    · intro k;fin_cases k <;> simp [n2,p2,hxs,hxt,hys,hyt]
  have hT_acyc : T.IsAcyclic:=by
    by_contra hnot
    rcases extract_cycle_of_not_acyclic T hnot with ⟨l,cyc,hl3,hcycinj,hcycadj⟩;choose p hpV hpv hp1 hp2 using fun k : Fin l=>(hcycadj k).2
    have hp_inj : Function.Injective p:=by
      intro a b hab;by_contra hne;let next : Fin l->Fin l:=fun k=>⟨(k.1+1) % l,Nat.mod_lt _ (by omega)⟩
      have hsub : ({nodeE (cyc a),nodeE (cyc (next a))} : Finset (Finset ℕ)) ⊆
          G.edges.filter (fun f=>p a∈f):=by
        intro f hf;simp only [mem_insert,mem_singleton] at hf;rcases hf with rfl | rfl
        · exact mem_filter.mpr ⟨hnode_mem _,hp1 a⟩
        · exact mem_filter.mpr ⟨hnode_mem _,hp2 a⟩
      have hpair_ne : nodeE (cyc a)≠nodeE (cyc (next a)):=fun h=>(hcycadj a).1 (hnode_inj h)
      have heq_set : ({nodeE (cyc a),nodeE (cyc (next a))} : Finset (Finset ℕ)) =
          G.edges.filter (fun f=>p a∈f) :=
        eq_of_subset_of_card_le hsub (by rw [card_pair hpair_ne];exact le_of_eq (hother (p a) (hpV a) (hpv a)))
      have hb1 : nodeE (cyc b)∈({nodeE (cyc a),nodeE (cyc (next a))} : Finset (Finset ℕ)):=heq_set▸mem_filter.mpr ⟨hnode_mem _,hab▸hp1 b⟩;have hb2 : nodeE (cyc (next b))∈({nodeE (cyc a),nodeE (cyc (next a))} : Finset (Finset ℕ)):=heq_set▸mem_filter.mpr ⟨hnode_mem _,hab▸hp2 b⟩;simp only [mem_insert,mem_singleton] at hb1 hb2
      have hb_next : b=next a:=by
        rcases hb1 with h1 | h2
        · exact (hne (hcycinj (hnode_inj h1)).symm).elim
        · exact hcycinj (hnode_inj h2)
      have hnb_a : next b=a:=by
        rcases hb2 with h1 | h2
        · exact hcycinj (hnode_inj h1)
        · exact ((hcycadj b).1 (congrArg cyc (hb_next.trans (hcycinj (hnode_inj h2)).symm))).elim
      have hmod2 : (a.1+2) % l=a.1:=by
        have h1 : b.1=(a.1+1) % l:=congrArg Fin.val hb_next;have h2 : (b.1+1) % l=a.1:=congrArg Fin.val hnb_a
        calc (a.1+2) % l=((a.1+1) % l+1) % l:=by rw [Nat.mod_add_mod]
          _=(b.1+1) % l:=by rw [← h1]
          _=a.1:=h2
      have halt:=a.2;by_cases ha2 : a.1+2 < l
      · rw [Nat.mod_eq_of_lt ha2] at hmod2;omega
      · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at hmod2;omega
    exact hnot_odd (critical_deg2_cycle_eq_oddCycle hG (by omega) (fun k=>nodeE (cyc k)) p
      (fun k=>hnode_mem (cyc k)) (hnode_inj.comp hcycinj) hp_inj
      (fun k=>hother (p k) (hpV k) (hpv k)) (fun k=>⟨hp1 k,hp2 k⟩))
  have hnonv_in_node : ∀ x∈G.verts,x≠v->∃ t : Fin (n+1),x∈nodeE t:=by
    intro x hx hxv;obtain ⟨e₁,e₂,hene,heq⟩:=card_eq_two.mp (hother x hx hxv);have he1 : e₁∈G.edges∧x∈e₁:=mem_filter.mp (heq.symm▸mem_insert_self _ _);have he2 : e₂∈G.edges∧x∈e₂:=mem_filter.mp (heq.symm▸mem_insert_of_mem (mem_singleton_self _));by_cases h1 : e₁.card=2∧v∈e₁
    · have h2 : ¬ (e₂.card=2∧v∈e₂):=fun h2=>hene (by
        have h1eq : e₁={v,x}:=eq_of_subset_of_card_le
          (fun a ha=>by rcases mem_insert.mp ha with rfl | ha';exact h1.2;rw [mem_singleton] at ha';exact ha'▸he1.2)
          (by rw [card_pair hxv.symm];omega) |>.symm
        have h2eq : e₂={v,x}:=eq_of_subset_of_card_le
          (fun a ha=>by rcases mem_insert.mp ha with rfl | ha';exact h2.2;rw [mem_singleton] at ha';exact ha'▸he2.2)
          (by rw [card_pair hxv.symm];omega) |>.symm
        exact h1eq.trans h2eq.symm)
      let t:=eEquiv ⟨e₂,mem_filter.mpr ⟨he2.1,h2⟩⟩
      exact ⟨t,by simpa [nodeE,t] using he2.2⟩
    · let t:=eEquiv ⟨e₁,mem_filter.mpr ⟨he1.1,h1⟩⟩
      exact ⟨t,by simpa [nodeE,t] using he1.2⟩
  have hT_conn : T.Connected:=by
    refine ⟨fun a b => ?_⟩
    suffices ∀ t : Fin (n+1),T.Reachable 0 t by exact (this a).symm.trans (this b)
    intro t;by_contra hnot;let C : Finset (Fin (n+1)):=Finset.univ.filter (fun u=>T.Reachable 0 u);let U : Finset ℕ := (C.biUnion (fun u=>(nodeE u).erase v));let W : Finset ℕ := ((Finset.univ \ C).biUnion (fun u=>(nodeE u).erase v));have h0C : (0 : Fin (n+1))∈C:=mem_filter.mpr ⟨mem_univ _,SimpleGraph.Reachable.refl _⟩;have htC : t∉C:=fun h=>hnot (mem_filter.mp h).2
    have hB_ge2 : ∀ u : Fin (n+1),2<=((nodeE u).erase v).card:=by
      intro u;have hc:=G.edge_card _ (hnode_mem u);by_cases hvu : v∈nodeE u
      · have hne2 : (nodeE u).card≠2:=fun h=>hnode_not_spoke u ⟨h,hvu⟩
        have:=card_erase_add_one hvu;omega
      · rw [erase_eq_of_notMem hvu];exact hc
    have hU_ne : U.Nonempty:=by
      obtain ⟨x,hx⟩:=card_pos.mp (by have:=hB_ge2 0;omega : 0 < ((nodeE 0).erase v).card)
      exact ⟨x,mem_biUnion.mpr ⟨0,h0C,hx⟩⟩
    have hW_ne : W.Nonempty:=by
      obtain ⟨x,hx⟩:=card_pos.mp (by have:=hB_ge2 t;omega : 0 < ((nodeE t).erase v).card)
      exact ⟨x,mem_biUnion.mpr ⟨t,mem_sdiff.mpr ⟨mem_univ t,htC⟩,hx⟩⟩
    have hU_sub : U⊆G.verts.erase v:=by
      intro x hx;rcases mem_biUnion.mp hx with ⟨u,-,hxu⟩;exact mem_erase.mpr ⟨(mem_erase.mp hxu).1,G.edge_sub _ (hnode_mem u) (mem_of_mem_erase hxu)⟩
    have hW_sub : W⊆G.verts.erase v:=by
      intro x hx;rcases mem_biUnion.mp hx with ⟨u,-,hxu⟩;exact mem_erase.mpr ⟨(mem_erase.mp hxu).1,G.edge_sub _ (hnode_mem u) (mem_of_mem_erase hxu)⟩
    have hdisj : Disjoint U W:=by
      rw [disjoint_left];intro x hxU hxW;rcases mem_biUnion.mp hxU with ⟨u1,hu1C,hxu1⟩;rcases mem_biUnion.mp hxW with ⟨u2,hu2W,hxu2⟩;have hu2not : u2∉C:=(mem_sdiff.mp hu2W).2;have hne12 : u1≠u2:=fun h=>hu2not (h▸hu1C);have hadj : T.Adj u1 u2:=⟨hne12,x,G.edge_sub _ (hnode_mem u1) (mem_of_mem_erase hxu1),(mem_erase.mp hxu1).1,mem_of_mem_erase hxu1,mem_of_mem_erase hxu2⟩;exact hu2not (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hu1C).2.trans hadj.reachable⟩)
    have hcov : U∪W=G.verts.erase v:=by
      apply Finset.Subset.antisymm (union_subset hU_sub hW_sub)
      intro x hx;rcases mem_erase.mp hx with ⟨hxv,hxV⟩;rcases hnonv_in_node x hxV hxv with ⟨u,hxu⟩;by_cases huC : u∈C
      · exact mem_union_left _ (mem_biUnion.mpr ⟨u,huC,mem_erase.mpr ⟨hxv,hxu⟩⟩)
      · exact mem_union_right _ (mem_biUnion.mpr ⟨u,mem_sdiff.mpr ⟨mem_univ u,huC⟩,mem_erase.mpr ⟨hxv,hxu⟩⟩)
    apply critical_no_sep_vertex hG hv hU_ne hW_ne hU_sub hW_sub hdisj hcov
    intro e he ⟨⟨a,ha⟩,⟨b,hb⟩⟩;rw [mem_inter] at ha hb;by_cases hsp : e.card=2∧v∈e
    ·
      have hav : a≠v:=(mem_erase.mp (hU_sub ha.2)).1;have hbv : b≠v:=(mem_erase.mp (hW_sub hb.2)).1;have hab : a≠b:=fun h=>disjoint_left.mp hdisj ha.2 (h▸hb.2)
      have h3 : ({v,a,b} : Finset ℕ)⊆e:=by
        intro z hz;simp only [mem_insert,mem_singleton] at hz;rcases hz with rfl | rfl | rfl;exact hsp.2;exact ha.1;exact hb.1
      have hc3:=card_le_card h3;rw [card_insert_of_notMem (by simp [hav.symm,hbv.symm]),card_pair hab] at hc3
      omega
    · let u:=eEquiv ⟨e,mem_filter.mpr ⟨he,hsp⟩⟩
      have heu : nodeE u=e:=by simp [nodeE,u]
      have ha_er : a∈(nodeE u).erase v:=mem_erase.mpr ⟨(mem_erase.mp (hU_sub ha.2)).1,heu.symm▸ha.1⟩;have hb_er : b∈(nodeE u).erase v:=mem_erase.mpr ⟨(mem_erase.mp (hW_sub hb.2)).1,heu.symm▸hb.1⟩;by_cases huC : u∈C
      · exact disjoint_left.mp hdisj (mem_biUnion.mpr ⟨u,huC,ha_er⟩)
          (by
            have hbU : b∈U:=mem_biUnion.mpr ⟨u,huC,hb_er⟩;exact (disjoint_left.mp hdisj hbU hb.2).elim)
      · exact disjoint_left.mp hdisj ha.2
          (mem_biUnion.mpr ⟨u,mem_sdiff.mpr ⟨mem_univ u,huC⟩,ha_er⟩)
  have hT_tree : T.IsTree:=⟨hT_conn,hT_acyc⟩
  let pEdge : Sym2 (Fin (n+1)) → ℕ := Sym2.lift ⟨fun s t=>if h : T.Adj s t then Classical.choose h.2 else 0,fun s t=>by
        by_cases h : T.Adj s t
        · have h' : T.Adj t s:=h.symm
          simp only [h,h',↓reduceDIte];have hs:=Classical.choose_spec h.2;have ht:=Classical.choose_spec h'.2;exact hno_par s t h.1 _ _ hs.2.1 ht.2.1 hs.2.2.1 hs.2.2.2 ht.2.2.2 ht.2.2.1
        · have h' : ¬ T.Adj t s:=fun hs=>h hs.symm
          simp only [h,h',↓reduceDIte]⟩
  have hpEdge_spec : ∀ s t : Fin (n+1),T.Adj s t->pEdge s(s,t)∈G.verts∧pEdge s(s,t)≠v∧pEdge s(s,t)∈nodeE s∧pEdge s(s,t)∈nodeE t:=by
    intro s t hst;simp only [pEdge,Sym2.lift_mk,hst,↓reduceDIte];have hs:=Classical.choose_spec hst.2;exact ⟨hs.1,hs.2.1,hs.2.2.1,hs.2.2.2⟩
  let P : Fin (n+1)->Finset ℕ := fun t =>
    (nodeE t).filter (fun x=>x≠v∧({v,x} : Finset ℕ)∈G.edges)
  let M : Finset (Fin (n+1)):=Finset.univ.filter (fun t=>v∈nodeE t)
  let B : Fin (n+1)->Finset ℕ := fun t =>
    P t∪((Finset.univ.filter (fun s : Fin (n+1)=>T.Adj t s)).image (fun s=>pEdge s(t,s)))
  have hB_eq : ∀ t : Fin (n+1),B t=(nodeE t).erase v:=by
    intro t;ext x;simp only [B,P,mem_union,mem_filter,mem_image,mem_univ,true_and,mem_erase];constructor
    · rintro (⟨hxt,hxv,_⟩ | ⟨s,hts,rfl⟩)
      · exact ⟨hxv,hxt⟩
      · exact ⟨(hpEdge_spec t s hts).2.1,(hpEdge_spec t s hts).2.2.1⟩
    · rintro ⟨hxv,hxt⟩
      have hxV : x∈G.verts:=G.edge_sub _ (hnode_mem t) hxt
      obtain ⟨e',he',he'ne⟩:=Finset.exists_mem_ne
        (by have:=hother x hxV hxv;unfold vertexDeg at this;omega : 1 < (G.edges.filter (fun f=>x∈f)).card) (nodeE t)
      rcases mem_filter.mp he' with ⟨he'G,hxe'⟩;by_cases hsp : e'.card=2∧v∈e'
      · left
        have he'eq : e'={v,x}:=eq_of_subset_of_card_le
          (fun a ha=>by rcases mem_insert.mp ha with rfl | ha';exact hsp.2;rw [mem_singleton] at ha';exact ha'▸hxe')
          (by rw [card_pair hxv.symm];omega) |>.symm
        exact ⟨hxt,hxv,he'eq▸he'G⟩
      · right
        let s:=eEquiv ⟨e',mem_filter.mpr ⟨he'G,hsp⟩⟩
        have hns : nodeE s=e':=by simp [nodeE,s]
        have hts_ne : t≠s:=fun h=>he'ne (by rw [← hns,← h])
        have hts : T.Adj t s:=⟨hts_ne,x,hxV,hxv,hxt,hns.symm▸hxe'⟩;refine ⟨s,hts,?_⟩;have hsp':=hpEdge_spec t s hts;exact hno_par t s hts_ne _ _ hsp'.2.1 hxv hsp'.2.2.1 hsp'.2.2.2 hxt (hns.symm▸hxe')
  have hp_inj : ∀ e₁ e₂ : Sym2 (Fin (n+1)),e₁∈T.edgeSet->e₂∈T.edgeSet->pEdge e₁=pEdge e₂->e₁=e₂:=by
    intro e₁ e₂ he₁ he₂ hpeq;induction e₁ using Sym2.ind with
    | _ s₁ t₁ =>
      induction e₂ using Sym2.ind with
      | _ s₂ t₂ =>
        have hs1:=hpEdge_spec s₁ t₁ he₁;have hs2:=hpEdge_spec s₂ t₂ he₂
        have hsub : ({nodeE s₁,nodeE t₁} : Finset (Finset ℕ))⊆G.edges.filter (fun f=>pEdge s(s₁,t₁)∈f):=by
          intro f hf;simp only [mem_insert,mem_singleton] at hf;rcases hf with rfl | rfl
          · exact mem_filter.mpr ⟨hnode_mem s₁,hs1.2.2.1⟩
          · exact mem_filter.mpr ⟨hnode_mem t₁,hs1.2.2.2⟩
        have hne1 : nodeE s₁≠nodeE t₁:=fun h=>he₁.1 (hnode_inj h);have heq_set : ({nodeE s₁,nodeE t₁} : Finset (Finset ℕ))=G.edges.filter (fun f=>pEdge s(s₁,t₁)∈f):=eq_of_subset_of_card_le hsub (by rw [card_pair hne1];exact le_of_eq (hother _ hs1.1 hs1.2.1))
        have hm1 : nodeE s₂∈({nodeE s₁,nodeE t₁} : Finset (Finset ℕ)):=heq_set▸mem_filter.mpr ⟨hnode_mem s₂,hpeq▸hs2.2.2.1⟩;have hm2 : nodeE t₂∈({nodeE s₁,nodeE t₁} : Finset (Finset ℕ)):=heq_set▸mem_filter.mpr ⟨hnode_mem t₂,hpeq▸hs2.2.2.2⟩;simp only [mem_insert,mem_singleton] at hm1 hm2;rcases hm1 with h1 | h1 <;> rcases hm2 with h2 | h2
        · exact (he₂.1 ((hnode_inj h1).trans (hnode_inj h2).symm)).elim
        · rw [hnode_inj h1,hnode_inj h2]
        · rw [hnode_inj h1,hnode_inj h2,Sym2.eq_swap]
        · exact (he₂.1 ((hnode_inj h1).trans (hnode_inj h2).symm)).elim
  have hp_nev : ∀ e : Sym2 (Fin (n+1)),e∈T.edgeSet->pEdge e≠v:=by
    intro e he;induction e using Sym2.ind with | _ s t=>exact (hpEdge_spec s t he).2.1
  have hv_notP : ∀ t : Fin (n+1),v∉P t:=fun t hvP=>(mem_filter.mp hvP).2.1 rfl
  have hP_disj : ∀ t₁ t₂ : Fin (n+1),t₁≠t₂->Disjoint (P t₁) (P t₂):=by
    intro t₁ t₂ hne;rw [disjoint_left];intro x hx1 hx2;rcases mem_filter.mp hx1 with ⟨hxt1,hxv,hsp⟩;rcases mem_filter.mp hx2 with ⟨hxt2,_,_⟩;have hsp_ne1 : ({v,x} : Finset ℕ)≠nodeE t₁:=fun h=>hnode_not_spoke t₁ ⟨by rw [← h,card_pair hxv.symm],h▸mem_insert_self _ _⟩
    have hsp_ne2 : ({v,x} : Finset ℕ)≠nodeE t₂:=fun h=>hnode_not_spoke t₂ ⟨by rw [← h,card_pair hxv.symm],h▸mem_insert_self _ _⟩
    have h12 : nodeE t₁≠nodeE t₂:=fun h=>hne (hnode_inj h)
    have h3sub : ({({v,x} : Finset ℕ),nodeE t₁,nodeE t₂} : Finset (Finset ℕ))⊆G.edges.filter (fun f=>x∈f):=by
      intro f hf;simp only [mem_insert,mem_singleton] at hf;rcases hf with rfl | rfl | rfl
      · exact mem_filter.mpr ⟨hsp,mem_insert_of_mem (mem_singleton_self _)⟩
      · exact mem_filter.mpr ⟨hnode_mem t₁,hxt1⟩
      · exact mem_filter.mpr ⟨hnode_mem t₂,hxt2⟩
    have hle:=card_le_card h3sub;rw [card_insert_of_notMem (by simp [hsp_ne1,hsp_ne2]),card_pair h12] at hle
    have:=hother x (G.edge_sub _ (hnode_mem t₁) hxt1) hxv;unfold vertexDeg at this;omega
  have hp_notP : ∀ e : Sym2 (Fin (n+1)),e∈T.edgeSet->∀ t : Fin (n+1),pEdge e∉P t:=by
    intro e he t hmem;induction e using Sym2.ind with
    | _ s₁ t₁ =>
      have hs1:=hpEdge_spec s₁ t₁ he;rcases mem_filter.mp hmem with ⟨_,hxv,hsp⟩;have hsp_ne1 : ({v,pEdge s(s₁,t₁)} : Finset ℕ)≠nodeE s₁:=fun h=>hnode_not_spoke s₁ ⟨by rw [← h,card_pair hxv.symm],h▸mem_insert_self _ _⟩
      have hsp_ne2 : ({v,pEdge s(s₁,t₁)} : Finset ℕ)≠nodeE t₁:=fun h=>hnode_not_spoke t₁ ⟨by rw [← h,card_pair hxv.symm],h▸mem_insert_self _ _⟩
      have h12 : nodeE s₁≠nodeE t₁:=fun h=>he.1 (hnode_inj h)
      have h3sub : ({({v,pEdge s(s₁,t₁)} : Finset ℕ),nodeE s₁,nodeE t₁} : Finset (Finset ℕ)) ⊆
          G.edges.filter (fun f=>pEdge s(s₁,t₁)∈f):=by
        intro f hf;simp only [mem_insert,mem_singleton] at hf;rcases hf with rfl | rfl | rfl
        · exact mem_filter.mpr ⟨hsp,mem_insert_of_mem (mem_singleton_self _)⟩
        · exact mem_filter.mpr ⟨hnode_mem s₁,hs1.2.2.1⟩
        · exact mem_filter.mpr ⟨hnode_mem t₁,hs1.2.2.2⟩
      have hle:=card_le_card h3sub;rw [card_insert_of_notMem (by simp [hsp_ne1,hsp_ne2]),card_pair h12] at hle
      have:=hother _ hs1.1 hs1.2.1;unfold vertexDeg at this;omega
  have hB_card : ∀ t : Fin (n+1),2<=(B t).card:=by
    intro t;rw [hB_eq t];have hc:=G.edge_card _ (hnode_mem t);by_cases hvt : v∈nodeE t
    · have hne2 : (nodeE t).card≠2:=fun h=>hnode_not_spoke t ⟨h,hvt⟩
      have:=card_erase_add_one hvt;omega
    · rw [erase_eq_of_notMem hvt];exact hc
  have hV_eq : G.verts=insert v (Finset.univ.biUnion B):=by
    ext x
    simp only [mem_insert,mem_biUnion,mem_univ,true_and,hB_eq,mem_erase];constructor
    · intro hx
      by_cases hxv : x=v
      · exact Or.inl hxv
      · right;rcases hnonv_in_node x hx hxv with ⟨t,hxt⟩;exact ⟨t,hxv,hxt⟩
    · rintro (rfl | ⟨t,_,hxt⟩)
      · exact hv
      · exact G.edge_sub _ (hnode_mem t) hxt
  have hE_eq : G.edges =
      (Finset.univ.image (fun t : Fin (n+1)=>if t∈M then insert v (B t) else B t)) ∪
      ((Finset.univ.biUnion P).image (fun p=>({v,p} : Finset ℕ))):=by
    have hnode_eq_if : ∀ t : Fin (n+1),(if t∈M then insert v (B t) else B t)=nodeE t:=by
      intro t;rw [hB_eq t];by_cases hvt : v∈nodeE t
      · simp [M,hvt,insert_erase hvt]
      · simp [M,hvt]
    simp_rw [hnode_eq_if]
    ext f
    simp only [mem_union,mem_image,mem_univ,true_and,mem_biUnion];constructor
    · intro hf
      by_cases hsp : f.card=2∧v∈f
      · right
        obtain ⟨x,hxf,hxv⟩:=Finset.exists_mem_ne (by omega : 1 < f.card) v
        have hfeq : f={v,x}:=eq_of_subset_of_card_le
          (fun a ha=>by rcases mem_insert.mp ha with rfl | ha';exact hsp.2;rw [mem_singleton] at ha';exact ha'▸hxf)
          (by rw [card_pair hxv.symm];omega) |>.symm
        rcases hnonv_in_node x (G.edge_sub f hf hxf) hxv with ⟨t,hxt⟩;exact ⟨x,⟨t,mem_filter.mpr ⟨hxt,hxv,hfeq▸hf⟩⟩,hfeq.symm⟩
      · left
        let t:=eEquiv ⟨f,mem_filter.mpr ⟨hf,hsp⟩⟩
        exact ⟨t,by simp [nodeE,t]⟩
    · rintro (⟨t,rfl⟩ | ⟨p,⟨t,hpt⟩,rfl⟩)
      · exact hnode_mem t
      · exact (mem_filter.mp hpt).2.2
  have hdegv_eq : M.card+∑ t : Fin (n+1),(P t).card=vertexDeg G v:=by
    have hsp_eq : G.edges.filter (fun f=>v∈f) =
        (M.image nodeE)∪((Finset.univ.biUnion P).image (fun p=>({v,p} : Finset ℕ))):=by
      ext f
      simp only [mem_filter,mem_union,mem_image,mem_biUnion,mem_univ,true_and];constructor
      · rintro ⟨hf,hvf⟩
        by_cases hsp : f.card=2∧v∈f
        · right
          obtain ⟨x,hxf,hxv⟩:=Finset.exists_mem_ne (by omega : 1 < f.card) v
          have hfeq : f={v,x}:=eq_of_subset_of_card_le
            (fun a ha=>by rcases mem_insert.mp ha with rfl | ha';exact hsp.2;rw [mem_singleton] at ha';exact ha'▸hxf)
            (by rw [card_pair hxv.symm];omega) |>.symm
          rcases hnonv_in_node x (G.edge_sub f hf hxf) hxv with ⟨t,hxt⟩;exact ⟨x,⟨t,mem_filter.mpr ⟨hxt,hxv,hfeq▸hf⟩⟩,hfeq.symm⟩
        · left
          let t:=eEquiv ⟨f,mem_filter.mpr ⟨hf,hsp⟩⟩
          exact ⟨t,mem_filter.mpr ⟨mem_univ t,by simpa [nodeE,t] using hvf⟩,by simp [nodeE,t]⟩
      · rintro (⟨t,htM,rfl⟩ | ⟨p,⟨t,hpt⟩,rfl⟩)
        · exact ⟨hnode_mem t,(mem_filter.mp htM).2⟩
        · exact ⟨(mem_filter.mp hpt).2.2,mem_insert_self _ _⟩
    have hdisj_ms : Disjoint (M.image nodeE) ((Finset.univ.biUnion P).image (fun p=>({v,p} : Finset ℕ))):=by
      rw [disjoint_left];intro f hf1 hf2;rcases mem_image.mp hf1 with ⟨t,_,rfl⟩;rcases mem_image.mp hf2 with ⟨p,hp,hfeq⟩;rcases mem_biUnion.mp hp with ⟨s,-,hps⟩;have hpv : p≠v:=(mem_filter.mp hps).2.1;exact hnode_not_spoke t ⟨by rw [← hfeq,card_pair hpv.symm],hfeq▸mem_insert_self _ _⟩
    have hsp_inj : Set.InjOn (fun p : ℕ => ({v,p} : Finset ℕ)) (Finset.univ.biUnion P : Set ℕ):=by
      intro p₁ hp₁ p₂ hp₂ heq;rcases mem_biUnion.mp hp₁ with ⟨s,-,hps⟩;have hp1v : p₁≠v:=(mem_filter.mp hps).2.1;dsimp only at heq;have hmem : p₁∈({v,p₂} : Finset ℕ):=heq▸mem_insert_of_mem (mem_singleton_self _);simp only [mem_insert,mem_singleton] at hmem;exact hmem.resolve_left hp1v
    rw [vertexDeg,hsp_eq,card_union_of_disjoint hdisj_ms,Finset.card_image_of_injective _ hnode_inj,card_image_of_injOn hsp_inj,card_biUnion (fun a _ b _ hab=>hP_disj a b hab)]
  let branchNodes (s t : Fin (n+1)) : Finset (Fin (n+1)):=Finset.univ.filter (fun u=>T.dist s u < T.dist t u)
  let branchG (s t : Fin (n+1)) : Hypergraph :=
    { verts:=insert v ((branchNodes s t).biUnion B)
      edges:=((branchNodes s t).image nodeE) ∪
        (((branchNodes s t).biUnion P).image (fun p=>({v,p} : Finset ℕ)))
      edge_sub:=fun f hf=>by
        rcases mem_union.mp hf with hfN | hfS
        · rcases mem_image.mp hfN with ⟨u,hu,rfl⟩
          intro x hx;by_cases hxv : x=v
          · exact hxv▸mem_insert_self _ _
          · exact mem_insert_of_mem (mem_biUnion.mpr ⟨u,hu,hB_eq u▸mem_erase.mpr ⟨hxv,hx⟩⟩)
        · rcases mem_image.mp hfS with ⟨p,hp,rfl⟩
          rcases mem_biUnion.mp hp with ⟨u,hu,hpu⟩;intro x hx;simp only [mem_insert,mem_singleton] at hx;rcases hx with rfl | rfl
          · exact mem_insert_self _ _
          · exact mem_insert_of_mem (mem_biUnion.mpr ⟨u,hu,mem_union_left _ hpu⟩)
      edge_card:=fun f hf=>by
        rcases mem_union.mp hf with hfN | hfS
        · rcases mem_image.mp hfN with ⟨u,_,rfl⟩;exact G.edge_card _ (hnode_mem u)
        · rcases mem_image.mp hfS with ⟨p,hp,rfl⟩
          rcases mem_biUnion.mp hp with ⟨u,-,hpu⟩;exact G.edge_card _ (mem_filter.mp hpu).2.2 }
  have hbranch_prop : ∀ s t : Fin (n+1),T.Adj s t->IsProperSubhypergraph (branchG s t) G:=by
    intro s t hst;refine ⟨⟨?_,?_⟩,Or.inr ?_⟩
    · intro x hx
      rw [hV_eq];rcases mem_insert.mp hx with rfl | hxU
      · exact mem_insert_self _ _
      · rcases mem_biUnion.mp hxU with ⟨u,-,hxu⟩
        exact mem_insert_of_mem (mem_biUnion.mpr ⟨u,mem_univ u,hxu⟩)
    · intro f hf
      rcases mem_union.mp hf with hfN | hfS
      · rcases mem_image.mp hfN with ⟨u,_,rfl⟩;exact hnode_mem u
      · rcases mem_image.mp hfS with ⟨p,hp,rfl⟩
        rcases mem_biUnion.mp hp with ⟨u,-,hpu⟩;exact (mem_filter.mp hpu).2.2
    · intro hEeq
      have ht_in : nodeE t∈(branchG s t).edges:=hEeq.symm▸hnode_mem t;rcases mem_union.mp ht_in with hfN | hfS
      · rcases mem_image.mp hfN with ⟨u,hu,heq⟩
        have hut : u=t:=hnode_inj heq;subst hut;exact (tree_branch_props hT_tree hst).2.2.1 (mem_filter.mp hu).2
      · rcases mem_image.mp hfS with ⟨p,hp,hfeq⟩
        rcases mem_biUnion.mp hp with ⟨u,-,hpu⟩;have hpv : p≠v:=(mem_filter.mp hpu).2.1;exact hnode_not_spoke t ⟨by rw [← hfeq,card_pair hpv.symm],hfeq▸mem_insert_self _ _⟩
  let branchCol (s t : Fin (n+1)) (α : Fin 2) : Prop:=∃ c : ℕ → Fin 2,IsProperColoring (branchG s t) 2 c∧c v=0∧c (pEdge s(s,t)) = α
  have hbranch_ne : ∀ s t : Fin (n+1),T.Adj s t->∃ α : Fin 2,branchCol s t α := by
    intro s t hst;rcases hG.2 (branchG s t) (hbranch_prop s t hst) with ⟨c₀,hc₀⟩;let σ : Equiv.Perm (Fin 2):=Equiv.swap (c₀ v) 0;exact ⟨σ (c₀ (pEdge s(s,t))),σ ∘ c₀,(colorable_iff_perm σ).mpr hc₀,by simp [σ],rfl⟩
  have hbranch_disj : ∀ (t s₁ s₂ : Fin (n+1)),T.Adj s₁ t->T.Adj s₂ t->s₁≠s₂->Disjoint (branchNodes s₁ t) (branchNodes s₂ t):=by
    intro t s₁ s₂ hs1 hs2 hne;rw [disjoint_left];intro u hu1 hu2;have h1 : T.dist s₁ u < T.dist t u:=(mem_filter.mp hu1).2;have h2 : T.dist s₂ u < T.dist t u:=(mem_filter.mp hu2).2;have hu_net : u≠t:=fun h=>by subst h;simp at h1
    rcases (tree_parent_unique hT_tree u).2 t hu_net.symm with ⟨w,⟨hwt,hdw⟩,hw_uniq⟩;have hs1eq : s₁=w:=hw_uniq s₁ ⟨hs1,by rwa [SimpleGraph.dist_comm (u:=u) (v:=s₁),SimpleGraph.dist_comm (u:=u) (v:=t)]⟩
    have hs2eq : s₂=w:=hw_uniq s₂ ⟨hs2,by rwa [SimpleGraph.dist_comm (u:=u) (v:=s₂),SimpleGraph.dist_comm (u:=u) (v:=t)]⟩
    exact hne (hs1eq.trans hs2eq.symm)
  have hbranch_cover : ∀ (t u : Fin (n+1)),u≠t->∃ s : Fin (n+1),T.Adj s t∧u∈branchNodes s t:=by
    intro t u hut;rcases (tree_parent_unique hT_tree u).2 t hut.symm with ⟨s,⟨hst,hds⟩,_⟩;refine ⟨s,hst,mem_filter.mpr ⟨mem_univ u,?_⟩⟩;rwa [SimpleGraph.dist_comm (u:=s) (v:=u),SimpleGraph.dist_comm (u:=t) (v:=u)]
  have hbranch_verts_disj : ∀ (t s₁ s₂ : Fin (n+1)),T.Adj s₁ t->T.Adj s₂ t->s₁≠s₂->Disjoint ((branchNodes s₁ t).biUnion B) ((branchNodes s₂ t).biUnion B):=by
    intro t s₁ s₂ hs1 hs2 hne;rw [disjoint_left];intro x hx1 hx2;rcases mem_biUnion.mp hx1 with ⟨u₁,hu₁,hxu1⟩;rcases mem_biUnion.mp hx2 with ⟨u₂,hu₂,hxu2⟩;have hu12 : u₁≠u₂:=fun h=>disjoint_left.mp (hbranch_disj t s₁ s₂ hs1 hs2 hne) hu₁ (h▸hu₂);rw [hB_eq u₁,mem_erase] at hxu1;rw [hB_eq u₂,mem_erase] at hxu2;have hadj : T.Adj u₁ u₂:=⟨hu12,x,G.edge_sub _ (hnode_mem u₁) hxu1.2,hxu1.1,hxu1.2,hxu2.2⟩;have hnot : u₂∉branchNodes s₁ t:=fun h=>disjoint_left.mp (hbranch_disj t s₁ s₂ hs1 hs2 hne) h hu₂;have hcross:=(tree_branch_props hT_tree hs1).2.2.2 u₁ u₂ hadj (mem_filter.mp hu₁).2 (fun h=>hnot (mem_filter.mpr ⟨mem_univ _,h⟩));have ht_in : t∈branchNodes s₂ t:=hcross.2▸hu₂;exact (tree_branch_props hT_tree hs2).2.2.1 (mem_filter.mp ht_in).2
  have hbranch_disj_Pt : ∀ (t s : Fin (n+1)),T.Adj s t->Disjoint ((branchNodes s t).biUnion B) (P t):=by
    intro t s hst;rw [disjoint_left];intro x hxB hxPt;rcases mem_biUnion.mp hxB with ⟨u,hu,hxu⟩;have hut : u≠t:=fun h=>(tree_branch_props hT_tree hst).2.2.1 (by subst h;exact (mem_filter.mp hu).2)
    rcases mem_union.mp hxu with hxPu | hxEu
    · exact disjoint_left.mp (hP_disj u t hut) hxPu hxPt
    · rcases mem_image.mp hxEu with ⟨w,hw,rfl⟩
      exact hp_notP s(u,w) (mem_filter.mp hw).2 t hxPt
  have hbranch_meet_Bt : ∀ (t s : Fin (n+1)),T.Adj s t->∀ x∈B t,x∈(branchNodes s t).biUnion B↔x=pEdge s(s,t):=by
    intro t s hst x hxBt;constructor
    · intro hxU
      rcases mem_biUnion.mp hxU with ⟨u,hu,hxu⟩;have hut : u≠t:=fun h=>(tree_branch_props hT_tree hst).2.2.1 (by subst h;exact (mem_filter.mp hu).2)
      rw [hB_eq u,mem_erase] at hxu;rw [hB_eq t,mem_erase] at hxBt;have hadj : T.Adj u t:=⟨hut,x,G.edge_sub _ (hnode_mem t) hxBt.2,hxBt.1,hxu.2,hxBt.2⟩;have hcross:=(tree_branch_props hT_tree hst).2.2.2 u t hadj (mem_filter.mp hu).2 (tree_branch_props hT_tree hst).2.2.1;have hcu : u=s:=hcross.1;rw [hcu] at hadj hxu;have hsp:=hpEdge_spec s t hst;exact hno_par s t hst.1 x (pEdge s(s,t)) hxBt.1 hsp.2.1 hxu.2 hxBt.2 hsp.2.2.1 hsp.2.2.2
    · rintro rfl
      exact mem_biUnion.mpr ⟨s,mem_filter.mpr ⟨mem_univ s,(tree_branch_props hT_tree hst).2.1⟩,hB_eq s▸mem_erase.mpr ⟨(hpEdge_spec s t hst).2.1,(hpEdge_spec s t hst).2.2.1⟩⟩
  have hnode_mono : ∀ (t : Fin (n+1)) (α : Fin (n+1)->Fin 2),(∀ s : Fin (n+1),T.Adj s t->branchCol s t (α s))->∃ c_t : Fin 2,(∀ s : Fin (n+1),T.Adj s t → α s=c_t)∧(t∈M->c_t=0)∧((P t).Nonempty->c_t=1):=by
    intro t α hα;choose cb hcb_prop hcb_v hcb_p using fun s (h : T.Adj s t)=>hα s h
    let c : ℕ → Fin 2:=fun x =>
      if x=v then 0
      else if hx : ∃ s : Fin (n+1),T.Adj s t∧x∈(branchNodes s t).biUnion B then
        cb (Classical.choose hx) (Classical.choose_spec hx).1 x
      else 1
    have hcv : c v=0:=by simp [c]
    have hcb_agree : ∀ (s : Fin (n+1)) (hst : T.Adj s t) (x : ℕ),x∈(branchG s t).verts->c x=cb s hst x:=by
      intro s hst x hx;rcases mem_insert.mp hx with rfl | hxU
      · rw [hcv,hcb_v s hst]
      · have hxv : x≠v:=by
          rcases mem_biUnion.mp hxU with ⟨u,-,hxu⟩;exact (mem_erase.mp (hB_eq u▸hxu)).1
        have hex : ∃ s' : Fin (n+1),T.Adj s' t∧x∈(branchNodes s' t).biUnion B:=⟨s,hst,hxU⟩;simp only [c,hxv,↓reduceIte,hex,↓reduceDIte];have hspec:=Classical.choose_spec hex
        have hseq : Classical.choose hex=s:=by
          by_contra hne
          exact disjoint_left.mp (hbranch_verts_disj t _ s hspec.1 hst hne) hspec.2 hxU
        have hcb_eq : ∀ (s' : Fin (n+1)) (h' : T.Adj s' t),s'=s->cb s' h' x=cb s hst x:=fun s' h' heq=>by subst heq;rfl
        exact hcb_eq _ _ hseq
    have hc_Pt : ∀ p∈P t,c p=1:=by
      intro p hp;have hpv : p≠v:=(mem_filter.mp hp).2.1
      have hnot : ¬ ∃ s : Fin (n+1),T.Adj s t∧p∈(branchNodes s t).biUnion B:=by
        rintro ⟨s,hst,hmem⟩
        exact disjoint_left.mp (hbranch_disj_Pt t s hst) hmem hp
      simp only [c,hpv,↓reduceIte,hnot,↓reduceDIte]
    have hmono : ∀ x∈nodeE t,∀ y∈nodeE t,c x=c y:=by
      by_contra hnot
      push Not at hnot
      apply hG.1
      refine ⟨c,fun f hf => ?_⟩
      by_cases hft : f=nodeE t
      · exact hft▸hnot
      · by_cases hsp : f.card=2∧v∈f
        · obtain ⟨x,hxf,hxv⟩:=Finset.exists_mem_ne (by omega : 1 < f.card) v
          have hfeq : f={v,x}:=eq_of_subset_of_card_le
            (fun a ha=>by rcases mem_insert.mp ha with rfl | ha';exact hsp.2;rw [mem_singleton] at ha';exact ha'▸hxf)
            (by rw [card_pair hxv.symm];omega) |>.symm
          rcases hnonv_in_node x (G.edge_sub f hf hxf) hxv with ⟨u,hxu⟩;have hxPu : x∈P u:=mem_filter.mpr ⟨hxu,hxv,hfeq▸hf⟩;by_cases hut : u=t
          · subst hut
            exact ⟨v,hsp.2,x,hxf,by rw [hcv,hc_Pt x hxPu];decide⟩
          · rcases hbranch_cover t u hut with ⟨s,hst,hus⟩
            have hsp_in : f∈(branchG s t).edges:=mem_union_right _ (mem_image.mpr ⟨x,mem_biUnion.mpr ⟨u,hus,hxPu⟩,hfeq.symm⟩);rcases hcb_prop s hst f hsp_in with ⟨a,ha,b,hb,hab⟩
            exact ⟨a,ha,b,hb,by
              rw [hcb_agree s hst a ((branchG s t).edge_sub f hsp_in ha),hcb_agree s hst b ((branchG s t).edge_sub f hsp_in hb)];exact hab⟩
        · let u:=eEquiv ⟨f,mem_filter.mpr ⟨hf,hsp⟩⟩
          have hfu : nodeE u=f:=by simp [nodeE,u]
          have hut : u≠t:=fun h=>hft (by rw [← hfu,h])
          rcases hbranch_cover t u hut with ⟨s,hst,hus⟩;have hf_in : f∈(branchG s t).edges:=mem_union_left _ (mem_image.mpr ⟨u,hus,hfu⟩);rcases hcb_prop s hst f hf_in with ⟨a,ha,b,hb,hab⟩
          exact ⟨a,ha,b,hb,by
            rw [hcb_agree s hst a ((branchG s t).edge_sub f hf_in ha),hcb_agree s hst b ((branchG s t).edge_sub f hf_in hb)];exact hab⟩
    obtain ⟨x₀,hx₀⟩:=card_pos.mp (by have:=hB_card t;omega : 0 < (B t).card)
    have hx₀_in : x₀∈nodeE t:=mem_of_mem_erase (hB_eq t▸hx₀);refine ⟨c x₀,fun s hst => ?_,fun htM => ?_,fun ⟨p,hp⟩ => ?_⟩
    · have hp_in : pEdge s(s,t)∈nodeE t:=(hpEdge_spec s t hst).2.2.2
      have hp_br : pEdge s(s,t)∈(branchG s t).verts:=mem_insert_of_mem ((hbranch_meet_Bt t s hst _ (hB_eq t▸mem_erase.mpr ⟨(hpEdge_spec s t hst).2.1,hp_in⟩)).mpr rfl);rw [← hcb_p s hst,← hcb_agree s hst _ hp_br];exact hmono _ hp_in x₀ hx₀_in
    · rw [← hcv];exact (hmono v (mem_filter.mp htM).2 x₀ hx₀_in).symm
    · rw [← hc_Pt p hp];exact (hmono p (mem_filter.mp hp).1 x₀ hx₀_in).symm
  have hex_cNode : ∀ t : Fin (n+1),∃ c_t : Fin 2,(∀ s : Fin (n+1),T.Adj s t->∀ γ : Fin 2,branchCol s t γ → γ = c_t)∧(t∈M->c_t=0)∧((P t).Nonempty->c_t=1):=by
    intro t
    let α₀ : Fin (n+1)->Fin 2:=fun s =>
      if h : T.Adj s t then Classical.choose (hbranch_ne s t h) else 0
    have hα₀ : ∀ s : Fin (n+1),T.Adj s t->branchCol s t (α₀ s):=fun s h=>by
      simp only [α₀,h,↓reduceDIte];exact Classical.choose_spec (hbranch_ne s t h)
    rcases hnode_mono t α₀ hα₀ with ⟨c_t,hct_br,hct_M,hct_P⟩;refine ⟨c_t,fun s₀ hs₀ γ hγ => ?_,hct_M,hct_P⟩;let α₁ : Fin (n+1)->Fin 2:=fun s=>if s=s₀ then γ else α₀ s
    have hα₁ : ∀ s : Fin (n+1),T.Adj s t->branchCol s t (α₁ s):=fun s h=>by
      dsimp only [α₁];split_ifs with hs
      · exact hs▸hγ
      · exact hα₀ s h
    rcases hnode_mono t α₁ hα₁ with ⟨c_t',hct'_br,hct'_M,hct'_P⟩;have hγ_eq : γ = c_t':=by simpa [α₁] using hct'_br s₀ hs₀
    rw [hγ_eq];have hp0_mem : pEdge s(s₀,t)∈B t:=hB_eq t▸mem_erase.mpr ⟨(hpEdge_spec s₀ t hs₀).2.1,(hpEdge_spec s₀ t hs₀).2.2.2⟩;obtain ⟨z,hzB,hzne⟩:=Finset.exists_mem_ne (by have:=hB_card t;omega : 1 < (B t).card) (pEdge s(s₀,t))
    rcases mem_union.mp hzB with hzP | hzE
    · rw [hct'_P ⟨z,hzP⟩,hct_P ⟨z,hzP⟩]
    · rcases mem_image.mp hzE with ⟨s₁,hs₁,rfl⟩
      have hs1t : T.Adj s₁ t:=(mem_filter.mp hs₁).2.symm;have hs1ne : s₁≠s₀:=fun h=>hzne (by rw [h,Sym2.eq_swap])
      have h1 : α₀ s₁=c_t:=hct_br s₁ hs1t;have h2 : α₁ s₁=c_t':=hct'_br s₁ hs1t;simp only [α₁,hs1ne,↓reduceIte] at h2;exact h2.symm.trans h1
  choose cNode hcNode_br hcNode_M hcNode_P using hex_cNode
  have hcNode_adj : ∀ s t : Fin (n+1),T.Adj s t->cNode s≠cNode t:=by
    intro s t hst;rcases hbranch_ne s t hst with ⟨α,c,hc_prop,hcv,hcp⟩;have hα_ct : α = cNode t:=hcNode_br t s hst α ⟨c,hc_prop,hcv,hcp⟩
    have hother_col : ∀ x∈nodeE s,x≠pEdge s(s,t)->c x=cNode s:=by
      intro x hxs hxne;by_cases hxv : x=v
      · subst hxv;rw [hcv,hcNode_M s (mem_filter.mpr ⟨mem_univ s,hxs⟩)]
      · have hxB : x∈B s:=hB_eq s▸mem_erase.mpr ⟨hxv,hxs⟩
        rcases mem_union.mp hxB with hxP | hxE
        ·
          have hsp_in : ({v,x} : Finset ℕ)∈(branchG s t).edges:=mem_union_right _ (mem_image.mpr
              ⟨x,mem_biUnion.mpr ⟨s,mem_filter.mpr ⟨mem_univ s,(tree_branch_props hT_tree hst).2.1⟩,hxP⟩,rfl⟩)
          rcases hc_prop {v,x} hsp_in with ⟨a,ha,b,hb,hab⟩
          have hcx_ne0 : c x≠0:=by
            simp only [mem_insert,mem_singleton] at ha hb;rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
            · exact (hab rfl).elim
            · rw [hcv] at hab;exact hab.symm
            · rw [hcv] at hab;exact hab
            · exact (hab rfl).elim
          have hcx1 : c x=1:=by
            rcases Fin.eq_zero_or_eq_succ (c x) with h0 | ⟨j,hj⟩
            · exact absurd h0 hcx_ne0
            · rw [hj,Subsingleton.elim j 0];rfl
          rw [hcx1,hcNode_P s ⟨x,hxP⟩]
        · rcases mem_image.mp hxE with ⟨u,hu,rfl⟩
          have hus : T.Adj u s:=(mem_filter.mp hu).2.symm;have hut : u≠t:=fun h=>hxne (by rw [h])
          have hsub_nodes : branchNodes u s⊆branchNodes s t:=by
            intro w hw;by_contra hnot;have hw_us : T.dist u w < T.dist s w:=(mem_filter.mp hw).2
            have hw_ts : T.dist t w < T.dist s w:=by
              have h1:=(tree_branch_props hT_tree hst).1 w;have h2 : ¬ (T.dist s w < T.dist t w):=fun h=>hnot (mem_filter.mpr ⟨mem_univ w,h⟩);omega
            have hws : w≠s:=fun h=>by subst h;simp at hw_us
            rcases (tree_parent_unique hT_tree w).2 s hws.symm with ⟨z,⟨hzs,hdz⟩,hz_uniq⟩;have huz : u=z:=hz_uniq u ⟨hus,by rwa [SimpleGraph.dist_comm (u:=w) (v:=u),SimpleGraph.dist_comm (u:=w) (v:=s)]⟩
            have htz : t=z:=hz_uniq t ⟨hst.symm,by rwa [SimpleGraph.dist_comm (u:=w) (v:=t),SimpleGraph.dist_comm (u:=w) (v:=s)]⟩
            exact hut (huz.trans htz.symm)
          have hsub_G : IsSubhypergraph (branchG u s) (branchG s t):=by
            constructor
            · intro a ha
              rcases mem_insert.mp ha with rfl | haU
              · exact mem_insert_self _ _
              · rcases mem_biUnion.mp haU with ⟨w,hw,haw⟩
                exact mem_insert_of_mem (mem_biUnion.mpr ⟨w,hsub_nodes hw,haw⟩)
            · intro f hf
              rcases mem_union.mp hf with hfN | hfS
              · rcases mem_image.mp hfN with ⟨w,hw,rfl⟩
                exact mem_union_left _ (mem_image.mpr ⟨w,hsub_nodes hw,rfl⟩)
              · rcases mem_image.mp hfS with ⟨p,hp,rfl⟩
                rcases mem_biUnion.mp hp with ⟨w,hw,hpw⟩;exact mem_union_right _ (mem_image.mpr ⟨p,mem_biUnion.mpr ⟨w,hsub_nodes hw,hpw⟩,rfl⟩)
          have hbc : branchCol u s (c (pEdge s(u,s))):=⟨c,properColoring_mono hsub_G hc_prop,hcv,rfl⟩;rw [Sym2.eq_swap];exact hcNode_br s u hus (c (pEdge s(u,s))) hbc
    have hs_in : nodeE s∈(branchG s t).edges:=mem_union_left _ (mem_image.mpr ⟨s,mem_filter.mpr ⟨mem_univ s,(tree_branch_props hT_tree hst).2.1⟩,rfl⟩);rcases hc_prop (nodeE s) hs_in with ⟨x,hx,y,hy,hxy⟩;intro heq;have hpx : c (pEdge s(s,t))=cNode s:=by rw [hcp,hα_ct,heq]
    have hcx : c x=cNode s:=by
      by_cases h : x=pEdge s(s,t)
      · exact h▸hpx
      · exact hother_col x hx h
    have hcy : c y=cNode s:=by
      by_cases h : y=pEdge s(s,t)
      · exact h▸hpx
      · exact hother_col y hy h
    exact hxy (hcx.trans hcy.symm)
  let σ : Fin (n+1)->Bool:=fun t=>decide (cNode t=1)
  refine ⟨n,T,inferInstance,v,pEdge,P,M,σ,hT_tree,?_,?_,?_,hp_inj,hp_nev,hv_notP,hP_disj,hp_notP,hB_card,by omega,hV_eq,hE_eq⟩
  · intro t₁ t₂ hadj hσeq
    have hne:=hcNode_adj t₁ t₂ hadj;dsimp only [σ] at hσeq;generalize cNode t₁=a at hne hσeq;generalize cNode t₂=b at hne hσeq;fin_cases a <;> fin_cases b <;> first | exact absurd rfl hne | exact absurd hσeq (by decide)
  · intro t htM
    dsimp only [σ];rw [hcNode_M t htM];rfl
  · intro t htP
    dsimp only [σ];rw [hcNode_P t htP];rfl
private lemma inC2_iff_inRecC2 (G : Hypergraph) : InC2 G↔InRecC2 G:=by
  refine ⟨?_,fun h=>(inRecC2_inC2_and_card h).1⟩
  suffices ∀ m : ℕ,∀ H : Hypergraph,H.verts.card<=m->InC2 H->InRecC2 H by
    exact this G.verts.card G le_rfl
  intro m;induction m with
  | zero =>
    intro H hle hH;have:=critical_card_ge (by omega) hH.1;omega
  | succ m ih =>
    intro H hle hH;let high : Finset ℕ := H.verts.filter (fun x=>3<=vertexDeg H x);by_cases hhigh : high.card<=1
    ·
      apply InRecC2.base
      by_cases h0 : high.card=0
      · left
        apply oddCycle_of_all_deg_le_two hH.1
        intro x hx;by_contra hgt;have hmem : x∈high:=mem_filter.mpr ⟨hx,by omega⟩
        have hpos : 0 < high.card:=card_pos.mpr ⟨x,hmem⟩;omega
      · right
        have h1 : high.card=1:=by omega
        obtain ⟨v,hv_eq⟩:=card_eq_one.mp h1;have hv_mem : v∈high:=hv_eq.symm▸mem_singleton_self v;rcases mem_filter.mp hv_mem with ⟨hvV,hdegv⟩;apply labeledTree_of_one_high_deg hH.1 hvV hdegv;intro x hx hxv;have hge2 : 2<=vertexDeg H x:=critical_deg_ge (by omega) hH.1 hx
        have hle2 : vertexDeg H x<=2:=by
          by_contra hgt
          have hx_in : x∈high:=mem_filter.mpr ⟨hx,by omega⟩
          rw [hv_eq,mem_singleton] at hx_in;exact hxv hx_in
        omega
    ·
      obtain ⟨a,ha,b,hb,hab⟩:=one_lt_card.mp (by omega : 1 < high.card)
      rcases mem_filter.mp ha with ⟨haV,hdega⟩;rcases mem_filter.mp hb with ⟨hbV,hdegb⟩;rcases hH.2 a haV b hbV hab with ⟨X,hXV,haX,hbX,hcut_le⟩;have hcut_ge : 2<=(edgeCut H X).card:=critical_cut_ge (by omega) hH.1 hXV ⟨a,haX⟩ ⟨b,mem_sdiff.mpr ⟨hbV,hbX⟩⟩
      have hcut2 : (edgeCut H X).card=2:=by omega
      have hX2 : 2<=X.card:=by
        by_contra hlt
        have h1 : X.card=1:=by have:=card_pos.mpr ⟨a,haX⟩;omega
        obtain ⟨x,hx_eq⟩:=card_eq_one.mp h1;have hxa : a=x:=mem_singleton.mp (hx_eq▸haX);subst hxa
        have heq : edgeCut H {a}=H.edges.filter (fun e=>a∈e):=by
          ext e;simp only [edgeCut,mem_filter]
          constructor
          · rintro ⟨he,⟨z,hz⟩,_⟩;rw [mem_inter,mem_singleton] at hz;exact ⟨he,hz.2▸hz.1⟩
          · rintro ⟨he,hae⟩
            refine ⟨he,⟨a,mem_inter.mpr ⟨hae,mem_singleton_self a⟩⟩,?_⟩
            obtain ⟨w,hw,hwa⟩:=Finset.exists_mem_ne (by have:=H.edge_card e he;omega : 1 < e.card) a
            exact ⟨w,mem_inter.mpr ⟨hw,mem_sdiff.mpr ⟨H.edge_sub e he hw,by simp [hwa]⟩⟩⟩
        rw [hx_eq,heq] at hcut2;rw [vertexDeg] at hdega;omega
      have hY2 : 2<=(H.verts \ X).card:=by
        by_contra hlt
        have hbY : b∈H.verts \ X:=mem_sdiff.mpr ⟨hbV,hbX⟩;have h1 : (H.verts \ X).card=1:=by have:=card_pos.mpr ⟨b,hbY⟩;omega
        obtain ⟨y,hy_eq⟩:=card_eq_one.mp h1;have hyb : b=y:=mem_singleton.mp (hy_eq▸hbY);subst hyb
        have heq : edgeCut H {b}=H.edges.filter (fun e=>b∈e):=by
          ext e;simp only [edgeCut,mem_filter]
          constructor
          · rintro ⟨he,⟨z,hz⟩,_⟩;rw [mem_inter,mem_singleton] at hz;exact ⟨he,hz.2▸hz.1⟩
          · rintro ⟨he,hbe⟩
            refine ⟨he,⟨b,mem_inter.mpr ⟨hbe,mem_singleton_self b⟩⟩,?_⟩
            obtain ⟨w,hw,hwb⟩:=Finset.exists_mem_ne (by have:=H.edge_card e he;omega : 1 < e.card) b
            exact ⟨w,mem_inter.mpr ⟨hw,mem_sdiff.mpr ⟨H.edge_sub e he hw,by simp [hwb]⟩⟩⟩
        rw [← edgeCut_symm H hXV,hy_eq,heq] at hcut2;rw [vertexDeg] at hdegb;omega
      rcases critical_toft_decompose_of_2cut hH hXV hX2 hY2 hcut2 with ⟨G₁,G₂,hG₁,hG₂,hlt1,hlt2,hSp⟩;exact InRecC2.split (ih G₁ (by omega) hG₁) (ih G₂ (by omega) hG₂) hSp
private lemma inC2_card_eq (G : Hypergraph) (hG : InC2 G) : G.edges.card=G.verts.card:=(inRecC2_inC2_and_card ((inC2_iff_inRecC2 G).mp hG)).2
private lemma hyperwheel_inC2 {G : Hypergraph} (hW : IsHyperwheel G) : InC2 G:=by
  classical
  rcases hW with ⟨u,huV,R,huR,hR2,hV,hE⟩;by_cases hR3 : 3<=R.card
  ·
    apply (labeledTree_inC2_and_card ?_).1
    refine ⟨0,⊥,inferInstance,u,fun _=>0,fun _=>R,∅,fun _=>true,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · refine ⟨⟨fun a b=>by fin_cases a;fin_cases b;exact SimpleGraph.Reachable.refl _⟩,fun a c hc => ?_⟩
      cases c with
      | nil=>exact absurd hc.three_le_length (by simp)
      | cons h _=>exact h.elim
    · intro a b h;exact h.elim
    · intro t ht;exact (notMem_empty t ht).elim
    · intro t _;rfl
    · intro e₁ e₂ he₁;induction e₁ using Sym2.ind with | _ a b=>exact he₁.elim
    · intro e he;induction e using Sym2.ind with | _ a b=>exact he.elim
    · intro t;exact huR
    · intro a b hab;fin_cases a;fin_cases b;exact (hab rfl).elim
    · intro e he;induction e using Sym2.ind with | _ a b=>exact he.elim
    · intro t;fin_cases t;simpa [SimpleGraph.bot_adj] using hR2
    · simpa using hR3
    · simp [hV,SimpleGraph.bot_adj]
    · simp [hE,SimpleGraph.bot_adj]
  ·
    have hR2eq : R.card=2:=by omega
    obtain ⟨a,b,hab,rfl⟩:=card_eq_two.mp hR2eq;have hua : u≠a:=fun h=>huR (h▸mem_insert_self _ _);have hub : u≠b:=fun h=>huR (h▸mem_insert_of_mem (mem_singleton_self _));apply (oddCycle_inC2_and_card ?_).1;let f : Fin 3 → ℕ := fun i=>if i=0 then u else if i=1 then a else b;refine ⟨1,f,le_rfl,?_,?_,?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢
      · exact (hua hij).elim
      · exact (hub hij).elim
      · exact (hua hij.symm).elim
      · exact (hab hij).elim
      · exact (hub hij.symm).elim
      · exact (hab hij.symm).elim
    · rw [hV];ext x
      simp only [mem_insert,mem_singleton,mem_image,mem_univ,true_and];constructor
      · rintro (rfl | rfl | rfl)
        · exact ⟨0,rfl⟩
        · exact ⟨1,rfl⟩
        · exact ⟨2,rfl⟩
      · rintro ⟨i,rfl⟩;fin_cases i <;> simp [f]
    · rw [hE];ext e
      simp only [mem_insert,mem_image,mem_singleton,mem_univ,true_and];constructor
      · rintro (rfl | ⟨r,rfl | rfl,rfl⟩)
        · exact ⟨1,by simp [f]⟩
        · exact ⟨0,by simp [f]⟩
        · exact ⟨2,by simp [f,Finset.pair_comm]⟩
      · rintro ⟨i,rfl⟩
        fin_cases i
        · right;exact ⟨a,Or.inl rfl,by simp [f]⟩
        · left;simp [f]
        · right;exact ⟨b,Or.inr rfl,by simp [f,Finset.pair_comm]⟩
private lemma hajosJoin_preserves_inC2 {G₁ G₂ G : Hypergraph}
    (hG₁ : InC2 G₁) (hG₂ : InC2 G₂) (hJ : IsHajosJoin G₁ G₂ G) : InC2 G:=by
  classical
  rcases hJ with ⟨hdisj,e₁,e₂,v₁,v₂,z,inclZ,he₁,he₂,hv₁,hv₂,hz₁,hz₂,hV,hE⟩;let repl₁ : Finset ℕ → Finset ℕ := fun f=>if v₁∈f then insert z (f.erase v₁) else f;let repl₂ : Finset ℕ → Finset ℕ := fun f=>if v₂∈f then insert z (f.erase v₂) else f;let eStar : Finset ℕ := (e₁.erase v₁)∪(e₂.erase v₂);let eNew : Finset ℕ := if inclZ then insert z eStar else eStar;have hE' : G.edges=insert eNew ((G₁.edges.erase e₁).image repl₁∪(G₂.edges.erase e₂).image repl₂):=hE;have hv1V : v₁∈G₁.verts:=G₁.edge_sub e₁ he₁ hv₁;have hv2V : v₂∈G₂.verts:=G₂.edge_sub e₂ he₂ hv₂
  have hmap1 : ∀ x∈G₁.verts,(if x=v₁ then z else x)∈G.verts:=by
    intro x hx;rw [hV];by_cases h : x=v₁
    · simp [h]
    · simp only [h,↓reduceIte]
      exact mem_insert_of_mem (mem_union_left _ (mem_erase.mpr ⟨h,hx⟩))
  have hmap2 : ∀ y∈G₂.verts,(if y=v₂ then z else y)∈G.verts:=by
    intro y hy;rw [hV];by_cases h : y=v₂
    · simp [h]
    · simp only [h,↓reduceIte]
      exact mem_insert_of_mem (mem_union_right _ (mem_erase.mpr ⟨h,hy⟩))
  have hrepl1_eq : ∀ f : Finset ℕ,repl₁ f=f.image (fun x=>if x=v₁ then z else x):=by
    intro f;ext a;simp only [repl₁,mem_image];by_cases hv : v₁∈f
    · simp only [hv,↓reduceIte,mem_insert,mem_erase]
      constructor
      · rintro (rfl | ⟨hav,haf⟩)
        · exact ⟨v₁,hv,by simp⟩
        · exact ⟨a,haf,by simp [hav]⟩
      · rintro ⟨x,hxf,rfl⟩
        by_cases hx : x=v₁
        · left;simp [hx]
        · right;simp [hx,hxf]
    · simp only [hv,↓reduceIte]
      constructor
      · intro ha;have hne : a≠v₁:=fun h=>hv (h▸ha);exact ⟨a,ha,by simp [hne]⟩
      · rintro ⟨x,hxf,rfl⟩;have hx : x≠v₁:=fun h=>hv (h▸hxf);simp [hx,hxf]
  have hrepl2_eq : ∀ f : Finset ℕ,repl₂ f=f.image (fun y=>if y=v₂ then z else y):=by
    intro f;ext a;simp only [repl₂,mem_image];by_cases hv : v₂∈f
    · simp only [hv,↓reduceIte,mem_insert,mem_erase]
      constructor
      · rintro (rfl | ⟨hav,haf⟩)
        · exact ⟨v₂,hv,by simp⟩
        · exact ⟨a,haf,by simp [hav]⟩
      · rintro ⟨y,hyf,rfl⟩
        by_cases hy : y=v₂
        · left;simp [hy]
        · right;simp [hy,hyf]
    · simp only [hv,↓reduceIte]
      constructor
      · intro ha;have hne : a≠v₂:=fun h=>hv (h▸ha);exact ⟨a,ha,by simp [hne]⟩
      · rintro ⟨y,hyf,rfl⟩;have hy : y≠v₂:=fun h=>hv (h▸hyf);simp [hy,hyf]
  have hnotcol : ¬ IsColorable G 2:=by
    rintro ⟨c,hc⟩
    let c₁ : ℕ → Fin 2:=fun x=>if x=v₁ then c z else c x
    let c₂ : ℕ → Fin 2:=fun y=>if y=v₂ then c z else c y
    have h1_mono : ∀ x∈e₁,c₁ x=c z:=by
      by_contra h
      push Not at h
      rcases h with ⟨x,hx,hcx⟩;apply hG₁.1.1;refine ⟨c₁,fun f hf => ?_⟩;by_cases hfe : f=e₁
      · subst hfe;exact ⟨x,hx,v₁,hv₁,by simp [c₁,hcx]⟩
      · have hrf : repl₁ f∈G.edges:=by
          rw [hE'];exact mem_insert_of_mem (mem_union_left _ (mem_image.mpr ⟨f,mem_erase.mpr ⟨hfe,hf⟩,rfl⟩))
        rcases hc (repl₁ f) hrf with ⟨a,ha,b,hb,hab⟩;rw [hrepl1_eq] at ha hb;rcases mem_image.mp ha with ⟨x₁,hx₁,rfl⟩;rcases mem_image.mp hb with ⟨x₂,hx₂,rfl⟩;exact ⟨x₁,hx₁,x₂,hx₂,by simp only [c₁];rw [← apply_ite c,← apply_ite c];exact hab⟩
    have h2_mono : ∀ y∈e₂,c₂ y=c z:=by
      by_contra h
      push Not at h
      rcases h with ⟨y,hy,hcy⟩;apply hG₂.1.1;refine ⟨c₂,fun f hf => ?_⟩;by_cases hfe : f=e₂
      · subst hfe;exact ⟨y,hy,v₂,hv₂,by simp [c₂,hcy]⟩
      · have hrf : repl₂ f∈G.edges:=by
          rw [hE'];exact mem_insert_of_mem (mem_union_right _ (mem_image.mpr ⟨f,mem_erase.mpr ⟨hfe,hf⟩,rfl⟩))
        rcases hc (repl₂ f) hrf with ⟨a,ha,b,hb,hab⟩;rw [hrepl2_eq] at ha hb;rcases mem_image.mp ha with ⟨y₁,hy₁,rfl⟩;rcases mem_image.mp hb with ⟨y₂,hy₂,rfl⟩;exact ⟨y₁,hy₁,y₂,hy₂,by simp only [c₂];rw [← apply_ite c,← apply_ite c];exact hab⟩
    have heNew_mono : ∀ a∈eNew,c a=c z:=by
      intro a ha
      have ha' : a=z∨a∈eStar:=by
        dsimp only [eNew] at ha;cases inclZ <;> simp at ha ⊢
        · exact Or.inr ha
        · exact ha
      rcases ha' with rfl | haS
      · rfl
      · rcases mem_union.mp haS with ha1 | ha2
        · rcases mem_erase.mp ha1 with ⟨hav1,hae1⟩
          have:=h1_mono a hae1;simpa [c₁,hav1] using this
        · rcases mem_erase.mp ha2 with ⟨hav2,hae2⟩
          have:=h2_mono a hae2;simpa [c₂,hav2] using this
    rcases hc eNew (hE▸mem_insert_self _ _) with ⟨a,ha,b,hb,hab⟩;exact hab ((heNew_mono a ha).trans (heNew_mono b hb).symm)
  have hcombine : ∀ (c₁ c₂ : ℕ → Fin 2),c₁ v₁=c₂ v₂->(∀ f∈G₁.edges.erase e₁,∃ x∈f,∃ y∈f,c₁ x≠c₁ y)->(∀ f∈G₂.edges.erase e₂,∃ x∈f,∃ y∈f,c₂ x≠c₂ y)->∃ c : ℕ → Fin 2,(∀ x∈G₁.verts.erase v₁,c x=c₁ x)∧(∀ y∈G₂.verts.erase v₂,c y=c₂ y)∧c z=c₁ v₁∧(∀ f∈G.edges.erase eNew,∃ a∈f,∃ b∈f,c a≠c b):=by
    intro c₁ c₂ hceq hc1 hc2
    let c : ℕ → Fin 2:=fun a =>
      if a=z then c₁ v₁
      else if a∈G₁.verts.erase v₁ then c₁ a
      else c₂ a
    have hcz : c z=c₁ v₁:=by simp [c]
    have hcG1 : ∀ x∈G₁.verts.erase v₁,c x=c₁ x:=fun x hx=>by
      have hxz : x≠z:=fun h=>hz₁ (h▸hx);simp only [c,hxz,↓reduceIte,hx]
    have hcG2 : ∀ y∈G₂.verts.erase v₂,c y=c₂ y:=fun y hy=>by
      have hyz : y≠z:=fun h=>hz₂ (h▸hy);have hy1 : y∉G₁.verts.erase v₁:=fun h=>disjoint_left.mp hdisj (mem_of_mem_erase h) (mem_of_mem_erase hy);simp only [c,hyz,↓reduceIte,hy1]
    refine ⟨c,hcG1,hcG2,hcz,fun f hf => ?_⟩
    have hfe : f≠eNew:=(mem_erase.mp hf).1;have hfG : f∈G.edges:=mem_of_mem_erase hf;rw [hE'] at hfG;have hf12:=(mem_insert.mp hfG).resolve_left hfe;rcases mem_union.mp hf12 with hf1 | hf2
    · rcases mem_image.mp hf1 with ⟨g,hg,rfl⟩
      rcases hc1 g hg with ⟨x,hx,y,hy,hxy⟩
      have hmap_eq : ∀ u∈g,c (if u=v₁ then z else u)=c₁ u:=by
        intro u hu;by_cases huv : u=v₁
        · subst huv;simp [hcz]
        · simp only [huv,↓reduceIte]
          exact hcG1 u (mem_erase.mpr ⟨huv,G₁.edge_sub g (mem_of_mem_erase hg) hu⟩)
      rw [hrepl1_eq];exact ⟨if x=v₁ then z else x,mem_image_of_mem _ hx,if y=v₁ then z else y,mem_image_of_mem _ hy,by rw [hmap_eq x hx,hmap_eq y hy];exact hxy⟩
    · rcases mem_image.mp hf2 with ⟨g,hg,rfl⟩
      rcases hc2 g hg with ⟨x,hx,y,hy,hxy⟩
      have hmap_eq : ∀ u∈g,c (if u=v₂ then z else u)=c₂ u:=by
        intro u hu;by_cases huv : u=v₂
        · subst huv;simp [hcz,hceq]
        · simp only [huv,↓reduceIte]
          exact hcG2 u (mem_erase.mpr ⟨huv,G₂.edge_sub g (mem_of_mem_erase hg) hu⟩)
      rw [hrepl2_eq];exact ⟨if x=v₂ then z else x,mem_image_of_mem _ hx,if y=v₂ then z else y,mem_image_of_mem _ hy,by rw [hmap_eq x hx,hmap_eq y hy];exact hxy⟩
  have hdel_col : ∀ f∈G.edges,IsColorable (delEdge G f) 2:=by
    intro f hf;rw [hE'] at hf;rcases mem_insert.mp hf with rfl | hf12
    · rcases delEdge_colorable hG₁.1 he₁ with ⟨c₁,hc₁⟩
      rcases delEdge_colorable hG₂.1 he₂ with ⟨c₂₀,hc₂₀⟩;let σ : Equiv.Perm (Fin 2):=Equiv.swap (c₂₀ v₂) (c₁ v₁);let c₂ := σ ∘ c₂₀;have hc₂ : IsProperColoring (delEdge G₂ e₂) 2 c₂:=(colorable_iff_perm σ).mpr hc₂₀;rcases hcombine c₁ c₂ (by simp [c₂,σ]) hc₁ hc₂ with ⟨c,_,_,_,hc_rest⟩
      exact ⟨c,hc_rest⟩
    · rcases mem_union.mp hf12 with hf1 | hf2
      · rcases mem_image.mp hf1 with ⟨g,hg,rfl⟩
        rcases delEdge_colorable hG₁.1 (mem_of_mem_erase hg) with ⟨c₁,hc₁⟩;rcases delEdge_colorable hG₂.1 he₂ with ⟨c₂₀,hc₂₀⟩;let σ : Equiv.Perm (Fin 2):=Equiv.swap (c₂₀ v₂) (c₁ v₁);let c₂ := σ ∘ c₂₀;have hc₂ : IsProperColoring (delEdge G₂ e₂) 2 c₂:=(colorable_iff_perm σ).mpr hc₂₀;have he1_in : e₁∈(delEdge G₁ g).edges:=mem_erase.mpr ⟨(mem_erase.mp hg).1.symm,he₁⟩;rcases hc₁ e₁ he1_in with ⟨a,ha,b,hb,hab⟩
        obtain ⟨x₀,hx₀,hx₀ne⟩ : ∃ x∈e₁.erase v₁,c₁ x≠c₁ v₁:=by
          by_cases hca : c₁ a=c₁ v₁
          · have hcb : c₁ b≠c₁ v₁:=fun h=>hab (hca.trans h.symm)
            exact ⟨b,mem_erase.mpr ⟨fun h=>hcb (h▸rfl),hb⟩,hcb⟩
          · exact ⟨a,mem_erase.mpr ⟨fun h=>hca (h▸rfl),ha⟩,hca⟩
        have he2_mono : ∀ y∈e₂,c₂ y=c₁ v₁:=by
          by_contra h;push Not at h;rcases h with ⟨y,hy,hcy⟩
          apply hG₂.1.1;refine ⟨c₂,fun e he => ?_⟩
          by_cases hee : e=e₂
          · exact hee▸⟨y,hy,v₂,hv₂,by simpa [c₂,σ] using hcy⟩
          · exact hc₂ e (mem_erase.mpr ⟨hee,he⟩)
        obtain ⟨y₀,hy₀⟩ : (e₂.erase v₂).Nonempty:=by
          have:=G₂.edge_card e₂ he₂;have:=card_erase_add_one hv₂;exact card_pos.mp (by omega)
        let c : ℕ → Fin 2:=fun u =>
          if u=z then c₁ v₁ else if u∈G₁.verts.erase v₁ then c₁ u else c₂ u
        have hcz : c z=c₁ v₁:=by simp [c]
        have hcG1 : ∀ x∈G₁.verts.erase v₁,c x=c₁ x:=fun x hx=>by
          have hxz : x≠z:=fun h=>hz₁ (h▸hx);simp only [c,hxz,↓reduceIte,hx]
        have hcG2 : ∀ y∈G₂.verts.erase v₂,c y=c₂ y:=fun y hy=>by
          have hyz : y≠z:=fun h=>hz₂ (h▸hy);have hy1 : y∉G₁.verts.erase v₁:=fun h=>disjoint_left.mp hdisj (mem_of_mem_erase h) (mem_of_mem_erase hy);simp only [c,hyz,↓reduceIte,hy1]
        refine ⟨c,fun e he => ?_⟩
        have her : e≠repl₁ g:=(mem_erase.mp he).1;have heG : e∈G.edges:=mem_of_mem_erase he;rw [hE'] at heG;rcases mem_insert.mp heG with rfl | he12
        · have hx0_in : x₀∈eNew:=by
            dsimp only [eNew];cases inclZ <;> [exact mem_union_left _ hx₀;exact mem_insert_of_mem (mem_union_left _ hx₀)]
          have hy0_in : y₀∈eNew:=by
            dsimp only [eNew];cases inclZ <;> [exact mem_union_right _ hy₀;exact mem_insert_of_mem (mem_union_right _ hy₀)]
          refine ⟨x₀,hx0_in,y₀,hy0_in,?_⟩
          rw [hcG1 x₀ (Finset.erase_subset_erase v₁ (G₁.edge_sub e₁ he₁) hx₀),hcG2 y₀ (Finset.erase_subset_erase v₂ (G₂.edge_sub e₂ he₂) hy₀),he2_mono y₀ (mem_of_mem_erase hy₀)];exact hx₀ne
        · rcases mem_union.mp he12 with he1' | he2'
          · rcases mem_image.mp he1' with ⟨g',hg',rfl⟩
            have hgg' : g'≠g:=fun h=>her (h▸rfl);rcases hc₁ g' (mem_erase.mpr ⟨hgg',mem_of_mem_erase hg'⟩) with ⟨x,hx,y,hy,hxy⟩
            have hmap_eq : ∀ u∈g',c (if u=v₁ then z else u)=c₁ u:=fun u hu=>by
              by_cases huv : u=v₁
              · subst huv;simp [hcz]
              · simp only [huv,↓reduceIte]
                exact hcG1 u (mem_erase.mpr ⟨huv,G₁.edge_sub g' (mem_of_mem_erase hg') hu⟩)
            rw [hrepl1_eq];exact ⟨if x=v₁ then z else x,mem_image_of_mem _ hx,if y=v₁ then z else y,mem_image_of_mem _ hy,by rw [hmap_eq x hx,hmap_eq y hy];exact hxy⟩
          · rcases mem_image.mp he2' with ⟨g',hg',rfl⟩
            rcases hc₂ g' hg' with ⟨x,hx,y,hy,hxy⟩
            have hmap_eq : ∀ u∈g',c (if u=v₂ then z else u)=c₂ u:=fun u hu=>by
              by_cases huv : u=v₂
              · subst huv;simp [hcz,c₂,σ]
              · simp only [huv,↓reduceIte]
                exact hcG2 u (mem_erase.mpr ⟨huv,G₂.edge_sub g' (mem_of_mem_erase hg') hu⟩)
            rw [hrepl2_eq];exact ⟨if x=v₂ then z else x,mem_image_of_mem _ hx,if y=v₂ then z else y,mem_image_of_mem _ hy,by rw [hmap_eq x hx,hmap_eq y hy];exact hxy⟩
      ·
        rcases mem_image.mp hf2 with ⟨g,hg,rfl⟩;rcases delEdge_colorable hG₂.1 (mem_of_mem_erase hg) with ⟨c₂,hc₂⟩;rcases delEdge_colorable hG₁.1 he₁ with ⟨c₁₀,hc₁₀⟩;let σ : Equiv.Perm (Fin 2):=Equiv.swap (c₁₀ v₁) (c₂ v₂);let c₁ := σ ∘ c₁₀;have hc₁ : IsProperColoring (delEdge G₁ e₁) 2 c₁:=(colorable_iff_perm σ).mpr hc₁₀;have he2_in : e₂∈(delEdge G₂ g).edges:=mem_erase.mpr ⟨(mem_erase.mp hg).1.symm,he₂⟩;rcases hc₂ e₂ he2_in with ⟨a,ha,b,hb,hab⟩
        obtain ⟨y₀,hy₀,hy₀ne⟩ : ∃ y∈e₂.erase v₂,c₂ y≠c₂ v₂:=by
          by_cases hca : c₂ a=c₂ v₂
          · have hcb : c₂ b≠c₂ v₂:=fun h=>hab (hca.trans h.symm)
            exact ⟨b,mem_erase.mpr ⟨fun h=>hcb (h▸rfl),hb⟩,hcb⟩
          · exact ⟨a,mem_erase.mpr ⟨fun h=>hca (h▸rfl),ha⟩,hca⟩
        have he1_mono : ∀ x∈e₁,c₁ x=c₂ v₂:=by
          by_contra h;push Not at h;rcases h with ⟨x,hx,hcx⟩
          apply hG₁.1.1;refine ⟨c₁,fun e he => ?_⟩
          by_cases hee : e=e₁
          · exact hee▸⟨x,hx,v₁,hv₁,by simpa [c₁,σ] using hcx⟩
          · exact hc₁ e (mem_erase.mpr ⟨hee,he⟩)
        obtain ⟨x₀,hx₀⟩ : (e₁.erase v₁).Nonempty:=by
          have:=G₁.edge_card e₁ he₁;have:=card_erase_add_one hv₁;exact card_pos.mp (by omega)
        let c : ℕ → Fin 2:=fun u =>
          if u=z then c₂ v₂ else if u∈G₁.verts.erase v₁ then c₁ u else c₂ u
        have hcz : c z=c₂ v₂:=by simp [c]
        have hcG1 : ∀ x∈G₁.verts.erase v₁,c x=c₁ x:=fun x hx=>by
          have hxz : x≠z:=fun h=>hz₁ (h▸hx);simp only [c,hxz,↓reduceIte,hx]
        have hcG2 : ∀ y∈G₂.verts.erase v₂,c y=c₂ y:=fun y hy=>by
          have hyz : y≠z:=fun h=>hz₂ (h▸hy);have hy1 : y∉G₁.verts.erase v₁:=fun h=>disjoint_left.mp hdisj (mem_of_mem_erase h) (mem_of_mem_erase hy);simp only [c,hyz,↓reduceIte,hy1]
        refine ⟨c,fun e he => ?_⟩
        have her : e≠repl₂ g:=(mem_erase.mp he).1;have heG : e∈G.edges:=mem_of_mem_erase he;rw [hE'] at heG;rcases mem_insert.mp heG with rfl | he12
        · have hx0_in : x₀∈eNew:=by
            dsimp only [eNew];cases inclZ <;> [exact mem_union_left _ hx₀;exact mem_insert_of_mem (mem_union_left _ hx₀)]
          have hy0_in : y₀∈eNew:=by
            dsimp only [eNew];cases inclZ <;> [exact mem_union_right _ hy₀;exact mem_insert_of_mem (mem_union_right _ hy₀)]
          refine ⟨x₀,hx0_in,y₀,hy0_in,?_⟩
          rw [hcG1 x₀ (Finset.erase_subset_erase v₁ (G₁.edge_sub e₁ he₁) hx₀),hcG2 y₀ (Finset.erase_subset_erase v₂ (G₂.edge_sub e₂ he₂) hy₀),he1_mono x₀ (mem_of_mem_erase hx₀)];exact hy₀ne.symm
        · rcases mem_union.mp he12 with he1' | he2'
          · rcases mem_image.mp he1' with ⟨g',hg',rfl⟩
            rcases hc₁ g' hg' with ⟨x,hx,y,hy,hxy⟩
            have hmap_eq : ∀ u∈g',c (if u=v₁ then z else u)=c₁ u:=fun u hu=>by
              by_cases huv : u=v₁
              · subst huv;simp [hcz,c₁,σ]
              · simp only [huv,↓reduceIte]
                exact hcG1 u (mem_erase.mpr ⟨huv,G₁.edge_sub g' (mem_of_mem_erase hg') hu⟩)
            rw [hrepl1_eq];exact ⟨if x=v₁ then z else x,mem_image_of_mem _ hx,if y=v₁ then z else y,mem_image_of_mem _ hy,by rw [hmap_eq x hx,hmap_eq y hy];exact hxy⟩
          · rcases mem_image.mp he2' with ⟨g',hg',rfl⟩
            have hgg' : g'≠g:=fun h=>her (h▸rfl);rcases hc₂ g' (mem_erase.mpr ⟨hgg',mem_of_mem_erase hg'⟩) with ⟨x,hx,y,hy,hxy⟩
            have hmap_eq : ∀ u∈g',c (if u=v₂ then z else u)=c₂ u:=fun u hu=>by
              by_cases huv : u=v₂
              · subst huv;simp [hcz]
              · simp only [huv,↓reduceIte]
                exact hcG2 u (mem_erase.mpr ⟨huv,G₂.edge_sub g' (mem_of_mem_erase hg') hu⟩)
            rw [hrepl2_eq];exact ⟨if x=v₂ then z else x,mem_image_of_mem _ hx,if y=v₂ then z else y,mem_image_of_mem _ hy,by rw [hmap_eq x hx,hmap_eq y hy];exact hxy⟩
  have hno_iso : ∀ a∈G.verts,∃ f∈G.edges,a∈f:=by
    intro a ha;rw [hV] at ha;rcases mem_insert.mp ha with rfl | ha12
    ·
      have hdeg:=critical_deg_ge (by omega) hG₁.1 hv1V
      obtain ⟨g,hg,hge1⟩:=Finset.exists_mem_ne (by rw [vertexDeg] at hdeg;omega : 1 < (G₁.edges.filter (fun f=>v₁∈f)).card) e₁
      rcases mem_filter.mp hg with ⟨hg1,hv1g⟩
      exact ⟨repl₁ g,by rw [hE'];exact mem_insert_of_mem (mem_union_left _ (mem_image.mpr ⟨g,mem_erase.mpr ⟨hge1,hg1⟩,rfl⟩)),
        by simp [repl₁,hv1g]⟩
    · rcases mem_union.mp ha12 with ha1 | ha2
      · rcases critical_no_isolated hG₁.1 (mem_of_mem_erase ha1) with ⟨g,hg1,hag⟩
        by_cases hge : g=e₁
        · subst hge
          exact ⟨eNew,hE▸mem_insert_self _ _,by
            dsimp only [eNew];cases inclZ
            · exact mem_union_left _ (mem_erase.mpr ⟨(mem_erase.mp ha1).1,hag⟩)
            · exact mem_insert_of_mem (mem_union_left _ (mem_erase.mpr ⟨(mem_erase.mp ha1).1,hag⟩))⟩
        · exact ⟨repl₁ g,by rw [hE'];exact mem_insert_of_mem (mem_union_left _ (mem_image.mpr ⟨g,mem_erase.mpr ⟨hge,hg1⟩,rfl⟩)),
            by rw [hrepl1_eq];exact mem_image.mpr ⟨a,hag,by simp [(mem_erase.mp ha1).1]⟩⟩
      · rcases critical_no_isolated hG₂.1 (mem_of_mem_erase ha2) with ⟨g,hg2,hag⟩
        by_cases hge : g=e₂
        · subst hge
          exact ⟨eNew,hE▸mem_insert_self _ _,by
            dsimp only [eNew];cases inclZ
            · exact mem_union_right _ (mem_erase.mpr ⟨(mem_erase.mp ha2).1,hag⟩)
            · exact mem_insert_of_mem (mem_union_right _ (mem_erase.mpr ⟨(mem_erase.mp ha2).1,hag⟩))⟩
        · exact ⟨repl₂ g,by rw [hE'];exact mem_insert_of_mem (mem_union_right _ (mem_image.mpr ⟨g,mem_erase.mpr ⟨hge,hg2⟩,rfl⟩)),
            by rw [hrepl2_eq];exact mem_image.mpr ⟨a,hag,by simp [(mem_erase.mp ha2).1]⟩⟩
  have hcrit : IsCritical G 2:=by
    refine ⟨hnotcol,fun H hH => ?_⟩
    have hE_ne : H.edges≠G.edges:=by
      intro hEeq;rcases hH.2 with hVne | hEne
      · apply hVne;apply Finset.Subset.antisymm hH.1.1
        intro a ha;rcases hno_iso a ha with ⟨f,hf,haf⟩;exact H.edge_sub f (hEeq.symm▸hf) haf
      · exact hEne hEeq
    obtain ⟨f,hfG,hfH⟩:=exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hH.1.2,hE_ne⟩);exact colorable_mono (G:=delEdge G f) ⟨hH.1.1,fun g hg=>mem_erase.mpr ⟨fun (h : g=f)=>hfH (h▸hg),hH.1.2 hg⟩⟩ (hdel_col f hfG)
  have hlift1 : ∀ U : Finset ℕ,U⊆G₁.verts.erase v₁->(edgeCut G U).card<=(edgeCut G₁ U).card:=by
    intro U hU;have hv1U : v₁∉U:=fun h=>(mem_erase.mp (hU h)).1 rfl;have hzU : z∉U:=fun h=>hz₁ (hU h);have hUG : U⊆G.verts:=fun a ha=>hV▸mem_insert_of_mem (mem_union_left _ (hU ha))
    have hsub : edgeCut G U⊆(edgeCut G₁ U).image (fun g=>if g=e₁ then eNew else repl₁ g):=by
      intro f hf;rcases mem_filter.mp hf with ⟨hfG,⟨a,ha⟩,⟨b,hb⟩⟩;rw [mem_inter] at ha;rw [mem_inter,mem_sdiff] at hb;rw [hE'] at hfG;rcases mem_insert.mp hfG with rfl | hf12
      · refine mem_image.mpr ⟨e₁,mem_filter.mpr ⟨he₁,?_,?_⟩,by simp⟩
        · have ha1 : a∈e₁:=by
            have ha' : a=z∨a∈eStar:=by
              dsimp only [eNew] at ha;cases inclZ <;> simp at ha
              · exact Or.inr ha.1
              · exact ha.1
            rcases ha' with rfl | haS
            · exact (hzU ha.2).elim
            · rcases mem_union.mp haS with hae1 | hae2
              · exact mem_of_mem_erase hae1
              · exact (disjoint_left.mp hdisj (mem_of_mem_erase (hU ha.2))
                  (G₂.edge_sub e₂ he₂ (mem_of_mem_erase hae2))).elim
          exact ⟨a,mem_inter.mpr ⟨ha1,ha.2⟩⟩
        · exact ⟨v₁,mem_inter.mpr ⟨hv₁,mem_sdiff.mpr ⟨hv1V,hv1U⟩⟩⟩
      · rcases mem_union.mp hf12 with hf1 | hf2
        · rcases mem_image.mp hf1 with ⟨g,hg,rfl⟩
          have hge1 : g≠e₁:=(mem_erase.mp hg).1;have hg1 : g∈G₁.edges:=mem_of_mem_erase hg;refine mem_image.mpr ⟨g,mem_filter.mpr ⟨hg1,?_,?_⟩,by simp [hge1]⟩
          · rw [hrepl1_eq] at ha
            rcases mem_image.mp ha.1 with ⟨x,hxg,hxeq⟩;have hxv1 : x≠v₁:=fun h=>hzU (by rw [h,if_pos rfl] at hxeq;exact hxeq▸ha.2)
            simp only [hxv1,↓reduceIte] at hxeq;exact ⟨x,mem_inter.mpr ⟨hxg,hxeq▸ha.2⟩⟩
          · rw [hrepl1_eq] at hb
            rcases mem_image.mp hb.1 with ⟨y,hyg,hyeq⟩;by_cases hyv1 : y=v₁
            · exact ⟨y,mem_inter.mpr ⟨hyg,mem_sdiff.mpr ⟨hyv1▸hv1V,hyv1▸hv1U⟩⟩⟩
            · simp only [hyv1,↓reduceIte] at hyeq
              exact ⟨y,mem_inter.mpr ⟨hyg,mem_sdiff.mpr ⟨G₁.edge_sub g hg1 hyg,hyeq▸hb.2.2⟩⟩⟩
        · rcases mem_image.mp hf2 with ⟨g,hg,rfl⟩
          rw [hrepl2_eq] at ha;rcases mem_image.mp ha.1 with ⟨y,hyg,hyeq⟩;by_cases hyv2 : y=v₂
          · subst hyv2;simp only [↓reduceIte] at hyeq;exact (hzU (hyeq▸ha.2)).elim
          · simp only [hyv2,↓reduceIte] at hyeq
            exact (disjoint_left.mp hdisj (mem_of_mem_erase (hU ha.2))
              (G₂.edge_sub g (mem_of_mem_erase hg) (hyeq▸hyg))).elim
    exact le_trans (card_le_card hsub) card_image_le
  have hlift2 : ∀ W : Finset ℕ,W⊆G₂.verts.erase v₂->(edgeCut G W).card<=(edgeCut G₂ W).card:=by
    intro W hW;have hv2W : v₂∉W:=fun h=>(mem_erase.mp (hW h)).1 rfl;have hzW : z∉W:=fun h=>hz₂ (hW h)
    have hsub : edgeCut G W⊆(edgeCut G₂ W).image (fun g=>if g=e₂ then eNew else repl₂ g):=by
      intro f hf;rcases mem_filter.mp hf with ⟨hfG,⟨a,ha⟩,⟨b,hb⟩⟩;rw [mem_inter] at ha;rw [mem_inter,mem_sdiff] at hb;rw [hE'] at hfG;rcases mem_insert.mp hfG with rfl | hf12
      · refine mem_image.mpr ⟨e₂,mem_filter.mpr ⟨he₂,?_,?_⟩,by simp⟩
        · have ha2 : a∈e₂:=by
            have ha' : a=z∨a∈eStar:=by
              dsimp only [eNew] at ha;cases inclZ <;> simp at ha
              · exact Or.inr ha.1
              · exact ha.1
            rcases ha' with rfl | haS
            · exact (hzW ha.2).elim
            · rcases mem_union.mp haS with hae1 | hae2
              · exact (disjoint_right.mp hdisj (mem_of_mem_erase (hW ha.2))
                  (G₁.edge_sub e₁ he₁ (mem_of_mem_erase hae1))).elim
              · exact mem_of_mem_erase hae2
          exact ⟨a,mem_inter.mpr ⟨ha2,ha.2⟩⟩
        · exact ⟨v₂,mem_inter.mpr ⟨hv₂,mem_sdiff.mpr ⟨hv2V,hv2W⟩⟩⟩
      · rcases mem_union.mp hf12 with hf1 | hf2
        · rcases mem_image.mp hf1 with ⟨g,hg,rfl⟩
          rw [hrepl1_eq] at ha;rcases mem_image.mp ha.1 with ⟨x,hxg,hxeq⟩;by_cases hxv1 : x=v₁
          · subst hxv1;simp only [↓reduceIte] at hxeq;exact (hzW (hxeq▸ha.2)).elim
          · simp only [hxv1,↓reduceIte] at hxeq
            exact (disjoint_right.mp hdisj (mem_of_mem_erase (hW ha.2))
              (G₁.edge_sub g (mem_of_mem_erase hg) (hxeq▸hxg))).elim
        · rcases mem_image.mp hf2 with ⟨g,hg,rfl⟩
          have hge2 : g≠e₂:=(mem_erase.mp hg).1;have hg2 : g∈G₂.edges:=mem_of_mem_erase hg;refine mem_image.mpr ⟨g,mem_filter.mpr ⟨hg2,?_,?_⟩,by simp [hge2]⟩
          · rw [hrepl2_eq] at ha
            rcases mem_image.mp ha.1 with ⟨y,hyg,hyeq⟩;have hyv2 : y≠v₂:=fun h=>hzW (by rw [h,if_pos rfl] at hyeq;exact hyeq▸ha.2)
            simp only [hyv2,↓reduceIte] at hyeq;exact ⟨y,mem_inter.mpr ⟨hyg,hyeq▸ha.2⟩⟩
          · rw [hrepl2_eq] at hb
            rcases mem_image.mp hb.1 with ⟨y,hyg,hyeq⟩;by_cases hyv2 : y=v₂
            · exact ⟨y,mem_inter.mpr ⟨hyg,mem_sdiff.mpr ⟨hyv2▸hv2V,hyv2▸hv2W⟩⟩⟩
            · simp only [hyv2,↓reduceIte] at hyeq
              exact ⟨y,mem_inter.mpr ⟨hyg,mem_sdiff.mpr ⟨G₂.edge_sub g hg2 hyg,hyeq▸hb.2.2⟩⟩⟩
    exact le_trans (card_le_card hsub) card_image_le
  have hlam : MaxLocalEdgeConnLe G 2:=by
    intro a ha b hb hab;rw [hV] at ha hb
    have hsep1 : ∀ x∈G₁.verts.erase v₁,∀ y∈G.verts,x≠y->∃ U⊆G.verts,x∈U∧y∉U∧(edgeCut G U).card<=2:=by
      intro x hx y hy hxy;have hx1 : x∈G₁.verts:=mem_of_mem_erase hx;have hxv1 : x≠v₁:=(mem_erase.mp hx).1;by_cases hy1 : y∈G₁.verts.erase v₁
      · rcases hG₁.2 x hx1 y (mem_of_mem_erase hy1) hxy with ⟨U,hUV,hxU,hyU,hcutU⟩
        by_cases hv1U : v₁∈U
        · let U' : Finset ℕ := G₁.verts \ U
          have hU'sub : U'⊆G₁.verts.erase v₁:=fun u hu =>
            mem_erase.mpr ⟨fun h=>(mem_sdiff.mp hu).2 (h▸hv1U),(mem_sdiff.mp hu).1⟩
          have hU'G : U'⊆G.verts:=fun u hu=>hV▸mem_insert_of_mem (mem_union_left _ (hU'sub hu));refine ⟨G.verts \ U',sdiff_subset,mem_sdiff.mpr ⟨hV▸mem_insert_of_mem (mem_union_left _ hx),fun h=>(mem_sdiff.mp h).2 hxU⟩,fun h=>(mem_sdiff.mp h).2 (mem_sdiff.mpr ⟨mem_of_mem_erase hy1,hyU⟩),?_⟩;rw [edgeCut_symm G hU'G];exact le_trans (hlift1 U' hU'sub) (by rw [edgeCut_symm G₁ hUV];exact hcutU)
        · have hUsub : U⊆G₁.verts.erase v₁:=fun u hu=>mem_erase.mpr ⟨fun h=>hv1U (h▸hu),hUV hu⟩
          exact ⟨U,fun u hu=>hV▸mem_insert_of_mem (mem_union_left _ (hUsub hu)),hxU,hyU,le_trans (hlift1 U hUsub) hcutU⟩
      · rcases hG₁.2 x hx1 v₁ hv1V hxv1 with ⟨U,hUV,hxU,hv1U,hcutU⟩
        have hUsub : U⊆G₁.verts.erase v₁:=fun u hu=>mem_erase.mpr ⟨fun h=>hv1U (h▸hu),hUV hu⟩;exact ⟨U,fun u hu=>hV▸mem_insert_of_mem (mem_union_left _ (hUsub hu)),hxU,fun hyU=>hy1 (hUsub hyU),le_trans (hlift1 U hUsub) hcutU⟩
    have hsep2 : ∀ x∈G₂.verts.erase v₂,∀ y∈G.verts,x≠y->∃ U⊆G.verts,x∈U∧y∉U∧(edgeCut G U).card<=2:=by
      intro x hx y hy hxy;have hx2 : x∈G₂.verts:=mem_of_mem_erase hx;have hxv2 : x≠v₂:=(mem_erase.mp hx).1;by_cases hy2 : y∈G₂.verts.erase v₂
      · rcases hG₂.2 x hx2 y (mem_of_mem_erase hy2) hxy with ⟨W,hWV,hxW,hyW,hcutW⟩
        by_cases hv2W : v₂∈W
        · let W' : Finset ℕ := G₂.verts \ W
          have hW'sub : W'⊆G₂.verts.erase v₂:=fun u hu =>
            mem_erase.mpr ⟨fun h=>(mem_sdiff.mp hu).2 (h▸hv2W),(mem_sdiff.mp hu).1⟩
          have hW'G : W'⊆G.verts:=fun u hu=>hV▸mem_insert_of_mem (mem_union_right _ (hW'sub hu));refine ⟨G.verts \ W',sdiff_subset,mem_sdiff.mpr ⟨hV▸mem_insert_of_mem (mem_union_right _ hx),fun h=>(mem_sdiff.mp h).2 hxW⟩,fun h=>(mem_sdiff.mp h).2 (mem_sdiff.mpr ⟨mem_of_mem_erase hy2,hyW⟩),?_⟩;rw [edgeCut_symm G hW'G];exact le_trans (hlift2 W' hW'sub) (by rw [edgeCut_symm G₂ hWV];exact hcutW)
        · have hWsub : W⊆G₂.verts.erase v₂:=fun u hu=>mem_erase.mpr ⟨fun h=>hv2W (h▸hu),hWV hu⟩
          exact ⟨W,fun u hu=>hV▸mem_insert_of_mem (mem_union_right _ (hWsub hu)),hxW,hyW,le_trans (hlift2 W hWsub) hcutW⟩
      · rcases hG₂.2 x hx2 v₂ hv2V hxv2 with ⟨W,hWV,hxW,hv2W,hcutW⟩
        have hWsub : W⊆G₂.verts.erase v₂:=fun u hu=>mem_erase.mpr ⟨fun h=>hv2W (h▸hu),hWV hu⟩;exact ⟨W,fun u hu=>hV▸mem_insert_of_mem (mem_union_right _ (hWsub hu)),hxW,fun hyW=>hy2 (hWsub hyW),le_trans (hlift2 W hWsub) hcutW⟩
    rcases mem_insert.mp ha with rfl | ha12
    · rcases mem_insert.mp hb with rfl | hb12
      · exact (hab rfl).elim
      ·
        have hsep_b : ∃ U⊆G.verts,b∈U∧a∉U∧(edgeCut G U).card<=2:=by
          rcases mem_union.mp hb12 with hb1 | hb2
          · exact hsep1 b hb1 a (hV▸mem_insert_self _ _) hab.symm
          · exact hsep2 b hb2 a (hV▸mem_insert_self _ _) hab.symm
        rcases hsep_b with ⟨U,hUV,hbU,hzU,hcutU⟩;exact ⟨G.verts \ U,sdiff_subset,mem_sdiff.mpr ⟨hV▸mem_insert_self _ _,hzU⟩,fun h=>(mem_sdiff.mp h).2 hbU,by rw [edgeCut_symm G hUV];exact hcutU⟩
    · rcases mem_union.mp ha12 with ha1 | ha2
      · exact hsep1 a ha1 b (hV▸hb) hab
      · exact hsep2 a ha2 b (hV▸hb) hab
  exact ⟨hcrit,hlam⟩
private lemma inH2_sub_inC2 (G : Hypergraph) (hH : InH2 G) : InC2 G:=by
  induction hH with
  | wheel G hW=>exact hyperwheel_inC2 hW
  | iso _ hIso ih=>exact iso_preserves_inC2 hIso ih
  | hajos _ _ hJ ih₁ ih₂=>exact hajosJoin_preserves_inC2 ih₁ ih₂ hJ
private lemma singleton_split_is_hajosJoin {G₁ G₂ G : Hypergraph} {e : Finset ℕ} {v : ℕ}
    {A S : Fin 2->Finset ℕ} (hToft : IsToftSplitK 2 G₁ G₂ G e v A S)
    (hsing : (S 0).card=1∨(S 1).card=1) :
    IsHajosJoin G₁ G₂ G:=by
  classical
  have hbuild : ∀ (i₀ i₁ : Fin 2),i₀≠i₁->(S i₀).card=1->IsHajosJoin G₁ G₂ G:=by
    intro i₀ i₁ hne hcard1;obtain ⟨s,hs_eq⟩:=card_eq_one.mp hcard1;have hs_e : s∈e:=(hToft.2.2.2.2.2.2.2.1 i₀).2 (hs_eq.symm▸mem_singleton_self s);have hdisj:=hToft.2.1;have hAi0 : insert v (A i₀)∈G₂.edges:=(mem_filter.mp (hToft.2.2.2.2.2.2.1.symm▸mem_image.mpr ⟨i₀,mem_univ i₀,rfl⟩)).1;have hAi1 : insert v (A i₁)∈G₂.edges:=(mem_filter.mp (hToft.2.2.2.2.2.2.1.symm▸mem_image.mpr ⟨i₁,mem_univ i₁,rfl⟩)).1
    have hA_ne : insert v (A i₀)≠insert v (A i₁):=fun h=>hne (hToft.2.2.2.2.1 (by
      have:=congrArg (fun u=>Finset.erase u v) h;simpa [erase_insert (hToft.2.2.2.2.2.1 i₀).1,erase_insert (hToft.2.2.2.2.2.1 i₁).1] using this))
    have hs_G1 : s∈G₁.verts:=G₁.edge_sub e hToft.2.2.1 hs_e;have hs_notG2 : s∉G₂.verts.erase v:=fun h=>disjoint_left.mp hdisj hs_G1 (mem_of_mem_erase h)
    have he_union : S i₀∪S i₁=e:=by
      have hcov:=hToft.2.2.2.2.2.2.2.2.1;rw [← hcov];ext x;simp only [mem_union,mem_biUnion,mem_univ,true_and];constructor
      · rintro (h | h);exact ⟨i₀,h⟩;exact ⟨i₁,h⟩
      · rintro ⟨j,hj⟩
        have : j=i₀∨j=i₁:=by fin_cases i₀ <;> fin_cases i₁ <;> fin_cases j <;> simp_all
        rcases this with rfl | rfl <;> [exact Or.inl hj;exact Or.inr hj]
    have hSi1_eq : (if decide (s∈S i₁) then insert s (e.erase s) else e.erase s)=S i₁:=by
      ext x
      by_cases hs1 : s∈S i₁
      · simp only [hs1,decide_true,↓reduceIte,mem_insert,mem_erase]
        constructor
        · rintro (rfl | ⟨hxs,hxe⟩)
          · exact hs1
          · have : x∈S i₀∪S i₁:=he_union.symm▸hxe
            rcases mem_union.mp this with h0 | h1
            · rw [hs_eq,mem_singleton] at h0;exact (hxs h0).elim
            · exact h1
        · intro hx
          by_cases hxs : x=s
          · exact Or.inl hxs
          · exact Or.inr ⟨hxs,(hToft.2.2.2.2.2.2.2.1 i₁).2 hx⟩
      · simp only [hs1,decide_false,Bool.false_eq_true,↓reduceIte,mem_erase]
        constructor
        · rintro ⟨hxs,hxe⟩
          have : x∈S i₀∪S i₁:=he_union.symm▸hxe;rcases mem_union.mp this with h0 | h1
          · rw [hs_eq,mem_singleton] at h0;exact (hxs h0).elim
          · exact h1
        · intro hx
          exact ⟨fun h=>hs1 (h▸hx),(hToft.2.2.2.2.2.2.2.1 i₁).2 hx⟩
    refine ⟨hdisj,e,insert v (A i₁),s,v,s,decide (s∈S i₁),hToft.2.2.1,hAi1,hs_e,mem_insert_self _ _,notMem_erase s G₁.verts,hs_notG2,?_,?_⟩
    · rw [hToft.2.2.2.2.2.2.2.2.2.1]
      ext x;simp only [mem_union,mem_insert,mem_erase]
      by_cases hxs : x=s
      · subst hxs;simp [hs_G1]
      · simp [hxs]
    ·
      have hrepl1_id : ∀ f : Finset ℕ,(if s∈f then insert s (f.erase s) else f)=f:=fun f=>by
        split_ifs with h
        · exact insert_erase h
        · rfl
      have hG2_er : G₂.edges.erase (insert v (A i₁)) =
          insert (insert v (A i₀)) (G₂.edges.filter (fun f=>v∉f)):=by
        ext f
        simp only [mem_erase,mem_insert,mem_filter];constructor
        · rintro ⟨hne1,hf2⟩
          by_cases hvf : v∈f
          · left
            have hmem : f∈Finset.univ.image (fun j : Fin 2=>insert v (A j)):=hToft.2.2.2.2.2.2.1▸mem_filter.mpr ⟨hf2,hvf⟩;rcases mem_image.mp hmem with ⟨j,-,rfl⟩;have : j=i₀∨j=i₁:=by fin_cases i₀ <;> fin_cases i₁ <;> fin_cases j <;> simp_all
            rcases this with rfl | rfl
            · rfl
            · exact (hne1 rfl).elim
          · exact Or.inr ⟨hf2,hvf⟩
        · rintro (rfl | ⟨hf2,hvf⟩)
          · exact ⟨hA_ne,hAi0⟩
          · exact ⟨fun h=>hvf (h▸mem_insert_self _ _),hf2⟩
      have heNew_eq : (if decide (s∈S i₁) then insert s ((e.erase s)∪((insert v (A i₁)).erase v))
            else (e.erase s)∪((insert v (A i₁)).erase v))=S i₁∪A i₁:=by
        rw [erase_insert (hToft.2.2.2.2.2.1 i₁).1];by_cases hs1 : s∈S i₁
        · simp only [hs1,decide_true,↓reduceIte] at hSi1_eq ⊢
          rw [← hSi1_eq,Finset.insert_union]
        · simp only [hs1,decide_false,Bool.false_eq_true,↓reduceIte] at hSi1_eq ⊢
          rw [← hSi1_eq]
      rw [hToft.2.2.2.2.2.2.2.2.2.2];rw [heNew_eq,hG2_er,image_insert];simp_rw [hrepl1_id]
      have hrepl2_id : (G₂.edges.filter (fun f=>v∉f)).image (fun f=>if v∈f then insert s (f.erase v) else f) =
          G₂.edges.filter (fun f=>v∉f):=by
        ext f;simp only [mem_image,mem_filter]
        constructor
        · rintro ⟨g,⟨hg2,hvg⟩,rfl⟩;simp [hvg,hg2]
        · rintro ⟨hf2,hvf⟩;exact ⟨f,⟨hf2,hvf⟩,by simp [hvf]⟩
      rw [image_id',hrepl2_id]
      have hrepl2_i0 : (if v∈insert v (A i₀) then insert s ((insert v (A i₀)).erase v) else insert v (A i₀)) =
          S i₀∪A i₀:=by
        simp [erase_insert (hToft.2.2.2.2.2.1 i₀).1,hs_eq]
      rw [hrepl2_i0]
      have himg_pair : Finset.univ.image (fun j : Fin 2=>S j∪A j)={S i₀∪A i₀,S i₁∪A i₁}:=by
        ext f;simp only [mem_image,mem_univ,true_and,mem_insert,mem_singleton]
        constructor
        · rintro ⟨j,rfl⟩
          have : j=i₀∨j=i₁:=by fin_cases i₀ <;> fin_cases i₁ <;> fin_cases j <;> simp_all
          rcases this with rfl | rfl <;> [exact Or.inl rfl;exact Or.inr rfl]
        · rintro (rfl | rfl) <;> [exact ⟨i₀,rfl⟩;exact ⟨i₁,rfl⟩]
      rw [himg_pair];ext f;simp only [mem_union,mem_insert,mem_singleton];tauto
  rcases hsing with h0 | h1
  · exact hbuild 0 1 (by decide) h0
  · exact hbuild 1 0 (by decide) h1
private def renameVertex (G : Hypergraph) (v v' : ℕ) (hv' : v'∉G.verts) : Hypergraph where
  verts:=G.verts.image (fun x=>if x=v then v' else x)
  edges:=G.edges.image (fun e=>e.image (fun x=>if x=v then v' else x))
  edge_sub:=fun e he=>by
    rcases mem_image.mp he with ⟨e₀,he₀,rfl⟩;exact image_subset_image (G.edge_sub e₀ he₀)
  edge_card:=fun e he=>by
    rcases mem_image.mp he with ⟨e₀,he₀,rfl⟩
    have hinj : Set.InjOn (fun x=>if x=v then v' else x) (e₀ : Set ℕ):=by
      intro a ha b hb hab;by_cases hav : a=v <;> by_cases hbv : b=v
      · exact hav.trans hbv.symm
      · simp only [hav,hbv,↓reduceIte] at hab;exact absurd (hab▸G.edge_sub e₀ he₀ hb) hv'
      · simp only [hav,hbv,↓reduceIte] at hab;exact absurd (hab.symm▸G.edge_sub e₀ he₀ ha) hv'
      · simp only [hav,hbv,↓reduceIte] at hab;exact hab
    rw [card_image_of_injOn hinj];exact G.edge_card e₀ he₀
private lemma renameVertex_iso (G : Hypergraph) (v v' : ℕ) (hv' : v'∉G.verts) :
    HypergraphIso G (renameVertex G v v' hv'):=by
  refine ⟨fun x=>if x=v then v' else x,?_,rfl,rfl⟩
  intro a ha b hb hab;by_cases hav : a=v <;> by_cases hbv : b=v
  · exact hav.trans hbv.symm
  · simp only [hav,hbv,↓reduceIte] at hab;exact absurd (hab▸hb) hv'
  · simp only [hav,hbv,↓reduceIte] at hab;exact absurd (hab.symm▸ha) hv'
  · simp only [hav,hbv,↓reduceIte] at hab;exact hab
private def stdOddCycle (r : ℕ) (hr : 1<=r) : Hypergraph where
  verts:=Finset.range (2*r+1)
  edges:=(Finset.univ : Finset (Fin (2*r+1))).image (fun i =>
    ({i.1,(i.1+1) % (2*r+1)} : Finset ℕ))
  edge_sub:=fun e he=>by
    rcases mem_image.mp he with ⟨i,-,rfl⟩;intro x hx;simp only [mem_insert,mem_singleton] at hx;rcases hx with rfl | rfl
    · exact mem_range.mpr i.2
    · exact mem_range.mpr (Nat.mod_lt _ (by omega))
  edge_card:=fun e he=>by
    rcases mem_image.mp he with ⟨i,-,rfl⟩
    have hne : i.1≠(i.1+1) % (2*r+1):=by
      have hilt:=i.2;by_cases h : i.1+1 < 2*r+1
      · rw [Nat.mod_eq_of_lt h];omega
      · rw [show i.1+1=2*r+1 by omega,Nat.mod_self];omega
    rw [card_pair hne]
private lemma oddCycle_iso_std {G : Hypergraph} (hC : IsOddCycle G) :
    ∃ (r : ℕ) (hr : 1<=r),HypergraphIso (stdOddCycle r hr) G:=by
  rcases hC with ⟨r,f,hr,hfinj,hV,hE⟩;refine ⟨r,hr,fun x=>if hx : x < 2*r+1 then f ⟨x,hx⟩ else 0,?_,?_,?_⟩
  · intro a ha b hb hab
    have halt : a < 2*r+1:=mem_range.mp ha;have hblt : b < 2*r+1:=mem_range.mp hb;simp only [halt,hblt,↓reduceDIte] at hab;exact congrArg Fin.val (hfinj hab)
  · rw [hV];ext y
    simp only [stdOddCycle,mem_image,mem_range,mem_univ,true_and];constructor
    · rintro ⟨x,hx,rfl⟩;exact ⟨⟨x,hx⟩,by simp [hx]⟩
    · rintro ⟨i,rfl⟩;exact ⟨i.1,i.2,by simp [i.2]⟩
  · rw [hE];ext e
    simp only [stdOddCycle,mem_image,mem_univ,true_and];constructor
    · rintro ⟨_,⟨i,rfl⟩,rfl⟩
      refine ⟨i,?_⟩
      have hlt : (i.1+1) % (2*r+1) < 2*r+1:=Nat.mod_lt _ (by omega)
      ext y;simp only [mem_image,mem_insert,mem_singleton]
      constructor
      · rintro (rfl | rfl)
        · exact ⟨i.1,Or.inl rfl,by simp only [i.2,↓reduceDIte]⟩
        · exact ⟨(i.1+1) % (2*r+1),Or.inr rfl,by simp only [hlt,↓reduceDIte]⟩
      · rintro ⟨x,rfl | rfl,rfl⟩
        · left;simp only [i.2,↓reduceDIte]
        · right;simp only [hlt,↓reduceDIte]
    · rintro ⟨i,rfl⟩
      have hlt : (i.1+1) % (2*r+1) < 2*r+1:=Nat.mod_lt _ (by omega)
      refine ⟨{i.1,(i.1+1) % (2*r+1)},⟨i,rfl⟩,?_⟩
      ext y;simp only [mem_image,mem_insert,mem_singleton]
      constructor
      · rintro ⟨x,rfl | rfl,rfl⟩
        · left;simp only [i.2,↓reduceDIte]
        · right;simp only [hlt,↓reduceDIte]
      · rintro (rfl | rfl)
        · exact ⟨i.1,Or.inl rfl,by simp only [i.2,↓reduceDIte]⟩
        · exact ⟨(i.1+1) % (2*r+1),Or.inr rfl,by simp only [hlt,↓reduceDIte]⟩
private lemma oddCycle_inH2 {G : Hypergraph} (hC : IsOddCycle G) : InH2 G:=by
  have hstd : ∀ (r : ℕ) (hr : 1<=r),InH2 (stdOddCycle r hr):=by
    intro r;induction r with
    | zero=>intro h;omega
    | succ r ih =>
      intro hr;by_cases hr0 : r=0
      · subst hr0
        change InH2 (stdOddCycle 1 (le_refl 1));apply InH2.wheel;refine ⟨0,by decide,{1,2},by decide,by decide,by decide,by decide⟩
      · have hr1 : 1<=r:=by omega
        have hG1 : InH2 (stdOddCycle r hr1):=ih hr1;let m:=2*r+1
        let T3 : Hypergraph :=
          { verts:={m,m+1,m+2}
            edges:={{m,m+1},{m+1,m+2},{m+2,m}}
            edge_sub:=fun e he=>by
              simp only [mem_insert,mem_singleton] at he;rcases he with rfl | rfl | rfl <;> (intro x hx;simp at hx ⊢;omega)
            edge_card:=fun e he=>by
              simp only [mem_insert,mem_singleton] at he;rcases he with rfl | rfl | rfl <;> rw [card_pair (by omega)] }
        have hT3 : InH2 T3:=by
          apply InH2.wheel
          refine ⟨m,mem_insert_self _ _,{m+1,m+2},by simp only [mem_insert,mem_singleton,not_or];omega,
            by rw [card_pair (by omega)],rfl,?_⟩
          ext e;simp only [T3,mem_insert,mem_singleton,mem_image]
          constructor
          · rintro (rfl | rfl | rfl)
            · right;exact ⟨m+1,Or.inl rfl,rfl⟩
            · left;rfl
            · right;exact ⟨m+2,Or.inr rfl,Finset.pair_comm _ _⟩
          · rintro (rfl | ⟨x,rfl | rfl,rfl⟩)
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl rfl
            · exact Or.inr (Or.inr (Finset.pair_comm _ _))
        apply InH2.hajos hG1 hT3
        refine ⟨?_,{m - 1,0},{m+2,m},0,m+2,0,false,?_,?_,mem_insert_of_mem (mem_singleton_self _),mem_insert_self _ _,notMem_erase _ _,by simp [T3],?_,?_⟩
        · rw [disjoint_left];intro x hx1 hx2
          simp only [stdOddCycle,mem_range] at hx1;simp only [T3,mem_insert,mem_singleton] at hx2;omega
        · simp only [stdOddCycle,mem_image,mem_univ,true_and]
          refine ⟨⟨m - 1,by omega⟩,?_⟩
          have : (m - 1+1) % (2*r+1)=0:=by rw [show m - 1+1=2*r+1 by omega,Nat.mod_self]
          exact congrArg (fun k=>({m - 1,k} : Finset ℕ)) this
        · simp [T3]
        ·
          ext x
          simp only [stdOddCycle,T3,mem_range,mem_insert,mem_union,mem_erase,mem_singleton];omega
        ·
          ext e
          simp only [stdOddCycle,T3,mem_image,mem_univ,true_and,mem_insert,mem_union,mem_erase,mem_singleton,Bool.false_eq_true,↓reduceIte]
          have her1 : ({m - 1,0} : Finset ℕ).erase 0={m - 1}:=by
            ext a;simp only [mem_erase,mem_insert,mem_singleton];omega
          have her2 : ({m+2,m} : Finset ℕ).erase (m+2)={m}:=by
            ext a;simp only [mem_erase,mem_insert,mem_singleton];omega
          rw [her1,her2];constructor
          · rintro ⟨i,rfl⟩
            have hilt:=i.2;by_cases hi1 : i.1 < m - 1
            · right;left
              refine ⟨{i.1,(i.1+1) % m},⟨?_,⟨⟨i.1,by omega⟩,rfl⟩⟩,?_⟩
              · intro heq
                have h0 : 0∈({i.1,(i.1+1) % m} : Finset ℕ):=heq▸mem_insert_of_mem (mem_singleton_self _);simp only [mem_insert,mem_singleton,Nat.mod_eq_of_lt (by omega : i.1+1 < m)] at h0
                have h1 : m - 1∈({i.1,i.1+1} : Finset ℕ):=by
                  rw [Nat.mod_eq_of_lt (by omega : i.1+1 < m)] at heq
                  exact heq▸mem_insert_self _ _
                simp only [mem_insert,mem_singleton] at h1;omega
              · have h0_not : (0 : ℕ)∉({i.1,(i.1+1) % m} : Finset ℕ)∨i.1=0:=by
                  by_cases h0 : i.1=0
                  · exact Or.inr h0
                  · left;simp [Nat.mod_eq_of_lt (by omega : i.1+1 < m)];omega
                rw [Nat.mod_eq_of_lt (by omega : i.1+1 < m),Nat.mod_eq_of_lt (by omega : i.1+1 < 2*(r+1)+1)]
                split_ifs with h0
                · exact insert_erase h0
                · rfl
            · by_cases hi2 : i.1=m - 1
              · left;rw [hi2,Nat.mod_eq_of_lt (by omega : m - 1+1 < 2*(r+1)+1),show m - 1+1=m by omega]
                ext a;simp
              · by_cases hi3 : i.1=m
                · right;right
                  refine ⟨{m,m+1},⟨by intro h;have : m+2∈({m,m+1} : Finset ℕ):=h▸mem_insert_self _ _;simp at this,Or.inl rfl⟩,?_⟩
                  have hnot : m+2∉({m,m+1} : Finset ℕ):=by simp
                  rw [if_neg hnot,hi3,Nat.mod_eq_of_lt (by omega : m+1 < 2*(r+1)+1)]
                · have hi4 : i.1=m+1:=by omega
                  right;right
                  refine ⟨{m+1,m+2},⟨by intro h;have : m∈({m+1,m+2} : Finset ℕ):=h▸mem_insert_of_mem (mem_singleton_self _);simp at this,Or.inr (Or.inl rfl)⟩,?_⟩
                  have hin : m+2∈({m+1,m+2} : Finset ℕ):=mem_insert_of_mem (mem_singleton_self _);rw [if_pos hin,hi4,show m+1+1=2*(r+1)+1 by omega,Nat.mod_self]
                  ext a;simp only [mem_insert,mem_erase,mem_singleton];omega
          · rintro (rfl | ⟨g,⟨hgne,⟨i,rfl⟩⟩,rfl⟩ | ⟨g,⟨hgne,rfl | rfl | rfl⟩,rfl⟩)
            · refine ⟨⟨m - 1,by omega⟩,?_⟩
              rw [Nat.mod_eq_of_lt (by omega : m - 1+1 < 2*(r+1)+1),show m - 1+1=m by omega]
              ext a;simp
            · have hilt:=i.2
              have hine : i.1≠m - 1:=by
                intro h;apply hgne;have : (m - 1+1) % (2*r+1)=0:=by rw [show m - 1+1=2*r+1 by omega,Nat.mod_self]
                rw [h,this]
              refine ⟨⟨i.1,by omega⟩,?_⟩
              rw [Nat.mod_eq_of_lt (by omega : i.1+1 < m),Nat.mod_eq_of_lt (by omega : i.1+1 < 2*(r+1)+1)]
              split_ifs with h0
              · exact (insert_erase h0).symm
              · rfl
            · refine ⟨⟨m,by omega⟩,?_⟩
              have hnot : m+2∉({m,m+1} : Finset ℕ):=by simp
              rw [if_neg hnot,Nat.mod_eq_of_lt (by omega : m+1 < 2*(r+1)+1)]
            · refine ⟨⟨m+1,by omega⟩,?_⟩
              have hin : m+2∈({m+1,m+2} : Finset ℕ):=mem_insert_of_mem (mem_singleton_self _);rw [if_pos hin,show m+1+1=2*(r+1)+1 by omega,Nat.mod_self]
              ext a;simp only [mem_insert,mem_erase,mem_singleton];omega
            · exact (hgne rfl).elim
  rcases oddCycle_iso_std hC with ⟨r,hr,hIso⟩;exact InH2.iso (hstd r hr) hIso
private lemma starting_inH2 {G : Hypergraph} (hS : IsStartingHypergraph G) : InH2 G:=by
  suffices ∀ m : ℕ,∀ H : Hypergraph,H.verts.card<=m->IsStartingHypergraph H->InH2 H by
    exact this G.verts.card G le_rfl hS
  intro m;induction m with
  | zero =>
    intro H hle hSH;have hcard:=critical_card_ge (by omega) (starting_inC2_and_card hSH).1.1
    omega
  | succ m ih =>
    intro H hle hSH;rcases hSH with hC | hLT
    · exact oddCycle_inH2 hC
    · classical
      have hH_crit : IsCritical H 2:=(labeledTree_inC2_and_card hLT).1.1;rcases hLT with ⟨n,T,instDec,v,pEdge,P,M,σ,hT,hσ_adj,hσ_M,hσ_P,hp_inj,hp_nev,hv_notP,hP_disj,hp_notP,hB_card,hdegv,hV,hE⟩
      let B : Fin (n+1)->Finset ℕ := fun t =>
        P t∪((Finset.univ.filter (fun s : Fin (n+1)=>T.Adj t s)).image (fun s=>pEdge s(t,s)))
      let nodeEdge : Fin (n+1)->Finset ℕ := fun t=>if t∈M then insert v (B t) else B t
      by_cases hn0 : n=0
      ·
        subst hn0
        have hB0 : B 0=P 0:=by
          ext x;simp only [B,mem_union,mem_image,mem_filter,mem_univ,true_and]
          constructor
          · rintro (h | ⟨s,hs,_⟩)
            · exact h
            · fin_cases s;exact (hs.ne rfl).elim
          · exact Or.inl
        have hP0_card : 2<=(P 0).card:=hB0▸hB_card 0;have hP0_ne : (P 0).Nonempty:=card_pos.mp (by omega)
        have hσ0 : σ 0=true:=hσ_P 0 hP0_ne;have h0M : (0 : Fin 1)∉M:=fun h=>by have:=hσ_M 0 h;rw [hσ0] at this;exact absurd this (by decide)
        apply InH2.wheel
        refine ⟨v,hV▸mem_insert_self _ _,P 0,hv_notP 0,hP0_card,?_,?_⟩
        · rw [hV];congr 1
          ext x;simp
        · rw [hE]
          ext f;simp only [mem_union,mem_image,mem_univ,true_and,mem_biUnion,mem_insert]
          constructor
          · rintro (⟨t,rfl⟩ | ⟨a,⟨t,ha⟩,rfl⟩)
            · have ht : t=0:=Fin.ext (by omega);subst ht
              left;simp only [h0M,↓reduceIte];exact hB0
            · have ht : t=0:=Fin.ext (by omega);subst ht
              right;exact ⟨a,ha,rfl⟩
          · rintro (rfl | ⟨a,ha,rfl⟩)
            · left;exact ⟨0,by simp only [h0M,↓reduceIte];exact hB0⟩
            · right;exact ⟨a,⟨0,ha⟩,rfl⟩
      ·
        have hn1 : 1<=n:=by omega
        obtain ⟨t₀,hσt₀⟩ : ∃ t₀ : Fin (n+1),σ t₀=false:=by
          cases h0 : σ 0 with
          | false=>exact ⟨0,h0⟩
          | true =>
            have h1ne : (⟨1,by omega⟩ : Fin (n+1))≠0:=by intro h;have:=congrArg Fin.val h;simp at this
            obtain ⟨p,hp⟩:=hT.connected.exists_walk_length_eq_dist 0 ⟨1,by omega⟩
            cases p with
            | cons hadj _ =>
              rename_i s _
              have hne:=hσ_adj 0 s hadj;rw [h0] at hne;cases hs : σ s
              · exact ⟨s,hs⟩
              · exact absurd hs.symm hne
        have hPt0_emp : P t₀ = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem];intro p hp;have:=hσ_P t₀ ⟨p,hp⟩;rw [hσt₀] at this;exact absurd this (by decide)
        let Nt0 : Finset (Fin (n+1)):=Finset.univ.filter (fun s=>T.Adj t₀ s)
        have hBt0 : B t₀=Nt0.image (fun s=>pEdge s(t₀,s)):=by
          simp [B,Nt0,hPt0_emp]
        have hNt0_ge2 : 2<=Nt0.card:=by
          have h2 : 2<=(B t₀).card:=hB_card t₀;rw [hBt0] at h2;exact le_trans h2 card_image_le
        obtain ⟨s₀,hs₀⟩:=card_pos.mp (by omega : 0 < Nt0.card)
        have hs0_adj : T.Adj s₀ t₀:=(mem_filter.mp hs₀).2.symm;let I₁ : Finset (Fin (n+1)):={s₀};let I₂ : Finset (Fin (n+1)):=Nt0.erase s₀;have hI2_ne : I₂.Nonempty:=card_pos.mp (by have h:=card_erase_add_one hs₀;change I₂.card+1=Nt0.card at h;omega)
        let br (s : Fin (n+1)) : Finset (Fin (n+1)):=Finset.univ.filter (fun u=>T.dist s u < T.dist t₀ u)
        let N₁ : Finset (Fin (n+1)):=br s₀
        let N₂ : Finset (Fin (n+1)):=I₂.biUnion br
        have hN12_disj : Disjoint N₁ N₂:=by
          rw [disjoint_left];intro u hu1 hu2;rcases mem_biUnion.mp hu2 with ⟨s₂,hs₂,hu2'⟩;have hs2_ne : s₂≠s₀:=(mem_erase.mp hs₂).1;have hs2_adj : T.Adj s₂ t₀:=(mem_filter.mp (mem_of_mem_erase hs₂)).2.symm;have h1 : T.dist s₀ u < T.dist t₀ u:=(mem_filter.mp hu1).2;have h2 : T.dist s₂ u < T.dist t₀ u:=(mem_filter.mp hu2').2;have hut0 : u≠t₀:=fun h=>by subst h;simp at h1
          rcases (tree_parent_unique hT u).2 t₀ hut0.symm with ⟨w,_,hw_uniq⟩;have e1:=hw_uniq s₀ ⟨hs0_adj,by rwa [SimpleGraph.dist_comm (u:=u) (v:=s₀),SimpleGraph.dist_comm (u:=u) (v:=t₀)]⟩
          have e2:=hw_uniq s₂ ⟨hs2_adj,by rwa [SimpleGraph.dist_comm (u:=u) (v:=s₂),SimpleGraph.dist_comm (u:=u) (v:=t₀)]⟩
          exact hs2_ne (e2.trans e1.symm)
        have hN12_cov : ∀ u : Fin (n+1),u≠t₀->u∈N₁∨u∈N₂:=by
          intro u hut0;rcases (tree_parent_unique hT u).2 t₀ hut0.symm with ⟨s,⟨hst,hds⟩,_⟩;have hs_mem : s∈Nt0:=mem_filter.mpr ⟨mem_univ s,hst.symm⟩;have hu_br : u∈br s:=mem_filter.mpr ⟨mem_univ u,by rwa [SimpleGraph.dist_comm (u:=s) (v:=u),SimpleGraph.dist_comm (u:=t₀) (v:=u)]⟩
          by_cases hss0 : s=s₀
          · exact Or.inl (by change u∈br s₀;rw [← hss0];exact hu_br)
          · exact Or.inr (mem_biUnion.mpr ⟨s,mem_erase.mpr ⟨hss0,hs_mem⟩,hu_br⟩)
        have ht0_notN1 : t₀∉N₁:=fun h=>(tree_branch_props hT hs0_adj).2.2.1 (mem_filter.mp h).2
        have ht0_notN2 : t₀∉N₂:=by
          intro h;rcases mem_biUnion.mp h with ⟨s,hs,hu⟩;exact (tree_branch_props hT (mem_filter.mp (mem_of_mem_erase hs)).2.symm).2.2.1 (mem_filter.mp hu).2
        let D₁ : Finset ℕ := {v,pEdge s(t₀,s₀)}
        let D₂ : Finset ℕ := insert v (I₂.image (fun s=>pEdge s(t₀,s)))
        let H₁ : Hypergraph :=
          { verts:=insert v (N₁.biUnion B)
            edges:=insert D₁ ((N₁.image nodeEdge)∪((N₁.biUnion P).image (fun p=>({v,p} : Finset ℕ))))
            edge_sub:=fun f hf=>by
              rcases mem_insert.mp hf with rfl | hf12
              · intro x hx;simp only [D₁,mem_insert,mem_singleton] at hx
                rcases hx with rfl | rfl
                · exact mem_insert_self _ _
                · refine mem_insert_of_mem (mem_biUnion.mpr ⟨s₀,mem_filter.mpr ⟨mem_univ s₀,(tree_branch_props hT hs0_adj).2.1⟩,mem_union_right _ (mem_image.mpr ⟨t₀,mem_filter.mpr ⟨mem_univ t₀,hs0_adj⟩,by rw [Sym2.eq_swap]⟩)⟩)
              · rcases mem_union.mp hf12 with hfN | hfS
                · rcases mem_image.mp hfN with ⟨u,hu,rfl⟩
                  intro x hx;dsimp only [nodeEdge] at hx;split_ifs at hx
                  · rcases mem_insert.mp hx with rfl | hxB
                    · exact mem_insert_self _ _
                    · exact mem_insert_of_mem (mem_biUnion.mpr ⟨u,hu,hxB⟩)
                  · exact mem_insert_of_mem (mem_biUnion.mpr ⟨u,hu,hx⟩)
                · rcases mem_image.mp hfS with ⟨p,hp,rfl⟩
                  rcases mem_biUnion.mp hp with ⟨u,hu,hpu⟩;intro x hx;simp only [mem_insert,mem_singleton] at hx;rcases hx with rfl | rfl
                  · exact mem_insert_self _ _
                  · exact mem_insert_of_mem (mem_biUnion.mpr ⟨u,hu,mem_union_left _ hpu⟩)
            edge_card:=fun f hf=>by
              rcases mem_insert.mp hf with rfl | hf12
              · rw [card_pair (hp_nev s(t₀,s₀) hs0_adj.symm).symm]
              · rcases mem_union.mp hf12 with hfN | hfS
                · rcases mem_image.mp hfN with ⟨u,_,rfl⟩
                  exact H.edge_card _ (hE▸mem_union_left _ (mem_image.mpr ⟨u,mem_univ u,rfl⟩))
                · rcases mem_image.mp hfS with ⟨p,hp,rfl⟩
                  rcases mem_biUnion.mp hp with ⟨u,-,hpu⟩
                  exact H.edge_card _ (hE▸mem_union_right _ (mem_image.mpr
                    ⟨p,mem_biUnion.mpr ⟨u,mem_univ u,hpu⟩,rfl⟩)) }
        let H₂ : Hypergraph :=
          { verts:=insert v (N₂.biUnion B)
            edges:=insert D₂ ((N₂.image nodeEdge)∪((N₂.biUnion P).image (fun p=>({v,p} : Finset ℕ))))
            edge_sub:=fun f hf=>by
              rcases mem_insert.mp hf with rfl | hf12
              · intro x hx
                rcases mem_insert.mp hx with rfl | hxI
                · exact mem_insert_self _ _
                · rcases mem_image.mp hxI with ⟨s,hs,rfl⟩
                  have hs_adj : T.Adj s t₀:=(mem_filter.mp (mem_of_mem_erase hs)).2.symm;refine mem_insert_of_mem (mem_biUnion.mpr ⟨s,mem_biUnion.mpr ⟨s,hs,mem_filter.mpr ⟨mem_univ s,(tree_branch_props hT hs_adj).2.1⟩⟩,mem_union_right _ (mem_image.mpr ⟨t₀,mem_filter.mpr ⟨mem_univ t₀,hs_adj⟩,by rw [Sym2.eq_swap]⟩)⟩)
              · rcases mem_union.mp hf12 with hfN | hfS
                · rcases mem_image.mp hfN with ⟨u,hu,rfl⟩
                  intro x hx;dsimp only [nodeEdge] at hx;split_ifs at hx
                  · rcases mem_insert.mp hx with rfl | hxB
                    · exact mem_insert_self _ _
                    · exact mem_insert_of_mem (mem_biUnion.mpr ⟨u,hu,hxB⟩)
                  · exact mem_insert_of_mem (mem_biUnion.mpr ⟨u,hu,hx⟩)
                · rcases mem_image.mp hfS with ⟨p,hp,rfl⟩
                  rcases mem_biUnion.mp hp with ⟨u,hu,hpu⟩;intro x hx;simp only [mem_insert,mem_singleton] at hx;rcases hx with rfl | rfl
                  · exact mem_insert_self _ _
                  · exact mem_insert_of_mem (mem_biUnion.mpr ⟨u,hu,mem_union_left _ hpu⟩)
            edge_card:=fun f hf=>by
              rcases mem_insert.mp hf with rfl | hf12
              · have hv_notI : v∉I₂.image (fun s=>pEdge s(t₀,s)):=by
                  intro hmem;rcases mem_image.mp hmem with ⟨s,hs,hpe⟩;exact hp_nev s(t₀,s) (mem_filter.mp (mem_of_mem_erase hs)).2 hpe
                rw [card_insert_of_notMem hv_notI];rcases hI2_ne with ⟨s,hs⟩;have:=card_pos.mpr ⟨pEdge s(t₀,s),mem_image_of_mem (fun s=>pEdge s(t₀,s)) hs⟩;omega
              · rcases mem_union.mp hf12 with hfN | hfS
                · rcases mem_image.mp hfN with ⟨u,_,rfl⟩
                  exact H.edge_card _ (hE▸mem_union_left _ (mem_image.mpr ⟨u,mem_univ u,rfl⟩))
                · rcases mem_image.mp hfS with ⟨p,hp,rfl⟩
                  rcases mem_biUnion.mp hp with ⟨u,-,hpu⟩
                  exact H.edge_card _ (hE▸mem_union_right _ (mem_image.mpr
                    ⟨p,mem_biUnion.mpr ⟨u,mem_univ u,hpu⟩,rfl⟩)) }
        have hv_notB : ∀ t : Fin (n+1),v∉B t:=by
          intro t hvB;rcases mem_union.mp hvB with hvP | hvE
          · exact hv_notP t hvP
          · rcases mem_image.mp hvE with ⟨s,hs,hpe⟩
            exact hp_nev s(t,s) (mem_filter.mp hs).2 hpe
        have hB_erase_v : ∀ t : Fin (n+1),(nodeEdge t).erase v=B t:=by
          intro t;dsimp only [nodeEdge];split_ifs
          · exact erase_insert (hv_notB t)
          · exact erase_eq_of_notMem (hv_notB t)
        have hboundary_forced : ∀ (I : Finset (Fin (n+1))),I⊆Nt0->∀ (c : ℕ → Fin 2),(∀ u∈I.biUnion br,∃ x∈nodeEdge u,∃ y∈nodeEdge u,c x≠c y)->(∀ u∈I.biUnion br,∀ p∈P u,c p≠c v)->∀ s∈I,c (pEdge s(t₀,s))=c v:=by
          intro I hI c hcN hcP s₀' hs₀';by_contra hne_col;let NI:=I.biUnion br
          have hex_g : ∀ u∈insert t₀ NI,∃ e∈T.edgeFinset,u∈e∧(∀ w : Fin (n+1),w∈e->w∈insert t₀ NI)∧(c (pEdge e)=c v ↔ σ u=true):=by
            intro u hu;rcases mem_insert.mp hu with rfl | huNI
            · have hs0'_adj : T.Adj u s₀':=(mem_filter.mp (hI hs₀')).2
              refine ⟨s(u,s₀'),SimpleGraph.mem_edgeFinset.mpr hs0'_adj,Sym2.mem_mk_left _ _,?_,?_⟩
              · intro w hw;rcases Sym2.mem_iff.mp hw with rfl | rfl
                · exact mem_insert_self _ _
                · exact mem_insert_of_mem (mem_biUnion.mpr ⟨w,hs₀',mem_filter.mpr ⟨mem_univ w,(tree_branch_props hT hs0'_adj.symm).2.1⟩⟩)
              · simp [hσt₀,hne_col]
            · rcases mem_biUnion.mp huNI with ⟨s,hsI,hubr⟩
              have hs_adj : T.Adj s t₀:=(mem_filter.mp (hI hsI)).2.symm
              have hnbr_in : ∀ w : Fin (n+1),T.Adj u w->w∈insert t₀ NI:=by
                intro w huw;by_cases hwbr : w∈br s
                · exact mem_insert_of_mem (mem_biUnion.mpr ⟨s,hsI,hwbr⟩)
                · have hcross:=(tree_branch_props hT hs_adj).2.2.2 u w huw (mem_filter.mp hubr).2
                    (fun h=>hwbr (mem_filter.mpr ⟨mem_univ w,h⟩))
                  rw [hcross.2];exact mem_insert_self _ _
              rcases hcN u huNI with ⟨x,hx,y,hy,hxy⟩;cases hσu : σ u with
              | false =>
                obtain ⟨z,hz,hcz⟩ : ∃ z∈nodeEdge u,c z≠c v:=by
                  by_cases hcx : c x=c v
                  · exact ⟨y,hy,fun hcy=>hxy (hcx.trans hcy.symm)⟩
                  · exact ⟨x,hx,hcx⟩
                have hzv : z≠v:=fun h=>hcz (h▸rfl);have hzB : z∈B u:=hB_erase_v u▸mem_erase.mpr ⟨hzv,hz⟩;rcases mem_union.mp hzB with hzP | hzE
                · have:=hσ_P u ⟨z,hzP⟩;rw [hσu] at this;exact absurd this (by decide)
                · rcases mem_image.mp hzE with ⟨w,hw,rfl⟩
                  have huw : T.Adj u w:=(mem_filter.mp hw).2;refine ⟨s(u,w),SimpleGraph.mem_edgeFinset.mpr huw,Sym2.mem_mk_left _ _,?_,by simp [hcz]⟩
                  intro a ha;rcases Sym2.mem_iff.mp ha with rfl | rfl
                  · exact mem_insert_of_mem huNI
                  · exact hnbr_in a huw
              | true =>
                have huM : u∉M:=fun h=>by have:=hσ_M u h;rw [hσu] at this;exact absurd this (by decide)
                obtain ⟨z,hz,hcz⟩ : ∃ z∈B u,c z=c v:=by
                  have hxB : x∈B u:=by simpa [nodeEdge,huM] using hx
                  have hyB : y∈B u:=by simpa [nodeEdge,huM] using hy
                  by_cases hcx : c x=c v
                  · exact ⟨x,hxB,hcx⟩
                  · have hfin2 : ∀ a b d : Fin 2,a≠b->a≠d->b=d:=by decide
                    exact ⟨y,hyB,hfin2 (c x) (c y) (c v) hxy hcx⟩
                rcases mem_union.mp hz with hzP | hzE
                · exact absurd hcz (hcP u huNI z hzP)
                · rcases mem_image.mp hzE with ⟨w,hw,rfl⟩
                  have huw : T.Adj u w:=(mem_filter.mp hw).2;refine ⟨s(u,w),SimpleGraph.mem_edgeFinset.mpr huw,Sym2.mem_mk_left _ _,?_,by simp [hcz]⟩
                  intro a ha;rcases Sym2.mem_iff.mp ha with rfl | rfl
                  · exact mem_insert_of_mem huNI
                  · exact hnbr_in a huw
          let subE : Finset (Sym2 (Fin (n+1))):=T.edgeFinset.filter (fun e=>∀ w : Fin (n+1),w∈e->w∈insert t₀ NI)
          have hsubE_le : subE.card<=NI.card:=by
            obtain ⟨hdist_ne,hpar_uniq⟩:=tree_parent_unique hT t₀
            have hsurj : subE⊆NI.image (fun u =>
                if hu : u≠t₀ then s(Classical.choose (hpar_uniq u hu).exists,u) else s(u,u)):=by
              intro e he;rcases mem_filter.mp he with ⟨heT,heSub⟩;induction e using Sym2.ind with
              | _ a b =>
                have hab : T.Adj a b:=SimpleGraph.mem_edgeFinset.mp heT;have hne:=hdist_ne a b hab;have ha_in : a∈insert t₀ NI:=heSub a (Sym2.mem_mk_left _ _);have hb_in : b∈insert t₀ NI:=heSub b (Sym2.mem_mk_right _ _);by_cases hlt : T.dist t₀ a < T.dist t₀ b
                · have hbt0 : b≠t₀:=fun h=>by subst h;simp at hlt
                  have hbNI : b∈NI:=(mem_insert.mp hb_in).resolve_left hbt0;have hpar : Classical.choose (hpar_uniq b hbt0).exists=a:=(hpar_uniq b hbt0).unique (Classical.choose_spec (hpar_uniq b hbt0).exists) ⟨hab,hlt⟩;exact mem_image.mpr ⟨b,hbNI,by simp [hbt0,hpar]⟩
                · have hgt : T.dist t₀ b < T.dist t₀ a:=by omega
                  have hat0 : a≠t₀:=fun h=>by subst h;simp at hgt
                  have haNI : a∈NI:=(mem_insert.mp ha_in).resolve_left hat0;have hpar : Classical.choose (hpar_uniq a hat0).exists=b:=(hpar_uniq a hat0).unique (Classical.choose_spec (hpar_uniq a hat0).exists) ⟨hab.symm,hgt⟩;exact mem_image.mpr ⟨a,haNI,by simp [hat0,hpar,Sym2.eq_swap]⟩
            exact le_trans (card_le_card hsurj) card_image_le
          let gFun : Fin (n+1)->Sym2 (Fin (n+1)):=fun u =>
            if hu : u∈insert t₀ NI then Classical.choose (hex_g u hu) else s(u,u)
          have hg_mem : ∀ u∈insert t₀ NI,gFun u∈subE:=by
            intro u hu;simp only [gFun,hu,↓reduceDIte];have hspec:=Classical.choose_spec (hex_g u hu);exact mem_filter.mpr ⟨hspec.1,hspec.2.2.1⟩
          have hg_inj : Set.InjOn gFun ((insert t₀ NI : Finset _) : Set (Fin (n+1))):=by
            intro u₁ hu₁ u₂ hu₂ heq;have hu₁' : u₁∈insert t₀ NI:=hu₁;have hu₂' : u₂∈insert t₀ NI:=hu₂;dsimp only [gFun] at heq;rw [dif_pos hu₁',dif_pos hu₂'] at heq;have h1:=Classical.choose_spec (hex_g u₁ hu₁');have h2:=Classical.choose_spec (hex_g u₂ hu₂')
            have hσeq : σ u₁ = σ u₂:=by
              have hc1:=h1.2.2.2;have hc2:=h2.2.2.2;rw [heq] at hc1;have hiff : (σ u₁=true)↔(σ u₂=true):=hc1.symm.trans hc2;cases hσ1 : σ u₁ <;> cases hσ2 : σ u₂ <;> rw [hσ1,hσ2] at hiff <;> simp at hiff ⊢
            have hmem1 : u₁∈Classical.choose (hex_g u₁ hu₁'):=h1.2.1;have hmem2 : u₂∈Classical.choose (hex_g u₁ hu₁'):=heq▸h2.2.1;have hedge : Classical.choose (hex_g u₁ hu₁')∈T.edgeSet:=SimpleGraph.mem_edgeFinset.mp h1.1;induction he : Classical.choose (hex_g u₁ hu₁') using Sym2.ind with
            | _ a b =>
              rw [he] at hmem1 hmem2 hedge;rcases Sym2.mem_iff.mp hmem1 with rfl | rfl <;> rcases Sym2.mem_iff.mp hmem2 with rfl | rfl
              · rfl
              · exact absurd hσeq (hσ_adj _ _ hedge)
              · exact absurd hσeq.symm (hσ_adj _ _ hedge)
              · rfl
          have ht0_notNI : t₀∉NI:=by
            intro h;rcases mem_biUnion.mp h with ⟨s,hs,hu⟩;exact (tree_branch_props hT (mem_filter.mp (hI hs)).2.symm).2.2.1 (mem_filter.mp hu).2
          have hle_card : (insert t₀ NI).card<=subE.card:=by
            rw [← card_image_of_injOn hg_inj];exact card_le_card (fun e he=>by rcases mem_image.mp he with ⟨u,hu,rfl⟩;exact hg_mem u hu)
          rw [card_insert_of_notMem ht0_notNI] at hle_card;omega
        have hside_inH2 : ∀ (I I' : Finset (Fin (n+1))) (HI : Hypergraph),I.Nonempty->I'.Nonempty->Disjoint I I'->I∪I'=Nt0->HI.verts=insert v ((I.biUnion br).biUnion B)->HI.edges=insert (insert v (I.image (fun s=>pEdge s(t₀,s))))
              (((I.biUnion br).image nodeEdge)∪(((I.biUnion br).biUnion P).image (fun p=>({v,p} : Finset ℕ)))) →
            InH2 HI:=by
          intro I I' HI hIne hI'ne hIdisj hIcov hHIV hHIE;let NI:=I.biUnion br;let DI:=insert v (I.image (fun s=>pEdge s(t₀,s)));have hIsub : I⊆Nt0:=by rw [← hIcov];exact subset_union_left
          have hI'sub : I'⊆Nt0:=by rw [← hIcov];exact subset_union_right
          have hlt_verts : HI.verts.card < H.verts.card:=by
            have hsubV : HI.verts⊆H.verts:=by
              rw [hHIV,hV];intro x hx;rcases mem_insert.mp hx with rfl | hxU
              · exact mem_insert_self _ _
              · rcases mem_biUnion.mp hxU with ⟨u,-,hxu⟩
                exact mem_insert_of_mem (mem_biUnion.mpr ⟨u,mem_univ u,hxu⟩)
            rcases hI'ne with ⟨s',hs'⟩;have hs'_adj : T.Adj t₀ s':=(mem_filter.mp (hI'sub hs')).2
            have hp_inH : pEdge s(t₀,s')∈H.verts:=by
              rw [hV];exact mem_insert_of_mem (mem_biUnion.mpr
                ⟨t₀,mem_univ t₀,mem_union_right _ (mem_image.mpr ⟨s',hI'sub hs',rfl⟩)⟩)
            have hp_notHI : pEdge s(t₀,s')∉HI.verts:=by
              rw [hHIV];intro hmem;rcases mem_insert.mp hmem with hpeq | hmemU
              · exact hp_nev s(t₀,s') hs'_adj hpeq
              · rcases mem_biUnion.mp hmemU with ⟨u,huNI,hxu⟩
                rcases mem_biUnion.mp huNI with ⟨s,hsI,hubr⟩;have hs_adj : T.Adj s t₀:=(mem_filter.mp (hIsub hsI)).2.symm;have hut0 : u≠t₀:=fun h=>(tree_branch_props hT hs_adj).2.2.1 (by subst h;exact (mem_filter.mp hubr).2)
                rcases mem_union.mp hxu with hxP | hxE
                · exact hp_notP s(t₀,s') hs'_adj u hxP
                · rcases mem_image.mp hxE with ⟨w,hw,hpeq⟩
                  have hsym : s(u,w)=s(t₀,s'):=hp_inj _ _ (mem_filter.mp hw).2 hs'_adj hpeq;have hu_mem : u∈s(t₀,s'):=hsym▸Sym2.mem_mk_left u w;rcases Sym2.mem_iff.mp hu_mem with rfl | rfl
                  · exact hut0 rfl
                  · have hss' : s≠u:=fun h=>disjoint_left.mp hIdisj (h▸hsI) hs'
                    have h1 : T.dist s u < T.dist t₀ u:=(mem_filter.mp hubr).2;have h2 : T.dist t₀ u=1:=SimpleGraph.dist_eq_one_iff_adj.mpr hs'_adj;have h0 : T.dist s u=0:=by omega
                    have : s=u:=(SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp h0).resolve_right (not_not.mpr (hT.connected s u));exact hss' this
            exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsubV,fun heq=>hp_notHI (heq▸hp_inH)⟩)
          have hHI_notcol : ¬ IsColorable HI 2:=by
            rintro ⟨c,hc⟩
            have hcN : ∀ u∈NI,∃ x∈nodeEdge u,∃ y∈nodeEdge u,c x≠c y:=fun u hu =>
              hc (nodeEdge u) (hHIE▸mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ hu)))
            have hcP : ∀ u∈NI,∀ p∈P u,c p≠c v:=fun u hu p hp=>by
              have hsp : ({v,p} : Finset ℕ)∈HI.edges:=hHIE▸mem_insert_of_mem (mem_union_right _ (mem_image.mpr
                  ⟨p,mem_biUnion.mpr ⟨u,hu,hp⟩,rfl⟩))
              rcases hc {v,p} hsp with ⟨x,hx,y,hy,hxy⟩;simp only [mem_insert,mem_singleton] at hx hy;rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
              · exact (hxy rfl).elim
              · exact hxy.symm
              · exact hxy
              · exact (hxy rfl).elim
            rcases hc DI (hHIE▸mem_insert_self _ _) with ⟨x,hx,y,hy,hxy⟩
            have hall : ∀ z∈DI,c z=c v:=fun z hz=>by
              rcases mem_insert.mp hz with rfl | hzI
              · rfl
              · rcases mem_image.mp hzI with ⟨s,hs,rfl⟩
                exact hboundary_forced I hIsub c hcN hcP s hs
            exact hxy ((hall x hx).trans (hall y hy).symm)
          have hHI_del : ∀ f∈HI.edges,IsColorable (delEdge HI f) 2:=by
            intro f hf;rw [hHIE] at hf;rcases mem_insert.mp hf with rfl | hf12
            ·
              have ht0_in : nodeEdge t₀∈H.edges:=hE▸mem_union_left _ (mem_image_of_mem _ (mem_univ t₀));rcases delEdge_colorable hH_crit ht0_in with ⟨c,hc⟩;refine ⟨c,fun g hg => ?_⟩;have hgne : g≠DI:=(mem_erase.mp hg).1;have hgHI : g∈HI.edges:=mem_of_mem_erase hg;rw [hHIE] at hgHI;rcases (mem_insert.mp hgHI).resolve_left hgne with hg12;rcases mem_union.mp hg12 with hgN | hgS
              · rcases mem_image.mp hgN with ⟨u,hu,rfl⟩
                have hut0 : u≠t₀:=by
                  intro h;subst h;rcases mem_biUnion.mp hu with ⟨s,hs,hub⟩;exact (tree_branch_props hT (mem_filter.mp (hIsub hs)).2.symm).2.2.1 (mem_filter.mp hub).2
                have hne_edge : nodeEdge u≠nodeEdge t₀:=by
                  intro heq
                  have hBeq : B u=B t₀:=by
                    have:=congrArg (fun s=>Finset.erase s v) heq;rwa [hB_erase_v u,hB_erase_v t₀] at this
                  have hsub : B u⊆{pEdge s(u,t₀)}:=by
                    intro x hx1;have hx2 : x∈B t₀:=hBeq▸hx1;rcases mem_union.mp hx1 with hxP | hxE
                    · rw [hBt0] at hx2;rcases mem_image.mp hx2 with ⟨w,hw,rfl⟩
                      exact absurd hxP (hp_notP s(t₀,w) (mem_filter.mp hw).2 u)
                    · rcases mem_image.mp hxE with ⟨w₁,hw₁,rfl⟩
                      rw [hBt0] at hx2;rcases mem_image.mp hx2 with ⟨w₂,hw₂,hpeq⟩;have hsym:=hp_inj s(t₀,w₂) s(u,w₁) (mem_filter.mp hw₂).2 (mem_filter.mp hw₁).2 hpeq;have hmem : t₀∈s(u,w₁):=hsym▸Sym2.mem_mk_left _ _;rcases Sym2.mem_iff.mp hmem with rfl | rfl
                      · exact (hut0 rfl).elim
                      · exact mem_singleton.mpr (by rw [Sym2.eq_swap])
                  have hle:=card_le_card hsub;have h2 : 2<=(B u).card:=hB_card u;simp at hle;omega
                exact hc (nodeEdge u) (mem_erase.mpr ⟨hne_edge,hE▸mem_union_left _ (mem_image_of_mem _ (mem_univ u))⟩)
              · rcases mem_image.mp hgS with ⟨p,hp,rfl⟩
                rcases mem_biUnion.mp hp with ⟨u,-,hpu⟩;have hpv : p≠v:=fun h=>hv_notP u (h▸hpu)
                have hne_sp : ({v,p} : Finset ℕ)≠nodeEdge t₀:=by
                  intro heq;dsimp only [nodeEdge] at heq;split_ifs at heq
                  · have hc1 : (insert v (B t₀)).card=(B t₀).card+1:=card_insert_of_notMem (hv_notB t₀)
                    have hc2 : ({v,p} : Finset ℕ).card=2:=card_pair hpv.symm;have h2 : 2<=(B t₀).card:=hB_card t₀;rw [← heq] at hc1;omega
                  · exact hv_notB t₀ (heq▸mem_insert_self _ _)
                exact hc {v,p} (mem_erase.mpr ⟨hne_sp,hE▸mem_union_right _ (mem_image.mpr
                  ⟨p,mem_biUnion.mpr ⟨u,mem_univ u,hpu⟩,rfl⟩)⟩)
            ·
              have hfH : f∈H.edges:=by
                rcases mem_union.mp hf12 with hfN | hfS
                · rcases mem_image.mp hfN with ⟨u,-,rfl⟩
                  exact hE▸mem_union_left _ (mem_image_of_mem _ (mem_univ u))
                · rcases mem_image.mp hfS with ⟨p,hp,rfl⟩
                  rcases mem_biUnion.mp hp with ⟨u,-,hpu⟩;exact hE▸mem_union_right _ (mem_image.mpr ⟨p,mem_biUnion.mpr ⟨u,mem_univ u,hpu⟩,rfl⟩)
              have hf_notI' : ∀ u∈I'.biUnion br,f≠nodeEdge u∧∀ p∈P u,f≠({v,p} : Finset ℕ):=by
                intro u hu'
                have hu_notNI : u∉NI:=by
                  intro huI;rcases mem_biUnion.mp hu' with ⟨s',hs',hub'⟩;rcases mem_biUnion.mp huI with ⟨s,hs,hub⟩;have h1 : T.dist s u < T.dist t₀ u:=(mem_filter.mp hub).2;have h2 : T.dist s' u < T.dist t₀ u:=(mem_filter.mp hub').2;have hut0 : u≠t₀:=fun h=>by subst h;simp at h1
                  rcases (tree_parent_unique hT u).2 t₀ hut0.symm with ⟨w,_,hw_uniq⟩;have e1:=hw_uniq s ⟨(mem_filter.mp (hIsub hs)).2.symm,by rwa [SimpleGraph.dist_comm (u:=u) (v:=s),SimpleGraph.dist_comm (u:=u) (v:=t₀)]⟩
                  have e2:=hw_uniq s' ⟨(mem_filter.mp (hI'sub hs')).2.symm,by rwa [SimpleGraph.dist_comm (u:=u) (v:=s'),SimpleGraph.dist_comm (u:=u) (v:=t₀)]⟩
                  exact disjoint_left.mp hIdisj hs ((e1.trans e2.symm)▸hs')
                constructor
                · intro heq
                  rcases mem_union.mp hf12 with hfN | hfS
                  · rcases mem_image.mp hfN with ⟨u₁,hu₁,rfl⟩
                    have hne : u₁≠u:=fun h=>hu_notNI (h▸hu₁)
                    have hBeq : B u₁=B u:=by
                      have:=congrArg (fun s=>Finset.erase s v) heq;rwa [hB_erase_v u₁,hB_erase_v u] at this
                    have hsub : B u₁⊆{pEdge s(u₁,u)}:=by
                      intro x hx1;have hx2 : x∈B u:=hBeq▸hx1;rcases mem_union.mp hx1 with hxP | hxE
                      · rcases mem_union.mp hx2 with hxP2 | hxE2
                        · exact absurd hxP2 (disjoint_left.mp (hP_disj u₁ u hne) hxP)
                        · rcases mem_image.mp hxE2 with ⟨w,hw,rfl⟩;exact absurd hxP (hp_notP s(u,w) (mem_filter.mp hw).2 u₁)
                      · rcases mem_image.mp hxE with ⟨w₁,hw₁,rfl⟩
                        rcases mem_union.mp hx2 with hxP2 | hxE2
                        · exact absurd hxP2 (hp_notP s(u₁,w₁) (mem_filter.mp hw₁).2 u)
                        · rcases mem_image.mp hxE2 with ⟨w₂,hw₂,hpeq⟩
                          have hsym:=hp_inj s(u,w₂) s(u₁,w₁) (mem_filter.mp hw₂).2 (mem_filter.mp hw₁).2 hpeq;have hmem : u∈s(u₁,w₁):=hsym▸Sym2.mem_mk_left _ _;rcases Sym2.mem_iff.mp hmem with rfl | rfl
                          · exact (hne rfl).elim
                          · exact mem_singleton.mpr (by rw [Sym2.eq_swap])
                    have hle:=card_le_card hsub;have h2 : 2<=(B u₁).card:=hB_card u₁;simp at hle;omega
                  · rcases mem_image.mp hfS with ⟨p,hp,rfl⟩
                    rcases mem_biUnion.mp hp with ⟨u₁,-,hpu₁⟩;have hpv : p≠v:=fun h=>hv_notP u₁ (h▸hpu₁);dsimp only [nodeEdge] at heq;split_ifs at heq
                    · have hc1 : (insert v (B u)).card=(B u).card+1:=card_insert_of_notMem (hv_notB u)
                      have hc2 : ({v,p} : Finset ℕ).card=2:=card_pair hpv.symm;have h2 : 2<=(B u).card:=hB_card u;rw [← heq] at hc1;omega
                    · exact hv_notB u (heq▸mem_insert_self _ _)
                · intro p hpu heq
                  have hpv : p≠v:=fun h=>hv_notP u (h▸hpu);rcases mem_union.mp hf12 with hfN | hfS
                  · rcases mem_image.mp hfN with ⟨u₁,-,rfl⟩
                    dsimp only [nodeEdge] at heq;split_ifs at heq
                    · have hc1 : (insert v (B u₁)).card=(B u₁).card+1:=card_insert_of_notMem (hv_notB u₁)
                      have hc2 : ({v,p} : Finset ℕ).card=2:=card_pair hpv.symm;have h2 : 2<=(B u₁).card:=hB_card u₁;rw [heq] at hc1;omega
                    · exact hv_notB u₁ (heq.symm▸mem_insert_self _ _)
                  · rcases mem_image.mp hfS with ⟨p₁,hp₁,rfl⟩
                    rcases mem_biUnion.mp hp₁ with ⟨u₁,hu₁,hpu₁⟩;have hp1v : p₁≠v:=fun h=>hv_notP u₁ (h▸hpu₁)
                    have hpeq : p₁=p:=by
                      have hmem : p₁∈({v,p} : Finset ℕ):=heq▸mem_insert_of_mem (mem_singleton_self _);simp only [mem_insert,mem_singleton] at hmem;exact hmem.resolve_left hp1v
                    have hne : u₁≠u:=fun h=>hu_notNI (h▸hu₁);exact disjoint_left.mp (hP_disj u₁ u hne) (hpeq▸hpu₁) hpu
              have hf_not_t0 : f≠nodeEdge t₀:=by
                rcases mem_union.mp hf12 with hfN | hfS
                · rcases mem_image.mp hfN with ⟨u,hu,rfl⟩
                  have hut0 : u≠t₀:=by
                    intro h;subst h;rcases mem_biUnion.mp hu with ⟨s,hs,hub⟩;exact (tree_branch_props hT (mem_filter.mp (hIsub hs)).2.symm).2.2.1 (mem_filter.mp hub).2
                  intro heq
                  have hBeq : B u=B t₀:=by
                    have:=congrArg (fun s=>Finset.erase s v) heq;rwa [hB_erase_v u,hB_erase_v t₀] at this
                  have hsub : B u⊆{pEdge s(u,t₀)}:=by
                    intro x hx1;have hx2 : x∈B t₀:=hBeq▸hx1;rcases mem_union.mp hx1 with hxP | hxE
                    · rw [hBt0] at hx2;rcases mem_image.mp hx2 with ⟨w,hw,rfl⟩
                      exact absurd hxP (hp_notP s(t₀,w) (mem_filter.mp hw).2 u)
                    · rcases mem_image.mp hxE with ⟨w₁,hw₁,rfl⟩
                      rw [hBt0] at hx2;rcases mem_image.mp hx2 with ⟨w₂,hw₂,hpeq⟩;have hsym:=hp_inj s(t₀,w₂) s(u,w₁) (mem_filter.mp hw₂).2 (mem_filter.mp hw₁).2 hpeq;have hmem : t₀∈s(u,w₁):=hsym▸Sym2.mem_mk_left _ _;rcases Sym2.mem_iff.mp hmem with rfl | rfl
                      · exact (hut0 rfl).elim
                      · exact mem_singleton.mpr (by rw [Sym2.eq_swap])
                  have hle:=card_le_card hsub;have h2 : 2<=(B u).card:=hB_card u;simp at hle;omega
                · rcases mem_image.mp hfS with ⟨p,hp,rfl⟩
                  rcases mem_biUnion.mp hp with ⟨u,-,hpu⟩;have hpv : p≠v:=fun h=>hv_notP u (h▸hpu);intro heq;dsimp only [nodeEdge] at heq;split_ifs at heq
                  · have hc1 : (insert v (B t₀)).card=(B t₀).card+1:=card_insert_of_notMem (hv_notB t₀)
                    have hc2 : ({v,p} : Finset ℕ).card=2:=card_pair hpv.symm;have h2 : 2<=(B t₀).card:=hB_card t₀;rw [← heq] at hc1;omega
                  · exact hv_notB t₀ (heq▸mem_insert_self _ _)
              rcases delEdge_colorable hH_crit hfH with ⟨c,hc⟩
              have hI'_col : ∀ s'∈I',c (pEdge s(t₀,s'))=c v:=by
                apply hboundary_forced I' hI'sub c
                · intro u hu'
                  exact hc (nodeEdge u) (mem_erase.mpr ⟨(hf_notI' u hu').1.symm,hE▸mem_union_left _ (mem_image_of_mem _ (mem_univ u))⟩)
                · intro u hu' p hpu
                  have hsp : ({v,p} : Finset ℕ)∈(delEdge H f).edges:=mem_erase.mpr ⟨(hf_notI' u hu').2 p hpu |>.symm,hE▸mem_union_right _ (mem_image.mpr ⟨p,mem_biUnion.mpr ⟨u,mem_univ u,hpu⟩,rfl⟩)⟩;rcases hc {v,p} hsp with ⟨x,hx,y,hy,hxy⟩;simp only [mem_insert,mem_singleton] at hx hy;rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
                  · exact (hxy rfl).elim
                  · exact hxy.symm
                  · exact hxy
                  · exact (hxy rfl).elim
              have hDI_prop : ∃ x∈DI,∃ y∈DI,c x≠c y:=by
                rcases hc (nodeEdge t₀) (mem_erase.mpr ⟨hf_not_t0.symm,hE▸mem_union_left _ (mem_image_of_mem _ (mem_univ t₀))⟩) with ⟨x,hx,y,hy,hxy⟩
                obtain ⟨z,hz,hcz⟩ : ∃ z∈nodeEdge t₀,c z≠c v:=by
                  by_cases hcx : c x=c v
                  · exact ⟨y,hy,fun hcy=>hxy (hcx.trans hcy.symm)⟩
                  · exact ⟨x,hx,hcx⟩
                have hzv : z≠v:=fun h=>hcz (h▸rfl);have hzB : z∈B t₀:=hB_erase_v t₀▸mem_erase.mpr ⟨hzv,hz⟩;rw [hBt0] at hzB;rcases mem_image.mp hzB with ⟨s,hsNt0,rfl⟩;rw [← hIcov] at hsNt0;have hsI : s∈I:=(mem_union.mp hsNt0).resolve_right (fun hs'=>hcz (hI'_col s hs'));exact ⟨v,mem_insert_self _ _,pEdge s(t₀,s),mem_insert_of_mem (mem_image_of_mem _ hsI),hcz.symm⟩
              refine ⟨c,fun g hg => ?_⟩
              have hgf : g≠f:=(mem_erase.mp hg).1;have hgHI : g∈HI.edges:=mem_of_mem_erase hg;rw [hHIE] at hgHI;rcases mem_insert.mp hgHI with rfl | hg12
              · exact hDI_prop
              · rcases mem_union.mp hg12 with hgN | hgS
                · rcases mem_image.mp hgN with ⟨u,-,rfl⟩
                  exact hc (nodeEdge u) (mem_erase.mpr ⟨hgf,hE▸mem_union_left _ (mem_image_of_mem _ (mem_univ u))⟩)
                · rcases mem_image.mp hgS with ⟨p,hp,rfl⟩
                  rcases mem_biUnion.mp hp with ⟨u,-,hpu⟩
                  exact hc {v,p} (mem_erase.mpr ⟨hgf,hE▸mem_union_right _ (mem_image.mpr
                    ⟨p,mem_biUnion.mpr ⟨u,mem_univ u,hpu⟩,rfl⟩)⟩)
          have hHI_no_iso : ∀ x∈HI.verts,∃ f∈HI.edges,x∈f:=by
            intro x hx;rw [hHIV] at hx;rcases mem_insert.mp hx with rfl | hxU
            · exact ⟨DI,hHIE▸mem_insert_self _ _,mem_insert_self _ _⟩
            · rcases mem_biUnion.mp hxU with ⟨u,hu,hxu⟩
              exact ⟨nodeEdge u,hHIE▸mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ hu)),
                by dsimp only [nodeEdge];split_ifs <;> [exact mem_insert_of_mem hxu;exact hxu]⟩
          have hHI_crit : IsCritical HI 2:=by
            refine ⟨hHI_notcol,fun J hJ => ?_⟩
            have hE_ne : J.edges≠HI.edges:=by
              intro hEeq;rcases hJ.2 with hVne | hEne
              · apply hVne;apply Finset.Subset.antisymm hJ.1.1
                intro x hx;rcases hHI_no_iso x hx with ⟨f,hf,hxf⟩;exact J.edge_sub f (hEeq.symm▸hf) hxf
              · exact hEne hEeq
            obtain ⟨f,hfHI,hfJ⟩:=exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hJ.1.2,hE_ne⟩);exact colorable_mono (G:=delEdge HI f) ⟨hJ.1.1,fun g hg=>mem_erase.mpr ⟨fun (h : g=f)=>hfJ (h▸hg),hJ.1.2 hg⟩⟩ (hHI_del f hfHI)
          have hHI_deg : ∀ x∈HI.verts,x≠v->vertexDeg HI x<=2:=by
            intro x hx hxv;rw [hHIV] at hx;have hxU : x∈NI.biUnion B:=(mem_insert.mp hx).resolve_left hxv;rcases mem_biUnion.mp hxU with ⟨u,hu,hxu⟩;rcases mem_union.mp hxu with hxP | hxE
            · have hsub : HI.edges.filter (fun f=>x∈f)⊆{nodeEdge u,({v,x} : Finset ℕ)}:=by
                intro f hf;rcases mem_filter.mp hf with ⟨hfHI,hxf⟩;rw [hHIE] at hfHI;rcases mem_insert.mp hfHI with rfl | hf12
                · rcases mem_insert.mp hxf with rfl | hxI
                  · exact (hxv rfl).elim
                  · rcases mem_image.mp hxI with ⟨s,hs,hpeq⟩
                    exact absurd (hpeq▸hxP) (hp_notP s(t₀,s) (mem_filter.mp (hIsub hs)).2 u)
                · rcases mem_union.mp hf12 with hfN | hfS
                  · rcases mem_image.mp hfN with ⟨u',-,rfl⟩
                    have hxB' : x∈B u':=hB_erase_v u'▸mem_erase.mpr ⟨hxv,hxf⟩
                    have heq : u'=u:=by
                      by_contra hne
                      rcases mem_union.mp hxB' with hxP' | hxE'
                      · exact disjoint_left.mp (hP_disj u u' (Ne.symm hne)) hxP hxP'
                      · rcases mem_image.mp hxE' with ⟨w,hw,hpeq⟩
                        exact hp_notP s(u',w) (mem_filter.mp hw).2 u (hpeq▸hxP)
                    rw [heq];exact mem_insert_self _ _
                  · rcases mem_image.mp hfS with ⟨p,_,rfl⟩
                    simp only [mem_insert,mem_singleton] at hxf;rw [hxf.resolve_left hxv];exact mem_insert_of_mem (mem_singleton_self _)
              exact le_trans (card_le_card hsub) card_le_two
            · rcases mem_image.mp hxE with ⟨w,hw,rfl⟩
              have huw : T.Adj u w:=(mem_filter.mp hw).2
              have hsub : HI.edges.filter (fun f=>pEdge s(u,w)∈f)⊆{nodeEdge u,if w=t₀ then DI else nodeEdge w}:=by
                intro f hf;rcases mem_filter.mp hf with ⟨hfHI,hxf⟩;rw [hHIE] at hfHI;rcases mem_insert.mp hfHI with rfl | hf12
                · rcases mem_insert.mp hxf with hpeq | hxI
                  · exact (hp_nev s(u,w) huw hpeq).elim
                  · rcases mem_image.mp hxI with ⟨s,hs,hpeq⟩
                    have hsym:=hp_inj s(t₀,s) s(u,w) (mem_filter.mp (hIsub hs)).2 huw hpeq;have ht0_mem : t₀∈s(u,w):=hsym▸Sym2.mem_mk_left _ _
                    have hut0 : u≠t₀:=by
                      intro h;subst h;rcases mem_biUnion.mp hu with ⟨s₁,hs₁,hub₁⟩;exact (tree_branch_props hT (mem_filter.mp (hIsub hs₁)).2.symm).2.2.1 (mem_filter.mp hub₁).2
                    have hwt0 : w=t₀:=(Sym2.mem_iff.mp ht0_mem).resolve_left hut0.symm |>.symm;simp only [mem_insert,mem_singleton,hwt0,↓reduceIte];exact Or.inr rfl
                · rcases mem_union.mp hf12 with hfN | hfS
                  · rcases mem_image.mp hfN with ⟨a,ha,rfl⟩
                    have hxBa : pEdge s(u,w)∈B a:=hB_erase_v a▸mem_erase.mpr ⟨hxv,hxf⟩;rcases mem_union.mp hxBa with hxPa | hxEa
                    · exact absurd hxPa (hp_notP s(u,w) huw a)
                    · rcases mem_image.mp hxEa with ⟨b,hb,hpeq⟩
                      have hsym:=hp_inj s(a,b) s(u,w) (mem_filter.mp hb).2 huw hpeq;have ha_mem : a∈s(u,w):=hsym▸Sym2.mem_mk_left _ _;rcases Sym2.mem_iff.mp ha_mem with rfl | rfl
                      · exact mem_insert_self _ _
                      · have hat0 : a≠t₀:=by
                          intro h;subst h;rcases mem_biUnion.mp ha with ⟨s₁,hs₁,hub₁⟩;exact (tree_branch_props hT (mem_filter.mp (hIsub hs₁)).2.symm).2.2.1 (mem_filter.mp hub₁).2
                        simp [hat0]
                  · rcases mem_image.mp hfS with ⟨p,hp,rfl⟩
                    rcases mem_biUnion.mp hp with ⟨a,-,hpa⟩;simp only [mem_insert,mem_singleton] at hxf;exact absurd (hxf.resolve_left hxv▸hpa) (hp_notP s(u,w) huw a)
              exact le_trans (card_le_card hsub) card_le_two
          apply ih HI (by omega)
          by_cases hv3 : 3<=vertexDeg HI v
          · right
            exact labeledTree_of_one_high_deg hHI_crit (hHIV▸mem_insert_self _ _) hv3
              (fun x hx hxv=>le_antisymm (hHI_deg x hx hxv) (critical_deg_ge (by omega) hHI_crit hx))
          · left
            apply oddCycle_of_all_deg_le_two hHI_crit
            intro x hx;by_cases hxv : x=v
            · subst hxv;omega
            · exact hHI_deg x hx hxv
        have hI1_ne : I₁.Nonempty:=singleton_nonempty s₀;have hI12_disj : Disjoint I₁ I₂:=disjoint_singleton_left.mpr (notMem_erase s₀ Nt0)
        have hI12_cov : I₁∪I₂=Nt0:=by
          simp only [I₁,I₂,singleton_union];exact insert_erase hs₀
        have hH1_inH2 : InH2 H₁:=hside_inH2 I₁ I₂ H₁ hI1_ne hI2_ne hI12_disj hI12_cov
          (by simp [H₁,N₁,I₁]) (by simp [H₁,N₁,D₁,I₁])
        have hH2_inH2 : InH2 H₂:=hside_inH2 I₂ I₁ H₂ hI2_ne hI1_ne hI12_disj.symm
          (by rw [union_comm];exact hI12_cov) rfl rfl
        let v₂ : ℕ := H.verts.sup id+1
        have hv2_notH : v₂∉H.verts:=fun h=>by have hle:=Finset.le_sup (f:=id) h;dsimp only [id,v₂] at hle ⊢;omega
        have hv2_notH2 : v₂∉H₂.verts:=by
          intro h;apply hv2_notH;rw [hV];rcases mem_insert.mp h with rfl | hU
          · exact mem_insert_self _ _
          · rcases mem_biUnion.mp hU with ⟨u,-,hxu⟩
            exact mem_insert_of_mem (mem_biUnion.mpr ⟨u,mem_univ u,hxu⟩)
        let H₂':=renameVertex H₂ v v₂ hv2_notH2
        have hH2'_inH2 : InH2 H₂':=InH2.iso hH2_inH2 (renameVertex_iso H₂ v v₂ hv2_notH2)
        have hNB_disj : Disjoint (N₁.biUnion B) (N₂.biUnion B):=by
          rw [disjoint_left];intro x hx1 hx2;rcases mem_biUnion.mp hx1 with ⟨u₁,hu₁,hxu1⟩;rcases mem_biUnion.mp hx2 with ⟨u₂,hu₂,hxu2⟩;have hu12 : u₁≠u₂:=fun h=>disjoint_left.mp hN12_disj hu₁ (h▸hu₂);rcases mem_union.mp hxu1 with hxP1 | hxE1
          · rcases mem_union.mp hxu2 with hxP2 | hxE2
            · exact disjoint_left.mp (hP_disj u₁ u₂ hu12) hxP1 hxP2
            · rcases mem_image.mp hxE2 with ⟨w,hw,rfl⟩
              exact hp_notP s(u₂,w) (mem_filter.mp hw).2 u₁ hxP1
          · rcases mem_image.mp hxE1 with ⟨w₁,hw₁,rfl⟩
            rcases mem_union.mp hxu2 with hxP2 | hxE2
            · exact hp_notP s(u₁,w₁) (mem_filter.mp hw₁).2 u₂ hxP2
            · rcases mem_image.mp hxE2 with ⟨w₂,hw₂,hpeq⟩
              have hsym:=hp_inj s(u₂,w₂) s(u₁,w₁) (mem_filter.mp hw₂).2 (mem_filter.mp hw₁).2 hpeq;have hu2_mem : u₂∈s(u₁,w₁):=hsym▸Sym2.mem_mk_left _ _
              have hu12_adj : T.Adj u₁ u₂:=by
                rcases Sym2.mem_iff.mp hu2_mem with rfl | rfl
                · exact (hu12 rfl).elim
                · exact (mem_filter.mp hw₁).2
              have hcross:=(tree_branch_props hT hs0_adj).2.2.2 u₁ u₂ hu12_adj (mem_filter.mp hu₁).2
                (fun h=>disjoint_left.mp hN12_disj (mem_filter.mpr ⟨mem_univ u₂,h⟩) hu₂)
              exact ht0_notN2 (hcross.2▸hu₂)
        have hv_not_NB1 : v∉N₁.biUnion B:=fun h=>by
          rcases mem_biUnion.mp h with ⟨u,-,hu⟩;exact hv_notB u hu
        have hv_not_NB2 : v∉N₂.biUnion B:=fun h=>by
          rcases mem_biUnion.mp h with ⟨u,-,hu⟩;exact hv_notB u hu
        have hv2_not_NB2 : v₂∉N₂.biUnion B:=fun h=>hv2_notH2 (mem_insert_of_mem h)
        have hH2'_V : H₂'.verts=insert v₂ (N₂.biUnion B):=by
          ext x;simp only [H₂',renameVertex,H₂,mem_image,mem_insert]
          constructor
          · rintro ⟨y,rfl | hy,rfl⟩
            · left;simp
            · right;have hyv : y≠v:=fun h=>hv_not_NB2 (h▸hy);simp [hyv,hy]
          · rintro (rfl | hx)
            · exact ⟨v,Or.inl rfl,by simp⟩
            · have hxv : x≠v:=fun h=>hv_not_NB2 (h▸hx);exact ⟨x,Or.inr hx,by simp [hxv]⟩
        let D₂' : Finset ℕ := D₂.image (fun x=>if x=v then v₂ else x)
        have hD2'_eq : D₂'=insert v₂ (I₂.image (fun s=>pEdge s(t₀,s))):=by
          ext x;simp only [D₂',D₂,mem_image,mem_insert]
          constructor
          · rintro ⟨y,rfl | hy,rfl⟩
            · left;simp
            · right;rcases hy with ⟨s,hs,rfl⟩
              have hnev:=hp_nev s(t₀,s) (mem_filter.mp (mem_of_mem_erase hs)).2;exact ⟨s,hs,by simp [hnev]⟩
          · rintro (rfl | ⟨s,hs,rfl⟩)
            · exact ⟨v,Or.inl rfl,by simp⟩
            · have hnev:=hp_nev s(t₀,s) (mem_filter.mp (mem_of_mem_erase hs)).2
              exact ⟨pEdge s(t₀,s),Or.inr ⟨s,hs,rfl⟩,by simp [hnev]⟩
        apply InH2.hajos hH1_inH2 hH2'_inH2
        refine ⟨?_,D₁,D₂',v,v₂,v,decide (t₀∈M),mem_insert_self _ _,mem_image_of_mem _ (mem_insert_self _ _),mem_insert_self _ _,hD2'_eq▸mem_insert_self _ _,notMem_erase _ _,?_,?_,?_⟩
        · rw [hH2'_V,disjoint_left]
          intro x hx1 hx2;rcases mem_insert.mp hx1 with rfl | hx1'
          · rcases mem_insert.mp hx2 with hv12 | hx2'
            · exact hv2_notH (hv12▸(hV▸mem_insert_self _ _))
            · exact hv_not_NB2 hx2'
          · rcases mem_insert.mp hx2 with rfl | hx2'
            · apply hv2_notH;rw [hV];rcases mem_biUnion.mp hx1' with ⟨u,-,hxu⟩
              exact mem_insert_of_mem (mem_biUnion.mpr ⟨u,mem_univ u,hxu⟩)
            · exact disjoint_left.mp hNB_disj hx1' hx2'
        · rw [hH2'_V,erase_insert hv2_not_NB2];exact hv_not_NB2
        ·
          rw [hH2'_V,erase_insert hv2_not_NB2];simp only [H₁,erase_insert hv_not_NB1];rw [hV];congr 1;ext x;simp only [mem_biUnion,mem_univ,true_and,mem_union];constructor
          · rintro ⟨u,hxu⟩
            have hxuB : x∈B u:=mem_union.mpr hxu;by_cases hut0 : u=t₀
            · subst hut0;rw [hBt0] at hxuB
              rcases mem_image.mp hxuB with ⟨s,hsNt0,rfl⟩;rw [← hI12_cov] at hsNt0;rcases mem_union.mp hsNt0 with hs1 | hs2
              · rw [mem_singleton] at hs1;subst hs1
                left;exact ⟨s,mem_filter.mpr ⟨mem_univ s,(tree_branch_props hT hs0_adj).2.1⟩,mem_union_right _ (mem_image.mpr ⟨u,mem_filter.mpr ⟨mem_univ u,hs0_adj⟩,by rw [Sym2.eq_swap]⟩)⟩
              · right
                have hs_adj : T.Adj s u:=(mem_filter.mp (mem_of_mem_erase hs2)).2.symm;exact ⟨s,mem_biUnion.mpr ⟨s,hs2,mem_filter.mpr ⟨mem_univ s,(tree_branch_props hT hs_adj).2.1⟩⟩,mem_union_right _ (mem_image.mpr ⟨u,mem_filter.mpr ⟨mem_univ u,hs_adj⟩,by rw [Sym2.eq_swap]⟩)⟩
            · rcases hN12_cov u hut0 with hu1 | hu2
              · left;exact ⟨u,hu1,hxuB⟩
              · right;exact ⟨u,hu2,hxuB⟩
          · rintro (⟨u,_,hxu⟩ | ⟨u,_,hxu⟩) <;> exact ⟨u,mem_union.mp hxu⟩
        ·
          have hD1_not : D₁∉(N₁.image nodeEdge)∪((N₁.biUnion P).image (fun p=>({v,p} : Finset ℕ))):=by
            intro hmem;rcases mem_union.mp hmem with hN | hS
            · rcases mem_image.mp hN with ⟨u,-,heq⟩
              have hpv:=hp_nev s(t₀,s₀) hs0_adj.symm;dsimp only [nodeEdge] at heq;split_ifs at heq
              · have hc1 : (insert v (B u)).card=(B u).card+1:=card_insert_of_notMem (hv_notB u)
                have hc2 : D₁.card=2:=card_pair hpv.symm;have h2 : 2<=(B u).card:=hB_card u;rw [heq] at hc1;omega
              · exact hv_notB u (heq.symm▸mem_insert_self _ _)
            · rcases mem_image.mp hS with ⟨p,hp,heq⟩
              rcases mem_biUnion.mp hp with ⟨u,-,hpu⟩;have hpv : p≠v:=fun h=>hv_notP u (h▸hpu)
              have hpeq : p=pEdge s(t₀,s₀):=by
                have hmem : p∈D₁:=heq▸mem_insert_of_mem (mem_singleton_self _);simp only [D₁,mem_insert,mem_singleton] at hmem;exact hmem.resolve_left hpv
              exact hp_notP s(t₀,s₀) hs0_adj.symm u (hpeq▸hpu)
          have hD2_not : D₂∉(N₂.image nodeEdge)∪((N₂.biUnion P).image (fun p=>({v,p} : Finset ℕ))):=by
            intro hmem;rcases hI2_ne with ⟨s₂,hs₂⟩;have hs2_adj : T.Adj t₀ s₂:=(mem_filter.mp (mem_of_mem_erase hs₂)).2;have hps2_in : pEdge s(t₀,s₂)∈D₂:=mem_insert_of_mem (mem_image_of_mem _ hs₂);rcases mem_union.mp hmem with hN | hS
            · rcases mem_image.mp hN with ⟨u,hu2,heq⟩
              have hvu : u∈M:=by
                by_contra hnot;dsimp only [nodeEdge] at heq;rw [if_neg hnot] at heq
                exact hv_notB u (heq.symm▸mem_insert_self _ _)
              have hσu : σ u=false:=hσ_M u hvu;have hps2_B : pEdge s(t₀,s₂)∈B u:=hB_erase_v u▸mem_erase.mpr ⟨hp_nev _ hs2_adj,heq▸hps2_in⟩;rcases mem_union.mp hps2_B with hP | hE'
              · exact hp_notP s(t₀,s₂) hs2_adj u hP
              · rcases mem_image.mp hE' with ⟨w,hw,hpeq⟩
                have hsym:=hp_inj s(u,w) s(t₀,s₂) (mem_filter.mp hw).2 hs2_adj hpeq;have hu_mem : u∈s(t₀,s₂):=hsym▸Sym2.mem_mk_left _ _;rcases Sym2.mem_iff.mp hu_mem with rfl | rfl
                · exact ht0_notN2 hu2
                · have hne:=hσ_adj t₀ u hs2_adj;rw [hσt₀,hσu] at hne;exact hne rfl
            · rcases mem_image.mp hS with ⟨p,hp,heq⟩
              rcases mem_biUnion.mp hp with ⟨u,-,hpu⟩;have hmem : pEdge s(t₀,s₂)∈({v,p} : Finset ℕ):=heq▸hps2_in;simp only [mem_insert,mem_singleton] at hmem;exact hp_notP s(t₀,s₂) hs2_adj u ((hmem.resolve_left (hp_nev _ hs2_adj))▸hpu)
          have hrepl1_id : ∀ f : Finset ℕ,(if v∈f then insert v (f.erase v) else f)=f:=fun f=>by
            split_ifs with h;exact insert_erase h;rfl
          have hrepl2_undo : ∀ f∈H₂.edges,(let f':=f.image (fun x=>if x=v then v₂ else x);
                if v₂∈f' then insert v (f'.erase v₂) else f')=f:=by
            intro f hf;have hf_notv2 : v₂∉f:=fun h=>hv2_notH2 (H₂.edge_sub f hf h);dsimp only;by_cases hvf : v∈f
            · have hv2_in : v₂∈f.image (fun x=>if x=v then v₂ else x):=mem_image.mpr ⟨v,hvf,by simp⟩
              rw [if_pos hv2_in];ext a;simp only [mem_insert,mem_erase,mem_image];constructor
              · rintro (rfl | ⟨hav2,x,hxf,rfl⟩)
                · exact hvf
                · by_cases hxv : x=v
                  · simp [hxv] at hav2
                  · simpa [hxv] using hxf
              · intro haf
                by_cases hav : a=v
                · exact Or.inl hav
                · right;refine ⟨fun h=>hf_notv2 (h▸haf),a,haf,by simp [hav]⟩
            · have hv2_not : v₂∉f.image (fun x=>if x=v then v₂ else x):=by
                intro h;rcases mem_image.mp h with ⟨x,hxf,hxeq⟩;have hxv : x≠v:=fun h=>hvf (h▸hxf);simp only [hxv,↓reduceIte] at hxeq;exact hf_notv2 (hxeq▸hxf)
              rw [if_neg hv2_not];ext a;simp only [mem_image];constructor
              · rintro ⟨x,hxf,rfl⟩;have hxv : x≠v:=fun h=>hvf (h▸hxf);simpa [hxv] using hxf
              · intro haf;have hav : a≠v:=fun h=>hvf (h▸haf);exact ⟨a,haf,by simp [hav]⟩
          have hD1_er : D₁.erase v={pEdge s(t₀,s₀)}:=erase_insert (by simp [(hp_nev s(t₀,s₀) hs0_adj.symm).symm])
          have hD2'_er : D₂'.erase v₂=I₂.image (fun s=>pEdge s(t₀,s)):=by
            rw [hD2'_eq];apply erase_insert;intro h;rcases mem_image.mp h with ⟨s,hs,hpeq⟩;apply hv2_notH;rw [hV];rw [← hpeq];exact mem_insert_of_mem (mem_biUnion.mpr ⟨t₀,mem_univ t₀,mem_union_right _ (mem_image.mpr ⟨s,mem_of_mem_erase hs,rfl⟩)⟩)
          have heNew_eq : (if decide (t₀∈M) then insert v (D₁.erase v∪D₂'.erase v₂) else D₁.erase v∪D₂'.erase v₂)=nodeEdge t₀:=by
            rw [hD1_er,hD2'_er]
            have hU_eq : ({pEdge s(t₀,s₀)} : Finset ℕ)∪I₂.image (fun s=>pEdge s(t₀,s))=B t₀:=by
              rw [hBt0,← hI12_cov,image_union];simp [I₁]
            rw [hU_eq];dsimp only [nodeEdge];by_cases htM : t₀∈M <;> simp [htM]
          have hH1_er : H₁.edges.erase D₁=(N₁.image nodeEdge)∪((N₁.biUnion P).image (fun p=>({v,p} : Finset ℕ))):=erase_insert hD1_not
          have hH2'_er : (H₂'.edges.erase D₂').image (fun f=>if v₂∈f then insert v (f.erase v₂) else f) =
              (N₂.image nodeEdge)∪((N₂.biUnion P).image (fun p=>({v,p} : Finset ℕ))):=by
            have hD2_er : H₂.edges.erase D₂=(N₂.image nodeEdge)∪((N₂.biUnion P).image (fun p=>({v,p} : Finset ℕ))):=erase_insert hD2_not;rw [← hD2_er];ext f;simp only [H₂',renameVertex,mem_image,mem_erase];constructor
            · rintro ⟨f',⟨hf'ne,⟨g,hg2,rfl⟩⟩,rfl⟩
              have hg_eq:=hrepl2_undo g hg2;rw [hg_eq];exact ⟨fun h=>hf'ne (h▸rfl),hg2⟩
            · rintro ⟨hgne,hg2⟩
              refine ⟨f.image (fun x=>if x=v then v₂ else x),⟨?_,⟨f,hg2,rfl⟩⟩,hrepl2_undo f hg2⟩
              intro heq;apply hgne;have h1:=hrepl2_undo f hg2;have h2:=hrepl2_undo D₂ (mem_insert_self _ _);dsimp only [D₂'] at heq;rw [← h1,heq,h2]
          rw [heNew_eq,hH1_er,hH2'_er];simp_rw [hrepl1_id];rw [image_id',hE];ext f;simp only [mem_union,mem_insert,mem_image,mem_univ,true_and,mem_biUnion];constructor
          · rintro (⟨u,rfl⟩ | ⟨p,⟨u,hpu⟩,rfl⟩)
            · by_cases hut0 : u=t₀
              · subst hut0;exact Or.inl rfl
              · rcases hN12_cov u hut0 with hu1 | hu2
                · exact Or.inr (Or.inl (Or.inl ⟨u,hu1,rfl⟩))
                · exact Or.inr (Or.inr (Or.inl ⟨u,hu2,rfl⟩))
            · have hut0 : u≠t₀:=fun h=>by subst h;rw [hPt0_emp] at hpu;exact notMem_empty p hpu
              rcases hN12_cov u hut0 with hu1 | hu2
              · exact Or.inr (Or.inl (Or.inr ⟨p,⟨u,hu1,hpu⟩,rfl⟩))
              · exact Or.inr (Or.inr (Or.inr ⟨p,⟨u,hu2,hpu⟩,rfl⟩))
          · rintro (rfl | ((⟨u,_,rfl⟩ | ⟨p,⟨u,_,hpu⟩,rfl⟩) | (⟨u,_,rfl⟩ | ⟨p,⟨u,_,hpu⟩,rfl⟩)))
            · exact Or.inl ⟨t₀,rfl⟩
            · exact Or.inl ⟨u,rfl⟩
            · exact Or.inr ⟨p,⟨u,hpu⟩,rfl⟩
            · exact Or.inl ⟨u,rfl⟩
            · exact Or.inr ⟨p,⟨u,hpu⟩,rfl⟩
lemma not_colorable_of_fin' {n : ℕ} (G : Hypergraph)
    (hV : ∀ x∈G.verts,x < n)
    (h : ∀ c : Fin n->Fin 2,∃ e∈G.edges,∃ a : Fin 2,∀ x∈e,(if hx : x < n then c ⟨x,hx⟩ else 0)=a) :
    ¬ IsColorable G 2:=by
  rintro ⟨c,hc⟩
  rcases h (fun i=>c i.1) with ⟨e,he,a,ha⟩;rcases hc e he with ⟨x,hx,y,hy,hxy⟩;have hxn : x < n:=hV x (G.edge_sub e he hx);have hyn : y < n:=hV y (G.edge_sub e he hy);have h1:=ha x hx;have h2:=ha y hy;simp only [hxn,↓reduceDIte] at h1;simp only [hyn,↓reduceDIte] at h2;exact hxy (h1.trans h2.symm)
lemma isCritical_of_delEdge (G : Hypergraph)
    (hnot : ¬ IsColorable G 2)
    (hnoiso : ∀ v∈G.verts,∃ e∈G.edges,v∈e)
    (hdel : ∀ e∈G.edges,IsColorable (delEdge G e) 2) :
    IsCritical G 2:=by
  refine ⟨hnot,fun H ⟨⟨hHV,hHE⟩,hne⟩ => ?_⟩
  by_cases hEeq : H.edges=G.edges
  · exfalso
    have hVne : H.verts≠G.verts:=hne.resolve_right (not_not.mpr hEeq);apply hVne;apply Finset.Subset.antisymm hHV;intro v hv;rcases hnoiso v hv with ⟨e,he,hve⟩;exact H.edge_sub e (hEeq.symm▸he) hve
  · have hss : H.edges ⊂ G.edges:=Finset.ssubset_iff_subset_ne.mpr ⟨hHE,hEeq⟩
    rcases exists_of_ssubset hss with ⟨e,heG,heH⟩;have hsub : IsSubhypergraph H (delEdge G e):=⟨hHV,fun f hf=>mem_erase.mpr ⟨fun h=>heH (h▸hf),hHE hf⟩⟩;exact colorable_mono hsub (hdel e heG)
lemma maxLocalEdgeConnLe_of_fin (G : Hypergraph)
    (h : ∀ x∈G.verts,∀ y∈G.verts,x≠y->∃ U∈G.verts.powerset,x∈U∧y∉U∧(edgeCut G U).card<=2) :
    MaxLocalEdgeConnLe G 2:=by
  intro x hx y hy hxy;rcases h x hx y hy hxy with ⟨U,hU,hxU,hyU,hcard⟩;exact ⟨U,mem_powerset.mp hU,hxU,hyU,hcard⟩
lemma colorable_delEdge_of_witness (G : Hypergraph) (e : Finset ℕ) (c : ℕ → Fin 2)
    (hc : ∀ f∈G.edges.erase e,∃ x∈f,∃ y∈f,c x≠c y) :
    IsColorable (delEdge G e) 2 :=
  ⟨c,hc⟩
lemma inC2_obstructionQ : InC2 obstructionQ:=by
  refine ⟨isCritical_of_delEdge obstructionQ ?_ (by decide) ?_,?_⟩
  · rintro ⟨c,hc⟩
    have h2 : ∀ a b : ℕ,({a,b} : Finset ℕ)∈obstructionQ.edges->c a≠c b:=by
      intro a b hab;rcases hc {a,b} hab with ⟨x,hx,y,hy,hxy⟩;simp only [mem_insert,mem_singleton] at hx hy;rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> first | exact absurd rfl hxy | exact hxy | exact hxy.symm
    have hfin : ∀ a b : Fin 2,a≠b->b=1 - a:=by decide
    have hc2:=hfin _ _ (h2 0 2 (by decide))
    have hc3:=hfin _ _ (h2 0 3 (by decide))
    have hc4:=hfin _ _ (h2 0 4 (by decide))
    have hc5:=hfin _ _ (h2 0 5 (by decide))
    have hc6:=hfin _ _ (h2 1 6 (by decide))
    have hc7:=hfin _ _ (h2 1 7 (by decide))
    have hc1 : c 1=c 0:=by
      rcases hc {2,3,1} (by decide) with ⟨x,hx,y,hy,hxy⟩
      simp only [mem_insert,mem_singleton] at hx hy;rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> simp only [hc2,hc3,ne_eq,not_true_eq_false] at hxy <;> (generalize c 0=a at hxy ⊢;generalize c 1=b at hxy ⊢;revert a b;decide)
    rcases hc {4,5,6,7} (by decide) with ⟨u,hu,w,hw,huw⟩
    simp only [mem_insert,mem_singleton] at hu hw;rcases hu with rfl | rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl | rfl <;> simp only [hc4,hc5,hc6,hc7,hc1,ne_eq,not_true_eq_false] at huw
  · intro e he
    simp only [mem_insert,mem_singleton] at he;rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact colorable_delEdge_of_witness obstructionQ {0,2}
        (fun x=>if x=0∨x=2∨x=6∨x=7 then 0 else 1) (by decide)
    · exact colorable_delEdge_of_witness obstructionQ {0,3}
        (fun x=>if x=0∨x=3∨x=6∨x=7 then 0 else 1) (by decide)
    · exact colorable_delEdge_of_witness obstructionQ {0,4}
        (fun x=>if x=0∨x=1∨x=4 then 0 else 1) (by decide)
    · exact colorable_delEdge_of_witness obstructionQ {0,5}
        (fun x=>if x=0∨x=1∨x=5 then 0 else 1) (by decide)
    · exact colorable_delEdge_of_witness obstructionQ {1,6}
        (fun x=>if x=0∨x=1∨x=6 then 0 else 1) (by decide)
    · exact colorable_delEdge_of_witness obstructionQ {1,7}
        (fun x=>if x=0∨x=1∨x=7 then 0 else 1) (by decide)
    · exact colorable_delEdge_of_witness obstructionQ {2,3,1}
        (fun x=>if x=0∨x=6∨x=7 then 0 else 1) (by decide)
    · exact colorable_delEdge_of_witness obstructionQ {4,5,6,7}
        (fun x=>if x=0∨x=1 then 0 else 1) (by decide)
  · intro x hx y hy hxy
    let U : Finset ℕ :=
      if x=0∧y=1 then {0,2,3,4,5}
      else if x=1∧y=0 then {1,6,7}
      else if x≠0∧x≠1 then {x}
      else obstructionQ.verts.erase y
    refine ⟨U,?_,?_,?_,?_⟩
    · revert x y;decide
    · revert x y;decide
    · revert x y;decide
    · revert x y;decide
def HasMixedSeparator (G : Hypergraph) : Prop:=∃ z∈G.verts,∃ f∈G.edges,∃ P₁ P₂ : Finset ℕ,P₁.Nonempty∧P₂.Nonempty∧Disjoint P₁ P₂∧P₁∪P₂=G.verts.erase z∧(∀ g∈G.edges.erase f,¬ ((g∩P₁).Nonempty∧(g∩P₂).Nonempty))∧(∀ c : ℕ → Fin 2,IsProperColoring (delEdge G f) 2 c->∀ x∈f,c x=c z)
lemma iso_preserves_hyperwheel {G H : Hypergraph} (hiso : HypergraphIso G H) (hw : IsHyperwheel G) :
    IsHyperwheel H:=by
  rcases hiso with ⟨φ,hφ_inj,hφV,hφE⟩;rcases hw with ⟨u,hu,R,huR,hRcard,hGV,hGE⟩;refine ⟨φ u,hφV▸mem_image_of_mem φ hu,R.image φ,?_,?_,?_,?_⟩
  · intro hmem
    rcases mem_image.mp hmem with ⟨r,hr,hreq⟩;have hrV : r∈G.verts:=hGV▸mem_insert_of_mem hr;exact huR (hφ_inj hrV hu hreq▸hr)
  · rwa [card_image_of_injOn (hφ_inj.mono (fun x hx=>hGV▸mem_insert_of_mem hx))]
  · rw [← hφV,hGV,image_insert]
  · rw [← hφE,hGE,image_insert,image_image]
    congr 1;ext e
    simp only [mem_image,Function.comp_apply];constructor
    · rintro ⟨r,hr,rfl⟩
      exact ⟨φ r,⟨r,hr,rfl⟩,by ext x;simp⟩
    · rintro ⟨y,⟨r,hr,rfl⟩,rfl⟩
      exact ⟨r,hr,by ext x;simp⟩
lemma iso_preserves_mixedSeparator {G H : Hypergraph} (hiso : HypergraphIso G H) (hms : HasMixedSeparator G) :
    HasMixedSeparator H:=by
  rcases hiso with ⟨φ,hφ_inj,hφV,hφE⟩;rcases hms with ⟨z,hz,f,hf,P₁,P₂,hP1ne,hP2ne,hP12,hPcov,hnoCross,hcol⟩
  have hP1sub : P₁⊆G.verts:=fun x hx =>
    mem_of_mem_erase (hPcov▸mem_union_left P₂ hx)
  have hP2sub : P₂⊆G.verts:=fun x hx =>
    mem_of_mem_erase (hPcov▸mem_union_right P₁ hx)
  refine ⟨φ z,hφV▸mem_image_of_mem φ hz,f.image φ,hφE▸mem_image_of_mem _ hf,P₁.image φ,P₂.image φ,hP1ne.image φ,hP2ne.image φ,?_,?_,?_,?_⟩
  · rw [disjoint_left]
    intro y hy1 hy2;rcases mem_image.mp hy1 with ⟨x₁,hx₁,rfl⟩;rcases mem_image.mp hy2 with ⟨x₂,hx₂,hxeq⟩;exact disjoint_left.mp hP12 hx₁ (hφ_inj (hP2sub hx₂) (hP1sub hx₁) hxeq▸hx₂)
  · rw [← image_union,hPcov,← hφV]
    ext y;simp only [mem_image,mem_erase]
    constructor
    · rintro ⟨x,⟨hxz,hxV⟩,rfl⟩
      exact ⟨fun h=>hxz (hφ_inj hxV hz h),x,hxV,rfl⟩
    · rintro ⟨hyz,x,hxV,rfl⟩
      exact ⟨x,⟨fun h=>hyz (h▸rfl),hxV⟩,rfl⟩
  · intro g' hg' hcross
    rcases mem_erase.mp hg' with ⟨hg'ne,hg'E⟩;rw [← hφE] at hg'E;rcases mem_image.mp hg'E with ⟨g,hgE,rfl⟩;have hgne : g≠f:=fun h=>hg'ne (h▸rfl);rcases hcross with ⟨⟨y₁,hy₁⟩,⟨y₂,hy₂⟩⟩;rcases mem_inter.mp hy₁ with ⟨hy1g,hy1P⟩;rcases mem_inter.mp hy₂ with ⟨hy2g,hy2P⟩;rcases mem_image.mp hy1g with ⟨x₁,hx1g,rfl⟩;rcases mem_image.mp hy1P with ⟨w₁,hw1P,h1eq⟩;rcases mem_image.mp hy2g with ⟨x₂,hx2g,rfl⟩;rcases mem_image.mp hy2P with ⟨w₂,hw2P,h2eq⟩;have hx1P : x₁∈P₁:=hφ_inj (hP1sub hw1P) (G.edge_sub g hgE hx1g) h1eq▸hw1P;have hx2P : x₂∈P₂:=hφ_inj (hP2sub hw2P) (G.edge_sub g hgE hx2g) h2eq▸hw2P
    exact hnoCross g (mem_erase.mpr ⟨hgne,hgE⟩)
      ⟨⟨x₁,mem_inter.mpr ⟨hx1g,hx1P⟩⟩,⟨x₂,mem_inter.mpr ⟨hx2g,hx2P⟩⟩⟩
  · intro c hc y hy
    rcases mem_image.mp hy with ⟨x,hxf,rfl⟩
    have hc' : IsProperColoring (delEdge G f) 2 (fun w=>c (φ w)):=by
      intro g hg;rcases mem_erase.mp hg with ⟨hgne,hgE⟩
      have hg'ne : g.image φ ≠ f.image φ := by
        intro heq;apply hgne;ext a;constructor
        · intro ha
          have : φ a∈f.image φ := heq▸mem_image_of_mem φ ha;rcases mem_image.mp this with ⟨b,hbf,hba⟩;exact hφ_inj (G.edge_sub f hf hbf) (G.edge_sub g hgE ha) hba▸hbf
        · intro ha
          have : φ a∈g.image φ := heq.symm▸mem_image_of_mem φ ha;rcases mem_image.mp this with ⟨b,hbg,hba⟩;exact hφ_inj (G.edge_sub g hgE hbg) (G.edge_sub f hf ha) hba▸hbg
      rcases hc (g.image φ) (mem_erase.mpr ⟨hg'ne,hφE▸mem_image_of_mem _ hgE⟩) with
        ⟨y₁,hy₁,y₂,hy₂,hne⟩
      rcases mem_image.mp hy₁ with ⟨x₁,hx₁,rfl⟩;rcases mem_image.mp hy₂ with ⟨x₂,hx₂,rfl⟩;exact ⟨x₁,hx₁,x₂,hx₂,hne⟩
    exact hcol (fun w=>c (φ w)) hc' x hxf
lemma hajosJoin_mixed_separator {G₁ G₂ G : Hypergraph}
    (hj : IsHajosJoin G₁ G₂ G) (h1 : InC2 G₁) (h2 : InC2 G₂) :
    HasMixedSeparator G:=by
  rcases hj with ⟨hdisj,e₁,e₂,v₁,v₂,z,inclZ,he₁,he₂,hv₁,hv₂,hz1,hz2,hGV,hGE⟩;set repl₁ : Finset ℕ → Finset ℕ := fun f=>if v₁∈f then insert z (f.erase v₁) else f;set repl₂ : Finset ℕ → Finset ℕ := fun f=>if v₂∈f then insert z (f.erase v₂) else f;set eStar : Finset ℕ := (e₁.erase v₁)∪(e₂.erase v₂);set eNew : Finset ℕ := if inclZ then insert z eStar else eStar;set P₁ : Finset ℕ := G₁.verts.erase v₁;set P₂ : Finset ℕ := G₂.verts.erase v₂;have hv1V : v₁∈G₁.verts:=G₁.edge_sub e₁ he₁ hv₁;have hv2V : v₂∈G₂.verts:=G₂.edge_sub e₂ he₂ hv₂;have hcard1 : 3<=G₁.verts.card:=critical_card_ge (by omega) h1.1
  have hcard2 : 3<=G₂.verts.card:=critical_card_ge (by omega) h2.1
  have hP1ne : P₁.Nonempty:=card_pos.mp (by rw [card_erase_of_mem hv1V];omega)
  have hP2ne : P₂.Nonempty:=card_pos.mp (by rw [card_erase_of_mem hv2V];omega)
  have hP12 : Disjoint P₁ P₂:=hdisj.mono (erase_subset _ _) (erase_subset _ _)
  have hPcov : P₁∪P₂=G.verts.erase z:=by
    rw [hGV,erase_insert (by simp [P₁,P₂,hz1,hz2])]
  refine ⟨z,hGV▸mem_insert_self _ _,eNew,hGE▸mem_insert_self _ _,P₁,P₂,hP1ne,hP2ne,hP12,hPcov,?_,?_⟩
  · intro g hg hcross
    rcases mem_erase.mp hg with ⟨hgne,hgE⟩;rw [hGE] at hgE;rcases mem_union.mp ((mem_insert.mp hgE).resolve_left hgne) with hg1 | hg2
    · rcases mem_image.mp hg1 with ⟨f,hf,rfl⟩
      rcases hcross.2 with ⟨x,hx⟩;rcases mem_inter.mp hx with ⟨hxf,hxP2⟩
      have hx_in : x∈insert z P₁:=by
        dsimp only [repl₁] at hxf;split_ifs at hxf with hv
        · rcases mem_insert.mp hxf with rfl | h'
          · exact mem_insert_self _ _
          · exact mem_insert_of_mem (mem_erase.mpr ⟨(mem_erase.mp h').1,G₁.edge_sub f (mem_of_mem_erase hf) (mem_of_mem_erase h')⟩)
        · exact mem_insert_of_mem (mem_erase.mpr ⟨fun h=>hv (h▸hxf),G₁.edge_sub f (mem_of_mem_erase hf) hxf⟩)
      rcases mem_insert.mp hx_in with rfl | hxP1
      · exact hz2 hxP2
      · exact disjoint_left.mp hP12 hxP1 hxP2
    · rcases mem_image.mp hg2 with ⟨f,hf,rfl⟩
      rcases hcross.1 with ⟨x,hx⟩;rcases mem_inter.mp hx with ⟨hxf,hxP1⟩
      have hx_in : x∈insert z P₂:=by
        dsimp only [repl₂] at hxf;split_ifs at hxf with hv
        · rcases mem_insert.mp hxf with rfl | h'
          · exact mem_insert_self _ _
          · exact mem_insert_of_mem (mem_erase.mpr ⟨(mem_erase.mp h').1,G₂.edge_sub f (mem_of_mem_erase hf) (mem_of_mem_erase h')⟩)
        · exact mem_insert_of_mem (mem_erase.mpr ⟨fun h=>hv (h▸hxf),G₂.edge_sub f (mem_of_mem_erase hf) hxf⟩)
      rcases mem_insert.mp hx_in with rfl | hxP2
      · exact hz1 hxP1
      · exact disjoint_left.mp hP12 hxP1 hxP2
  · intro c hc x hx
    have hside1 : ∀ a∈e₁.erase v₁,c a=c z:=by
      let c₁ : ℕ → Fin 2:=fun w=>if w=v₁ then c z else c w
      have hc₁ : IsProperColoring (delEdge G₁ e₁) 2 c₁:=by
        intro f hf
        have hfG : repl₁ f∈(delEdge G eNew).edges:=by
          apply mem_erase.mpr
          refine ⟨?_,hGE▸mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ hf))⟩
          intro heq;have he2_ne : (e₂.erase v₂).Nonempty:=card_pos.mp (by rw [card_erase_of_mem hv₂];have:=G₂.edge_card e₂ he₂;omega)
          rcases he2_ne with ⟨y,hy⟩
          have hy_in : y∈repl₁ f:=by
            rw [heq];dsimp only [eNew,eStar];split_ifs
            · exact mem_insert_of_mem (mem_union_right _ hy)
            · exact mem_union_right _ hy
          have hyP2 : y∈P₂:=mem_erase.mpr ⟨(mem_erase.mp hy).1,G₂.edge_sub e₂ he₂ (mem_of_mem_erase hy)⟩;dsimp only [repl₁] at hy_in;split_ifs at hy_in with hv
          · rcases mem_insert.mp hy_in with rfl | hy'
            · exact hz2 hyP2
            · exact disjoint_left.mp hP12
                (mem_erase.mpr ⟨(mem_erase.mp hy').1,G₁.edge_sub f (mem_of_mem_erase hf) (mem_of_mem_erase hy')⟩) hyP2
          · exact disjoint_left.mp hP12
              (mem_erase.mpr ⟨fun h=>hv (h▸hy_in),G₁.edge_sub f (mem_of_mem_erase hf) hy_in⟩) hyP2
        rcases hc (repl₁ f) hfG with ⟨a,ha,b,hb,hab⟩;dsimp only [repl₁] at ha hb;split_ifs at ha hb with hv
        · have lift : ∀ u∈insert z (f.erase v₁),∃ u'∈f,c₁ u'=c u:=by
            intro u hu;rcases mem_insert.mp hu with rfl | hu'
            · exact ⟨v₁,hv,by simp [c₁]⟩
            · exact ⟨u,mem_of_mem_erase hu',by simp [c₁,(mem_erase.mp hu').1]⟩
          rcases lift a ha with ⟨a',ha',haeq⟩;rcases lift b hb with ⟨b',hb',hbeq⟩;exact ⟨a',ha',b',hb',by rw [haeq,hbeq];exact hab⟩
        · exact ⟨a,ha,b,hb,by
            have ha1 : a≠v₁:=fun h=>hv (h▸ha);have hb1 : b≠v₁:=fun h=>hv (h▸hb);simpa [c₁,ha1,hb1] using hab⟩
      have hmono : ¬ (∃ a∈e₁,∃ b∈e₁,c₁ a≠c₁ b):=by
        intro hprop;apply h1.1.1;refine ⟨c₁,fun f hf => ?_⟩;by_cases hfe : f=e₁
        · exact hfe▸hprop
        · exact hc₁ f (mem_erase.mpr ⟨hfe,hf⟩)
      intro a ha;by_contra hne;apply hmono;refine ⟨a,mem_of_mem_erase ha,v₁,hv₁,?_⟩;simpa [c₁,(mem_erase.mp ha).1] using hne
    have hside2 : ∀ a∈e₂.erase v₂,c a=c z:=by
      let c₂ : ℕ → Fin 2:=fun w=>if w=v₂ then c z else c w
      have hc₂ : IsProperColoring (delEdge G₂ e₂) 2 c₂:=by
        intro f hf
        have hfG : repl₂ f∈(delEdge G eNew).edges:=by
          apply mem_erase.mpr
          refine ⟨?_,hGE▸mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ hf))⟩
          intro heq;have he1_ne : (e₁.erase v₁).Nonempty:=card_pos.mp (by rw [card_erase_of_mem hv₁];have:=G₁.edge_card e₁ he₁;omega)
          rcases he1_ne with ⟨y,hy⟩
          have hy_in : y∈repl₂ f:=by
            rw [heq];dsimp only [eNew,eStar];split_ifs
            · exact mem_insert_of_mem (mem_union_left _ hy)
            · exact mem_union_left _ hy
          have hyP1 : y∈P₁:=mem_erase.mpr ⟨(mem_erase.mp hy).1,G₁.edge_sub e₁ he₁ (mem_of_mem_erase hy)⟩;dsimp only [repl₂] at hy_in;split_ifs at hy_in with hv
          · rcases mem_insert.mp hy_in with rfl | hy'
            · exact hz1 hyP1
            · exact disjoint_left.mp hP12 hyP1
                (mem_erase.mpr ⟨(mem_erase.mp hy').1,G₂.edge_sub f (mem_of_mem_erase hf) (mem_of_mem_erase hy')⟩)
          · exact disjoint_left.mp hP12 hyP1
              (mem_erase.mpr ⟨fun h=>hv (h▸hy_in),G₂.edge_sub f (mem_of_mem_erase hf) hy_in⟩)
        rcases hc (repl₂ f) hfG with ⟨a,ha,b,hb,hab⟩;dsimp only [repl₂] at ha hb;split_ifs at ha hb with hv
        · have lift : ∀ u∈insert z (f.erase v₂),∃ u'∈f,c₂ u'=c u:=by
            intro u hu;rcases mem_insert.mp hu with rfl | hu'
            · exact ⟨v₂,hv,by simp [c₂]⟩
            · exact ⟨u,mem_of_mem_erase hu',by simp [c₂,(mem_erase.mp hu').1]⟩
          rcases lift a ha with ⟨a',ha',haeq⟩;rcases lift b hb with ⟨b',hb',hbeq⟩;exact ⟨a',ha',b',hb',by rw [haeq,hbeq];exact hab⟩
        · exact ⟨a,ha,b,hb,by
            have ha2 : a≠v₂:=fun h=>hv (h▸ha);have hb2 : b≠v₂:=fun h=>hv (h▸hb);simpa [c₂,ha2,hb2] using hab⟩
      have hmono : ¬ (∃ a∈e₂,∃ b∈e₂,c₂ a≠c₂ b):=by
        intro hprop;apply h2.1.1;refine ⟨c₂,fun f hf => ?_⟩;by_cases hfe : f=e₂
        · exact hfe▸hprop
        · exact hc₂ f (mem_erase.mpr ⟨hfe,hf⟩)
      intro a ha;by_contra hne;apply hmono;refine ⟨a,mem_of_mem_erase ha,v₂,hv₂,?_⟩;simpa [c₂,(mem_erase.mp ha).1] using hne
    dsimp only [eNew,eStar] at hx;split_ifs at hx
    · rcases mem_insert.mp hx with rfl | hx'
      · rfl
      · rcases mem_union.mp hx' with hx1 | hx2
        · exact hside1 x hx1
        · exact hside2 x hx2
    · rcases mem_union.mp hx with hx1 | hx2
      · exact hside1 x hx1
      · exact hside2 x hx2
lemma inH2_hyperwheel_or_mixedSeparator {G : Hypergraph} (h : InH2 G) :
    IsHyperwheel G∨HasMixedSeparator G:=by
  induction h with
  | wheel G hw=>exact Or.inl hw
  | iso _ hiso ih =>
    rcases ih with hw | hms
    · exact Or.inl (iso_preserves_hyperwheel hiso hw)
    · exact Or.inr (iso_preserves_mixedSeparator hiso hms)
  | hajos h1 h2 hj _ _ =>
    exact Or.inr (hajosJoin_mixed_separator hj (inH2_sub_inC2 _ h1) (inH2_sub_inC2 _ h2))
private def qEdgesL : List (List ℕ):=[[0,2],[0,3],[0,4],[0,5],[1,6],[1,7],[2,3,1],[4,5,6,7]]
private def qStepL (z fi : ℕ) (S : List ℕ) : List ℕ := S ++ [0,1,2,3,4,5,6,7].filter (fun b =>
    b != z && !S.contains b &&
    (List.range 8).any (fun gi =>
      gi != fi &&
      let g:=qEdgesL.getD gi []
      g.contains b && S.any (fun a=>g.contains a)))
private def qReachL (z fi a : ℕ) : List ℕ := qStepL z fi (qStepL z fi (qStepL z fi (qStepL z fi (qStepL z fi (qStepL z fi [a])))))
private def qConnCheck : Bool:=[0,1,2,3,4,5,6,7].all (fun z =>
    (List.range 8).all (fun fi =>
      (z == 0 && (fi == 6 || fi == 7)) || (z == 1 && fi == 7) ||
      [0,1,2,3,4,5,6,7].any (fun a =>
        a != z && [0,1,2,3,4,5,6,7].all (fun b=>b == z || (qReachL z fi a).contains b))))
lemma not_inH2_obstructionQ : ¬ InH2 obstructionQ:=by
  intro hH2;rcases inH2_hyperwheel_or_mixedSeparator hH2 with hw | hms
  · rcases hw with ⟨u,-,R,huR,-,-,hQE⟩
    have hbig : ∀ e∈obstructionQ.edges,3<=e.card->e=R:=by
      intro e he h3;rw [hQE] at he;rcases mem_insert.mp he with rfl | himg
      · rfl
      · rcases mem_image.mp himg with ⟨r,-,rfl⟩
        have hle : ({u,r} : Finset ℕ).card<=2:=card_le_two;omega
    have h1 : ({2,3,1} : Finset ℕ)=R:=hbig {2,3,1} (by decide) (by decide)
    have h2 : ({4,5,6,7} : Finset ℕ)=R:=hbig {4,5,6,7} (by decide) (by decide)
    have h12 : ({2,3,1} : Finset ℕ)={4,5,6,7}:=h1.trans h2.symm;exact absurd h12 (by decide)
  · rcases hms with ⟨z,hz,f,hf,P₁,P₂,hP1ne,hP2ne,hP12,hPcov,hnoCross,hcol⟩
    have hsame : ∀ a b : ℕ,a∈obstructionQ.verts.erase z->b∈obstructionQ.verts.erase z->(∃ g∈obstructionQ.edges.erase f,a∈g∧b∈g)->(a∈P₁↔b∈P₁):=by
      intro a b haV hbV ⟨g,hg,hag,hbg⟩;have hnc:=hnoCross g hg;constructor <;> intro h
      · by_contra hb1
        have hb2 : b∈P₂:=(mem_union.mp (hPcov.symm▸hbV)).resolve_left hb1;exact hnc ⟨⟨a,mem_inter.mpr ⟨hag,h⟩⟩,⟨b,mem_inter.mpr ⟨hbg,hb2⟩⟩⟩
      · by_contra ha1
        have ha2 : a∈P₂:=(mem_union.mp (hPcov.symm▸haV)).resolve_left ha1;exact hnc ⟨⟨b,mem_inter.mpr ⟨hbg,h⟩⟩,⟨a,mem_inter.mpr ⟨hag,ha2⟩⟩⟩
    have hfi : ∃ fi∈List.range 8,(qEdgesL.getD fi []).toFinset=f:=by
      simp only [mem_insert,mem_singleton] at hf;rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨0,by decide,by decide⟩
      · exact ⟨1,by decide,by decide⟩
      · exact ⟨2,by decide,by decide⟩
      · exact ⟨3,by decide,by decide⟩
      · exact ⟨4,by decide,by decide⟩
      · exact ⟨5,by decide,by decide⟩
      · exact ⟨6,by decide,by decide⟩
      · exact ⟨7,by decide,by decide⟩
    rcases hfi with ⟨fi,hfi_mem,hfi_eq⟩;have hgi_mem : ∀ gi∈List.range 8,(qEdgesL.getD gi []).toFinset∈obstructionQ.edges:=by decide
    have hgi_inj : ∀ g1∈List.range 8,∀ g2∈List.range 8,(qEdgesL.getD g1 []).toFinset=(qEdgesL.getD g2 []).toFinset->g1=g2:=by decide
    have hstep : ∀ a₀ S,(∀ x∈S,x∈obstructionQ.verts.erase z∧(a₀∈P₁↔x∈P₁))->∀ b∈qStepL z fi S,b∈obstructionQ.verts.erase z∧(a₀∈P₁↔b∈P₁):=by
      intro a₀ S hS b hb;unfold qStepL at hb;rcases List.mem_append.mp hb with hbS | hbF
      · exact hS b hbS
      · rcases List.mem_filter.mp hbF with ⟨hb8,hcond⟩
        simp only [Bool.and_eq_true,bne_iff_ne,ne_eq,Bool.not_eq_true',List.any_eq_true,List.contains_iff_mem] at hcond;rcases hcond with ⟨⟨hbz,-⟩,gi,hgi,hgif,hbg,a,haS,hag⟩
        have hbV : b∈obstructionQ.verts.erase z:=mem_erase.mpr ⟨hbz,by
          have : ∀ x∈([0,1,2,3,4,5,6,7] : List ℕ),x∈obstructionQ.verts:=by decide
          exact this b hb8⟩
        have hgE : (qEdgesL.getD gi []).toFinset∈obstructionQ.edges.erase f:=by
          refine mem_erase.mpr ⟨fun heq=>hgif (hgi_inj gi hgi fi hfi_mem (heq.trans hfi_eq.symm)),hgi_mem gi hgi⟩
        exact ⟨hbV,(hS a haS).2.trans (hsame a b (hS a haS).1 hbV
          ⟨_,hgE,List.mem_toFinset.mpr hag,List.mem_toFinset.mpr hbg⟩)⟩
    have hchk : qConnCheck=true:=by decide
    have hzL : z∈([0,1,2,3,4,5,6,7] : List ℕ):=by
      have : ∀ x∈obstructionQ.verts,x∈([0,1,2,3,4,5,6,7] : List ℕ):=by decide
      exact this z hz
    have hcases : (z=0∧f={4,5,6,7})∨(z=0∧f={2,3,1})∨(z=1∧f={4,5,6,7}):=by
      unfold qConnCheck at hchk
      rw [List.all_eq_true] at hchk;have hz1:=hchk z hzL;rw [List.all_eq_true] at hz1;have hres:=hz1 fi hfi_mem;simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,List.any_eq_true,bne_iff_ne,ne_eq,List.all_eq_true,List.contains_iff_mem] at hres;rcases hres with ((⟨rfl,rfl | rfl⟩ | ⟨rfl,rfl⟩) | ⟨a₀,ha₀L,ha₀z,hall⟩)
      · exact Or.inr (Or.inl ⟨rfl,by rw [← hfi_eq];decide⟩)
      · exact Or.inl ⟨rfl,by rw [← hfi_eq];decide⟩
      · exact Or.inr (Or.inr ⟨rfl,by rw [← hfi_eq];decide⟩)
      · exfalso
        have ha₀V : a₀∈obstructionQ.verts.erase z:=mem_erase.mpr ⟨ha₀z,by
          have : ∀ x∈([0,1,2,3,4,5,6,7] : List ℕ),x∈obstructionQ.verts:=by decide
          exact this a₀ ha₀L⟩
        have h0 : ∀ x∈([a₀] : List ℕ),x∈obstructionQ.verts.erase z∧(a₀∈P₁↔x∈P₁):=fun x hx=>by
          rw [List.mem_singleton.mp hx];exact ⟨ha₀V,Iff.rfl⟩
        have h6:=hstep a₀ _ (hstep a₀ _ (hstep a₀ _ (hstep a₀ _ (hstep a₀ _ (hstep a₀ _ h0)))))
        have hall' : ∀ b∈obstructionQ.verts.erase z,a₀∈P₁↔b∈P₁:=fun b hb=>by
          have hbL : b∈([0,1,2,3,4,5,6,7] : List ℕ):=by
            have : ∀ x∈obstructionQ.verts,x∈([0,1,2,3,4,5,6,7] : List ℕ):=by decide
            exact this b (mem_of_mem_erase hb)
          have hbz : b≠z:=(mem_erase.mp hb).1;exact (h6 b ((hall b hbL).resolve_left hbz)).2
        rcases hP1ne with ⟨p₁,hp₁⟩;rcases hP2ne with ⟨p₂,hp₂⟩;have hp1V : p₁∈obstructionQ.verts.erase z:=hPcov▸mem_union_left P₂ hp₁;have hp2V : p₂∈obstructionQ.verts.erase z:=hPcov▸mem_union_right P₁ hp₂;exact disjoint_left.mp hP12 ((hall' p₂ hp2V).mp ((hall' p₁ hp1V).mpr hp₁)) hp₂
    rcases hcases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · let cA : ℕ → Fin 2:=fun x=>if x=0∨x=1 then 0 else 1
      have hcA : IsProperColoring (delEdge obstructionQ {4,5,6,7}) 2 cA:=by decide
      have heq:=hcol cA hcA 4 (by decide)
      exact absurd heq (by decide)
    · let cB : ℕ → Fin 2:=fun x=>if x=0∨x=6∨x=7 then 0 else 1
      have hcB : IsProperColoring (delEdge obstructionQ {2,3,1}) 2 cB:=by decide
      have heq:=hcol cB hcB 2 (by decide)
      exact absurd heq (by decide)
    · let cA : ℕ → Fin 2:=fun x=>if x=0∨x=1 then 0 else 1
      have hcA : IsProperColoring (delEdge obstructionQ {4,5,6,7}) 2 cA:=by decide
      have heq:=hcol cA hcA 4 (by decide)
      exact absurd heq (by decide)
lemma admissible_inter_card_le_one {G₁ : Hypergraph} {e S₀ S₁ : Finset ℕ}
    (he : e∈G₁.edges) (hS0 : S₀⊆e) (_hS1 : S₁⊆e)
    (hadm : IsAdmissibleSplit G₁ S₀ S₁) :
    (S₀∩S₁).card<=1:=by
  by_contra hgt
  push Not at hgt
  rcases one_lt_card.mp hgt with ⟨x,hx,y,hy,hxy⟩;have hxV : x∈G₁.verts:=G₁.edge_sub e he (hS0 (mem_inter.mp hx).1);have hyV : y∈G₁.verts:=G₁.edge_sub e he (hS0 (mem_inter.mp hy).1);rcases hadm x hxV y hyV hxy with ⟨U,hU,hxU,hyU,-,hnot⟩;apply hnot;exact ⟨⟨⟨x,mem_inter.mpr ⟨(mem_inter.mp hx).1,hxU⟩⟩,⟨y,mem_inter.mpr ⟨(mem_inter.mp hy).1,mem_sdiff.mpr ⟨hyV,hyU⟩⟩⟩⟩,⟨⟨x,mem_inter.mpr ⟨(mem_inter.mp hx).2,hxU⟩⟩,⟨y,mem_inter.mpr ⟨(mem_inter.mp hy).2,mem_sdiff.mpr ⟨hyV,hyU⟩⟩⟩⟩⟩
lemma toftSplit_vertexDeg {G₁ G₂ G : Hypergraph} {e : Finset ℕ} {v : ℕ} {A S : Fin 2->Finset ℕ}
    (hsplit : IsToftSplitK 2 G₁ G₂ G e v A S) :
    (∀ x∈G₁.verts,vertexDeg G x=vertexDeg G₁ x+(if x∈S 0∩S 1 then 1 else 0)) ∧
    (∀ y∈G₂.verts.erase v,vertexDeg G y=vertexDeg G₂ y):=by
  rcases hsplit with ⟨-,hdisj,he,hv,hAinj,hAprop,hG2v,hSprop,hScov,hGV,hGE⟩
  have hAsub : ∀ i : Fin 2,A i⊆G₂.verts.erase v:=by
    intro i y hy
    have hmem : insert v (A i)∈G₂.edges:=by
      have h1 : insert v (A i)∈G₂.edges.filter (fun f=>v∈f):=hG2v▸mem_image_of_mem _ (mem_univ i);exact (mem_filter.mp h1).1
    exact mem_erase.mpr ⟨fun h=>(hAprop i).1 (h▸hy),G₂.edge_sub _ hmem (mem_insert_of_mem hy)⟩
  have hSsub : ∀ i : Fin 2,S i⊆G₁.verts:=fun i=>(hSprop i).2.trans (G₁.edge_sub e he)
  have hSA_ne : S 0∪A 0≠S 1∪A 1:=by
    intro heq
    have hAeq : A 0=A 1:=by
      ext y;constructor
      · intro hy
        have hy' : y∈S 1∪A 1:=heq▸mem_union_right _ hy
        exact (mem_union.mp hy').resolve_left (fun h =>
          disjoint_left.mp hdisj (hSsub 1 h) (mem_of_mem_erase (hAsub 0 hy)))
      · intro hy
        have hy' : y∈S 0∪A 0:=heq.symm▸mem_union_right _ hy
        exact (mem_union.mp hy').resolve_left (fun h =>
          disjoint_left.mp hdisj (hSsub 0 h) (mem_of_mem_erase (hAsub 1 hy)))
    exact absurd (hAinj hAeq) (by decide)
  have hSA_notG1 : ∀ i : Fin 2,S i∪A i∉G₁.edges:=by
    intro i hmem;rcases (hAprop i).2 with ⟨y,hy⟩
    exact disjoint_left.mp hdisj (G₁.edge_sub _ hmem (mem_union_right _ hy))
      (mem_of_mem_erase (hAsub i hy))
  have hSA_notG2 : ∀ i : Fin 2,S i∪A i∉G₂.edges:=by
    intro i hmem;rcases (hSprop i).1 with ⟨x,hx⟩;exact disjoint_left.mp hdisj (hSsub i hx) (G₂.edge_sub _ hmem (mem_union_left _ hx))
  have himg_eq : (Finset.univ.image (fun i : Fin 2=>S i∪A i))={S 0∪A 0,S 1∪A 1}:=by
    ext f;simp only [mem_image,mem_univ,true_and,mem_insert,mem_singleton]
    constructor
    · rintro ⟨i,rfl⟩;fin_cases i <;> simp
    · rintro (rfl | rfl);exact ⟨0,rfl⟩;exact ⟨1,rfl⟩
  constructor
  · intro x hx
    have hx_notG2 : ∀ f∈G₂.edges,x∉f:=fun f hf hxf =>
      disjoint_left.mp hdisj hx (G₂.edge_sub f hf hxf)
    have hx_notA : ∀ i : Fin 2,x∉A i:=fun i hxA =>
      disjoint_left.mp hdisj hx (mem_of_mem_erase (hAsub i hxA))
    have hfilt : G.edges.filter (fun f=>x∈f) =
        (G₁.edges.erase e).filter (fun f=>x∈f) ∪
        ({S 0∪A 0,S 1∪A 1} : Finset (Finset ℕ)).filter (fun f=>x∈f):=by
      rw [hGE,himg_eq];ext f;simp only [mem_filter,mem_union,mem_insert,mem_singleton];constructor
      · rintro ⟨(h1 | h2) | h3,hxf⟩
        · exact Or.inl ⟨h1,hxf⟩
        · exact (hx_notG2 f h2.1 hxf).elim
        · exact Or.inr ⟨h3,hxf⟩
      · rintro (⟨h1,hxf⟩ | ⟨h3,hxf⟩)
        · exact ⟨Or.inl (Or.inl h1),hxf⟩
        · exact ⟨Or.inr h3,hxf⟩
    have hdisjF : Disjoint ((G₁.edges.erase e).filter (fun f=>x∈f))
        (({S 0∪A 0,S 1∪A 1} : Finset (Finset ℕ)).filter (fun f=>x∈f)):=by
      rw [disjoint_left];intro f hf1 hf2;have hfG1 : f∈G₁.edges:=mem_of_mem_erase (mem_filter.mp hf1).1;rcases mem_insert.mp (mem_filter.mp hf2).1 with rfl | h'
      · exact hSA_notG1 0 hfG1
      · rw [mem_singleton] at h';exact hSA_notG1 1 (h'▸hfG1)
    have hcard_pair : (({S 0∪A 0,S 1∪A 1} : Finset (Finset ℕ)).filter (fun f=>x∈f)).card =
        (if x∈S 0 then 1 else 0)+(if x∈S 1 then 1 else 0):=by
      have h0 : (x∈S 0∪A 0)↔x∈S 0:=by simp [hx_notA 0]
      have h1 : (x∈S 1∪A 1)↔x∈S 1:=by simp [hx_notA 1]
      rw [filter_insert,filter_singleton];by_cases hx0 : x∈S 0 <;> by_cases hx1 : x∈S 1 <;> simp [h0,h1,hx0,hx1,hSA_ne]
    unfold vertexDeg
    rw [hfilt,card_union_of_disjoint hdisjF,hcard_pair];by_cases hxe : x∈e
    · have hcov_x : x∈S 0∨x∈S 1:=by
        rw [← hScov] at hxe;rcases mem_biUnion.mp hxe with ⟨i,-,hxi⟩;fin_cases i
        · exact Or.inl hxi
        · exact Or.inr hxi
      have her : ((G₁.edges.erase e).filter (fun f=>x∈f)).card+1 =
          (G₁.edges.filter (fun f=>x∈f)).card:=by
        have h1 : (G₁.edges.erase e).filter (fun f=>x∈f) =
            (G₁.edges.filter (fun f=>x∈f)).erase e:=by
          ext f;simp only [mem_filter,mem_erase];tauto
        rw [h1,card_erase_add_one (mem_filter.mpr ⟨he,hxe⟩)]
      by_cases hx0 : x∈S 0 <;> by_cases hx1 : x∈S 1
      · simp only [mem_inter,hx0,hx1,and_self,↓reduceIte];omega
      · simp only [mem_inter,hx0,hx1,and_false,↓reduceIte];omega
      · simp only [mem_inter,hx0,hx1,false_and,↓reduceIte];omega
      · exact (hcov_x.elim hx0 hx1).elim
    · have hx0 : x∉S 0:=fun h=>hxe ((hSprop 0).2 h)
      have hx1 : x∉S 1:=fun h=>hxe ((hSprop 1).2 h)
      have her : (G₁.edges.erase e).filter (fun f=>x∈f)=G₁.edges.filter (fun f=>x∈f):=by
        ext f;simp only [mem_filter,mem_erase]
        constructor
        · rintro ⟨⟨-,hf⟩,hxf⟩;exact ⟨hf,hxf⟩
        · rintro ⟨hf,hxf⟩;exact ⟨⟨fun h=>hxe (h▸hxf),hf⟩,hxf⟩
      rw [her];simp [mem_inter,hx0,hx1]
  · intro y hy
    have hyv : y≠v:=(mem_erase.mp hy).1;have hyV : y∈G₂.verts:=mem_of_mem_erase hy
    have hy_notG1 : ∀ f∈G₁.edges,y∉f:=fun f hf hyf =>
      disjoint_left.mp hdisj (G₁.edge_sub f hf hyf) hyV
    have hy_notS : ∀ i : Fin 2,y∉S i:=fun i hyS =>
      disjoint_left.mp hdisj (hSsub i hyS) hyV
    have hfiltG : G.edges.filter (fun f=>y∈f) =
        (G₂.edges.filter (fun f=>v∉f)).filter (fun f=>y∈f) ∪
        ({S 0∪A 0,S 1∪A 1} : Finset (Finset ℕ)).filter (fun f=>y∈f):=by
      rw [hGE,himg_eq];ext f;simp only [mem_filter,mem_union,mem_insert,mem_singleton];constructor
      · rintro ⟨(h1 | h2) | h3,hyf⟩
        · exact (hy_notG1 f (mem_of_mem_erase h1) hyf).elim
        · exact Or.inl ⟨h2,hyf⟩
        · exact Or.inr ⟨h3,hyf⟩
      · rintro (⟨h2,hyf⟩ | ⟨h3,hyf⟩)
        · exact ⟨Or.inl (Or.inr h2),hyf⟩
        · exact ⟨Or.inr h3,hyf⟩
    have hdisjG : Disjoint ((G₂.edges.filter (fun f=>v∉f)).filter (fun f=>y∈f))
        (({S 0∪A 0,S 1∪A 1} : Finset (Finset ℕ)).filter (fun f=>y∈f)):=by
      rw [disjoint_left];intro f hf1 hf2;have hfG2 : f∈G₂.edges:=(mem_filter.mp (mem_filter.mp hf1).1).1;rcases mem_insert.mp (mem_filter.mp hf2).1 with rfl | h'
      · exact hSA_notG2 0 hfG2
      · rw [mem_singleton] at h';exact hSA_notG2 1 (h'▸hfG2)
    have hG2_split : G₂.edges.filter (fun f=>y∈f) =
        (G₂.edges.filter (fun f=>v∉f)).filter (fun f=>y∈f) ∪
        (G₂.edges.filter (fun f=>v∈f)).filter (fun f=>y∈f):=by
      ext f;simp only [mem_filter,mem_union];tauto
    have hdisjG2 : Disjoint ((G₂.edges.filter (fun f=>v∉f)).filter (fun f=>y∈f))
        ((G₂.edges.filter (fun f=>v∈f)).filter (fun f=>y∈f)):=by
      rw [disjoint_left];intro f h1 h2
      exact (mem_filter.mp (mem_filter.mp h1).1).2
        (mem_filter.mp (mem_filter.mp h2).1).2
    have hG2_pair : G₂.edges.filter (fun f=>v∈f)={insert v (A 0),insert v (A 1)}:=by
      rw [hG2v];ext f;simp only [mem_image,mem_univ,true_and,mem_insert,mem_singleton];constructor
      · rintro ⟨i,rfl⟩;fin_cases i <;> simp
      · rintro (rfl | rfl);exact ⟨0,rfl⟩;exact ⟨1,rfl⟩
    have hins_ne : insert v (A 0)≠insert v (A 1):=by
      intro heq
      have hAeq : A 0=A 1:=by
        rw [← erase_insert (hAprop 0).1,heq,erase_insert (hAprop 1).1]
      exact absurd (hAinj hAeq) (by decide)
    have hcard_eq : (({S 0∪A 0,S 1∪A 1} : Finset (Finset ℕ)).filter (fun f=>y∈f)).card =
        (({insert v (A 0),insert v (A 1)} : Finset (Finset ℕ)).filter (fun f=>y∈f)).card:=by
      have h0 : (y∈S 0∪A 0)↔y∈A 0:=by simp [hy_notS 0]
      have h1 : (y∈S 1∪A 1)↔y∈A 1:=by simp [hy_notS 1]
      have h0' : (y∈insert v (A 0))↔y∈A 0:=by simp [hyv]
      have h1' : (y∈insert v (A 1))↔y∈A 1:=by simp [hyv]
      rw [filter_insert,filter_singleton,filter_insert,filter_singleton];by_cases hy0 : y∈A 0 <;> by_cases hy1 : y∈A 1 <;> simp [h0,h1,h0',h1',hy0,hy1,hSA_ne,hins_ne]
    unfold vertexDeg
    rw [hfiltG,card_union_of_disjoint hdisjG,hG2_split,card_union_of_disjoint hdisjG2,hG2_pair,hcard_eq]
def stdC3 : Hypergraph where
  verts:={0,1,2}
  edges:={{0,1},{1,2},{0,2}}
  edge_sub:=by decide
  edge_card:=by decide
def stdW4 : Hypergraph where
  verts:={0,1,2,3}
  edges:={{0,1},{0,2},{0,3},{1,2,3}}
  edge_sub:=by decide
  edge_card:=by decide
def stdC5 : Hypergraph where
  verts:={0,1,2,3,4}
  edges:={{0,1},{1,2},{2,3},{3,4},{0,4}}
  edge_sub:=by decide
  edge_card:=by decide
def stdW5 : Hypergraph where
  verts:={0,1,2,3,4}
  edges:={{0,1},{0,2},{0,3},{0,4},{1,2,3,4}}
  edge_sub:=by decide
  edge_card:=by decide
def stdH3 : Hypergraph where
  verts:={0,1,2,3,4}
  edges:={{0,1},{0,2},{1,3},{2,4},{0,3,4}}
  edge_sub:=by decide
  edge_card:=by decide
def typeA : Hypergraph where
  verts:={0,1,2,3,4,5}
  edges:={{0,1},{0,2},{0,3},{0,4},{0,5},{1,2,3,4,5}}
  edge_sub:=by decide
  edge_card:=by decide
def typeB : Hypergraph where
  verts:={0,1,2,3,4,5}
  edges:={{0,1},{0,2},{1,3},{1,4},{1,2,5},{3,4,5}}
  edge_sub:=by decide
  edge_card:=by decide
def typeC : Hypergraph where
  verts:={0,1,2,3,4,5}
  edges:={{0,1},{0,2},{1,3},{2,4},{2,5},{3,4,5}}
  edge_sub:=by decide
  edge_card:=by decide
def typeD : Hypergraph where
  verts:={0,1,2,3,4,5}
  edges:={{0,2},{0,3},{1,2},{1,4},{1,5},{2,3,4,5}}
  edge_sub:=by decide
  edge_card:=by decide
def typeE : Hypergraph where
  verts:={0,1,2,3,4,5}
  edges:={{0,2},{0,5},{1,3},{1,4},{1,2,5},{3,4,5}}
  edge_sub:=by decide
  edge_card:=by decide
lemma iso_preserves_vertexDeg {G H : Hypergraph} {φ : ℕ → ℕ}
    (hφ_inj : Set.InjOn φ (G.verts : Set ℕ))
    (hφE : G.edges.image (fun e=>e.image φ)=H.edges)
    {x : ℕ} (hx : x∈G.verts) :
    vertexDeg H (φ x)=vertexDeg G x:=by
  unfold vertexDeg
  rw [← hφE]
  have h1 : (G.edges.image (fun e=>e.image φ)).filter (fun f => φ x∈f) =
      (G.edges.filter (fun e=>x∈e)).image (fun e=>e.image φ):=by
    ext f;simp only [mem_filter,mem_image]
    constructor
    · rintro ⟨⟨e,he,rfl⟩,hfx⟩
      rcases mem_image.mp hfx with ⟨y,hye,hyx⟩;have hy_eq : y=x:=hφ_inj (G.edge_sub e he hye) hx hyx;exact ⟨e,⟨he,hy_eq▸hye⟩,rfl⟩
    · rintro ⟨e,⟨he,hxe⟩,rfl⟩
      exact ⟨⟨e,he,rfl⟩,mem_image_of_mem φ hxe⟩
  rw [h1,card_image_of_injOn];intro e₁ he₁ e₂ he₂ heq;have he1 : e₁∈G.edges:=(mem_filter.mp he₁).1;have he2 : e₂∈G.edges:=(mem_filter.mp he₂).1;ext a;constructor
  · intro ha
    dsimp only at heq;have : φ a∈e₂.image φ := heq▸mem_image_of_mem φ ha;rcases mem_image.mp this with ⟨b,hb,hba⟩;exact hφ_inj (G.edge_sub e₂ he2 hb) (G.edge_sub e₁ he1 ha) hba▸hb
  · intro ha
    dsimp only at heq;have : φ a∈e₁.image φ := heq.symm▸mem_image_of_mem φ ha;rcases mem_image.mp this with ⟨b,hb,hba⟩;exact hφ_inj (G.edge_sub e₁ he1 hb) (G.edge_sub e₂ he2 ha) hba▸hb
lemma iso_preserves_admissibleSplit {G H : Hypergraph} {φ : ℕ → ℕ}
    (hφ_inj : Set.InjOn φ (G.verts : Set ℕ))
    (hφV : G.verts.image φ = H.verts)
    (hφE : G.edges.image (fun e=>e.image φ)=H.edges)
    {S₀ S₁ : Finset ℕ} (hS0 : S₀⊆G.verts) (hS1 : S₁⊆G.verts)
    (hadm : IsAdmissibleSplit G S₀ S₁) :
    IsAdmissibleSplit H (S₀.image φ) (S₁.image φ):=by
  intro x' hx' y' hy' hxy';rw [← hφV] at hx' hy';rcases mem_image.mp hx' with ⟨x,hx,rfl⟩;rcases mem_image.mp hy' with ⟨y,hy,rfl⟩;have hxy : x≠y:=fun h=>hxy' (h▸rfl);rcases hadm x hx y hy hxy with ⟨U,hU,hxU,hyU,hcut,hnot⟩;refine ⟨U.image φ,?_,mem_image_of_mem φ hxU,?_,?_,?_⟩
  · rw [← hφV];exact image_subset_image hU
  · intro hmem
    rcases mem_image.mp hmem with ⟨u,hu,huy⟩;exact hyU (hφ_inj (hU hu) hy huy▸hu)
  · have hcut_eq : edgeCut H (U.image φ)=(edgeCut G U).image (fun e=>e.image φ):=by
      have hdiff : H.verts \ U.image φ = (G.verts \ U).image φ := by
        rw [← hφV];ext z;simp only [mem_sdiff,mem_image];constructor
        · rintro ⟨⟨w,hw,rfl⟩,hnotU⟩
          exact ⟨w,⟨hw,fun hwU=>hnotU ⟨w,hwU,rfl⟩⟩,rfl⟩
        · rintro ⟨w,⟨hw,hwU⟩,rfl⟩
          refine ⟨⟨w,hw,rfl⟩,fun ⟨u,hu,huw⟩=>hwU (hφ_inj (hU hu) hw huw▸hu)⟩
      ext f
      simp only [edgeCut,mem_filter,mem_image];constructor
      · rintro ⟨hfH,⟨z₁,hz₁⟩,⟨z₂,hz₂⟩⟩
        rw [← hφE] at hfH;rcases mem_image.mp hfH with ⟨e,he,rfl⟩;refine ⟨e,⟨he,?_,?_⟩,rfl⟩
        · rcases mem_inter.mp hz₁ with ⟨hze,hzU⟩
          rcases mem_image.mp hze with ⟨a,ha,rfl⟩;rcases mem_image.mp hzU with ⟨u,hu,hua⟩;exact ⟨a,mem_inter.mpr ⟨ha,hφ_inj (hU hu) (G.edge_sub e he ha) hua▸hu⟩⟩
        · rcases mem_inter.mp hz₂ with ⟨hze,hzD⟩
          rw [hdiff] at hzD;rcases mem_image.mp hze with ⟨a,ha,rfl⟩;rcases mem_image.mp hzD with ⟨u,hu,hua⟩;exact ⟨a,mem_inter.mpr ⟨ha,hφ_inj (mem_sdiff.mp hu).1 (G.edge_sub e he ha) hua▸hu⟩⟩
      · rintro ⟨e,⟨he,⟨a,ha⟩,⟨b,hb⟩⟩,rfl⟩
        refine ⟨hφE▸mem_image_of_mem _ he,?_,?_⟩
        · exact ⟨φ a,mem_inter.mpr ⟨mem_image_of_mem φ (mem_inter.mp ha).1,mem_image_of_mem φ (mem_inter.mp ha).2⟩⟩
        · rw [hdiff]
          exact ⟨φ b,mem_inter.mpr ⟨mem_image_of_mem φ (mem_inter.mp hb).1,mem_image_of_mem φ (mem_inter.mp hb).2⟩⟩
    rw [hcut_eq,card_image_of_injOn]
    · exact hcut
    · intro e₁ he₁ e₂ he₂ heq
      have he1 : e₁∈G.edges:=(mem_filter.mp he₁).1;have he2 : e₂∈G.edges:=(mem_filter.mp he₂).1;ext a;constructor
      · intro ha
        dsimp only at heq;have : φ a∈e₂.image φ := heq▸mem_image_of_mem φ ha;rcases mem_image.mp this with ⟨b,hb,hba⟩;exact hφ_inj (G.edge_sub e₂ he2 hb) (G.edge_sub e₁ he1 ha) hba▸hb
      · intro ha
        dsimp only at heq;have : φ a∈e₁.image φ := heq.symm▸mem_image_of_mem φ ha;rcases mem_image.mp this with ⟨b,hb,hba⟩;exact hφ_inj (G.edge_sub e₁ he1 hb) (G.edge_sub e₂ he2 ha) hba▸hb
  · intro hsp
    apply hnot
    have back : ∀ S : Finset ℕ,S⊆G.verts->Splits H.verts (U.image φ) (S.image φ)->Splits G.verts U S:=by
      intro S hS ⟨⟨z₁,hz₁⟩,⟨z₂,hz₂⟩⟩;rcases mem_inter.mp hz₁ with ⟨hzS,hzU⟩;rcases mem_image.mp hzS with ⟨a,ha,rfl⟩;rcases mem_image.mp hzU with ⟨u,hu,hua⟩;rcases mem_inter.mp hz₂ with ⟨hz2S,hz2D⟩;rcases mem_image.mp hz2S with ⟨b,hb,rfl⟩;have hbnotU : b∉U:=fun hbU=>(mem_sdiff.mp hz2D).2 (mem_image_of_mem φ hbU);exact ⟨⟨a,mem_inter.mpr ⟨ha,hφ_inj (hU hu) (hS ha) hua▸hu⟩⟩,⟨b,mem_inter.mpr ⟨hb,mem_sdiff.mpr ⟨hS hb,hbnotU⟩⟩⟩⟩
    exact ⟨back S₀ hS0 hsp.1,back S₁ hS1 hsp.2⟩
lemma admissible_to_fin (G₁ : Hypergraph) (S₀ S₁ : Finset ℕ) (hadm : IsAdmissibleSplit G₁ S₀ S₁) :
    ∀ x∈G₁.verts,∀ y∈G₁.verts,x≠y->∃ U∈G₁.verts.powerset,x∈U∧y∉U∧(edgeCut G₁ U).card=2∧¬ (Splits G₁.verts U S₀∧Splits G₁.verts U S₁):=by
  intro x hx y hy hxy;rcases hadm x hx y hy hxy with ⟨U,hU,h1,h2,h3,h4⟩;exact ⟨U,mem_powerset.mpr hU,h1,h2,h3,h4⟩
lemma stdW4_no_ge2_split {e S₀ S₁ : Finset ℕ}
    (he : e∈stdW4.edges) (hS0 : S₀⊆e) (hS1 : S₁⊆e) (hcov : S₀∪S₁=e)
    (hc0 : 2<=S₀.card) (hc1 : 2<=S₁.card) (hadm : IsAdmissibleSplit stdW4 S₀ S₁) : False:=by
  have hdec : ∀ e∈stdW4.edges,∀ S₀∈e.powerset,∀ S₁∈e.powerset,S₀∪S₁=e->2<=S₀.card->2<=S₁.card->¬ (∀ x∈stdW4.verts,∀ y∈stdW4.verts,x≠y->∃ U∈stdW4.verts.powerset,x∈U∧y∉U∧(edgeCut stdW4 U).card=2∧¬ (Splits stdW4.verts U S₀∧Splits stdW4.verts U S₁)):=by decide
  exact hdec e he S₀ (mem_powerset.mpr hS0) S₁ (mem_powerset.mpr hS1) hcov hc0 hc1
    (admissible_to_fin stdW4 S₀ S₁ hadm)
lemma stdW5_ge2_split_disj {e S₀ S₁ : Finset ℕ}
    (he : e∈stdW5.edges) (hS0 : S₀⊆e) (hS1 : S₁⊆e) (hcov : S₀∪S₁=e)
    (hc0 : 2<=S₀.card) (hc1 : 2<=S₁.card) (hadm : IsAdmissibleSplit stdW5 S₀ S₁) :
    e={1,2,3,4}∧Disjoint S₀ S₁∧S₀.card=2∧S₁.card=2:=by
  have hdec : ∀ e∈stdW5.edges,∀ S₀∈e.powerset,∀ S₁∈e.powerset,S₀∪S₁=e->2<=S₀.card->2<=S₁.card->(∀ x∈stdW5.verts,∀ y∈stdW5.verts,x≠y->∃ U∈stdW5.verts.powerset,x∈U∧y∉U∧(edgeCut stdW5 U).card=2∧¬ (Splits stdW5.verts U S₀∧Splits stdW5.verts U S₁))->e={1,2,3,4}∧Disjoint S₀ S₁∧S₀.card=2∧S₁.card=2:=by decide
  exact hdec e he S₀ (mem_powerset.mpr hS0) S₁ (mem_powerset.mpr hS1) hcov hc0 hc1
    (admissible_to_fin stdW5 S₀ S₁ hadm)
lemma stdH3_ge2_split_cases {e S₀ S₁ : Finset ℕ}
    (he : e∈stdH3.edges) (hS0 : S₀⊆e) (hS1 : S₁⊆e) (hcov : S₀∪S₁=e)
    (hc0 : 2<=S₀.card) (hc1 : 2<=S₁.card) (hadm : IsAdmissibleSplit stdH3 S₀ S₁) :
    e={0,3,4}∧((S₀={0,3}∧S₁={0,4})∨(S₀={0,4}∧S₁={0,3})):=by
  have hdec : ∀ e∈stdH3.edges,∀ S₀∈e.powerset,∀ S₁∈e.powerset,S₀∪S₁=e->2<=S₀.card->2<=S₁.card->(∀ x∈stdH3.verts,∀ y∈stdH3.verts,x≠y->∃ U∈stdH3.verts.powerset,x∈U∧y∉U∧(edgeCut stdH3 U).card=2∧¬ (Splits stdH3.verts U S₀∧Splits stdH3.verts U S₁))->e={0,3,4}∧((S₀={0,3}∧S₁={0,4})∨(S₀={0,4}∧S₁={0,3})):=by decide
  exact hdec e he S₀ (mem_powerset.mpr hS0) S₁ (mem_powerset.mpr hS1) hcov hc0 hc1
    (admissible_to_fin stdH3 S₀ S₁ hadm)
private def finsetMask6 (S : Finset ℕ) : ℕ := (if 0∈S then 1 else 0)+(if 1∈S then 2 else 0)+(if 2∈S then 4 else 0) +
  (if 3∈S then 8 else 0)+(if 4∈S then 16 else 0)+(if 5∈S then 32 else 0)
private lemma finsetMask6_lt (S : Finset ℕ) : finsetMask6 S < 64:=by
  unfold finsetMask6;split_ifs <;> omega
private lemma finsetMask6_testBit (S : Finset ℕ) {i : ℕ} (hi : i < 6) :
    (finsetMask6 S).testBit i=decide (i∈S):=by
  have h : ∀ (b0 b1 b2 b3 b4 b5 : Bool) (j : Fin 6),((if b0 then 1 else 0)+(if b1 then 2 else 0)+(if b2 then 4 else 0) +
       (if b3 then 8 else 0)+(if b4 then 16 else 0)+(if b5 then 32 else 0)).testBit j.1 =
      (match j with | 0=>b0 | 1=>b1 | 2=>b2 | 3=>b3 | 4=>b4 | 5=>b5):=by decide
  have h':=h (decide (0∈S)) (decide (1∈S)) (decide (2∈S))
    (decide (3∈S)) (decide (4∈S)) (decide (5∈S)) ⟨i,hi⟩
  unfold finsetMask6
  simp only [decide_eq_true_eq] at h';interval_cases i <;> exact h'
private lemma finsetMask6_inj {A B : Finset ℕ}
    (hA : A⊆({0,1,2,3,4,5} : Finset ℕ)) (hB : B⊆({0,1,2,3,4,5} : Finset ℕ))
    (heq : finsetMask6 A=finsetMask6 B) : A=B:=by
  ext x
  by_cases hx : x < 6
  · have h1:=finsetMask6_testBit A hx
    have h2:=finsetMask6_testBit B hx;rw [heq] at h1;have hdec : decide (x∈A)=decide (x∈B):=h1.symm.trans h2;simpa using hdec
  · constructor <;> intro h <;> exfalso
    · have:=hA h;simp only [mem_insert,mem_singleton] at this;omega
    · have:=hB h;simp only [mem_insert,mem_singleton] at this;omega
private def maskInter6 (a b : ℕ) : Bool:=[0,1,2,3,4,5].any (fun i=>a.testBit i && b.testBit i)
private def maskDiff6 (a b : ℕ) : Bool:=[0,1,2,3,4,5].any (fun i=>a.testBit i && !b.testBit i)
private def maskSplits6 (u s : ℕ) : Bool:=maskInter6 s u && maskDiff6 s u
private def maskCut6 (es : List ℕ) (u : ℕ) : ℕ := (es.filter (fun e=>maskSplits6 u e)).length
private def maskSub6 (a b : ℕ) : Bool:=[0,1,2,3,4,5].all (fun i => !a.testBit i || b.testBit i)
private def maskCard6 (a : ℕ) : ℕ := ([0,1,2,3,4,5].filter (fun i=>a.testBit i)).length
private def maskUnionEq6 (a b e : ℕ) : Bool:=[0,1,2,3,4,5].all (fun i=>(a.testBit i || b.testBit i) == e.testBit i)
private def checkSplits6 (esG : List ℕ) (pred : ℕ → ℕ → ℕ → Bool) : Bool :=
  let cuts:=(List.range 64).filter (fun u=>maskCut6 esG u == 2)
  esG.all (fun e =>
    let subs:=(List.range 64).filter (fun s=>maskSub6 s e && decide (2<=maskCard6 s))
    subs.all (fun s0 =>
      subs.all (fun s1 =>
        if !maskUnionEq6 s0 s1 e then true
        else if [0,1,2,3,4,5].all (fun x=>[0,1,2,3,4,5].all (fun y =>
          x == y || cuts.any (fun u=>u.testBit x && !u.testBit y && !(maskSplits6 u s0 && maskSplits6 u s1))))
        then pred e s0 s1
        else true)))
private lemma mem_six_iff {x : ℕ} : x∈({0,1,2,3,4,5} : Finset ℕ)↔x < 6:=by
  simp only [mem_insert,mem_singleton];omega
private lemma maskInter6_iff {A B : Finset ℕ} (hA : A⊆({0,1,2,3,4,5} : Finset ℕ)) :
    maskInter6 (finsetMask6 A) (finsetMask6 B)=true↔(A∩B).Nonempty:=by
  simp only [maskInter6,List.any_eq_true,Bool.and_eq_true,Finset.Nonempty,mem_inter];constructor
  · rintro ⟨i,hi,h1,h2⟩
    have hilt : i < 6:=by simp at hi;omega
    rw [finsetMask6_testBit A hilt,decide_eq_true_eq] at h1;rw [finsetMask6_testBit B hilt,decide_eq_true_eq] at h2;exact ⟨i,h1,h2⟩
  · rintro ⟨i,hiA,hiB⟩
    have hilt : i < 6:=mem_six_iff.mp (hA hiA);refine ⟨i,by simp;omega,?_,?_⟩
    · rw [finsetMask6_testBit A hilt,decide_eq_true_eq];exact hiA
    · rw [finsetMask6_testBit B hilt,decide_eq_true_eq];exact hiB
private lemma maskDiff6_iff {A B : Finset ℕ} (hA : A⊆({0,1,2,3,4,5} : Finset ℕ)) :
    maskDiff6 (finsetMask6 A) (finsetMask6 B)=true↔(A∩(({0,1,2,3,4,5} : Finset ℕ) \ B)).Nonempty:=by
  simp only [maskDiff6,List.any_eq_true,Bool.and_eq_true,Bool.not_eq_true',Finset.Nonempty,mem_inter,mem_sdiff];constructor
  · rintro ⟨i,hi,h1,h2⟩
    have hilt : i < 6:=by simp at hi;omega
    rw [finsetMask6_testBit A hilt,decide_eq_true_eq] at h1;rw [finsetMask6_testBit B hilt,decide_eq_false_iff_not] at h2;exact ⟨i,h1,mem_six_iff.mpr hilt,h2⟩
  · rintro ⟨i,hiA,-,hiB⟩
    have hilt : i < 6:=mem_six_iff.mp (hA hiA);refine ⟨i,by simp;omega,?_,?_⟩
    · rw [finsetMask6_testBit A hilt,decide_eq_true_eq];exact hiA
    · rw [finsetMask6_testBit B hilt,decide_eq_false_iff_not];exact hiB
private lemma maskSplits6_iff {U S : Finset ℕ} (hS : S⊆({0,1,2,3,4,5} : Finset ℕ)) :
    maskSplits6 (finsetMask6 U) (finsetMask6 S)=true↔Splits ({0,1,2,3,4,5} : Finset ℕ) U S:=by
  simp only [maskSplits6,Bool.and_eq_true,Splits,maskInter6_iff hS,maskDiff6_iff hS]
private lemma maskCard6_eq {S : Finset ℕ} (hS : S⊆({0,1,2,3,4,5} : Finset ℕ)) :
    maskCard6 (finsetMask6 S)=S.card:=by
  have h : (([0,1,2,3,4,5].filter (fun i=>(finsetMask6 S).testBit i)).toFinset)=S:=by
    ext x
    simp only [List.mem_toFinset,List.mem_filter];constructor
    · rintro ⟨hx,hbit⟩
      have hilt : x < 6:=by simp at hx;omega
      rw [finsetMask6_testBit S hilt,decide_eq_true_eq] at hbit;exact hbit
    · intro hxS
      have hilt : x < 6:=mem_six_iff.mp (hS hxS);exact ⟨by simp;omega,by rw [finsetMask6_testBit S hilt,decide_eq_true_eq];exact hxS⟩
  have hnd : ([0,1,2,3,4,5].filter (fun i=>(finsetMask6 S).testBit i)).Nodup:=List.Nodup.filter _ (by decide)
  unfold maskCard6;rw [← List.toFinset_card_of_nodup hnd,h]
private lemma checkSplits6_sound {G : Hypergraph} {esG : List ℕ} {pred : ℕ → ℕ → ℕ → Bool}
    (hV : G.verts={0,1,2,3,4,5})
    (hnd : esG.Nodup) (hes : esG.toFinset=G.edges.image finsetMask6)
    (hchk : checkSplits6 esG pred=true)
    {e S₀ S₁ : Finset ℕ} (he : e∈G.edges) (hS0 : S₀⊆e) (hS1 : S₁⊆e)
    (hcov : S₀∪S₁=e) (hc0 : 2<=S₀.card) (hc1 : 2<=S₁.card)
    (hadm : IsAdmissibleSplit G S₀ S₁) :
    pred (finsetMask6 e) (finsetMask6 S₀) (finsetMask6 S₁)=true:=by
  have hS0V : S₀⊆{0,1,2,3,4,5}:=hV▸Subset.trans hS0 (G.edge_sub e he);have hS1V : S₁⊆{0,1,2,3,4,5}:=hV▸Subset.trans hS1 (G.edge_sub e he);have heV : e⊆{0,1,2,3,4,5}:=hV▸G.edge_sub e he
  have hcut_eq : ∀ U : Finset ℕ,maskCut6 esG (finsetMask6 U)=(edgeCut G U).card:=by
    intro U;have hndf : (esG.filter (fun m=>maskSplits6 (finsetMask6 U) m)).Nodup:=hnd.filter _
    have hset : (esG.filter (fun m=>maskSplits6 (finsetMask6 U) m)).toFinset =
        (edgeCut G U).image finsetMask6:=by
      ext m
      simp only [List.mem_toFinset,List.mem_filter,mem_image];rw [← List.mem_toFinset,hes,mem_image];constructor
      · rintro ⟨⟨f,hfG,rfl⟩,hsp⟩
        have hfV : f⊆{0,1,2,3,4,5}:=hV▸G.edge_sub f hfG;refine ⟨f,mem_filter.mpr ⟨hfG,?_⟩,rfl⟩;rw [hV];exact (maskSplits6_iff hfV).mp hsp
      · rintro ⟨f,hfC,rfl⟩
        rcases mem_filter.mp hfC with ⟨hfG,hsp⟩;have hfV : f⊆{0,1,2,3,4,5}:=hV▸G.edge_sub f hfG;rw [hV] at hsp;exact ⟨⟨f,hfG,rfl⟩,(maskSplits6_iff hfV).mpr hsp⟩
    have hinj : Set.InjOn finsetMask6 (edgeCut G U : Set (Finset ℕ)):=fun f₁ hf₁ f₂ hf₂ heq =>
      finsetMask6_inj (hV▸G.edge_sub f₁ (mem_filter.mp hf₁).1)
        (hV▸G.edge_sub f₂ (mem_filter.mp hf₂).1) heq
    unfold maskCut6
    rw [← List.toFinset_card_of_nodup hndf,hset,card_image_of_injOn hinj]
  have he_mem : finsetMask6 e∈esG:=by
    rw [← List.mem_toFinset,hes];exact mem_image_of_mem _ he
  have hsub_mem : ∀ S : Finset ℕ,S⊆e->2<=S.card->finsetMask6 S∈(List.range 64).filter (fun s=>maskSub6 s (finsetMask6 e) && decide (2<=maskCard6 s)):=by
    intro S hSe hSc;have hSV : S⊆{0,1,2,3,4,5}:=Subset.trans hSe heV;rw [List.mem_filter];refine ⟨List.mem_range.mpr (finsetMask6_lt S),?_⟩;simp only [Bool.and_eq_true,maskSub6,List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true',decide_eq_true_eq,maskCard6_eq hSV];refine ⟨fun i hi => ?_,hSc⟩;have hilt : i < 6:=by simp at hi;omega
    rw [finsetMask6_testBit S hilt,finsetMask6_testBit e hilt,decide_eq_false_iff_not,decide_eq_true_eq];by_cases h : i∈S
    · exact Or.inr (hSe h)
    · exact Or.inl h
  have hunion : maskUnionEq6 (finsetMask6 S₀) (finsetMask6 S₁) (finsetMask6 e)=true:=by
    simp only [maskUnionEq6,List.all_eq_true,beq_iff_eq];intro i hi;have hilt : i < 6:=by simp at hi;omega
    rw [finsetMask6_testBit S₀ hilt,finsetMask6_testBit S₁ hilt,finsetMask6_testBit e hilt];rw [← hcov];simp
  have hadm_b : [0,1,2,3,4,5].all (fun x=>[0,1,2,3,4,5].all (fun y =>
      x == y || ((List.range 64).filter (fun u=>maskCut6 esG u == 2)).any
        (fun u=>u.testBit x && !u.testBit y && !(maskSplits6 u (finsetMask6 S₀) && maskSplits6 u (finsetMask6 S₁)))))=true:=by
    simp only [List.all_eq_true,Bool.or_eq_true,beq_iff_eq,List.any_eq_true,List.mem_filter,List.mem_range,Bool.and_eq_true,Bool.not_eq_true'];intro x hx y hy;by_cases hxy : x=y
    · exact Or.inl hxy
    · right
      have hxlt : x < 6:=by simp at hx;omega
      have hylt : y < 6:=by simp at hy;omega
      rcases hadm x (hV▸mem_six_iff.mpr hxlt) y (hV▸mem_six_iff.mpr hylt) hxy with ⟨U,hUV,hxU,hyU,hcut,hnsp⟩;refine ⟨finsetMask6 U,⟨finsetMask6_lt U,by rw [hcut_eq U];exact hcut⟩,?_,?_⟩
      · rw [finsetMask6_testBit U hxlt,finsetMask6_testBit U hylt,decide_eq_true_eq,decide_eq_false_iff_not]
        exact ⟨hxU,hyU⟩
      · by_contra hsp
        simp only [Bool.not_eq_false,Bool.and_eq_true] at hsp;rw [maskSplits6_iff hS0V,maskSplits6_iff hS1V,← hV] at hsp;exact hnsp hsp
  unfold checkSplits6 at hchk
  rw [List.all_eq_true] at hchk;have h1:=hchk (finsetMask6 e) he_mem;rw [List.all_eq_true] at h1;have h2:=h1 (finsetMask6 S₀) (hsub_mem S₀ hS0 hc0);rw [List.all_eq_true] at h2;have hres:=h2 (finsetMask6 S₁) (hsub_mem S₁ hS1 hc1);simp only [hunion,Bool.not_true,Bool.false_eq_true,↓reduceIte,hadm_b] at hres;exact hres
lemma typeA_ge2_split_disj {e S₀ S₁ : Finset ℕ}
    (he : e∈typeA.edges) (hS0 : S₀⊆e) (hS1 : S₁⊆e) (hcov : S₀∪S₁=e)
    (hc0 : 2<=S₀.card) (hc1 : 2<=S₁.card) (hadm : IsAdmissibleSplit typeA S₀ S₁) :
    Disjoint S₀ S₁:=by
  have h:=checkSplits6_sound (G:=typeA) (esG:=[3,5,9,17,33,62])
    (pred:=fun _ s0 s1 => !maskInter6 s0 s1) rfl (by decide) (by decide) (by decide)
    he hS0 hS1 hcov hc0 hc1 hadm
  rw [Finset.disjoint_iff_inter_eq_empty,← not_nonempty_iff_eq_empty];intro hne;have hS0V : S₀⊆{0,1,2,3,4,5}:=Subset.trans hS0 (typeA.edge_sub e he);rw [(maskInter6_iff hS0V).mpr hne] at h;exact Bool.false_ne_true h
lemma typeB_ge2_split_inter_sub {e S₀ S₁ : Finset ℕ}
    (he : e∈typeB.edges) (hS0 : S₀⊆e) (hS1 : S₁⊆e) (hcov : S₀∪S₁=e)
    (hc0 : 2<=S₀.card) (hc1 : 2<=S₁.card) (hadm : IsAdmissibleSplit typeB S₀ S₁) :
    S₀∩S₁⊆{1}:=by
  have h:=checkSplits6_sound (G:=typeB) (esG:=[3,5,10,18,38,56])
    (pred:=fun _ s0 s1=>[0,2,3,4,5].all (fun i => !(s0.testBit i && s1.testBit i)))
    rfl (by decide) (by decide) (by decide) he hS0 hS1 hcov hc0 hc1 hadm
  simp only [List.all_eq_true,Bool.not_eq_true',Bool.and_eq_false_iff] at h;intro x hx;rcases mem_inter.mp hx with ⟨hx0,hx1⟩;have hxlt : x < 6:=mem_six_iff.mp (typeB.edge_sub e he (hS0 hx0));rw [mem_singleton];by_contra hxne;have:=h x (by simp;omega)
  rw [finsetMask6_testBit S₀ hxlt,finsetMask6_testBit S₁ hxlt] at this;simp [hx0,hx1] at this
lemma typeC_ge2_split_inter_sub {e S₀ S₁ : Finset ℕ}
    (he : e∈typeC.edges) (hS0 : S₀⊆e) (hS1 : S₁⊆e) (hcov : S₀∪S₁=e)
    (hc0 : 2<=S₀.card) (hc1 : 2<=S₁.card) (hadm : IsAdmissibleSplit typeC S₀ S₁) :
    S₀∩S₁⊆{2}:=by
  have h:=checkSplits6_sound (G:=typeC) (esG:=[3,5,10,20,36,56])
    (pred:=fun _ s0 s1=>[0,1,3,4,5].all (fun i => !(s0.testBit i && s1.testBit i)))
    rfl (by decide) (by decide) (by decide) he hS0 hS1 hcov hc0 hc1 hadm
  simp only [List.all_eq_true,Bool.not_eq_true',Bool.and_eq_false_iff] at h;intro x hx;rcases mem_inter.mp hx with ⟨hx0,hx1⟩;have hxlt : x < 6:=mem_six_iff.mp (typeC.edge_sub e he (hS0 hx0));rw [mem_singleton];by_contra hxne;have:=h x (by simp;omega)
  rw [finsetMask6_testBit S₀ hxlt,finsetMask6_testBit S₁ hxlt] at this;simp [hx0,hx1] at this
lemma typeD_ge2_split_cases {e S₀ S₁ : Finset ℕ}
    (he : e∈typeD.edges) (hS0 : S₀⊆e) (hS1 : S₁⊆e) (hcov : S₀∪S₁=e)
    (hc0 : 2<=S₀.card) (hc1 : 2<=S₁.card) (hadm : IsAdmissibleSplit typeD S₀ S₁) :
    e={2,3,4,5}∧((S₀={2,3}∧S₁={4,5})∨(S₀={4,5}∧S₁={2,3})∨(S₀={2,3}∧S₁={2,4,5})∨(S₀={2,4,5}∧S₁={2,3})):=by
  have h:=checkSplits6_sound (G:=typeD) (esG:=[5,9,6,18,34,60])
    (pred:=fun e s0 s1=>e == 60 && ((s0 == 12 && s1 == 48) || (s0 == 48 && s1 == 12) ||
      (s0 == 12 && s1 == 52) || (s0 == 52 && s1 == 12)))
    rfl (by decide) (by decide) (by decide) he hS0 hS1 hcov hc0 hc1 hadm
  have heV : e⊆{0,1,2,3,4,5}:=typeD.edge_sub e he;have h0V : S₀⊆{0,1,2,3,4,5}:=Subset.trans hS0 heV;have h1V : S₁⊆{0,1,2,3,4,5}:=Subset.trans hS1 heV;simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at h;refine ⟨finsetMask6_inj heV (by decide) h.1,?_⟩
  rcases h.2 with (((⟨h1,h2⟩ | ⟨h1,h2⟩) | ⟨h1,h2⟩) | ⟨h1,h2⟩)
  · exact Or.inl ⟨finsetMask6_inj h0V (by decide) h1,finsetMask6_inj h1V (by decide) h2⟩
  · exact Or.inr (Or.inl ⟨finsetMask6_inj h0V (by decide) h1,finsetMask6_inj h1V (by decide) h2⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨finsetMask6_inj h0V (by decide) h1,finsetMask6_inj h1V (by decide) h2⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨finsetMask6_inj h0V (by decide) h1,finsetMask6_inj h1V (by decide) h2⟩))
lemma typeE_ge2_split_cases {e S₀ S₁ : Finset ℕ}
    (he : e∈typeE.edges) (hS0 : S₀⊆e) (hS1 : S₁⊆e) (hcov : S₀∪S₁=e)
    (hc0 : 2<=S₀.card) (hc1 : 2<=S₁.card) (hadm : IsAdmissibleSplit typeE S₀ S₁) :
    e={1,2,5}∧((S₀={1,5}∧S₁={2,5})∨(S₀={2,5}∧S₁={1,5})):=by
  have h:=checkSplits6_sound (G:=typeE) (esG:=[5,33,10,18,38,56])
    (pred:=fun e s0 s1=>e == 38 && ((s0 == 34 && s1 == 36) || (s0 == 36 && s1 == 34)))
    rfl (by decide) (by decide) (by decide) he hS0 hS1 hcov hc0 hc1 hadm
  have heV : e⊆{0,1,2,3,4,5}:=typeE.edge_sub e he;have h0V : S₀⊆{0,1,2,3,4,5}:=Subset.trans hS0 heV;have h1V : S₁⊆{0,1,2,3,4,5}:=Subset.trans hS1 heV;simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at h;refine ⟨finsetMask6_inj heV (by decide) h.1,?_⟩
  rcases h.2 with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · exact Or.inl ⟨finsetMask6_inj h0V (by decide) h1,finsetMask6_inj h1V (by decide) h2⟩
  · exact Or.inr ⟨finsetMask6_inj h0V (by decide) h1,finsetMask6_inj h1V (by decide) h2⟩
lemma toftSplit_card_sum {G₁ G₂ G : Hypergraph} {e : Finset ℕ} {v : ℕ} {A S : Fin 2->Finset ℕ}
    (hsplit : IsToftSplitK 2 G₁ G₂ G e v A S) :
    G₁.verts.card+G₂.verts.card=G.verts.card+1:=by
  rcases hsplit with ⟨-,hdisj,-,hv,-,-,-,-,-,hGV,-⟩;have hdisj' : Disjoint G₁.verts (G₂.verts.erase v):=hdisj.mono_right (erase_subset _ _);rw [hGV,card_union_of_disjoint hdisj',add_assoc,card_erase_add_one hv]
lemma inC2_starting_or_two_high_deg {G : Hypergraph} (hG : InC2 G) :
    IsStartingHypergraph G∨∃ u∈G.verts,∃ w∈G.verts,u≠w∧3<=vertexDeg G u∧3<=vertexDeg G w:=by
  by_cases h1 : ∀ x∈G.verts,vertexDeg G x<=2
  · exact Or.inl (Or.inl (oddCycle_of_all_deg_le_two hG.1 h1))
  · push Not at h1
    rcases h1 with ⟨u,hu,hdu⟩;by_cases h2 : ∀ x∈G.verts,x≠u->vertexDeg G x<=2
    · exact Or.inl (Or.inr (labeledTree_of_one_high_deg hG.1 hu hdu
        (fun x hx hxu=>le_antisymm (h2 x hx hxu) (critical_deg_ge (by omega) hG.1 hx))))
    · push Not at h2
      rcases h2 with ⟨w,hw,hwu,hdw⟩;exact Or.inr ⟨u,hu,w,hw,hwu.symm,hdu,hdw⟩
lemma inC2_decompose_of_two_high_deg {G : Hypergraph} (hG : InC2 G)
    {u w : ℕ} (hu : u∈G.verts) (hw : w∈G.verts) (huw : u≠w)
    (hdu : 3<=vertexDeg G u) (hdw : 3<=vertexDeg G w) :
    ∃ G₁ G₂ : Hypergraph,InC2 G₁∧InC2 G₂∧G₁.verts.card < G.verts.card∧G₂.verts.card < G.verts.card∧IsAdmissibleToftSplit G₁ G₂ G:=by
  rcases hG.2 u hu w hw huw with ⟨X,hXV,huX,hwX,hcut_le⟩;have hXne : X.Nonempty:=⟨u,huX⟩;have hYne : (G.verts \ X).Nonempty:=⟨w,mem_sdiff.mpr ⟨hw,hwX⟩⟩;have hcut_ge : 2<=(edgeCut G X).card:=critical_cut_ge (by omega) hG.1 hXV hXne hYne
  have hcut2 : (edgeCut G X).card=2:=by omega
  have hX2 : 2<=X.card:=by
    by_contra hlt
    have hX1 : X.card=1:=by have:=card_pos.mpr hXne;omega
    have hXeq : X={u}:=(card_eq_one.mp hX1).elim fun a ha=>by
      have : u=a:=mem_singleton.mp (ha▸huX);exact this▸ha
    have hcut_eq : edgeCut G {u}=G.edges.filter (fun e=>u∈e):=by
      ext e;simp only [edgeCut,mem_filter]
      constructor
      · rintro ⟨he,⟨x,hx⟩,-⟩
        rcases mem_inter.mp hx with ⟨hxe,hxu⟩;exact ⟨he,mem_singleton.mp hxu▸hxe⟩
      · rintro ⟨he,hue⟩
        refine ⟨he,⟨u,mem_inter.mpr ⟨hue,mem_singleton_self u⟩⟩,?_⟩
        have hcard : 2<=e.card:=G.edge_card e he;have her_pos : 0 < (e.erase u).card:=by rw [card_erase_of_mem hue];omega
        rcases card_pos.mp her_pos with ⟨y,hy⟩;exact ⟨y,mem_inter.mpr ⟨mem_of_mem_erase hy,mem_sdiff.mpr ⟨G.edge_sub e he (mem_of_mem_erase hy),notMem_singleton.mpr (mem_erase.mp hy).1⟩⟩⟩
    rw [hXeq,hcut_eq] at hcut2;unfold vertexDeg at hdu;omega
  have hY2 : 2<=(G.verts \ X).card:=by
    by_contra hlt
    have hY1 : (G.verts \ X).card=1:=by have:=card_pos.mpr hYne;omega
    have hYeq : G.verts \ X={w}:=(card_eq_one.mp hY1).elim fun a ha=>by
      have : w=a:=mem_singleton.mp (ha▸mem_sdiff.mpr ⟨hw,hwX⟩);exact this▸ha
    have hcut_sym : edgeCut G (G.verts \ X)=edgeCut G X:=by
      exact edgeCut_symm G hXV
    have hcut_eq : edgeCut G {w}=G.edges.filter (fun e=>w∈e):=by
      ext e;simp only [edgeCut,mem_filter]
      constructor
      · rintro ⟨he,⟨x,hx⟩,-⟩
        rcases mem_inter.mp hx with ⟨hxe,hxw⟩;exact ⟨he,mem_singleton.mp hxw▸hxe⟩
      · rintro ⟨he,hwe⟩
        refine ⟨he,⟨w,mem_inter.mpr ⟨hwe,mem_singleton_self w⟩⟩,?_⟩
        have hcard : 2<=e.card:=G.edge_card e he;have her_pos : 0 < (e.erase w).card:=by rw [card_erase_of_mem hwe];omega
        rcases card_pos.mp her_pos with ⟨y,hy⟩;exact ⟨y,mem_inter.mpr ⟨mem_of_mem_erase hy,mem_sdiff.mpr ⟨G.edge_sub e he (mem_of_mem_erase hy),notMem_singleton.mpr (mem_erase.mp hy).1⟩⟩⟩
    rw [← hcut_sym,hYeq,hcut_eq] at hcut2;unfold vertexDeg at hdw;omega
  exact critical_toft_decompose_of_2cut hG hXV hX2 hY2 hcut2
lemma hyperwheel_iso_of_card {G H : Hypergraph}
    (hG : IsHyperwheel G) (hH : IsHyperwheel H) (hcard : G.verts.card=H.verts.card) :
    HypergraphIso G H:=by
  classical
  rcases hG with ⟨u₁,-,R₁,hu₁R,-,hGV,hGE⟩;rcases hH with ⟨u₂,-,R₂,hu₂R,-,hHV,hHE⟩
  have hRcard : R₁.card=R₂.card:=by
    rw [hGV,card_insert_of_notMem hu₁R,hHV,card_insert_of_notMem hu₂R] at hcard;omega
  let eR : {x // x∈R₁} ≃ {y // y∈R₂}:=Fintype.equivOfCardEq (by simp [hRcard])
  let φ : ℕ → ℕ := fun x=>if hx : x∈R₁ then (eR ⟨x,hx⟩).1 else if x=u₁ then u₂ else 0
  have hφ_u : φ u₁=u₂:=by simp [φ,hu₁R]
  have hφ_R : ∀ x (hx : x∈R₁),φ x=(eR ⟨x,hx⟩).1:=fun x hx=>by simp [φ,hx]
  refine ⟨φ,?_,?_,?_⟩
  · intro x hx y hy hxy
    rw [hGV] at hx hy;rcases mem_insert.mp hx with rfl | hxR <;> rcases mem_insert.mp hy with rfl | hyR
    · rfl
    · rw [hφ_u,hφ_R y hyR] at hxy
      exact (hu₂R (hxy▸(eR ⟨y,hyR⟩).2)).elim
    · rw [hφ_R x hxR,hφ_u] at hxy
      exact (hu₂R (hxy.symm▸(eR ⟨x,hxR⟩).2)).elim
    · rw [hφ_R x hxR,hφ_R y hyR] at hxy
      exact congrArg Subtype.val (eR.injective (Subtype.ext hxy))
  · rw [hGV,hHV,image_insert,hφ_u]
    congr 1;ext y;simp only [mem_image]
    constructor
    · rintro ⟨x,hxR,rfl⟩;rw [hφ_R x hxR];exact (eR ⟨x,hxR⟩).2
    · intro hyR
      refine ⟨(eR.symm ⟨y,hyR⟩).1,(eR.symm ⟨y,hyR⟩).2,?_⟩
      rw [hφ_R _ (eR.symm ⟨y,hyR⟩).2];simp
  · have hRimg : R₁.image φ = R₂:=by
      ext y;simp only [mem_image]
      constructor
      · rintro ⟨x,hxR,rfl⟩;rw [hφ_R x hxR];exact (eR ⟨x,hxR⟩).2
      · intro hyR
        refine ⟨(eR.symm ⟨y,hyR⟩).1,(eR.symm ⟨y,hyR⟩).2,?_⟩
        rw [hφ_R _ (eR.symm ⟨y,hyR⟩).2];simp
    rw [hGE,hHE,image_insert,hRimg];congr 1;ext e;simp only [mem_image];constructor
    · rintro ⟨f,⟨r,hr,rfl⟩,rfl⟩
      refine ⟨φ r,hRimg▸mem_image_of_mem φ hr,?_⟩
      rw [image_insert,image_singleton,hφ_u]
    · rintro ⟨y,hy,rfl⟩
      rw [← hRimg] at hy;rcases mem_image.mp hy with ⟨r,hr,rfl⟩;refine ⟨{u₁,r},⟨r,hr,rfl⟩,?_⟩;rw [image_insert,image_singleton,hφ_u]
lemma stdW4_isHyperwheel : IsHyperwheel stdW4:=⟨0,by decide,{1,2,3},by decide,by decide,by decide,by decide⟩
lemma stdW5_isHyperwheel : IsHyperwheel stdW5:=⟨0,by decide,{1,2,3,4},by decide,by decide,by decide,by decide⟩
lemma typeA_isHyperwheel : IsHyperwheel typeA:=⟨0,by decide,{1,2,3,4,5},by decide,by decide,by decide,by decide⟩
lemma stdOddCycle_1_iso_stdC3 : HypergraphIso (stdOddCycle 1 (by omega)) stdC3:=⟨id,Set.injOn_id _,by decide,by decide⟩
lemma stdOddCycle_2_iso_stdC5 : HypergraphIso (stdOddCycle 2 (by omega)) stdC5:=⟨id,Set.injOn_id _,by decide,by decide⟩
private lemma labeledTree_n2_card6 {G : Hypergraph} {T : SimpleGraph (Fin 3)}
    {v : ℕ} {pEdge : Sym2 (Fin 3) → ℕ} {P : Fin 3->Finset ℕ} {M : Finset (Fin 3)}
    {B : Fin 3->Finset ℕ} {a' m b' : Fin 3}
    (hp_inj : ∀ e₁ e₂ : Sym2 (Fin 3),e₁∈T.edgeSet->e₂∈T.edgeSet->pEdge e₁=pEdge e₂->e₁=e₂)
    (hp_nev : ∀ e : Sym2 (Fin 3),e∈T.edgeSet->pEdge e≠v)
    (hv_notP : ∀ t,v∉P t) (hP_disj : ∀ t₁ t₂,t₁≠t₂->Disjoint (P t₁) (P t₂))
    (hp_notP : ∀ e : Sym2 (Fin 3),e∈T.edgeSet->∀ t,pEdge e∉P t)
    (hGV : G.verts=insert v (Finset.univ.biUnion B))
    (hGE : G.edges=(Finset.univ.image fun t=>if t∈M then insert v (B t) else B t) ∪
        (Finset.univ.biUnion P).image (fun p=>{v,p}))
    (ha'm : a'≠m) (_hb'm : b'≠m) (ha'b' : a'≠b')
    (hadj_a' : T.Adj a' m) (hadj_b' : T.Adj b' m)
    (hPa'1 : (P a').card=1) (hPb'2 : (P b').card=2) (hPm : P m = ∅)
    (hBa' : B a'=insert (pEdge s(a',m)) (P a'))
    (hBb' : B b'=insert (pEdge s(b',m)) (P b'))
    (hBm' : B m={pEdge s(a',m),pEdge s(b',m)})
    (ha'M : a'∉M) (hb'M : b'∉M) (huniv3' : ∀ t : Fin 3,t=a'∨t=m∨t=b') :
    HypergraphIso G typeB∨HypergraphIso G typeC:=by
  rcases card_eq_one.mp hPa'1 with ⟨p0,hPa'_eq⟩;rcases card_eq_two.mp hPb'2 with ⟨p1,p2,hp12,hPb'_eq⟩
  have hpe'_ne : pEdge s(a',m)≠pEdge s(b',m):=by
    intro heq;have hsym:=hp_inj s(a',m) s(b',m) hadj_a' hadj_b' heq;have : a'∈s(b',m):=hsym▸Sym2.mem_mk_left _ _;rcases Sym2.mem_iff.mp this with rfl | rfl
    · exact ha'b' rfl
    · exact ha'm rfl
  have hv_ne_p0 : p0≠v:=fun h=>hv_notP a' (hPa'_eq▸h▸mem_singleton_self _);have hv_ne_p1 : p1≠v:=fun h=>hv_notP b' (hPb'_eq▸h▸mem_insert_self _ _);have hv_ne_p2 : p2≠v:=fun h=>hv_notP b' (hPb'_eq▸h▸mem_insert_of_mem (mem_singleton_self _))
  have hp0_ne_p1 : p0≠p1:=fun h=>disjoint_left.mp (hP_disj a' b' ha'b')
    (hPa'_eq▸mem_singleton_self _) (hPb'_eq▸h▸mem_insert_self _ _)
  have hp0_ne_p2 : p0≠p2:=fun h=>disjoint_left.mp (hP_disj a' b' ha'b')
    (hPa'_eq▸mem_singleton_self _) (hPb'_eq▸h▸mem_insert_of_mem (mem_singleton_self _))
  have he1_ne_v : pEdge s(a',m)≠v:=hp_nev s(a',m) hadj_a';have he2_ne_v : pEdge s(b',m)≠v:=hp_nev s(b',m) hadj_b';have he1_ne_p0 : pEdge s(a',m)≠p0:=fun h=>hp_notP s(a',m) hadj_a' a' (hPa'_eq▸h▸mem_singleton_self _);have he1_ne_p1 : pEdge s(a',m)≠p1:=fun h=>hp_notP s(a',m) hadj_a' b' (hPb'_eq▸h▸mem_insert_self _ _);have he1_ne_p2 : pEdge s(a',m)≠p2:=fun h=>hp_notP s(a',m) hadj_a' b' (hPb'_eq▸h▸mem_insert_of_mem (mem_singleton_self _));have he2_ne_p0 : pEdge s(b',m)≠p0:=fun h=>hp_notP s(b',m) hadj_b' a' (hPa'_eq▸h▸mem_singleton_self _);have he2_ne_p1 : pEdge s(b',m)≠p1:=fun h=>hp_notP s(b',m) hadj_b' b' (hPb'_eq▸h▸mem_insert_self _ _);have he2_ne_p2 : pEdge s(b',m)≠p2:=fun h=>hp_notP s(b',m) hadj_b' b' (hPb'_eq▸h▸mem_insert_of_mem (mem_singleton_self _))
  have hV_eq : G.verts={v,p0,p1,p2,pEdge s(a',m),pEdge s(b',m)}:=by
    rw [hGV];ext x;simp only [mem_insert,mem_singleton,mem_biUnion,mem_univ,true_and];constructor
    · rintro (rfl | ⟨t,hxt⟩)
      · exact Or.inl rfl
      · rcases huniv3' t with rfl | rfl | rfl
        · rw [hBa',hPa'_eq] at hxt;simp only [mem_insert,mem_singleton] at hxt;tauto
        · rw [hBm'] at hxt;simp only [mem_insert,mem_singleton] at hxt;tauto
        · rw [hBb',hPb'_eq] at hxt;simp only [mem_insert,mem_singleton] at hxt;tauto
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr ⟨a',hBa'▸mem_insert_of_mem (hPa'_eq▸mem_singleton_self _)⟩
      · exact Or.inr ⟨b',hBb'▸mem_insert_of_mem (hPb'_eq▸mem_insert_self _ _)⟩
      · exact Or.inr ⟨b',hBb'▸mem_insert_of_mem (hPb'_eq▸mem_insert_of_mem (mem_singleton_self _))⟩
      · exact Or.inr ⟨m,hBm'▸mem_insert_self _ _⟩
      · exact Or.inr ⟨m,hBm'▸mem_insert_of_mem (mem_singleton_self _)⟩
  by_cases hmM : m∈M
  ·
    let φ : ℕ → ℕ := fun x =>
      if x=p0 then 0 else if x=v then 1 else if x=pEdge s(a',m) then 2
      else if x=p1 then 3 else if x=p2 then 4 else 5
    have hE_eq : G.edges={{p0,v},{p0,pEdge s(a',m)},{v,p1},{v,p2},
        {v,pEdge s(a',m),pEdge s(b',m)},{p1,p2,pEdge s(b',m)}}:=by
      rw [hGE];ext e;simp only [mem_union,mem_image,mem_univ,true_and,mem_biUnion,mem_insert,mem_singleton];constructor
      · rintro (⟨t,rfl⟩ | ⟨p,⟨t,hpt⟩,rfl⟩)
        · rcases huniv3' t with rfl | rfl | rfl
          · simp only [ha'M,↓reduceIte,hBa',hPa'_eq];right;left;ext x;simp [or_comm]
          · simp only [hmM,↓reduceIte,hBm'];right;right;right;right;left;trivial
          · simp only [hb'M,↓reduceIte,hBb',hPb'_eq];right;right;right;right;right
            ext x;simp only [mem_insert,mem_singleton];tauto
        · rcases huniv3' t with rfl | rfl | rfl
          · rw [hPa'_eq,mem_singleton] at hpt;subst hpt;left;ext x;simp [or_comm]
          · rw [hPm] at hpt;exact (notMem_empty _ hpt).elim
          · rw [hPb'_eq,mem_insert,mem_singleton] at hpt
            rcases hpt with rfl | rfl
            · right;right;left;rfl
            · right;right;right;left;rfl
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
        · exact Or.inr ⟨p0,⟨a',hPa'_eq▸mem_singleton_self _⟩,by ext x;simp [or_comm]⟩
        · exact Or.inl ⟨a',by simp only [ha'M,↓reduceIte,hBa',hPa'_eq];ext x;simp [or_comm]⟩
        · exact Or.inr ⟨p1,⟨b',hPb'_eq▸mem_insert_self _ _⟩,rfl⟩
        · exact Or.inr ⟨p2,⟨b',hPb'_eq▸mem_insert_of_mem (mem_singleton_self _)⟩,rfl⟩
        · exact Or.inl ⟨m,by simp only [hmM,↓reduceIte,hBm']⟩
        · exact Or.inl ⟨b',by simp only [hb'M,↓reduceIte,hBb',hPb'_eq];ext x;simp only [mem_insert,mem_singleton];tauto⟩
    have hφ0 : φ p0=0:=by simp [φ]
    have hφ1 : φ v=1:=by simp [φ,hv_ne_p0.symm]
    have hφ2 : φ (pEdge s(a',m))=2:=by simp [φ,he1_ne_p0,he1_ne_v]
    have hφ3 : φ p1=3:=by simp [φ,hp0_ne_p1.symm,hv_ne_p1,he1_ne_p1.symm]
    have hφ4 : φ p2=4:=by simp [φ,hp0_ne_p2.symm,hv_ne_p2,he1_ne_p2.symm,hp12.symm]
    have hφ5 : φ (pEdge s(b',m))=5:=by simp [φ,he2_ne_p0,he2_ne_v,hpe'_ne.symm,he2_ne_p1,he2_ne_p2]
    refine Or.inl ⟨φ,?_,?_,?_⟩
    · intro x hx y hy hxy
      rw [hV_eq] at hx hy;simp only [mem_coe,mem_insert,mem_singleton] at hx hy;rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [hφ0,hφ1,hφ2,hφ3,hφ4,hφ5] at hxy <;> first | rfl | exact absurd hxy (by decide)
    · rw [hV_eq];ext y;simp only [typeB,mem_image,mem_insert,mem_singleton]
      constructor
      · rintro ⟨x,rfl | rfl | rfl | rfl | rfl | rfl,rfl⟩ <;> simp [hφ0,hφ1,hφ2,hφ3,hφ4,hφ5]
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
        · exact ⟨p0,Or.inr (Or.inl rfl),hφ0⟩
        · exact ⟨v,Or.inl rfl,hφ1⟩
        · exact ⟨pEdge s(a',m),Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),hφ2⟩
        · exact ⟨p1,Or.inr (Or.inr (Or.inl rfl)),hφ3⟩
        · exact ⟨p2,Or.inr (Or.inr (Or.inr (Or.inl rfl))),hφ4⟩
        · exact ⟨pEdge s(b',m),Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))),hφ5⟩
    · rw [hE_eq];ext e;simp only [typeB,mem_image,mem_insert,mem_singleton]
      constructor
      · rintro ⟨f,rfl | rfl | rfl | rfl | rfl | rfl,rfl⟩ <;> simp [image_insert,image_singleton,hφ0,hφ1,hφ2,hφ3,hφ4,hφ5]
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
        · exact ⟨{p0,v},Or.inl rfl,by simp [image_insert,image_singleton,hφ0,hφ1]⟩
        · exact ⟨{p0,pEdge s(a',m)},Or.inr (Or.inl rfl),by simp [image_insert,image_singleton,hφ0,hφ2]⟩
        · exact ⟨{v,p1},Or.inr (Or.inr (Or.inl rfl)),by simp [image_insert,image_singleton,hφ1,hφ3]⟩
        · exact ⟨{v,p2},Or.inr (Or.inr (Or.inr (Or.inl rfl))),by simp [image_insert,image_singleton,hφ1,hφ4]⟩
        · exact ⟨{v,pEdge s(a',m),pEdge s(b',m)},Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),by simp [image_insert,image_singleton,hφ1,hφ2,hφ5]⟩
        · exact ⟨{p1,p2,pEdge s(b',m)},Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))),by simp [image_insert,image_singleton,hφ3,hφ4,hφ5]⟩
  ·
    let φ : ℕ → ℕ := fun x =>
      if x=p0 then 0 else if x=pEdge s(a',m) then 1 else if x=v then 2
      else if x=pEdge s(b',m) then 3 else if x=p1 then 4 else 5
    have hE_eq : G.edges={{p0,pEdge s(a',m)},{p0,v},{pEdge s(a',m),pEdge s(b',m)},
        {v,p1},{v,p2},{pEdge s(b',m),p1,p2}}:=by
      rw [hGE];ext e;simp only [mem_union,mem_image,mem_univ,true_and,mem_biUnion,mem_insert,mem_singleton];constructor
      · rintro (⟨t,rfl⟩ | ⟨p,⟨t,hpt⟩,rfl⟩)
        · rcases huniv3' t with rfl | rfl | rfl
          · simp only [ha'M,↓reduceIte,hBa',hPa'_eq];left;ext x;simp [or_comm]
          · simp only [hmM,↓reduceIte,hBm'];right;right;left;trivial
          · simp only [hb'M,↓reduceIte,hBb',hPb'_eq];right;right;right;right;right;trivial
        · rcases huniv3' t with rfl | rfl | rfl
          · rw [hPa'_eq,mem_singleton] at hpt;subst hpt;right;left;ext x;simp [or_comm]
          · rw [hPm] at hpt;exact (notMem_empty _ hpt).elim
          · rw [hPb'_eq,mem_insert,mem_singleton] at hpt
            rcases hpt with rfl | rfl
            · right;right;right;left;rfl
            · right;right;right;right;left;rfl
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
        · exact Or.inl ⟨a',by simp only [ha'M,↓reduceIte,hBa',hPa'_eq];ext x;simp [or_comm]⟩
        · exact Or.inr ⟨p0,⟨a',hPa'_eq▸mem_singleton_self _⟩,by ext x;simp [or_comm]⟩
        · exact Or.inl ⟨m,by simp only [hmM,↓reduceIte,hBm']⟩
        · exact Or.inr ⟨p1,⟨b',hPb'_eq▸mem_insert_self _ _⟩,rfl⟩
        · exact Or.inr ⟨p2,⟨b',hPb'_eq▸mem_insert_of_mem (mem_singleton_self _)⟩,rfl⟩
        · exact Or.inl ⟨b',by simp only [hb'M,↓reduceIte,hBb',hPb'_eq]⟩
    have hφ0 : φ p0=0:=by simp [φ]
    have hφ1 : φ (pEdge s(a',m))=1:=by simp [φ,he1_ne_p0]
    have hφ2 : φ v=2:=by simp [φ,hv_ne_p0.symm,he1_ne_v.symm]
    have hφ3 : φ (pEdge s(b',m))=3:=by simp [φ,he2_ne_p0,hpe'_ne.symm,he2_ne_v]
    have hφ4 : φ p1=4:=by simp [φ,hp0_ne_p1.symm,he1_ne_p1.symm,hv_ne_p1,he2_ne_p1.symm]
    have hφ5 : φ p2=5:=by simp [φ,hp0_ne_p2.symm,he1_ne_p2.symm,hv_ne_p2,he2_ne_p2.symm,hp12.symm]
    refine Or.inr ⟨φ,?_,?_,?_⟩
    · intro x hx y hy hxy
      rw [hV_eq] at hx hy;simp only [mem_coe,mem_insert,mem_singleton] at hx hy;rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [hφ0,hφ1,hφ2,hφ3,hφ4,hφ5] at hxy <;> first | rfl | exact absurd hxy (by decide)
    · rw [hV_eq];ext y;simp only [typeC,mem_image,mem_insert,mem_singleton]
      constructor
      · rintro ⟨x,rfl | rfl | rfl | rfl | rfl | rfl,rfl⟩ <;> simp [hφ0,hφ1,hφ2,hφ3,hφ4,hφ5]
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
        · exact ⟨p0,Or.inr (Or.inl rfl),hφ0⟩
        · exact ⟨pEdge s(a',m),Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),hφ1⟩
        · exact ⟨v,Or.inl rfl,hφ2⟩
        · exact ⟨pEdge s(b',m),Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))),hφ3⟩
        · exact ⟨p1,Or.inr (Or.inr (Or.inl rfl)),hφ4⟩
        · exact ⟨p2,Or.inr (Or.inr (Or.inr (Or.inl rfl))),hφ5⟩
    · rw [hE_eq];ext e;simp only [typeC,mem_image,mem_insert,mem_singleton]
      constructor
      · rintro ⟨f,rfl | rfl | rfl | rfl | rfl | rfl,rfl⟩ <;> simp [image_insert,image_singleton,hφ0,hφ1,hφ2,hφ3,hφ4,hφ5]
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
        · exact ⟨{p0,pEdge s(a',m)},Or.inl rfl,by simp [image_insert,image_singleton,hφ0,hφ1]⟩
        · exact ⟨{p0,v},Or.inr (Or.inl rfl),by simp [image_insert,image_singleton,hφ0,hφ2]⟩
        · exact ⟨{pEdge s(a',m),pEdge s(b',m)},Or.inr (Or.inr (Or.inl rfl)),by simp [image_insert,image_singleton,hφ1,hφ3]⟩
        · exact ⟨{v,p1},Or.inr (Or.inr (Or.inr (Or.inl rfl))),by simp [image_insert,image_singleton,hφ2,hφ4]⟩
        · exact ⟨{v,p2},Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),by simp [image_insert,image_singleton,hφ2,hφ5]⟩
        · exact ⟨{pEdge s(b',m),p1,p2},Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))),by simp [image_insert,image_singleton,hφ3,hφ4,hφ5]⟩
lemma labeledTree_small_classification {G : Hypergraph} (hLT : IsLabeledTreeHypergraph G)
    (hcard : G.verts.card<=6) :
    HypergraphIso G stdW4∨HypergraphIso G stdW5∨HypergraphIso G stdH3 ∨
    HypergraphIso G typeA∨HypergraphIso G typeB∨HypergraphIso G typeC:=by
  rcases hLT with ⟨n,T,hdec,v,pEdge,P,M,σ,hT,hσ_adj,hσ_M,hσ_P,hp_inj,hp_nev,hv_notP,hP_disj,hp_notP,hB_card,hdegv,hGV,hGE⟩;have : DecidableRel T.Adj:=hdec
  set B : Fin (n+1)->Finset ℕ := fun t =>
    P t∪((Finset.univ.filter (fun s : Fin (n+1)=>T.Adj t s)).image (fun s=>pEdge s(t,s)))
  have hB_sub : ∀ t,B t=(fun t=>P t∪((@Finset.filter _ (fun s=>T.Adj t s) (hdec t) Finset.univ).image (fun s=>pEdge s(t,s)))) t:=fun t=>by
    dsimp only [B];congr 2;ext s;simp
  have hGV' : G.verts=insert v (Finset.univ.biUnion B):=by
    rw [hGV];congr 1;exact Finset.biUnion_congr rfl (fun t _=>(hB_sub t).symm)
  have hGE' : G.edges=(Finset.univ.image fun t=>if t∈M then insert v (B t) else B t) ∪
      (Finset.univ.biUnion P).image (fun p=>{v,p}):=by
    rw [hGE];congr 1;apply Finset.image_congr;intro t _;dsimp only;split_ifs <;> simp only [hB_sub t]
  have hB_card' : ∀ t,2<=(B t).card:=fun t=>by rw [hB_sub t];exact hB_card t
  clear hGV hGE hB_card;rename' hGV'=>hGV,hGE'=>hGE,hB_card'=>hB_card
  classical
  have hv_notB : ∀ t,v∉B t:=fun t h=>by
    rcases mem_union.mp h with hP | hE
    · exact hv_notP t hP
    · rcases mem_image.mp hE with ⟨s,hs,hpeq⟩
      exact hp_nev s(t,s) (mem_filter.mp hs).2 hpeq
  have hB_union : Finset.univ.biUnion B =
      (Finset.univ.biUnion P)∪(T.edgeFinset.image pEdge):=by
    ext x;simp only [mem_biUnion,mem_univ,true_and,mem_union,mem_image,SimpleGraph.mem_edgeFinset]
    constructor
    · rintro ⟨t,hx⟩
      rcases mem_union.mp hx with hP | hE
      · exact Or.inl ⟨t,hP⟩
      · rcases mem_image.mp hE with ⟨s,hs,rfl⟩
        exact Or.inr ⟨s(t,s),(mem_filter.mp hs).2,rfl⟩
    · rintro (⟨t,hP⟩ | ⟨e,he,rfl⟩)
      · exact ⟨t,mem_union_left _ hP⟩
      · induction e using Sym2.ind with
        | _ a b =>
          exact ⟨a,mem_union_right _ (mem_image.mpr
            ⟨b,mem_filter.mpr ⟨mem_univ b,he⟩,rfl⟩)⟩
  have hP_E_disj : Disjoint (Finset.univ.biUnion P) (T.edgeFinset.image pEdge):=by
    rw [disjoint_left];intro x hxP hxE;rcases mem_biUnion.mp hxP with ⟨t,-,hxt⟩;rcases mem_image.mp hxE with ⟨e,he,rfl⟩;exact hp_notP e (SimpleGraph.mem_edgeFinset.mp he) t hxt
  have hE_card : (T.edgeFinset.image pEdge).card=n:=by
    rw [card_image_of_injOn]
    · have htcard:=hT.card_edgeFinset
      simp only [Fintype.card_fin] at htcard;omega
    · intro e₁ he₁ e₂ he₂ heq
      exact hp_inj e₁ e₂ (SimpleGraph.mem_edgeFinset.mp he₁) (SimpleGraph.mem_edgeFinset.mp he₂) heq
  have hP_card : (Finset.univ.biUnion P).card=∑ t : Fin (n+1),(P t).card:=card_biUnion (fun t₁ _ t₂ _ hne=>hP_disj t₁ t₂ hne)
  have hGV_card : G.verts.card=n+1+∑ t : Fin (n+1),(P t).card:=by
    rw [hGV,card_insert_of_notMem (by
      intro h;rcases mem_biUnion.mp h with ⟨t,-,hvt⟩;exact hv_notB t hvt),
      hB_union,card_union_of_disjoint hP_E_disj,hP_card,hE_card]
    omega
  have hB_card_eq : ∀ t : Fin (n+1),(B t).card=(P t).card+T.degree t:=by
    intro t
    have hd : Disjoint (P t) ((Finset.univ.filter (fun s : Fin (n+1)=>T.Adj t s)).image (fun s=>pEdge s(t,s))):=by
      rw [disjoint_left];intro x hxP hxE;rcases mem_image.mp hxE with ⟨s,hs,rfl⟩;exact hp_notP s(t,s) (mem_filter.mp hs).2 t hxP
    rw [card_union_of_disjoint hd,card_image_of_injOn]
    · congr 1
      rw [← SimpleGraph.card_neighborFinset_eq_degree];congr 1;ext s;simp [SimpleGraph.mem_neighborFinset]
    · intro s₁ hs₁ s₂ hs₂ heq
      have hsym:=hp_inj s(t,s₁) s(t,s₂) (mem_filter.mp hs₁).2 (mem_filter.mp hs₂).2 heq;have hs1_in : s₁∈s(t,s₂):=hsym▸Sym2.mem_mk_right _ _;rcases Sym2.mem_iff.mp hs1_in with rfl | rfl
      · exact ((mem_filter.mp hs₁).2.ne rfl).elim
      · rfl
  have hsum_deg : ∑ t : Fin (n+1),T.degree t=2*n:=by
    have h1:=T.sum_degrees_eq_twice_card_edges;have htcard:=hT.card_edgeFinset;simp only [Fintype.card_fin] at htcard;omega
  have hsum_B : 2*(n+1)<=(∑ t : Fin (n+1),(P t).card)+2*n:=by
    calc 2*(n+1)=∑ _t : Fin (n+1),2:=by simp [mul_comm]
      _<=∑ t : Fin (n+1),(B t).card:=sum_le_sum (fun t _=>hB_card t)
      _=∑ t : Fin (n+1),((P t).card+T.degree t):=sum_congr rfl (fun t _=>hB_card_eq t)
      _=(∑ t : Fin (n+1),(P t).card)+∑ t : Fin (n+1),T.degree t:=sum_add_distrib
      _=(∑ t : Fin (n+1),(P t).card)+2*n:=by rw [hsum_deg]
  have hp_ge2 : 2<=∑ t : Fin (n+1),(P t).card:=by omega
  have hn_le3 : n<=3:=by omega
  have hleaf_P : ∀ t : Fin (n+1),T.degree t<=1->(P t).Nonempty:=by
    intro t hdt;have:=hB_card t;rw [hB_card_eq t] at this;exact card_pos.mp (by omega)
  have hdeg_pos : 1<=n->∀ t : Fin (n+1),1<=T.degree t:=by
    intro hn1 t
    have hex : ∃ s : Fin (n+1),s≠t:=by
      by_cases ht0 : t=⟨0,by omega⟩
      · exact ⟨⟨1,by omega⟩,by subst ht0;intro h;have:=congrArg Fin.val h;simp at this⟩
      · exact ⟨⟨0,by omega⟩,Ne.symm ht0⟩
    rcases hex with ⟨s,hst⟩;rcases hT.connected t s with ⟨p⟩;cases p with
    | nil=>exact (hst rfl).elim
    | @cons _ w _ hadj _ =>
      have : w∈T.neighborFinset t:=(SimpleGraph.mem_neighborFinset T t w).mpr hadj;rw [← SimpleGraph.card_neighborFinset_eq_degree];exact card_pos.mpr ⟨w,this⟩
  interval_cases n
  ·
    have hP0_ne : (P 0).Nonempty:=card_pos.mp (by have h : 2<=∑ t : Fin 1,(P t).card:=hp_ge2;rw [Fin.sum_univ_one] at h;omega)
    have hM_emp : M = ∅ := by
      ext t;simp only [notMem_empty,iff_false]
      intro htM;have ht0 : t=0:=Fin.ext (by omega)
      subst ht0;have h1:=hσ_M 0 htM;have h2:=hσ_P 0 hP0_ne;rw [h1] at h2;exact Bool.false_ne_true h2
    have hB0 : B 0=P 0:=by
      simp only [B,union_eq_left];intro x hx;rcases mem_image.mp hx with ⟨s,hs,-⟩;have hs0 : s=0:=Fin.ext (by omega)
      exact ((mem_filter.mp hs).2.ne hs0.symm).elim
    have hW : IsHyperwheel G:=by
      refine ⟨v,hGV▸mem_insert_self _ _,P 0,hv_notP 0,?_,?_,?_⟩
      · have:=hB_card 0;rwa [hB0] at this
      · rw [hGV];congr 1;simp [hB0]
      · rw [hGE,hM_emp];ext e;simp [hB0]
    have hcard_ge : 4<=G.verts.card:=by
      have hd : 3<=∑ t : Fin 1,(P t).card:=by simpa [hM_emp] using hdegv
      rw [Fin.sum_univ_one] at hd;have hv : G.verts.card=1+∑ t : Fin 1,(P t).card:=by simpa using hGV_card
      rw [Fin.sum_univ_one] at hv;omega
    have hcard_cases : G.verts.card=4∨G.verts.card=5∨G.verts.card=6:=by omega
    rcases hcard_cases with hc4 | hc5 | hc6
    · exact Or.inl (hyperwheel_iso_of_card hW stdW4_isHyperwheel (by rw [hc4];decide))
    · exact Or.inr (Or.inl (hyperwheel_iso_of_card hW stdW5_isHyperwheel (by rw [hc5];decide)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (hyperwheel_iso_of_card hW typeA_isHyperwheel (by rw [hc6];decide)))))
  ·
    exfalso
    have hd0 : 1<=T.degree 0:=hdeg_pos (by omega) 0
    have hd1 : 1<=T.degree 1:=hdeg_pos (by omega) 1
    have hsum2 : T.degree 0+T.degree 1=2:=by simpa [Fin.sum_univ_two] using hsum_deg
    have h01 : T.Adj 0 1:=by
      rw [← SimpleGraph.card_neighborFinset_eq_degree] at hd0;rcases card_pos.mp hd0 with ⟨w,hw⟩;have hadj:=(SimpleGraph.mem_neighborFinset T 0 w).mp hw;fin_cases w
      · exact (hadj.ne rfl).elim
      · exact hadj
    have hσ0:=hσ_P 0 (hleaf_P 0 (by omega))
    have hσ1:=hσ_P 1 (hleaf_P 1 (by omega))
    exact hσ_adj 0 1 h01 (hσ0.trans hσ1.symm)
  ·
    have hd0:=hdeg_pos (by omega) 0
    have hd1:=hdeg_pos (by omega) 1
    have hd2:=hdeg_pos (by omega) 2
    have hsum4 : T.degree 0+T.degree 1+T.degree 2=4:=by
      simpa [Fin.sum_univ_three,add_assoc] using hsum_deg
    have hpath : ∃ a m b : Fin 3,a≠m∧b≠m∧a≠b∧T.Adj a m∧T.Adj b m∧¬ T.Adj a b∧T.degree a=1∧T.degree b=1∧T.degree m=2:=by
      have hex_m : ∃ m : Fin 3,T.degree m=2:=by
        by_contra h;push Not at h
        have hdeg_le2 : ∀ x : Fin 3,T.degree x<=2:=fun x=>by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          have hsub : T.neighborFinset x⊆Finset.univ.erase x:=fun w hw =>
            mem_erase.mpr ⟨((SimpleGraph.mem_neighborFinset T _ w).mp hw).ne.symm,mem_univ w⟩
          exact le_trans (card_le_card hsub) (by fin_cases x <;> decide)
        have h0 : T.degree 0<=1:=by have:=h 0;have:=hdeg_le2 0;omega
        have h1 : T.degree 1<=1:=by have:=h 1;have:=hdeg_le2 1;omega
        have h2 : T.degree 2<=1:=by have:=h 2;have:=hdeg_le2 2;omega
        omega
      rcases hex_m with ⟨m,hdm⟩
      have hnb_eq : T.neighborFinset m=Finset.univ.erase m:=by
        apply eq_of_subset_of_card_le
        · intro w hw;exact mem_erase.mpr ⟨((SimpleGraph.mem_neighborFinset T _ w).mp hw).ne.symm,mem_univ w⟩
        · rw [SimpleGraph.card_neighborFinset_eq_degree,hdm,card_erase_of_mem (mem_univ m)]
          decide
      have hother : ∃ a b : Fin 3,a≠m∧b≠m∧a≠b∧Finset.univ.erase m={a,b}:=by
        fin_cases m
        · exact ⟨1,2,by decide,by decide,by decide,by decide⟩
        · exact ⟨0,2,by decide,by decide,by decide,by decide⟩
        · exact ⟨0,1,by decide,by decide,by decide,by decide⟩
      rcases hother with ⟨a,b,ham,hbm,hab,her⟩;have hadj_a : T.Adj a m:=((SimpleGraph.mem_neighborFinset T m a).mp (hnb_eq▸her▸mem_insert_self a {b})).symm;have hadj_b : T.Adj b m:=((SimpleGraph.mem_neighborFinset T m b).mp (hnb_eq▸her▸mem_insert_of_mem (mem_singleton_self b))).symm
      have hsum_ab : T.degree a+T.degree b=2:=by
        have huniv : ({a,b,m} : Finset (Fin 3))=Finset.univ:=by
          rw [← insert_erase (mem_univ m),her];ext x;simp [or_comm,or_left_comm]
        have hs : ∑ t : Fin 3,T.degree t=T.degree a+T.degree b+T.degree m:=by
          rw [← huniv,sum_insert (by simp [hab,ham]),sum_insert (by simp [hbm]),sum_singleton];omega
        have hsd : ∑ t : Fin 3,T.degree t=4:=hsum_deg;omega
      have hda : T.degree a=1:=by have:=hdeg_pos (by omega) a;have:=hdeg_pos (by omega) b;omega
      have hdb : T.degree b=1:=by have:=hdeg_pos (by omega) a;have:=hdeg_pos (by omega) b;omega
      have hnoab : ¬ T.Adj a b:=by
        intro hab_adj
        have hsub : ({m,b} : Finset (Fin 3))⊆T.neighborFinset a:=by
          intro x hx;simp only [mem_insert,mem_singleton] at hx;rcases hx with rfl | rfl
          · exact (SimpleGraph.mem_neighborFinset T a x).mpr hadj_a
          · exact (SimpleGraph.mem_neighborFinset T a x).mpr hab_adj
        have:=card_le_card hsub;rw [card_pair hbm.symm,SimpleGraph.card_neighborFinset_eq_degree,hda] at this;omega
      exact ⟨a,m,b,ham,hbm,hab,hadj_a,hadj_b,hnoab,hda,hdb,hdm⟩
    rcases hpath with ⟨a,m,b,ham,hbm,hab,hadj_a,hadj_b,hnoab,hda,hdb,hdm⟩
    have huniv3 : ∀ t : Fin 3,t=a∨t=m∨t=b:=by
      intro t
      have h3 : ({a,m,b} : Finset (Fin 3)).card=3:=by
        rw [card_insert_of_notMem (by simp [ham,hab]),card_pair hbm.symm]
      have hU : ({a,m,b} : Finset (Fin 3))=Finset.univ:=eq_univ_of_card _ (by simpa using h3)
      have : t∈({a,m,b} : Finset (Fin 3)):=hU▸mem_univ t;simpa [mem_insert,mem_singleton] using this
    have hPa_ne : (P a).Nonempty:=hleaf_P a (by omega)
    have hPb_ne : (P b).Nonempty:=hleaf_P b (by omega)
    have hσa : σ a=true:=hσ_P a hPa_ne;have hσb : σ b=true:=hσ_P b hPb_ne
    have hσm : σ m=false:=by
      have hne:=hσ_adj a m hadj_a;rw [hσa] at hne;cases h : σ m;rfl;exact (hne h.symm).elim
    have hPm : P m = ∅ := by
      by_contra hne
      have:=hσ_P m (nonempty_iff_ne_empty.mpr hne);rw [hσm] at this;exact Bool.false_ne_true this
    have haM : a∉M:=fun h=>by have:=hσ_M a h;rw [hσa] at this;exact Bool.false_ne_true this.symm
    have hbM : b∉M:=fun h=>by have:=hσ_M b h;rw [hσb] at this;exact Bool.false_ne_true this.symm
    have hp_sum : (P a).card+(P b).card=∑ t : Fin 3,(P t).card:=by
      have hU : ({a,m,b} : Finset (Fin 3))=Finset.univ:=by
        ext t;simp [huniv3 t]
      rw [← hU,sum_insert (by simp [ham,hab]),sum_insert (by simp [hbm.symm]),sum_singleton,hPm,card_empty];omega
    have hBa : B a=insert (pEdge s(a,m)) (P a):=by
      ext x;simp only [B,mem_union,mem_image,mem_filter,mem_univ,true_and,mem_insert]
      constructor
      · rintro (hxP | ⟨s,hs,rfl⟩)
        · exact Or.inr hxP
        · rcases huniv3 s with rfl | rfl | rfl
          · exact (hs.ne rfl).elim
          · exact Or.inl rfl
          · exact (hnoab hs).elim
      · rintro (rfl | hxP)
        · exact Or.inr ⟨m,hadj_a,rfl⟩
        · exact Or.inl hxP
    have hBb : B b=insert (pEdge s(b,m)) (P b):=by
      ext x;simp only [B,mem_union,mem_image,mem_filter,mem_univ,true_and,mem_insert]
      constructor
      · rintro (hxP | ⟨s,hs,rfl⟩)
        · exact Or.inr hxP
        · rcases huniv3 s with rfl | rfl | rfl
          · exact (hnoab hs.symm).elim
          · exact Or.inl rfl
          · exact (hs.ne rfl).elim
      · rintro (rfl | hxP)
        · exact Or.inr ⟨m,hadj_b,rfl⟩
        · exact Or.inl hxP
    have hBm : B m={pEdge s(a,m),pEdge s(b,m)}:=by
      ext x;simp only [B,hPm,empty_union,mem_image,mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
      constructor
      · rintro ⟨s,hs,rfl⟩
        rcases huniv3 s with rfl | rfl | rfl
        · exact Or.inl (by rw [Sym2.eq_swap])
        · exact (hs.ne rfl).elim
        · exact Or.inr (by rw [Sym2.eq_swap])
      · rintro (rfl | rfl)
        · exact ⟨a,hadj_a.symm,by rw [Sym2.eq_swap]⟩
        · exact ⟨b,hadj_b.symm,by rw [Sym2.eq_swap]⟩
    have hpe_ne : pEdge s(a,m)≠pEdge s(b,m):=by
      intro heq;have hsym:=hp_inj s(a,m) s(b,m) hadj_a hadj_b heq;have ha_in : a∈s(b,m):=hsym▸Sym2.mem_mk_left _ _;rcases Sym2.mem_iff.mp ha_in with rfl | rfl
      · exact hab rfl
      · exact ham rfl
    have hsumP_eq : ∑ t : Fin 3,(P t).card=(P a).card+(P b).card:=by
      have huniv : ({a,b,m} : Finset (Fin 3))=Finset.univ:=by
        ext x;simp only [mem_insert,mem_singleton,mem_univ,iff_true];exact (huniv3 x).imp_right Or.symm
      rw [← huniv,sum_insert (by simp [hab,ham]),sum_insert (by simp [hbm]),sum_singleton,hPm,card_empty,add_zero]
    have hPsum_le : ∑ t : Fin 3,(P t).card<=3:=by
      have : G.verts.card=3+∑ t : Fin 3,(P t).card:=by simpa using hGV_card
      omega
    have hPsum_ge : 2<=∑ t : Fin 3,(P t).card:=hp_ge2;have hsumP_cases : (P a).card+(P b).card=2∨(P a).card+(P b).card=3:=by omega
    rcases hsumP_cases with h2 | h3
    ·
      have hPa1 : (P a).card=1:=by have:=card_pos.mpr hPa_ne;have:=card_pos.mpr hPb_ne;omega
      have hPb1 : (P b).card=1:=by have:=card_pos.mpr hPa_ne;have:=card_pos.mpr hPb_ne;omega
      rcases card_eq_one.mp hPa1 with ⟨pa,hPa_eq⟩;rcases card_eq_one.mp hPb1 with ⟨pb,hPb_eq⟩
      have hmM : m∈M:=by
        by_contra hnot
        have hM_emp : M = ∅ := by
          ext t;simp only [notMem_empty,iff_false];intro ht
          rcases huniv3 t with rfl | rfl | rfl
          · exact haM ht
          · exact hnot ht
          · exact hbM ht
        rw [hM_emp,card_empty,zero_add] at hdegv;have hdv : 3<=∑ t : Fin 3,(P t).card:=hdegv;omega
      have hdisj_5 : pa≠v∧pb≠v∧pa≠pb∧pEdge s(a,m)≠v∧pEdge s(b,m)≠v∧pEdge s(a,m)≠pa∧pEdge s(a,m)≠pb∧pEdge s(b,m)≠pa∧pEdge s(b,m)≠pb:=⟨fun h=>hv_notP a (hPa_eq▸h▸mem_singleton_self _),fun h=>hv_notP b (hPb_eq▸h▸mem_singleton_self _),fun h=>disjoint_left.mp (hP_disj a b hab) (hPa_eq▸mem_singleton_self _)
            (hPb_eq▸h▸mem_singleton_self _),
          hp_nev s(a,m) hadj_a,hp_nev s(b,m) hadj_b,
          fun h=>hp_notP s(a,m) hadj_a a (hPa_eq▸h▸mem_singleton_self _),
          fun h=>hp_notP s(a,m) hadj_a b (hPb_eq▸h▸mem_singleton_self _),
          fun h=>hp_notP s(b,m) hadj_b a (hPa_eq▸h▸mem_singleton_self _),
          fun h=>hp_notP s(b,m) hadj_b b (hPb_eq▸h▸mem_singleton_self _)⟩
      let φ : ℕ → ℕ := fun x =>
        if x=v then 0 else if x=pa then 1 else if x=pb then 2
        else if x=pEdge s(a,m) then 3 else 4
      have hV_eq : G.verts={v,pa,pb,pEdge s(a,m),pEdge s(b,m)}:=by
        rw [hGV];ext x;simp only [mem_insert,mem_singleton,mem_biUnion,mem_univ,true_and];constructor
        · rintro (rfl | ⟨t,hxt⟩)
          · exact Or.inl rfl
          · rcases huniv3 t with rfl | rfl | rfl
            · rw [hBa,hPa_eq] at hxt;simp only [mem_insert,mem_singleton] at hxt;rcases hxt with rfl | rfl <;> simp
            · rw [hBm] at hxt;simp only [mem_insert,mem_singleton] at hxt;rcases hxt with rfl | rfl <;> simp
            · rw [hBb,hPb_eq] at hxt;simp only [mem_insert,mem_singleton] at hxt;rcases hxt with rfl | rfl <;> simp
        · rintro (rfl | rfl | rfl | rfl | rfl)
          · exact Or.inl rfl
          · exact Or.inr ⟨a,hBa▸mem_insert_of_mem (hPa_eq▸mem_singleton_self _)⟩
          · exact Or.inr ⟨b,hBb▸mem_insert_of_mem (hPb_eq▸mem_singleton_self _)⟩
          · exact Or.inr ⟨m,hBm▸mem_insert_self _ _⟩
          · exact Or.inr ⟨m,hBm▸mem_insert_of_mem (mem_singleton_self _)⟩
      have hE_eq : G.edges={{v,pa},{v,pb},{pa,pEdge s(a,m)},{pb,pEdge s(b,m)},
          {v,pEdge s(a,m),pEdge s(b,m)}}:=by
        rw [hGE];ext e;simp only [mem_union,mem_image,mem_univ,true_and,mem_biUnion,mem_insert,mem_singleton];constructor
        · rintro (⟨t,rfl⟩ | ⟨p,⟨t,hpt⟩,rfl⟩)
          · rcases huniv3 t with rfl | rfl | rfl
            · simp only [haM,↓reduceIte,hBa,hPa_eq];right;right;left;ext x;simp [or_comm]
            · simp only [hmM,↓reduceIte,hBm];right;right;right;right;trivial
            · simp only [hbM,↓reduceIte,hBb,hPb_eq];right;right;right;left;ext x;simp [or_comm]
          · rcases huniv3 t with rfl | rfl | rfl
            · rw [hPa_eq,mem_singleton] at hpt;subst hpt;exact Or.inl rfl
            · rw [hPm] at hpt;exact (notMem_empty _ hpt).elim
            · rw [hPb_eq,mem_singleton] at hpt;subst hpt;exact Or.inr (Or.inl rfl)
        · rintro (rfl | rfl | rfl | rfl | rfl)
          · exact Or.inr ⟨pa,⟨a,hPa_eq▸mem_singleton_self _⟩,rfl⟩
          · exact Or.inr ⟨pb,⟨b,hPb_eq▸mem_singleton_self _⟩,rfl⟩
          · exact Or.inl ⟨a,by simp only [haM,↓reduceIte,hBa,hPa_eq];ext x;simp [or_comm]⟩
          · exact Or.inl ⟨b,by simp only [hbM,↓reduceIte,hBb,hPb_eq];ext x;simp [or_comm]⟩
          · exact Or.inl ⟨m,by simp only [hmM,↓reduceIte,hBm]⟩
      have hφv : φ v=0:=by simp [φ]
      have hφpa : φ pa=1:=by simp [φ,hdisj_5]
      have hφpb : φ pb=2:=by simp [φ,hdisj_5,hdisj_5.2.2.1.symm]
      have hφam : φ (pEdge s(a,m))=3:=by simp [φ,hdisj_5]
      have hφbm : φ (pEdge s(b,m))=4:=by simp [φ,hdisj_5,hpe_ne.symm]
      refine Or.inr (Or.inr (Or.inl ⟨φ,?_,?_,?_⟩))
      · intro x hx y hy hxy
        rw [hV_eq] at hx hy;simp only [mem_coe,mem_insert,mem_singleton] at hx hy;rcases hx with rfl | rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl <;> simp only [hφv,hφpa,hφpb,hφam,hφbm] at hxy <;> first | rfl | exact absurd hxy (by decide)
      · rw [hV_eq];ext y
        simp only [stdH3,mem_image,mem_insert,mem_singleton];constructor
        · rintro ⟨x,rfl | rfl | rfl | rfl | rfl,rfl⟩ <;> simp [hφv,hφpa,hφpb,hφam,hφbm]
        · rintro (rfl | rfl | rfl | rfl | rfl)
          · exact ⟨v,Or.inl rfl,hφv⟩
          · exact ⟨pa,Or.inr (Or.inl rfl),hφpa⟩
          · exact ⟨pb,Or.inr (Or.inr (Or.inl rfl)),hφpb⟩
          · exact ⟨pEdge s(a,m),Or.inr (Or.inr (Or.inr (Or.inl rfl))),hφam⟩
          · exact ⟨pEdge s(b,m),Or.inr (Or.inr (Or.inr (Or.inr rfl))),hφbm⟩
      · rw [hE_eq];ext e
        simp only [stdH3,mem_image,mem_insert,mem_singleton];constructor
        · rintro ⟨f,rfl | rfl | rfl | rfl | rfl,rfl⟩ <;> simp [image_insert,image_singleton,hφv,hφpa,hφpb,hφam,hφbm]
        · rintro (rfl | rfl | rfl | rfl | rfl)
          · exact ⟨{v,pa},Or.inl rfl,by simp [image_insert,image_singleton,hφv,hφpa]⟩
          · exact ⟨{v,pb},Or.inr (Or.inl rfl),by simp [image_insert,image_singleton,hφv,hφpb]⟩
          · exact ⟨{pa,pEdge s(a,m)},Or.inr (Or.inr (Or.inl rfl)),by simp [image_insert,image_singleton,hφpa,hφam]⟩
          · exact ⟨{pb,pEdge s(b,m)},Or.inr (Or.inr (Or.inr (Or.inl rfl))),by simp [image_insert,image_singleton,hφpb,hφbm]⟩
          · exact ⟨{v,pEdge s(a,m),pEdge s(b,m)},Or.inr (Or.inr (Or.inr (Or.inr rfl))),by simp [image_insert,image_singleton,hφv,hφam,hφbm]⟩
    ·
      have hwlog : ∃ a' b' : Fin 3,a'≠m∧b'≠m∧a'≠b'∧T.Adj a' m∧T.Adj b' m∧(P a').card=1∧(P b').card=2∧B a'=insert (pEdge s(a',m)) (P a')∧B b'=insert (pEdge s(b',m)) (P b')∧B m={pEdge s(a',m),pEdge s(b',m)}∧a'∉M∧b'∉M∧(∀ t : Fin 3,t=a'∨t=m∨t=b'):=by
        have hca:=card_pos.mpr hPa_ne;have hcb:=card_pos.mpr hPb_ne;by_cases h1 : (P a).card=1
        · exact ⟨a,b,ham,hbm,hab,hadj_a,hadj_b,h1,by omega,hBa,hBb,hBm,haM,hbM,huniv3⟩
        · refine ⟨b,a,hbm,ham,hab.symm,hadj_b,hadj_a,by omega,by omega,hBb,hBa,?_,hbM,haM,fun t=>by rcases huniv3 t with rfl | rfl | rfl <;> tauto⟩
          rw [hBm];ext x;simp [or_comm]
      rcases hwlog with ⟨a',b',ha'm,hb'm,ha'b',hadj_a',hadj_b',hPa'1,hPb'2,hBa',hBb',hBm',ha'M,hb'M,huniv3'⟩
      rcases labeledTree_n2_card6 hp_inj hp_nev hv_notP hP_disj hp_notP hGV hGE
          ha'm hb'm ha'b' hadj_a' hadj_b' hPa'1 hPb'2 hPm hBa' hBb' hBm' ha'M hb'M huniv3' with hB | hC
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hB))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hC))))
  ·
    exfalso
    have hp2 : ∑ t : Fin 4,(P t).card=2:=by
      have h1 : G.verts.card=4+∑ t : Fin 4,(P t).card:=by simpa using hGV_card
      have h2 : 2<=∑ t : Fin 4,(P t).card:=hp_ge2;omega
    have hleaves_le2 : (Finset.univ.filter (fun t : Fin 4=>T.degree t=1)).card<=2:=by
      calc (Finset.univ.filter (fun t : Fin 4=>T.degree t=1)).card
          = ∑ _t∈Finset.univ.filter (fun t : Fin 4=>T.degree t=1),1:=by simp
        _<=∑ t∈Finset.univ.filter (fun t : Fin 4=>T.degree t=1),(P t).card:=sum_le_sum (fun t ht=>card_pos.mpr (hleaf_P t (by have:=(mem_filter.mp ht).2;omega)))
        _<=∑ t : Fin 4,(P t).card:=sum_le_sum_of_subset (filter_subset _ _)
        _=2:=hp2
    have hall_pos : ∀ t : Fin 4,1<=T.degree t:=hdeg_pos (by omega)
    have hsum6 : ∑ t : Fin 4,T.degree t=6:=hsum_deg
    have hdeg_le2 : ∀ t : Fin 4,T.degree t<=2:=by
      intro t;by_contra hgt;have hge3 : 3<=T.degree t:=by omega
      have hothers : ∑ s∈Finset.univ.erase t,T.degree s<=3:=by
        have h1:=add_sum_erase (Finset.univ : Finset (Fin 4)) (fun s=>T.degree s) (mem_univ t);change T.degree t+∑ s∈Finset.univ.erase t,T.degree s=∑ s : Fin 4,T.degree s at h1;rw [hsum6] at h1;omega
      have hall1 : ∀ s∈Finset.univ.erase t,T.degree s=1:=by
        intro s hs;by_contra hne;have hge2 : 2<=T.degree s:=by have:=hall_pos s;omega
        have hsub : ∑ u∈(Finset.univ.erase t).erase s,T.degree u>=2:=by
          have hc : ((Finset.univ.erase t).erase s).card=2:=by
            rw [card_erase_of_mem hs,card_erase_of_mem (mem_univ t)];decide
          calc 2=∑ _u∈(Finset.univ.erase t).erase s,1:=by simp [hc]
            _<=∑ u∈(Finset.univ.erase t).erase s,T.degree u:=sum_le_sum (fun u _=>hall_pos u)
        have hsplit:=add_sum_erase (Finset.univ.erase t) (fun u=>T.degree u) hs;omega
      have h3sub : Finset.univ.erase t⊆Finset.univ.filter (fun s : Fin 4=>T.degree s=1):=fun s hs=>mem_filter.mpr ⟨mem_univ s,hall1 s hs⟩;have h3card:=card_le_card h3sub;rw [card_erase_of_mem (mem_univ t)] at h3card;have : (Finset.univ : Finset (Fin 4)).card=4:=by decide
      omega
    have hleaves_eq2 : (Finset.univ.filter (fun t : Fin 4=>T.degree t=1)).card=2:=by
      have h1:=sum_filter_add_sum_filter_not (s:=(Finset.univ : Finset (Fin 4)))
        (p:=fun t=>T.degree t=1) (f:=fun t=>T.degree t)
      have hA : ∑ t∈Finset.univ.filter (fun t : Fin 4=>T.degree t=1),T.degree t =
          (Finset.univ.filter (fun t : Fin 4=>T.degree t=1)).card:=by
        rw [sum_congr rfl (fun t ht=>(mem_filter.mp ht).2)];simp
      have hB : ∑ t∈Finset.univ.filter (fun t : Fin 4=>¬ T.degree t=1),T.degree t =
          2*(Finset.univ.filter (fun t : Fin 4=>¬ T.degree t=1)).card:=by
        rw [sum_congr rfl (fun t ht=>show T.degree t=2 by have:=hall_pos t;have:=hdeg_le2 t;have:=(mem_filter.mp ht).2;omega)]
        simp [mul_comm]
      have hC : (Finset.univ.filter (fun t : Fin 4=>T.degree t=1)).card +
          (Finset.univ.filter (fun t : Fin 4=>¬ T.degree t=1)).card=4:=by
        rw [card_filter_add_card_filter_not];decide
      omega
    rcases card_eq_two.mp hleaves_eq2 with ⟨a,d,had,hL_eq⟩;have hamem : a∈Finset.univ.filter (fun t : Fin 4=>T.degree t=1):=hL_eq.symm▸mem_insert_self a {d};have hdmem : d∈Finset.univ.filter (fun t : Fin 4=>T.degree t=1):=hL_eq.symm▸mem_insert_of_mem (mem_singleton_self d);have hda : T.degree a=1:=(mem_filter.mp hamem).2;have hdd : T.degree d=1:=(mem_filter.mp hdmem).2;have hnb_a : (T.neighborFinset a).card=1:=by rw [SimpleGraph.card_neighborFinset_eq_degree,hda]
    rcases card_eq_one.mp hnb_a with ⟨b,hb_eq⟩;have hab : T.Adj a b:=(SimpleGraph.mem_neighborFinset T a b).mp (hb_eq▸mem_singleton_self b)
    have hbd : b≠d:=by
      intro h;subst h
      have hnb_b : T.neighborFinset b={a}:=by
        apply eq_of_subset_of_card_le
        · intro x hx
          have hcard1 : (T.neighborFinset b).card=1:=by rw [SimpleGraph.card_neighborFinset_eq_degree,hdd]
          rcases card_eq_one.mp hcard1 with ⟨y,hy⟩;have hay : a=y:=mem_singleton.mp (hy▸(SimpleGraph.mem_neighborFinset T b a).mpr hab.symm);exact mem_singleton.mpr ((mem_singleton.mp (hy▸hx)).trans hay.symm)
        · rw [card_singleton,SimpleGraph.card_neighborFinset_eq_degree,hdd]
      have hex_c : ∃ c : Fin 4,c≠a∧c≠b:=by
        have hlt : ({a,b} : Finset (Fin 4)).card < (Finset.univ : Finset (Fin 4)).card:=by
          rw [card_pair had];decide
        rcases exists_of_ssubset ((ssubset_univ_iff (s:=({a,b} : Finset (Fin 4)))).mpr (by
          intro h;rw [h] at hlt;exact lt_irrefl _ hlt)) with ⟨c,-,hc⟩
        exact ⟨c,fun h=>hc (h▸mem_insert_self _ _),fun h=>hc (h▸mem_insert_of_mem (mem_singleton_self _))⟩
      rcases hex_c with ⟨c,hca,hcb⟩;rcases hT.connected.preconnected a c with ⟨p⟩
      have hstay : ∀ {u w : Fin 4} (q : T.Walk u w),u∈({a,b} : Finset (Fin 4))->w∈({a,b} : Finset (Fin 4)):=by
        intro u w q;induction q with
        | nil=>exact id
        | @cons u v w huv _ ih =>
          intro hu;apply ih;simp only [mem_insert,mem_singleton] at hu ⊢;rcases hu with rfl | rfl
          · right;exact mem_singleton.mp (hb_eq▸(SimpleGraph.mem_neighborFinset T _ _).mpr huv)
          · left;exact mem_singleton.mp (hnb_b▸(SimpleGraph.mem_neighborFinset T _ _).mpr huv)
      have hc_in:=hstay p (mem_insert_self a {b});simp only [mem_insert,mem_singleton] at hc_in;exact hc_in.elim hca hcb
    have hdb : T.degree b=2:=by
      have hnotL : b∉Finset.univ.filter (fun t : Fin 4=>T.degree t=1):=by
        rw [hL_eq];simp [hab.ne.symm,hbd]
      have:=hall_pos b;have:=hdeg_le2 b;simp only [mem_filter,mem_univ,true_and] at hnotL;omega
    have hnb_d : (T.neighborFinset d).card=1:=by rw [SimpleGraph.card_neighborFinset_eq_degree,hdd]
    rcases card_eq_one.mp hnb_d with ⟨c,hc_eq⟩;have hdc : T.Adj d c:=(SimpleGraph.mem_neighborFinset T _ _).mp (hc_eq▸mem_singleton_self c)
    have hcb : c≠b:=by
      intro h;subst c
      have hnb_b : T.neighborFinset b={a,d}:=by
        apply eq_of_subset_of_card_le
        · intro x hx
          by_contra hnot
          have hsub : ({a,d,x} : Finset (Fin 4))⊆T.neighborFinset b:=by
            intro y hy;simp only [mem_insert,mem_singleton] at hy;rcases hy with rfl | rfl | rfl
            · exact (SimpleGraph.mem_neighborFinset T b y).mpr hab.symm
            · exact (SimpleGraph.mem_neighborFinset T b y).mpr hdc.symm
            · exact hx
          have h3 : ({a,d,x} : Finset (Fin 4)).card=3:=by
            have hax : a≠x:=fun h=>hnot (by rw [← h];exact mem_insert_self a {d});have hdx : d≠x:=fun h=>hnot (by rw [← h];exact mem_insert_of_mem (mem_singleton_self d));rw [card_insert_of_notMem (by simp [had,hax]),card_pair hdx]
          have:=card_le_card hsub;rw [h3,SimpleGraph.card_neighborFinset_eq_degree,hdb] at this;omega
        · rw [card_pair had,SimpleGraph.card_neighborFinset_eq_degree,hdb]
      have hex_e : ∃ e : Fin 4,e∉({a,b,d} : Finset (Fin 4)):=by
        have hlt : ({a,b,d} : Finset (Fin 4)).card < (Finset.univ : Finset (Fin 4)).card:=by
          have : ({a,b,d} : Finset (Fin 4)).card<=3:=by
            exact le_trans (card_insert_le a {b,d}) (Nat.add_le_add_right (le_trans (card_insert_le b {d}) (by simp)) 1)
          have hu4 : (Finset.univ : Finset (Fin 4)).card=4:=by decide
          omega
        rcases exists_of_ssubset ((ssubset_univ_iff (s:=({a,b,d} : Finset (Fin 4)))).mpr (by
          intro h;rw [h] at hlt;exact lt_irrefl _ hlt)) with ⟨e,-,he⟩
        exact ⟨e,he⟩
      rcases hex_e with ⟨e,he⟩;rcases hT.connected.preconnected b e with ⟨p⟩
      have hstay : ∀ {u w : Fin 4} (q : T.Walk u w),u∈({a,b,d} : Finset (Fin 4))->w∈({a,b,d} : Finset (Fin 4)):=by
        intro u w q;induction q with
        | nil=>exact id
        | @cons u v w huv _ ih =>
          intro hu;apply ih;simp only [mem_insert,mem_singleton] at hu ⊢;rcases hu with rfl | rfl | rfl
          · right;left;exact mem_singleton.mp (hb_eq▸(SimpleGraph.mem_neighborFinset T _ _).mpr huv)
          · have hv:=hnb_b▸(SimpleGraph.mem_neighborFinset T _ _).mpr huv
            simp only [mem_insert,mem_singleton] at hv;rcases hv with rfl | rfl;exact Or.inl rfl;exact Or.inr (Or.inr rfl)
          · right;left;exact mem_singleton.mp (hc_eq▸(SimpleGraph.mem_neighborFinset T _ _).mpr huv)
      exact he (hstay p (mem_insert_of_mem (mem_insert_self _ _)))
    have hca : c≠a:=by
      intro h;subst h;have:=mem_singleton.mp (hb_eq▸(SimpleGraph.mem_neighborFinset T _ _).mpr hdc.symm);exact hbd this.symm
    have hbc : T.Adj b c:=by
      have her : (T.neighborFinset b).erase a |>.Nonempty:=card_pos.mp (by rw [card_erase_of_mem ((SimpleGraph.mem_neighborFinset T b a).mpr hab.symm),SimpleGraph.card_neighborFinset_eq_degree,hdb];omega)
      rcases her with ⟨y,hy⟩;have hya : y≠a:=(mem_erase.mp hy).1;have hby : T.Adj b y:=(SimpleGraph.mem_neighborFinset T _ _).mp (mem_of_mem_erase hy);have hyb : y≠b:=hby.ne.symm
      have hyd : y≠d:=by
        intro h;subst h;exact hcb (mem_singleton.mp (hc_eq▸(SimpleGraph.mem_neighborFinset T _ _).mpr hby.symm)).symm
      have hyc : y=c:=by
        have h4 : ({a,b,c,d} : Finset (Fin 4)).card=4:=by
          rw [card_insert_of_notMem (by simp [hab.ne,hca.symm,had]),card_insert_of_notMem (by simp [hcb.symm,hbd]),card_pair hdc.ne.symm]
        have hU:=eq_univ_of_card ({a,b,c,d} : Finset (Fin 4)) (by simpa using h4)
        have : y∈({a,b,c,d} : Finset (Fin 4)):=hU▸mem_univ y;simp only [mem_insert,mem_singleton] at this;rcases this with rfl | rfl | rfl | rfl
        · exact (hya rfl).elim
        · exact (hyb rfl).elim
        · rfl
        · exact (hyd rfl).elim
      exact hyc▸hby
    have hσa : σ a=true:=hσ_P a (hleaf_P a (by omega))
    have hσd : σ d=true:=hσ_P d (hleaf_P d (by omega))
    have h1:=hσ_adj a b hab;have h2:=hσ_adj b c hbc;have h3:=hσ_adj c d hdc.symm;rw [hσa] at h1;rw [hσd] at h3;cases hb : σ b <;> cases hc : σ c <;> rw [hb] at h1 h2 <;> rw [hc] at h2 h3 <;> first | exact h1 rfl | exact h2 rfl | exact h3 rfl
lemma inC2_order_le_five {G : Hypergraph} (hG : InC2 G) (hcard : G.verts.card<=5) :
    HypergraphIso G stdC3∨HypergraphIso G stdW4∨HypergraphIso G stdC5 ∨
    HypergraphIso G stdW5∨HypergraphIso G stdH3:=by
  have hstart : IsStartingHypergraph G:=by
    rcases inC2_starting_or_two_high_deg hG with hs | ⟨u,hu,w,hw,huw,hdu,hdw⟩
    · exact hs
    · exfalso
      rcases inC2_decompose_of_two_high_deg hG hu hw huw hdu hdw with
        ⟨G₁,G₂,hG1,hG2,-,-,e,v,A,S,hsplit,hadm⟩
      have hc1 : 3<=G₁.verts.card:=critical_card_ge (by omega) hG1.1
      have hc2 : 3<=G₂.verts.card:=critical_card_ge (by omega) hG2.1
      have hsum:=toftSplit_card_sum hsplit;have h1eq : G₁.verts.card=3:=by omega
      have h2eq : G₂.verts.card=3:=by omega
      have hdeg2_of_3 : ∀ H : Hypergraph,InC2 H->H.verts.card=3->∀ x∈H.verts,vertexDeg H x=2:=by
        intro H hH hc3 x hx;have hge:=critical_deg_ge (by omega) hH.1 hx
        have hle : vertexDeg H x<=2:=by
          have hEc:=inC2_card_eq H hH;by_contra hgt
          have h3 : vertexDeg H x=3:=by
            have hle3 : vertexDeg H x<=H.edges.card:=card_le_card (filter_subset _ _);omega
          have hall : ∀ f∈H.edges,x∈f:=by
            have heq : H.edges.filter (fun f=>x∈f)=H.edges:=eq_of_subset_of_card_le (filter_subset _ _) (by unfold vertexDeg at h3;omega)
            intro f hf;have hf' : f∈H.edges.filter (fun f=>x∈f):=heq.symm▸hf;exact (mem_filter.mp hf').2
          apply hH.1.1
          refine ⟨fun y=>if y=x then 0 else 1,fun f hf => ?_⟩
          have hxf : x∈f:=hall f hf;have hcardf:=H.edge_card f hf;have her : 0 < (f.erase x).card:=by rw [card_erase_of_mem hxf];omega
          rcases card_pos.mp her with ⟨y,hy⟩;exact ⟨x,hxf,y,mem_of_mem_erase hy,by simp [(mem_erase.mp hy).1]⟩
        omega
      have hdeg:=toftSplit_vertexDeg hsplit;have hinter : (S 0∩S 1).card<=1:=admissible_inter_card_le_one hsplit.2.2.1 (hsplit.2.2.2.2.2.2.2.1 0).2 (hsplit.2.2.2.2.2.2.2.1 1).2 hadm
      have hmem_inter : ∀ x∈G.verts,3<=vertexDeg G x->x∈S 0∩S 1:=by
        intro x hx hdx;rw [hsplit.2.2.2.2.2.2.2.2.2.1] at hx;rcases mem_union.mp hx with hx1 | hx2
        · rw [hdeg.1 x hx1,hdeg2_of_3 G₁ hG1 h1eq x hx1] at hdx
          by_contra hnot;simp [hnot] at hdx
        · rw [hdeg.2 x hx2,hdeg2_of_3 G₂ hG2 h2eq x (mem_of_mem_erase hx2)] at hdx
          omega
      have h2le : 2<=(S 0∩S 1).card:=by
        have hsub : ({u,w} : Finset ℕ)⊆S 0∩S 1:=by
          intro x hx;simp only [mem_insert,mem_singleton] at hx;rcases hx with rfl | rfl
          · exact hmem_inter x hu hdu
          · exact hmem_inter x hw hdw
        exact le_trans (by rw [card_pair huw]) (card_le_card hsub)
      omega
  rcases hstart with hC | hLT
  · rcases oddCycle_iso_std hC with ⟨r,hr,hiso⟩
    have hc:=(iso_card_eq hiso).1;have hrange : (stdOddCycle r hr).verts.card=2*r+1:=card_range _;have hr_le : r=1∨r=2:=by omega
    rcases hr_le with rfl | rfl
    · exact Or.inl (iso_trans (iso_symm hiso) stdOddCycle_1_iso_stdC3)
    · exact Or.inr (Or.inr (Or.inl (iso_trans (iso_symm hiso) stdOddCycle_2_iso_stdC5)))
  · rcases labeledTree_small_classification hLT (by omega) with h | h | h | h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    · exfalso;have:=(iso_card_eq h).1;have h6 : typeA.verts.card=6:=(by decide);omega
    · exfalso;have:=(iso_card_eq h).1;have h6 : typeB.verts.card=6:=(by decide);omega
    · exfalso;have:=(iso_card_eq h).1;have h6 : typeC.verts.card=6:=(by decide);omega
lemma isHajosJoin_symm {G₁ G₂ G : Hypergraph} (hj : IsHajosJoin G₁ G₂ G) :
    IsHajosJoin G₂ G₁ G:=by
  rcases hj with ⟨hdisj,e₁,e₂,v₁,v₂,z,inclZ,he₁,he₂,hv₁,hv₂,hz1,hz2,hGV,hGE⟩;refine ⟨hdisj.symm,e₂,e₁,v₂,v₁,z,inclZ,he₂,he₁,hv₂,hv₁,hz2,hz1,?_,?_⟩
  · rw [hGV,union_comm]
  · rw [hGE,union_comm (e₂.erase v₂) (e₁.erase v₁),union_comm ((G₂.edges.erase e₂).image _)]
def stdW4Shift : Hypergraph where
  verts:={3,4,5,6}
  edges:={{3,4},{3,5},{3,6},{4,5,6}}
  edge_sub:=by decide
  edge_card:=by decide
lemma stdW4_iso_shift : HypergraphIso stdW4 stdW4Shift:=⟨fun x=>x+3,by intro x _ y _ h;dsimp only at h;omega,by decide,by decide⟩
def hajosConcreteEdges (G₁ G₂ : Hypergraph) (e₁ e₂ : Finset ℕ) (v₁ v₂ z : ℕ) (inclZ : Bool) :
    Finset (Finset ℕ) :=
  let repl₁ : Finset ℕ → Finset ℕ := fun f=>if v₁∈f then insert z (f.erase v₁) else f
  let repl₂ : Finset ℕ → Finset ℕ := fun f=>if v₂∈f then insert z (f.erase v₂) else f
  let eStar : Finset ℕ := (e₁.erase v₁)∪(e₂.erase v₂)
  let eNew : Finset ℕ := if inclZ then insert z eStar else eStar
  insert eNew (((G₁.edges.erase e₁).image repl₁)∪((G₂.edges.erase e₂).image repl₂))
def hajosConcreteVerts (G₁ G₂ : Hypergraph) (v₁ v₂ z : ℕ) : Finset ℕ := insert z ((G₁.verts.erase v₁)∪(G₂.verts.erase v₂))
def mapToD (w₁ u₁ r₁ _r₂ x : ℕ) : ℕ :=
  if x=w₁ then 0 else if x=3 then 1 else if x=7 then 2
  else if x=u₁ then 3 else if x=r₁ then 4 else 5
def mapToE (w₁ u₁ r₁ r₂ x : ℕ) : ℕ :=
  if x=w₁ then 0 else if x=3 then 1 else if x=u₁ then 2
  else if x=r₁ then 3 else if x=r₂ then 4 else 5
lemma hajos_C3_W4_iso_D_or_E {G₁ G₂ G : Hypergraph}
    (h1 : HypergraphIso G₁ stdC3) (h2 : HypergraphIso G₂ stdW4)
    (hj : IsHajosJoin G₁ G₂ G)
    (hdeg2 : 2<=(G.verts.filter (fun x=>3<=vertexDeg G x)).card) :
    HypergraphIso G typeD∨HypergraphIso G typeE:=by
  have h2' : HypergraphIso G₂ stdW4Shift:=iso_trans h2 stdW4_iso_shift;rcases h1 with ⟨φ₁,hφ1_inj,hφ1V,hφ1E⟩;rcases h2' with ⟨φ₂,hφ2_inj,hφ2V,hφ2E⟩;rcases hj with ⟨hdisj,e₁,e₂,v₁,v₂,z,inclZ,he₁,he₂,hv₁,hv₂,hz1,hz2,hGV,hGE⟩;set e₁':=e₁.image φ₁;set e₂':=e₂.image φ₂;set v₁' := φ₁ v₁;set v₂' := φ₂ v₂;have he1' : e₁'∈stdC3.edges:=hφ1E▸mem_image_of_mem _ he₁;have he2' : e₂'∈stdW4Shift.edges:=hφ2E▸mem_image_of_mem _ he₂;have hv1' : v₁'∈e₁':=mem_image_of_mem _ hv₁;have hv2' : v₂'∈e₂':=mem_image_of_mem _ hv₂
  let ψ : ℕ → ℕ := fun x =>
    if x=z then 7 else if x∈G₁.verts then φ₁ x else φ₂ x
  have hdisj_C3_W4 : Disjoint stdC3.verts stdW4Shift.verts:=by decide
  have h7_not1 : 7∉stdC3.verts:=by decide
  have h7_not2 : 7∉stdW4Shift.verts:=by decide
  have hψ_inj : Set.InjOn ψ (G.verts : Set ℕ):=by
    intro x hx y hy hxy;rw [hGV] at hx hy;rcases mem_insert.mp hx with rfl | hx12 <;> rcases mem_insert.mp hy with rfl | hy12
    · rfl
    · rcases mem_union.mp hy12 with hy1 | hy2
      · have hyx : y≠x:=fun h=>hz1 (h▸hy1)
        simp only [ψ,↓reduceIte,hyx,mem_of_mem_erase hy1] at hxy;exact (h7_not1 (hxy.symm▸(hφ1V▸mem_image_of_mem φ₁ (mem_of_mem_erase hy1)))).elim
      · have hyx : y≠x:=fun h=>hz2 (h▸hy2)
        have hynot1 : y∉G₁.verts:=fun h=>disjoint_left.mp hdisj h (mem_of_mem_erase hy2);simp only [ψ,↓reduceIte,hyx,hynot1] at hxy;exact (h7_not2 (hxy.symm▸(hφ2V▸mem_image_of_mem φ₂ (mem_of_mem_erase hy2)))).elim
    · rcases mem_union.mp hx12 with hx1 | hx2
      · have hxy' : x≠y:=fun h=>hz1 (h▸hx1)
        simp only [ψ,↓reduceIte,hxy',mem_of_mem_erase hx1] at hxy;exact (h7_not1 (hxy▸(hφ1V▸mem_image_of_mem φ₁ (mem_of_mem_erase hx1)))).elim
      · have hxy' : x≠y:=fun h=>hz2 (h▸hx2)
        have hxnot1 : x∉G₁.verts:=fun h=>disjoint_left.mp hdisj h (mem_of_mem_erase hx2);simp only [ψ,↓reduceIte,hxy',hxnot1] at hxy;exact (h7_not2 (hxy▸(hφ2V▸mem_image_of_mem φ₂ (mem_of_mem_erase hx2)))).elim
    · rcases mem_union.mp hx12 with hx1 | hx2 <;> rcases mem_union.mp hy12 with hy1 | hy2
      · have hxz : x≠z:=fun h=>hz1 (h▸hx1)
        have hyz : y≠z:=fun h=>hz1 (h▸hy1);simp only [ψ,hxz,hyz,↓reduceIte,mem_of_mem_erase hx1,mem_of_mem_erase hy1] at hxy;exact hφ1_inj (mem_of_mem_erase hx1) (mem_of_mem_erase hy1) hxy
      · have hxz : x≠z:=fun h=>hz1 (h▸hx1)
        have hyz : y≠z:=fun h=>hz2 (h▸hy2);have hynot1 : y∉G₁.verts:=fun h=>disjoint_left.mp hdisj h (mem_of_mem_erase hy2);simp only [ψ,hxz,hyz,↓reduceIte,mem_of_mem_erase hx1,hynot1] at hxy
        exact (disjoint_left.mp hdisj_C3_W4
          (hφ1V▸mem_image_of_mem φ₁ (mem_of_mem_erase hx1))
          (hxy▸hφ2V▸mem_image_of_mem φ₂ (mem_of_mem_erase hy2))).elim
      · have hxz : x≠z:=fun h=>hz2 (h▸hx2)
        have hyz : y≠z:=fun h=>hz1 (h▸hy1);have hxnot1 : x∉G₁.verts:=fun h=>disjoint_left.mp hdisj h (mem_of_mem_erase hx2);simp only [ψ,hxz,hyz,↓reduceIte,hxnot1,mem_of_mem_erase hy1] at hxy
        exact (disjoint_left.mp hdisj_C3_W4
          (hφ1V▸mem_image_of_mem φ₁ (mem_of_mem_erase hy1))
          (hxy.symm▸hφ2V▸mem_image_of_mem φ₂ (mem_of_mem_erase hx2))).elim
      · have hxz : x≠z:=fun h=>hz2 (h▸hx2)
        have hyz : y≠z:=fun h=>hz2 (h▸hy2);have hxnot1 : x∉G₁.verts:=fun h=>disjoint_left.mp hdisj h (mem_of_mem_erase hx2);have hynot1 : y∉G₁.verts:=fun h=>disjoint_left.mp hdisj h (mem_of_mem_erase hy2);simp only [ψ,hxz,hyz,↓reduceIte,hxnot1,hynot1] at hxy;exact hφ2_inj (mem_of_mem_erase hx2) (mem_of_mem_erase hy2) hxy
  have hψV : G.verts.image ψ = hajosConcreteVerts stdC3 stdW4Shift v₁' v₂' 7:=by
    rw [hGV,image_insert,image_union];have hψz : ψ z=7:=by simp [ψ]
    rw [hψz];unfold hajosConcreteVerts;congr 1;congr 1
    · rw [← hφ1V];ext y;simp only [mem_image,mem_erase]
      constructor
      · rintro ⟨x,⟨hxv,hxV⟩,rfl⟩
        have hxz : x≠z:=fun h=>hz1 (mem_erase.mpr ⟨hxv,hxV⟩ |> fun hm=>h▸hm);simp only [ψ,hxz,hxV,↓reduceIte];exact ⟨fun h=>hxv (hφ1_inj hxV (G₁.edge_sub e₁ he₁ hv₁) h),x,hxV,rfl⟩
      · rintro ⟨hyv,x,hxV,rfl⟩
        have hxv : x≠v₁:=fun h=>hyv (h▸rfl);have hxz : x≠z:=fun h=>hz1 (h▸mem_erase.mpr ⟨hxv,hxV⟩);exact ⟨x,⟨hxv,hxV⟩,by simp [ψ,hxz,hxV]⟩
    · rw [← hφ2V];ext y;simp only [mem_image,mem_erase]
      constructor
      · rintro ⟨x,⟨hxv,hxV⟩,rfl⟩
        have hxz : x≠z:=fun h=>hz2 (h▸mem_erase.mpr ⟨hxv,hxV⟩);have hxnot1 : x∉G₁.verts:=fun h=>disjoint_left.mp hdisj h hxV;simp only [ψ,hxz,hxnot1,↓reduceIte];exact ⟨fun h=>hxv (hφ2_inj hxV (G₂.edge_sub e₂ he₂ hv₂) h),x,hxV,rfl⟩
      · rintro ⟨hyv,x,hxV,rfl⟩
        have hxv : x≠v₂:=fun h=>hyv (h▸rfl);have hxz : x≠z:=fun h=>hz2 (h▸mem_erase.mpr ⟨hxv,hxV⟩);have hxnot1 : x∉G₁.verts:=fun h=>disjoint_left.mp hdisj h hxV;exact ⟨x,⟨hxv,hxV⟩,by simp [ψ,hxz,hxnot1]⟩
  have hψE : G.edges.image (fun f=>f.image ψ)=hajosConcreteEdges stdC3 stdW4Shift e₁' e₂' v₁' v₂' 7 inclZ:=by
    have himg1_er : ∀ f : Finset ℕ,f⊆G₁.verts->(f.erase v₁).image ψ = (f.image φ₁).erase v₁':=by
      intro f hf;ext y;simp only [mem_image,mem_erase];constructor
      · rintro ⟨x,⟨hxv,hxf⟩,rfl⟩
        have hxV : x∈G₁.verts:=hf hxf;have hxz : x≠z:=fun h=>hz1 (h▸mem_erase.mpr ⟨hxv,hxV⟩);simp only [ψ,hxz,hxV,↓reduceIte];exact ⟨fun h=>hxv (hφ1_inj hxV (G₁.edge_sub e₁ he₁ hv₁) h),x,hxf,rfl⟩
      · rintro ⟨hyv,x,hxf,rfl⟩
        have hxV : x∈G₁.verts:=hf hxf;have hxv : x≠v₁:=fun h=>hyv (h▸rfl);have hxz : x≠z:=fun h=>hz1 (h▸mem_erase.mpr ⟨hxv,hxV⟩);exact ⟨x,⟨hxv,hxf⟩,by simp [ψ,hxz,hxV]⟩
    have himg2_er : ∀ f : Finset ℕ,f⊆G₂.verts->(f.erase v₂).image ψ = (f.image φ₂).erase v₂':=by
      intro f hf;ext y;simp only [mem_image,mem_erase];constructor
      · rintro ⟨x,⟨hxv,hxf⟩,rfl⟩
        have hxV : x∈G₂.verts:=hf hxf;have hxz : x≠z:=fun h=>hz2 (h▸mem_erase.mpr ⟨hxv,hxV⟩);have hxnot1 : x∉G₁.verts:=fun h=>disjoint_left.mp hdisj h hxV;simp only [ψ,hxz,hxnot1,↓reduceIte];exact ⟨fun h=>hxv (hφ2_inj hxV (G₂.edge_sub e₂ he₂ hv₂) h),x,hxf,rfl⟩
      · rintro ⟨hyv,x,hxf,rfl⟩
        have hxV : x∈G₂.verts:=hf hxf;have hxv : x≠v₂:=fun h=>hyv (h▸rfl);have hxz : x≠z:=fun h=>hz2 (h▸mem_erase.mpr ⟨hxv,hxV⟩);have hxnot1 : x∉G₁.verts:=fun h=>disjoint_left.mp hdisj h hxV;exact ⟨x,⟨hxv,hxf⟩,by simp [ψ,hxz,hxnot1]⟩
    have hψz : ψ z=7:=by simp [ψ]
    rw [hGE,image_insert,image_union];unfold hajosConcreteEdges;dsimp only;congr 1
    · cases inclZ <;> simp [image_insert,image_union,hψz,himg1_er e₁ (G₁.edge_sub e₁ he₁),himg2_er e₂ (G₂.edge_sub e₂ he₂),e₁',e₂']
    · congr 1
      · rw [← hφ1E];ext g;simp only [mem_image,mem_erase]
        constructor
        · rintro ⟨_,⟨f,⟨hfne,hfE⟩,rfl⟩,rfl⟩
          have hfne' : f.image φ₁≠e₁':=by
            intro heq;apply hfne;ext a;constructor
            · intro ha
              rcases mem_image.mp (heq▸mem_image_of_mem φ₁ ha) with ⟨b,hb,hba⟩;exact hφ1_inj (G₁.edge_sub e₁ he₁ hb) (G₁.edge_sub f hfE ha) hba▸hb
            · intro ha
              have ha' : φ₁ a∈e₁':=mem_image_of_mem φ₁ ha;rcases mem_image.mp (heq.symm▸ha') with ⟨b,hb,hba⟩;exact hφ1_inj (G₁.edge_sub f hfE hb) (G₁.edge_sub e₁ he₁ ha) hba▸hb
          refine ⟨f.image φ₁,⟨hfne',f,hfE,rfl⟩,?_⟩
          by_cases hv : v₁∈f
          · have hv' : v₁'∈f.image φ₁:=mem_image_of_mem φ₁ hv
            simp only [hv,hv',↓reduceIte,image_insert,hψz,himg1_er f (G₁.edge_sub f hfE)]
          · have hv' : v₁'∉f.image φ₁:=fun h=>by
              rcases mem_image.mp h with ⟨b,hbf,hbv⟩;exact hv (hφ1_inj (G₁.edge_sub f hfE hbf) (G₁.edge_sub e₁ he₁ hv₁) hbv▸hbf)
            simp only [hv,hv',↓reduceIte];have:=himg1_er f (G₁.edge_sub f hfE);rw [erase_eq_of_notMem hv,erase_eq_of_notMem hv'] at this;exact this.symm
        · rintro ⟨_,⟨hfne',f,hfE,rfl⟩,rfl⟩
          have hfne : f≠e₁:=fun h=>hfne' (h▸rfl);refine ⟨if v₁∈f then insert z (f.erase v₁) else f,⟨f,⟨hfne,hfE⟩,rfl⟩,?_⟩;by_cases hv : v₁∈f
          · have hv' : v₁'∈f.image φ₁:=mem_image_of_mem φ₁ hv
            simp only [hv,hv',↓reduceIte,image_insert,hψz,himg1_er f (G₁.edge_sub f hfE)]
          · have hv' : v₁'∉f.image φ₁:=fun h=>by
              rcases mem_image.mp h with ⟨b,hbf,hbv⟩;exact hv (hφ1_inj (G₁.edge_sub f hfE hbf) (G₁.edge_sub e₁ he₁ hv₁) hbv▸hbf)
            simp only [hv,hv',↓reduceIte];have:=himg1_er f (G₁.edge_sub f hfE);rwa [erase_eq_of_notMem hv,erase_eq_of_notMem hv'] at this
      · rw [← hφ2E];ext g;simp only [mem_image,mem_erase]
        constructor
        · rintro ⟨_,⟨f,⟨hfne,hfE⟩,rfl⟩,rfl⟩
          have hfne' : f.image φ₂≠e₂':=by
            intro heq;apply hfne;ext a;constructor
            · intro ha
              rcases mem_image.mp (heq▸mem_image_of_mem φ₂ ha) with ⟨b,hb,hba⟩;exact hφ2_inj (G₂.edge_sub e₂ he₂ hb) (G₂.edge_sub f hfE ha) hba▸hb
            · intro ha
              have ha' : φ₂ a∈e₂':=mem_image_of_mem φ₂ ha;rcases mem_image.mp (heq.symm▸ha') with ⟨b,hb,hba⟩;exact hφ2_inj (G₂.edge_sub f hfE hb) (G₂.edge_sub e₂ he₂ ha) hba▸hb
          refine ⟨f.image φ₂,⟨hfne',f,hfE,rfl⟩,?_⟩
          by_cases hv : v₂∈f
          · have hv' : v₂'∈f.image φ₂:=mem_image_of_mem φ₂ hv
            simp only [hv,hv',↓reduceIte,image_insert,hψz,himg2_er f (G₂.edge_sub f hfE)]
          · have hv' : v₂'∉f.image φ₂:=fun h=>by
              rcases mem_image.mp h with ⟨b,hbf,hbv⟩;exact hv (hφ2_inj (G₂.edge_sub f hfE hbf) (G₂.edge_sub e₂ he₂ hv₂) hbv▸hbf)
            simp only [hv,hv',↓reduceIte];have:=himg2_er f (G₂.edge_sub f hfE);rw [erase_eq_of_notMem hv,erase_eq_of_notMem hv'] at this;exact this.symm
        · rintro ⟨_,⟨hfne',f,hfE,rfl⟩,rfl⟩
          have hfne : f≠e₂:=fun h=>hfne' (h▸rfl);refine ⟨if v₂∈f then insert z (f.erase v₂) else f,⟨f,⟨hfne,hfE⟩,rfl⟩,?_⟩;by_cases hv : v₂∈f
          · have hv' : v₂'∈f.image φ₂:=mem_image_of_mem φ₂ hv
            simp only [hv,hv',↓reduceIte,image_insert,hψz,himg2_er f (G₂.edge_sub f hfE)]
          · have hv' : v₂'∉f.image φ₂:=fun h=>by
              rcases mem_image.mp h with ⟨b,hbf,hbv⟩;exact hv (hφ2_inj (G₂.edge_sub f hfE hbf) (G₂.edge_sub e₂ he₂ hv₂) hbv▸hbf)
            simp only [hv,hv',↓reduceIte];have:=himg2_er f (G₂.edge_sub f hfE);rwa [erase_eq_of_notMem hv,erase_eq_of_notMem hv'] at this
  let H : Hypergraph :=
    { verts:=hajosConcreteVerts stdC3 stdW4Shift v₁' v₂' 7
      edges:=hajosConcreteEdges stdC3 stdW4Shift e₁' e₂' v₁' v₂' 7 inclZ
      edge_sub:=fun f hf=>by
        rw [← hψE] at hf;rcases mem_image.mp hf with ⟨g,hg,rfl⟩;rw [← hψV];exact image_subset_image (G.edge_sub g hg)
      edge_card:=fun f hf=>by
        rw [← hψE] at hf;rcases mem_image.mp hf with ⟨g,hg,rfl⟩;rw [card_image_of_injOn (hψ_inj.mono (G.edge_sub g hg))];exact G.edge_card g hg }
  have hGH : HypergraphIso G H:=⟨ψ,hψ_inj,hψV,hψE⟩
  have hHdeg2 : 2<=(H.verts.filter (fun y=>3<=(H.edges.filter (fun f=>y∈f)).card)).card:=by
    have hfilt : H.verts.filter (fun y=>3<=(H.edges.filter (fun f=>y∈f)).card) =
        (G.verts.filter (fun x=>3<=vertexDeg G x)).image ψ := by
      ext y;simp only [mem_filter,mem_image]
      constructor
      · rintro ⟨hyH,hdy⟩
        have hyV : y∈G.verts.image ψ := hψV.symm▸hyH;rcases mem_image.mp hyV with ⟨x,hxV,rfl⟩;have hdeq:=iso_preserves_vertexDeg (H:=H) hψ_inj hψE hxV;exact ⟨x,⟨hxV,hdeq▸hdy⟩,rfl⟩
      · rintro ⟨x,⟨hxV,hdx⟩,rfl⟩
        have hdeq:=iso_preserves_vertexDeg (H:=H) hψ_inj hψE hxV;exact ⟨by change ψ x∈hajosConcreteVerts _ _ _ _ _;rw [← hψV];exact mem_image_of_mem ψ hxV,by change 3<=vertexDeg H (ψ x);rw [hdeq];exact hdx⟩
    rw [hfilt,card_image_of_injOn (hψ_inj.mono (filter_subset _ _))];exact hdeg2
  have hdec : ∀ e₁'∈stdC3.edges,∀ e₂'∈stdW4Shift.edges,∀ v₁'∈e₁',∀ v₂'∈e₂',∀ inclZ : Bool,let V:=hajosConcreteVerts stdC3 stdW4Shift v₁' v₂' 7
      let E:=hajosConcreteEdges stdC3 stdW4Shift e₁' e₂' v₁' v₂' 7 inclZ
      2<=(V.filter (fun y=>3<=(E.filter (fun f=>y∈f)).card)).card →
      ∃ w₁∈stdC3.verts,∃ u₁∈stdC3.verts,∃ r₁∈stdW4Shift.verts,∃ r₂∈stdW4Shift.verts,((V.image (mapToD w₁ u₁ r₁ r₂)=typeD.verts∧E.image (fun f=>f.image (mapToD w₁ u₁ r₁ r₂))=typeD.edges∧∀ x∈V,∀ y∈V,mapToD w₁ u₁ r₁ r₂ x=mapToD w₁ u₁ r₁ r₂ y->x=y)∨(V.image (mapToE w₁ u₁ r₁ r₂)=typeE.verts∧E.image (fun f=>f.image (mapToE w₁ u₁ r₁ r₂))=typeE.edges∧∀ x∈V,∀ y∈V,mapToE w₁ u₁ r₁ r₂ x=mapToE w₁ u₁ r₁ r₂ y->x=y)):=by decide
  rcases hdec e₁' he1' e₂' he2' v₁' hv1' v₂' hv2' inclZ hHdeg2 with
    ⟨w₁,-,u₁,-,r₁,-,r₂,-,⟨hDV,hDE,hDinj⟩ | ⟨hEV,hEE,hEinj⟩⟩
  · exact Or.inl (iso_trans hGH ⟨mapToD w₁ u₁ r₁ r₂,fun x hx y hy hxy=>hDinj x hx y hy hxy,hDV,hDE⟩)
  · exact Or.inr (iso_trans hGH ⟨mapToE w₁ u₁ r₁ r₂,fun x hx y hy hxy=>hEinj x hx y hy hxy,hEV,hEE⟩)
lemma inC2_order_six {G : Hypergraph} (hG : InC2 G) (hcard : G.verts.card=6) :
    HypergraphIso G typeA∨HypergraphIso G typeB∨HypergraphIso G typeC ∨
    HypergraphIso G typeD∨HypergraphIso G typeE:=by
  rcases inC2_starting_or_two_high_deg hG with hstart | ⟨u,hu,w,hw,huw,hdu,hdw⟩
  · rcases hstart with hC | hLT
    · exfalso
      rcases oddCycle_iso_std hC with ⟨r,hr,hiso⟩;have:=(iso_card_eq hiso).1;rw [show (stdOddCycle r hr).verts.card=2*r+1 from card_range _] at this;omega
    · rcases labeledTree_small_classification hLT (by omega) with h | h | h | h | h | h
      · exfalso;have:=(iso_card_eq h).1;have h4 : stdW4.verts.card=4:=(by decide);omega
      · exfalso;have:=(iso_card_eq h).1;have h5 : stdW5.verts.card=5:=(by decide);omega
      · exfalso;have:=(iso_card_eq h).1;have h5 : stdH3.verts.card=5:=(by decide);omega
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
  · rcases inC2_decompose_of_two_high_deg hG hu hw huw hdu hdw with
      ⟨G₁,G₂,hG1,hG2,-,-,e,v,A,S,hsplit,hadm⟩
    have hc1 : 3<=G₁.verts.card:=critical_card_ge (by omega) hG1.1
    have hc2 : 3<=G₂.verts.card:=critical_card_ge (by omega) hG2.1
    have hsum:=toftSplit_card_sum hsplit
    have hdeg2 : 2<=(G.verts.filter (fun x=>3<=vertexDeg G x)).card:=by
      have hsub : ({u,w} : Finset ℕ)⊆G.verts.filter (fun x=>3<=vertexDeg G x):=by
        intro x hx;simp only [mem_insert,mem_singleton] at hx;rcases hx with rfl | rfl
        · exact mem_filter.mpr ⟨hu,hdu⟩
        · exact mem_filter.mpr ⟨hw,hdw⟩
      exact le_trans (by rw [card_pair huw]) (card_le_card hsub)
    have hsing : (S 0).card=1∨(S 1).card=1:=by
      by_contra hnot;push Not at hnot
      have hge0 : 2<=(S 0).card:=by have:=card_pos.mpr (hsplit.2.2.2.2.2.2.2.1 0).1;omega
      have hge1 : 2<=(S 1).card:=by have:=card_pos.mpr (hsplit.2.2.2.2.2.2.2.1 1).1;omega
      have hinter:=admissible_inter_card_le_one hsplit.2.2.1 (hsplit.2.2.2.2.2.2.2.1 0).2 (hsplit.2.2.2.2.2.2.2.1 1).2 hadm
      have hcov : S 0∪S 1=e:=by
        rw [← hsplit.2.2.2.2.2.2.2.2.1];ext x;simp [Fin.exists_fin_two]
      have he3 : 3<=e.card:=by
        have:=card_union_add_card_inter (S 0) (S 1);rw [hcov] at this;omega
      rcases inC2_order_le_five hG1 (by omega) with hC3 | hW4 | hC5 | hW5 | hH3
      · rcases hC3 with ⟨φ,hφinj,hφV,hφE⟩
        have he' : e.image φ ∈ stdC3.edges:=hφE▸mem_image_of_mem _ hsplit.2.2.1;have hce : (e.image φ).card=e.card:=card_image_of_injOn (hφinj.mono (G₁.edge_sub e hsplit.2.2.1));have hle2 : ∀ f∈stdC3.edges,f.card<=2:=by decide
        have:=hle2 _ he';omega
      · rcases hW4 with ⟨φ,hφinj,hφV,hφE⟩
        have hadm':=iso_preserves_admissibleSplit hφinj hφV hφE
          ((hsplit.2.2.2.2.2.2.2.1 0).2.trans (G₁.edge_sub e hsplit.2.2.1))
          ((hsplit.2.2.2.2.2.2.2.1 1).2.trans (G₁.edge_sub e hsplit.2.2.1)) hadm
        exact stdW4_no_ge2_split (hφE▸mem_image_of_mem _ hsplit.2.2.1)
          (image_subset_image (hsplit.2.2.2.2.2.2.2.1 0).2)
          (image_subset_image (hsplit.2.2.2.2.2.2.2.1 1).2)
          (by rw [← image_union,hcov])
          (by rw [card_image_of_injOn (hφinj.mono ((hsplit.2.2.2.2.2.2.2.1 0).2.trans (G₁.edge_sub e hsplit.2.2.1)))];exact hge0)
          (by rw [card_image_of_injOn (hφinj.mono ((hsplit.2.2.2.2.2.2.2.1 1).2.trans (G₁.edge_sub e hsplit.2.2.1)))];exact hge1)
          hadm'
      · have:=(iso_card_eq hC5).1;have h5 : stdC5.verts.card=5:=(by decide);omega
      · have:=(iso_card_eq hW5).1;have h5 : stdW5.verts.card=5:=(by decide);omega
      · have:=(iso_card_eq hH3).1;have h5 : stdH3.verts.card=5:=(by decide);omega
    have hj : IsHajosJoin G₁ G₂ G:=singleton_split_is_hajosJoin hsplit hsing;have hcases : (G₁.verts.card=3∧G₂.verts.card=4)∨(G₁.verts.card=4∧G₂.verts.card=3):=by omega
    have hiso3 : ∀ H : Hypergraph,InC2 H->H.verts.card=3->HypergraphIso H stdC3:=by
      intro H hH hc;rcases inC2_order_le_five hH (by omega) with h | h | h | h | h
      · exact h
      · exfalso;have:=(iso_card_eq h).1;have h4 : stdW4.verts.card=4:=(by decide);omega
      · exfalso;have:=(iso_card_eq h).1;have h5 : stdC5.verts.card=5:=(by decide);omega
      · exfalso;have:=(iso_card_eq h).1;have h5 : stdW5.verts.card=5:=(by decide);omega
      · exfalso;have:=(iso_card_eq h).1;have h5 : stdH3.verts.card=5:=(by decide);omega
    have hiso4 : ∀ H : Hypergraph,InC2 H->H.verts.card=4->HypergraphIso H stdW4:=by
      intro H hH hc;rcases inC2_order_le_five hH (by omega) with h | h | h | h | h
      · exfalso;have:=(iso_card_eq h).1;have h3 : stdC3.verts.card=3:=(by decide);omega
      · exact h
      · exfalso;have:=(iso_card_eq h).1;have h5 : stdC5.verts.card=5:=(by decide);omega
      · exfalso;have:=(iso_card_eq h).1;have h5 : stdW5.verts.card=5:=(by decide);omega
      · exfalso;have:=(iso_card_eq h).1;have h5 : stdH3.verts.card=5:=(by decide);omega
    rcases hcases with ⟨hc1',hc2'⟩ | ⟨hc1',hc2'⟩
    · rcases hajos_C3_W4_iso_D_or_E (hiso3 G₁ hG1 hc1') (hiso4 G₂ hG2 hc2') hj hdeg2 with hD | hE
      · exact Or.inr (Or.inr (Or.inr (Or.inl hD)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr hE)))
    · rcases hajos_C3_W4_iso_D_or_E (hiso3 G₂ hG2 hc2') (hiso4 G₁ hG1 hc1') (isHajosJoin_symm hj) hdeg2 with hD | hE
      · exact Or.inr (Or.inr (Or.inr (Or.inl hD)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr hE)))
lemma inC2_le_seven_inH2 : ∀ G : Hypergraph,InC2 G->G.verts.card<=7->InH2 G:=by
  suffices ∀ m : ℕ,m<=7->∀ G : Hypergraph,G.verts.card<=m->InC2 G->InH2 G by
    intro G hG hle;exact this G.verts.card hle G le_rfl hG
  intro m;induction m with
  | zero =>
    intro _ G h0 hG;have:=critical_card_ge (by omega) hG.1;omega
  | succ m ih =>
    intro hm7 G hle hG;rcases inC2_starting_or_two_high_deg hG with hstart | ⟨u,hu,w,hw,huw,hdu,hdw⟩
    · exact starting_inH2 hstart
    · rcases inC2_decompose_of_two_high_deg hG hu hw huw hdu hdw with
        ⟨G₁,G₂,hG1,hG2,hlt1,hlt2,e,v,A,S,hsplit,hadm⟩
      have hG1_H2 : InH2 G₁:=ih (by omega) G₁ (by omega) hG1
      have hG2_H2 : InH2 G₂:=ih (by omega) G₂ (by omega) hG2
      by_cases hsing : (S 0).card=1∨(S 1).card=1
      · exact InH2.hajos hG1_H2 hG2_H2 (singleton_split_is_hajosJoin hsplit hsing)
      · exfalso
        push Not at hsing
        have hge0 : 2<=(S 0).card:=by have:=card_pos.mpr (hsplit.2.2.2.2.2.2.2.1 0).1;omega
        have hge1 : 2<=(S 1).card:=by have:=card_pos.mpr (hsplit.2.2.2.2.2.2.2.1 1).1;omega
        have hcov : S 0∪S 1=e:=by
          rw [← hsplit.2.2.2.2.2.2.2.2.1];ext x;simp [Fin.exists_fin_two]
        have hinter:=admissible_inter_card_le_one hsplit.2.2.1 (hsplit.2.2.2.2.2.2.2.1 0).2 (hsplit.2.2.2.2.2.2.2.1 1).2 hadm
        have he3 : 3<=e.card:=by
          have:=card_union_add_card_inter (S 0) (S 1);rw [hcov] at this;omega
        have hsum:=toftSplit_card_sum hsplit;have hc2 : 3<=G₂.verts.card:=critical_card_ge (by omega) hG2.1
        have hc1_le5 : G₁.verts.card<=5:=by omega
        have hdeg:=toftSplit_vertexDeg hsplit;rcases inC2_order_le_five hG1 hc1_le5 with hC3 | hW4 | hC5 | hW5 | hH3
        · rcases hC3 with ⟨φ,hφinj,-,hφE⟩
          have he' : e.image φ ∈ stdC3.edges:=hφE▸mem_image_of_mem _ hsplit.2.2.1;have hce : (e.image φ).card=e.card:=card_image_of_injOn (hφinj.mono (G₁.edge_sub e hsplit.2.2.1));have hle2 : ∀ f∈stdC3.edges,f.card<=2:=by decide
          have:=hle2 _ he';omega
        · rcases hW4 with ⟨φ,hφinj,hφV,hφE⟩
          have hadm':=iso_preserves_admissibleSplit hφinj hφV hφE
            ((hsplit.2.2.2.2.2.2.2.1 0).2.trans (G₁.edge_sub e hsplit.2.2.1))
            ((hsplit.2.2.2.2.2.2.2.1 1).2.trans (G₁.edge_sub e hsplit.2.2.1)) hadm
          exact stdW4_no_ge2_split (hφE▸mem_image_of_mem _ hsplit.2.2.1)
            (image_subset_image (hsplit.2.2.2.2.2.2.2.1 0).2)
            (image_subset_image (hsplit.2.2.2.2.2.2.2.1 1).2)
            (by rw [← image_union,hcov])
            (by rw [card_image_of_injOn (hφinj.mono ((hsplit.2.2.2.2.2.2.2.1 0).2.trans (G₁.edge_sub e hsplit.2.2.1)))];exact hge0)
            (by rw [card_image_of_injOn (hφinj.mono ((hsplit.2.2.2.2.2.2.2.1 1).2.trans (G₁.edge_sub e hsplit.2.2.1)))];exact hge1)
            hadm'
        · rcases hC5 with ⟨φ,hφinj,-,hφE⟩
          have he' : e.image φ ∈ stdC5.edges:=hφE▸mem_image_of_mem _ hsplit.2.2.1;have hce : (e.image φ).card=e.card:=card_image_of_injOn (hφinj.mono (G₁.edge_sub e hsplit.2.2.1));have hle2 : ∀ f∈stdC5.edges,f.card<=2:=by decide
          have:=hle2 _ he';omega
        ·
          have hc1_5 : G₁.verts.card=5:=by rw [(iso_card_eq hW5).1];decide
          have hc2_3 : G₂.verts.card=3:=by omega
          rcases hW5 with ⟨φ,hφinj,hφV,hφE⟩
          have hadm':=iso_preserves_admissibleSplit hφinj hφV hφE
            ((hsplit.2.2.2.2.2.2.2.1 0).2.trans (G₁.edge_sub e hsplit.2.2.1))
            ((hsplit.2.2.2.2.2.2.2.1 1).2.trans (G₁.edge_sub e hsplit.2.2.1)) hadm
          have hdisjS':=(stdW5_ge2_split_disj (hφE▸mem_image_of_mem _ hsplit.2.2.1)
            (image_subset_image (hsplit.2.2.2.2.2.2.2.1 0).2)
            (image_subset_image (hsplit.2.2.2.2.2.2.2.1 1).2)
            (by rw [← image_union,hcov])
            (by rw [card_image_of_injOn (hφinj.mono ((hsplit.2.2.2.2.2.2.2.1 0).2.trans (G₁.edge_sub e hsplit.2.2.1)))];exact hge0)
            (by rw [card_image_of_injOn (hφinj.mono ((hsplit.2.2.2.2.2.2.2.1 1).2.trans (G₁.edge_sub e hsplit.2.2.1)))];exact hge1)
            hadm').2.1
          have hG2_C3 : HypergraphIso G₂ stdC3:=by
            rcases inC2_order_le_five hG2 (by omega) with h | h | h | h | h
            · exact h
            · exfalso;have:=(iso_card_eq h).1;have h4 : stdW4.verts.card=4:=(by decide);omega
            · exfalso;have:=(iso_card_eq h).1;have h5 : stdC5.verts.card=5:=(by decide);omega
            · exfalso;have:=(iso_card_eq h).1;have h5 : stdW5.verts.card=5:=(by decide);omega
            · exfalso;have:=(iso_card_eq h).1;have h5 : stdH3.verts.card=5:=(by decide);omega
          rcases hG2_C3 with ⟨ψ,hψinj,hψV,hψE⟩
          have hhigh_unique : ∀ x∈G.verts,3<=vertexDeg G x->x∈G₁.verts ∧ φ x=0:=by
            intro x hx hdx;rw [hsplit.2.2.2.2.2.2.2.2.2.1] at hx;rcases mem_union.mp hx with hx1 | hx2
            · have hnotI : x∉S 0∩S 1:=fun h =>
                disjoint_left.mp hdisjS' (mem_image_of_mem φ (mem_inter.mp h).1)
                  (mem_image_of_mem φ (mem_inter.mp h).2)
              rw [hdeg.1 x hx1,if_neg hnotI,add_zero,← iso_preserves_vertexDeg hφinj hφE hx1] at hdx;have hφx : φ x∈stdW5.verts:=hφV▸mem_image_of_mem φ hx1;have hdec : ∀ y∈stdW5.verts,3<=vertexDeg stdW5 y->y=0:=by decide
              exact ⟨hx1,hdec (φ x) hφx hdx⟩
            · rw [hdeg.2 x hx2,← iso_preserves_vertexDeg hψinj hψE (mem_of_mem_erase hx2)] at hdx
              have hψx : ψ x∈stdC3.verts:=hψV▸mem_image_of_mem ψ (mem_of_mem_erase hx2);have hdec : ∀ y∈stdC3.verts,¬ (3<=vertexDeg stdC3 y):=by decide
              exact (hdec (ψ x) hψx hdx).elim
          have hu':=hhigh_unique u hu hdu;have hw':=hhigh_unique w hw hdw;exact huw (hφinj hu'.1 hw'.1 (hu'.2.trans hw'.2.symm))
        ·
          have hc1_5 : G₁.verts.card=5:=by rw [(iso_card_eq hH3).1];decide
          have hc2_3 : G₂.verts.card=3:=by omega
          rcases hH3 with ⟨φ,hφinj,hφV,hφE⟩
          have hadm':=iso_preserves_admissibleSplit hφinj hφV hφE
            ((hsplit.2.2.2.2.2.2.2.1 0).2.trans (G₁.edge_sub e hsplit.2.2.1))
            ((hsplit.2.2.2.2.2.2.2.1 1).2.trans (G₁.edge_sub e hsplit.2.2.1)) hadm
          have hH3c:=(stdH3_ge2_split_cases (hφE▸mem_image_of_mem _ hsplit.2.2.1)
            (image_subset_image (hsplit.2.2.2.2.2.2.2.1 0).2)
            (image_subset_image (hsplit.2.2.2.2.2.2.2.1 1).2)
            (by rw [← image_union,hcov])
            (by rw [card_image_of_injOn (hφinj.mono ((hsplit.2.2.2.2.2.2.2.1 0).2.trans (G₁.edge_sub e hsplit.2.2.1)))];exact hge0)
            (by rw [card_image_of_injOn (hφinj.mono ((hsplit.2.2.2.2.2.2.2.1 1).2.trans (G₁.edge_sub e hsplit.2.2.1)))];exact hge1)
            hadm').2
          have hG2_C3 : HypergraphIso G₂ stdC3:=by
            rcases inC2_order_le_five hG2 (by omega) with h | h | h | h | h
            · exact h
            · exfalso;have:=(iso_card_eq h).1;have h4 : stdW4.verts.card=4:=(by decide);omega
            · exfalso;have:=(iso_card_eq h).1;have h5 : stdC5.verts.card=5:=(by decide);omega
            · exfalso;have:=(iso_card_eq h).1;have h5 : stdW5.verts.card=5:=(by decide);omega
            · exfalso;have:=(iso_card_eq h).1;have h5 : stdH3.verts.card=5:=(by decide);omega
          rcases hG2_C3 with ⟨ψ,hψinj,hψV,hψE⟩
          have hhigh_unique : ∀ x∈G.verts,3<=vertexDeg G x->x∈G₁.verts ∧ φ x=0:=by
            intro x hx hdx;rw [hsplit.2.2.2.2.2.2.2.2.2.1] at hx;rcases mem_union.mp hx with hx1 | hx2
            · by_cases hxI : x∈S 0∩S 1
              · have hφ0 : φ x∈(S 0).image φ ∩ (S 1).image φ := mem_inter.mpr ⟨mem_image_of_mem φ (mem_inter.mp hxI).1,mem_image_of_mem φ (mem_inter.mp hxI).2⟩
                rcases hH3c with ⟨hA,hB⟩ | ⟨hA,hB⟩ <;> rw [hA,hB] at hφ0
                · exact ⟨hx1,by have : ({0,3} : Finset ℕ)∩{0,4}={0}:=(by decide);exact mem_singleton.mp (this▸hφ0)⟩
                · exact ⟨hx1,by have : ({0,4} : Finset ℕ)∩{0,3}={0}:=(by decide);exact mem_singleton.mp (this▸hφ0)⟩
              · rw [hdeg.1 x hx1,if_neg hxI,add_zero,← iso_preserves_vertexDeg hφinj hφE hx1] at hdx
                have hφx : φ x∈stdH3.verts:=hφV▸mem_image_of_mem φ hx1;have hdec : ∀ y∈stdH3.verts,3<=vertexDeg stdH3 y->y=0:=by decide
                exact ⟨hx1,hdec (φ x) hφx hdx⟩
            · rw [hdeg.2 x hx2,← iso_preserves_vertexDeg hψinj hψE (mem_of_mem_erase hx2)] at hdx
              have hψx : ψ x∈stdC3.verts:=hψV▸mem_image_of_mem ψ (mem_of_mem_erase hx2);have hdec : ∀ y∈stdC3.verts,¬ (3<=vertexDeg stdC3 y):=by decide
              exact (hdec (ψ x) hψx hdx).elim
          have hu':=hhigh_unique u hu hdu;have hw':=hhigh_unique w hw hdw;exact huw (hφinj hu'.1 hw'.1 (hu'.2.trans hw'.2.symm))
def caseH3W4 : Hypergraph where
  verts:={0,1,2,3,4,5,6,7}
  edges:={{0,1},{0,2},{1,3},{2,4},{5,6},{5,7},{0,3,5},{0,4,6,7}}
  edge_sub:=by decide
  edge_card:=by decide
def caseH3W4_F1 : Hypergraph where
  verts:={0,1,3}
  edges:={{0,1},{1,3},{0,3}}
  edge_sub:=by decide
  edge_card:=by decide
def caseH3W4_F2 : Hypergraph where
  verts:={8,2,4,5,6,7}
  edges:={{8,2},{2,4},{5,6},{5,7},{8,4,6,7},{8,5}}
  edge_sub:=by decide
  edge_card:=by decide
def caseD1 : Hypergraph where
  verts:={0,1,2,3,4,5,6,7}
  edges:={{0,2},{0,3},{1,2},{1,4},{1,5},{6,7},{2,3,6},{4,5,7}}
  edge_sub:=by decide
  edge_card:=by decide
def caseD1_F1 : Hypergraph where
  verts:={1,4,5,7}
  edges:={{1,4},{1,5},{4,5,7},{1,7}}
  edge_sub:=by decide
  edge_card:=by decide
def caseD1_F2 : Hypergraph where
  verts:={8,0,2,3,6}
  edges:={{0,2},{0,3},{8,2},{2,3,6},{8,6}}
  edge_sub:=by decide
  edge_card:=by decide
def caseD2 : Hypergraph where
  verts:={0,1,2,3,4,5,6,7}
  edges:={{0,2},{0,3},{1,2},{1,4},{1,5},{6,7},{2,3,6},{2,4,5,7}}
  edge_sub:=by decide
  edge_card:=by decide
def caseD2_F1 : Hypergraph where
  verts:={2,1,4,5}
  edges:={{1,2},{1,4},{1,5},{2,4,5}}
  edge_sub:=by decide
  edge_card:=by decide
def caseD2_F2 : Hypergraph where
  verts:={8,0,3,6,7}
  edges:={{0,8},{0,3},{8,3,6},{6,7},{8,7}}
  edge_sub:=by decide
  edge_card:=by decide
def caseE : Hypergraph where
  verts:={0,1,2,3,4,5,6,7}
  edges:={{0,2},{0,5},{1,3},{1,4},{3,4,5},{6,7},{1,5,6},{2,5,7}}
  edge_sub:=by decide
  edge_card:=by decide
def caseE_F1 : Hypergraph where
  verts:={5,0,2}
  edges:={{0,2},{0,5},{2,5}}
  edge_sub:=by decide
  edge_card:=by decide
def caseE_F2 : Hypergraph where
  verts:={8,1,3,4,6,7}
  edges:={{1,3},{1,4},{3,4,8},{6,7},{1,8,6},{8,7}}
  edge_sub:=by decide
  edge_card:=by decide
private lemma not_colorable_of_list (G : Hypergraph) (vs : List ℕ)
    (hsub : ∀ e∈G.edges,∀ x∈e,x∈vs)
    (hchk : ∀ f : Fin vs.length->Fin 2,∃ e∈G.edges,∃ a : Fin 2,∀ x∈e,(if hx : vs.idxOf x < vs.length then f ⟨vs.idxOf x,hx⟩ else 0)=a) :
    ¬ IsColorable G 2:=by
  rintro ⟨c,hc⟩
  rcases hchk (fun i=>c (vs[i.1]'i.2)) with ⟨e,he,a,ha⟩;rcases hc e he with ⟨x,hx,y,hy,hxy⟩;have h1:=ha x hx;have h2:=ha y hy;have hxi : vs.idxOf x < vs.length:=List.idxOf_lt_length_iff.mpr (hsub e he x hx);have hyi : vs.idxOf y < vs.length:=List.idxOf_lt_length_iff.mpr (hsub e he y hy);simp only [hxi,hyi,↓reduceDIte,List.getElem_idxOf] at h1 h2;exact hxy (h1.trans h2.symm)
lemma caseH3W4_inH2 : InH2 caseH3W4:=by
  have h1 : InC2 caseH3W4_F1:=by
    refine ⟨isCritical_of_delEdge caseH3W4_F1 (not_colorable_of_list caseH3W4_F1 [0,1,3] (by decide) (by decide)) (by decide) ?_,maxLocalEdgeConnLe_of_fin caseH3W4_F1 (by decide)⟩
    intro e he;simp only [caseH3W4_F1,mem_insert,mem_singleton] at he;rcases he with rfl | rfl | rfl
    · exact colorable_delEdge_of_witness caseH3W4_F1 {0,1} (fun x=>if x=3 then 1 else 0) (by decide)
    · exact colorable_delEdge_of_witness caseH3W4_F1 {1,3} (fun x=>if x=0 then 1 else 0) (by decide)
    · exact colorable_delEdge_of_witness caseH3W4_F1 {0,3} (fun x=>if x=1 then 1 else 0) (by decide)
  have h2 : InC2 caseH3W4_F2:=by
    refine ⟨isCritical_of_delEdge caseH3W4_F2 (not_colorable_of_list caseH3W4_F2 [8,2,4,5,6,7] (by decide) (by decide)) (by decide) ?_,maxLocalEdgeConnLe_of_fin caseH3W4_F2 (by decide)⟩
    intro e he;simp only [caseH3W4_F2,mem_insert,mem_singleton] at he;rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exact colorable_delEdge_of_witness caseH3W4_F2 {8,2} (fun x=>if x=4∨x=5 then 0 else 1) (by decide)
    · exact colorable_delEdge_of_witness caseH3W4_F2 {2,4} (fun x=>if x=2∨x=4∨x=5 then 0 else 1) (by decide)
    · exact colorable_delEdge_of_witness caseH3W4_F2 {5,6} (fun x=>if x=2∨x=5∨x=6 then 0 else 1) (by decide)
    · exact colorable_delEdge_of_witness caseH3W4_F2 {5,7} (fun x=>if x=4∨x=6∨x=8 then 0 else 1) (by decide)
    · exact colorable_delEdge_of_witness caseH3W4_F2 {8,4,6,7} (fun x=>if x=8∨x=4∨x=6∨x=7 then 0 else 1) (by decide)
    · exact colorable_delEdge_of_witness caseH3W4_F2 {8,5} (fun x=>if x=8∨x=4∨x=5 then 0 else 1) (by decide)
  exact InH2.hajos (inC2_le_seven_inH2 caseH3W4_F1 h1 (by decide)) (inC2_le_seven_inH2 caseH3W4_F2 h2 (by decide))
    ⟨by decide,{0,3},{8,5},0,8,0,true,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
lemma caseD1_inH2 : InH2 caseD1:=by
  have h1 : InC2 caseD1_F1:=by
    refine ⟨isCritical_of_delEdge caseD1_F1 (not_colorable_of_list caseD1_F1 [1,4,5,7] (by decide) (by decide)) (by decide) ?_,maxLocalEdgeConnLe_of_fin caseD1_F1 (by decide)⟩
    intro e he;simp only [caseD1_F1,mem_insert,mem_singleton] at he;rcases he with rfl | rfl | rfl | rfl
    · exact colorable_delEdge_of_witness caseD1_F1 {1,4} (fun x=>if x=1∨x=4 then 0 else 1) (by decide)
    · exact colorable_delEdge_of_witness caseD1_F1 {1,5} (fun x=>if x=1∨x=5 then 0 else 1) (by decide)
    · exact colorable_delEdge_of_witness caseD1_F1 {4,5,7} (fun x=>if x=1 then 0 else 1) (by decide)
    · exact colorable_delEdge_of_witness caseD1_F1 {1,7} (fun x=>if x=1∨x=7 then 0 else 1) (by decide)
  have h2 : InC2 caseD1_F2:=by
    refine ⟨isCritical_of_delEdge caseD1_F2 (not_colorable_of_list caseD1_F2 [8,0,2,3,6] (by decide) (by decide)) (by decide) ?_,maxLocalEdgeConnLe_of_fin caseD1_F2 (by decide)⟩
    intro e he;simp only [caseD1_F2,mem_insert,mem_singleton] at he;rcases he with rfl | rfl | rfl | rfl | rfl
    · exact colorable_delEdge_of_witness caseD1_F2 {0,2} (fun x=>if x=0∨x=2∨x=6 then 0 else 1) (by decide)
    · exact colorable_delEdge_of_witness caseD1_F2 {0,3} (fun x=>if x=0∨x=3∨x=8 then 0 else 1) (by decide)
    · exact colorable_delEdge_of_witness caseD1_F2 {8,2} (fun x=>if x=8∨x=2∨x=3 then 0 else 1) (by decide)
    · exact colorable_delEdge_of_witness caseD1_F2 {2,3,6} (fun x=>if x=0∨x=8 then 0 else 1) (by decide)
    · exact colorable_delEdge_of_witness caseD1_F2 {8,6} (fun x=>if x=0∨x=8∨x=6 then 0 else 1) (by decide)
  exact InH2.hajos (inC2_le_seven_inH2 caseD1_F1 h1 (by decide)) (inC2_le_seven_inH2 caseD1_F2 h2 (by decide))
    ⟨by decide,{1,7},{8,6},1,8,1,false,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
lemma caseD2_inH2 : InH2 caseD2:=by
  have h1 : InC2 caseD2_F1:=by
    refine ⟨isCritical_of_delEdge caseD2_F1 (not_colorable_of_list caseD2_F1 [2,1,4,5] (by decide) (by decide)) (by decide) ?_,maxLocalEdgeConnLe_of_fin caseD2_F1 (by decide)⟩
    intro e he;simp only [caseD2_F1,mem_insert,mem_singleton] at he;rcases he with rfl | rfl | rfl | rfl
    · exact colorable_delEdge_of_witness caseD2_F1 {1,2} (fun x=>if x=1∨x=2 then 0 else 1) (by decide)
    · exact colorable_delEdge_of_witness caseD2_F1 {1,4} (fun x=>if x=1∨x=4 then 0 else 1) (by decide)
    · exact colorable_delEdge_of_witness caseD2_F1 {1,5} (fun x=>if x=1∨x=5 then 0 else 1) (by decide)
    · exact colorable_delEdge_of_witness caseD2_F1 {2,4,5} (fun x=>if x=1 then 0 else 1) (by decide)
  have h2 : InC2 caseD2_F2:=by
    refine ⟨isCritical_of_delEdge caseD2_F2 (not_colorable_of_list caseD2_F2 [8,0,3,6,7] (by decide) (by decide)) (by decide) ?_,maxLocalEdgeConnLe_of_fin caseD2_F2 (by decide)⟩
    intro e he;simp only [caseD2_F2,mem_insert,mem_singleton] at he;rcases he with rfl | rfl | rfl | rfl | rfl
    · exact colorable_delEdge_of_witness caseD2_F2 {0,8} (fun x=>if x=0∨x=8∨x=6 then 0 else 1) (by decide)
    · exact colorable_delEdge_of_witness caseD2_F2 {0,3} (fun x=>if x=6∨x=8 then 0 else 1) (by decide)
    · exact colorable_delEdge_of_witness caseD2_F2 {8,3,6} (fun x=>if x=0∨x=7 then 0 else 1) (by decide)
    · exact colorable_delEdge_of_witness caseD2_F2 {6,7} (fun x=>if x=0∨x=6∨x=7 then 0 else 1) (by decide)
    · exact colorable_delEdge_of_witness caseD2_F2 {8,7} (fun x=>if x=0∨x=6 then 0 else 1) (by decide)
  exact InH2.hajos (inC2_le_seven_inH2 caseD2_F1 h1 (by decide)) (inC2_le_seven_inH2 caseD2_F2 h2 (by decide))
    ⟨by decide,{2,4,5},{8,7},2,8,2,true,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
lemma caseE_inH2 : InH2 caseE:=by
  have h1 : InC2 caseE_F1:=by
    refine ⟨isCritical_of_delEdge caseE_F1 (not_colorable_of_list caseE_F1 [5,0,2] (by decide) (by decide)) (by decide) ?_,maxLocalEdgeConnLe_of_fin caseE_F1 (by decide)⟩
    intro e he;simp only [caseE_F1,mem_insert,mem_singleton] at he;rcases he with rfl | rfl | rfl
    · exact colorable_delEdge_of_witness caseE_F1 {0,2} (fun x=>if x=5 then 1 else 0) (by decide)
    · exact colorable_delEdge_of_witness caseE_F1 {0,5} (fun x=>if x=2 then 1 else 0) (by decide)
    · exact colorable_delEdge_of_witness caseE_F1 {2,5} (fun x=>if x=0 then 1 else 0) (by decide)
  have h2 : InC2 caseE_F2:=by
    refine ⟨isCritical_of_delEdge caseE_F2 (not_colorable_of_list caseE_F2 [8,1,3,4,6,7] (by decide) (by decide)) (by decide) ?_,maxLocalEdgeConnLe_of_fin caseE_F2 (by decide)⟩
    intro e he;simp only [caseE_F2,mem_insert,mem_singleton] at he;rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exact colorable_delEdge_of_witness caseE_F2 {1,3} (fun x=>if x=1∨x=3∨x=7 then 0 else 1) (by decide)
    · exact colorable_delEdge_of_witness caseE_F2 {1,4} (fun x=>if x=1∨x=4∨x=7 then 0 else 1) (by decide)
    · exact colorable_delEdge_of_witness caseE_F2 {3,4,8} (fun x=>if x=1∨x=7 then 0 else 1) (by decide)
    · exact colorable_delEdge_of_witness caseE_F2 {6,7} (fun x=>if x=1∨x=8 then 0 else 1) (by decide)
    · exact colorable_delEdge_of_witness caseE_F2 {1,8,6} (fun x=>if x=1∨x=8∨x=6 then 0 else 1) (by decide)
    · exact colorable_delEdge_of_witness caseE_F2 {8,7} (fun x=>if x=1∨x=8∨x=7 then 0 else 1) (by decide)
  exact InH2.hajos (inC2_le_seven_inH2 caseE_F1 h1 (by decide)) (inC2_le_seven_inH2 caseE_F2 h2 (by decide))
    ⟨by decide,{2,5},{8,7},5,8,5,true,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
lemma toftSplit_iso_concrete {G₁ G₂ G H₁ H₂ : Hypergraph} {e : Finset ℕ} {v : ℕ} {A S : Fin 2->Finset ℕ}
    (hsplit : IsToftSplitK 2 G₁ G₂ G e v A S)
    {φ₁ φ₂ : ℕ → ℕ}
    (hφ1_inj : Set.InjOn φ₁ (G₁.verts : Set ℕ)) (hφ1V : G₁.verts.image φ₁=H₁.verts)
    (hφ1E : G₁.edges.image (fun f=>f.image φ₁)=H₁.edges)
    (hφ2_inj : Set.InjOn φ₂ (G₂.verts : Set ℕ)) (hφ2V : G₂.verts.image φ₂=H₂.verts)
    (hφ2E : G₂.edges.image (fun f=>f.image φ₂)=H₂.edges)
    (hHdisj : Disjoint H₁.verts H₂.verts) :
    ∃ H : Hypergraph,HypergraphIso G H∧H.verts=H₁.verts∪(H₂.verts.erase (φ₂ v))∧H.edges=(H₁.edges.erase (e.image φ₁))∪(H₂.edges.filter (fun f => φ₂ v∉f)) ∪
        {(S 0).image φ₁∪(A 0).image φ₂,(S 1).image φ₁∪(A 1).image φ₂}:=by
  rcases hsplit with ⟨-,hdisj,he,hv,hAinj,hAprop,hG2v,hSprop,hScov,hGV,hGE⟩;let ψ : ℕ → ℕ := fun x=>if x∈G₁.verts then φ₁ x else φ₂ x
  have hψ_inj : Set.InjOn ψ (G.verts : Set ℕ):=by
    intro x hx y hy hxy;rw [hGV] at hx hy;rcases mem_union.mp hx with hx1 | hx2 <;> rcases mem_union.mp hy with hy1 | hy2
    · simp only [ψ,hx1,hy1,↓reduceIte] at hxy;exact hφ1_inj hx1 hy1 hxy
    · have hynot1 : y∉G₁.verts:=fun h=>disjoint_left.mp hdisj h (mem_of_mem_erase hy2)
      simp only [ψ,hx1,hynot1,↓reduceIte] at hxy
      exact (disjoint_left.mp hHdisj (hφ1V▸mem_image_of_mem φ₁ hx1)
        (hxy▸hφ2V▸mem_image_of_mem φ₂ (mem_of_mem_erase hy2))).elim
    · have hxnot1 : x∉G₁.verts:=fun h=>disjoint_left.mp hdisj h (mem_of_mem_erase hx2)
      simp only [ψ,hxnot1,hy1,↓reduceIte] at hxy
      exact (disjoint_left.mp hHdisj (hφ1V▸mem_image_of_mem φ₁ hy1)
        (hxy.symm▸hφ2V▸mem_image_of_mem φ₂ (mem_of_mem_erase hx2))).elim
    · have hxnot1 : x∉G₁.verts:=fun h=>disjoint_left.mp hdisj h (mem_of_mem_erase hx2)
      have hynot1 : y∉G₁.verts:=fun h=>disjoint_left.mp hdisj h (mem_of_mem_erase hy2);simp only [ψ,hxnot1,hynot1,↓reduceIte] at hxy;exact hφ2_inj (mem_of_mem_erase hx2) (mem_of_mem_erase hy2) hxy
  have hψ_img1 : ∀ f : Finset ℕ,f⊆G₁.verts->f.image ψ = f.image φ₁:=fun f hf =>
    image_congr (fun x hx=>by simp [ψ,hf hx])
  have hψ_img2 : ∀ f : Finset ℕ,f⊆G₂.verts->f.image ψ = f.image φ₂:=fun f hf =>
    image_congr (fun x hx=>by
      have hnot1 : x∉G₁.verts:=fun h=>disjoint_left.mp hdisj h (hf hx);simp [ψ,hnot1])
  have hψV : G.verts.image ψ = H₁.verts∪(H₂.verts.erase (φ₂ v)):=by
    rw [hGV,image_union,hψ_img1 _ (Finset.Subset.refl _),hφ1V,hψ_img2 _ (erase_subset _ _)];congr 1;rw [← hφ2V];ext y;simp only [mem_image,mem_erase];constructor
    · rintro ⟨x,⟨hxv,hxV⟩,rfl⟩
      exact ⟨fun h=>hxv (hφ2_inj hxV hv h),x,hxV,rfl⟩
    · rintro ⟨hyv,x,hxV,rfl⟩
      exact ⟨x,⟨fun h=>hyv (h▸rfl),hxV⟩,rfl⟩
  have hψE : G.edges.image (fun f=>f.image ψ) =
      (H₁.edges.erase (e.image φ₁))∪(H₂.edges.filter (fun f => φ₂ v∉f)) ∪
        {(S 0).image φ₁∪(A 0).image φ₂,(S 1).image φ₁∪(A 1).image φ₂}:=by
    have hAsub : ∀ i : Fin 2,A i⊆G₂.verts:=fun i y hy=>by
      have hmem : insert v (A i)∈G₂.edges:=(mem_filter.mp (hG2v▸mem_image_of_mem _ (mem_univ i))).1;exact G₂.edge_sub _ hmem (mem_insert_of_mem hy)
    rw [hGE,image_union,image_union];congr 1
    · congr 1
      · rw [← hφ1E];ext g;simp only [mem_image,mem_erase]
        constructor
        · rintro ⟨f,⟨hfne,hfE⟩,rfl⟩
          rw [hψ_img1 f (G₁.edge_sub f hfE)];refine ⟨?_,f,hfE,rfl⟩;intro heq;apply hfne;ext a;constructor
          · intro ha
            rcases mem_image.mp (heq▸mem_image_of_mem φ₁ ha) with ⟨b,hb,hba⟩;exact hφ1_inj (G₁.edge_sub e he hb) (G₁.edge_sub f hfE ha) hba▸hb
          · intro ha
            rcases mem_image.mp (heq.symm▸mem_image_of_mem φ₁ ha) with ⟨b,hb,hba⟩;exact hφ1_inj (G₁.edge_sub f hfE hb) (G₁.edge_sub e he ha) hba▸hb
        · rintro ⟨hgne,f,hfE,rfl⟩
          exact ⟨f,⟨fun h=>hgne (h▸rfl),hfE⟩,hψ_img1 f (G₁.edge_sub f hfE)⟩
      · rw [← hφ2E];ext g;simp only [mem_image,mem_filter]
        constructor
        · rintro ⟨f,⟨hfE,hvf⟩,rfl⟩
          rw [hψ_img2 f (G₂.edge_sub f hfE)];refine ⟨⟨f,hfE,rfl⟩,fun hmem => ?_⟩;rcases mem_image.mp hmem with ⟨b,hbf,hbv⟩;exact hvf (hφ2_inj (G₂.edge_sub f hfE hbf) hv hbv▸hbf)
        · rintro ⟨⟨f,hfE,rfl⟩,hvf'⟩
          exact ⟨f,⟨hfE,fun h=>hvf' (mem_image_of_mem φ₂ h)⟩,hψ_img2 f (G₂.edge_sub f hfE)⟩
    · ext g;simp only [mem_image,mem_univ,true_and,mem_insert,mem_singleton]
      constructor
      · rintro ⟨_,⟨i,rfl⟩,rfl⟩
        rw [image_union,hψ_img1 _ ((hSprop i).2.trans (G₁.edge_sub e he)),hψ_img2 _ (hAsub i)];fin_cases i <;> simp
      · rintro (rfl | rfl)
        · exact ⟨S 0∪A 0,⟨0,rfl⟩,by rw [image_union,hψ_img1 _ ((hSprop 0).2.trans (G₁.edge_sub e he)),hψ_img2 _ (hAsub 0)]⟩
        · exact ⟨S 1∪A 1,⟨1,rfl⟩,by rw [image_union,hψ_img1 _ ((hSprop 1).2.trans (G₁.edge_sub e he)),hψ_img2 _ (hAsub 1)]⟩
  let H : Hypergraph :=
    { verts:=H₁.verts∪(H₂.verts.erase (φ₂ v))
      edges:=(H₁.edges.erase (e.image φ₁))∪(H₂.edges.filter (fun f => φ₂ v∉f)) ∪
        {(S 0).image φ₁∪(A 0).image φ₂,(S 1).image φ₁∪(A 1).image φ₂}
      edge_sub:=fun f hf=>by
        rw [← hψE] at hf;rcases mem_image.mp hf with ⟨g,hg,rfl⟩;rw [← hψV];exact image_subset_image (G.edge_sub g hg)
      edge_card:=fun f hf=>by
        rw [← hψE] at hf;rcases mem_image.mp hf with ⟨g,hg,rfl⟩;rw [card_image_of_injOn (hψ_inj.mono (G.edge_sub g hg))];exact G.edge_card g hg }
  exact ⟨H,⟨ψ,hψ_inj,hψV,hψE⟩,rfl,rfl⟩
lemma inC2_order_eight_unique :
    ∀ G : Hypergraph,InC2 G->¬ InH2 G->G.verts.card=8->HypergraphIso G obstructionQ:=by
  intro G hG hnotH2 hcard8
  have htwo : ∃ u∈G.verts,∃ w∈G.verts,u≠w∧3<=vertexDeg G u∧3<=vertexDeg G w:=by
    rcases inC2_starting_or_two_high_deg hG with hs | h2
    · exact (hnotH2 (starting_inH2 hs)).elim
    · exact h2
  rcases htwo with ⟨u,hu,w,hw,huw,hdu,hdw⟩
  rcases inC2_decompose_of_two_high_deg hG hu hw huw hdu hdw with
    ⟨G₁,G₂,hG1,hG2,hlt1,hlt2,e,v,A,S,hsplit,hadm⟩
  have hG1_H2 : InH2 G₁:=inC2_le_seven_inH2 G₁ hG1 (by omega)
  have hG2_H2 : InH2 G₂:=inC2_le_seven_inH2 G₂ hG2 (by omega)
  have hge0 : 2<=(S 0).card:=by
    by_contra hlt
    have h1 : (S 0).card=1:=by have:=card_pos.mpr (hsplit.2.2.2.2.2.2.2.1 0).1;omega
    exact hnotH2 (InH2.hajos hG1_H2 hG2_H2 (singleton_split_is_hajosJoin hsplit (Or.inl h1)))
  have hge1 : 2<=(S 1).card:=by
    by_contra hlt
    have h1 : (S 1).card=1:=by have:=card_pos.mpr (hsplit.2.2.2.2.2.2.2.1 1).1;omega
    exact hnotH2 (InH2.hajos hG1_H2 hG2_H2 (singleton_split_is_hajosJoin hsplit (Or.inr h1)))
  have hcov : S 0∪S 1=e:=by
    rw [← hsplit.2.2.2.2.2.2.2.2.1];ext x;simp [Fin.exists_fin_two]
  have hinter:=admissible_inter_card_le_one hsplit.2.2.1 (hsplit.2.2.2.2.2.2.2.1 0).2 (hsplit.2.2.2.2.2.2.2.1 1).2 hadm
  have he3 : 3<=e.card:=by
    have:=card_union_add_card_inter (S 0) (S 1);rw [hcov] at this;omega
  have hsum:=toftSplit_card_sum hsplit;have hc1_ge : 3<=G₁.verts.card:=critical_card_ge (by omega) hG1.1
  have hc2_ge : 3<=G₂.verts.card:=critical_card_ge (by omega) hG2.1
  have hc1_ge5 : 5<=G₁.verts.card:=by
    by_contra hlt
    rcases inC2_order_le_five hG1 (by omega) with hC3 | hW4 | hC5 | hW5 | hH3
    · rcases hC3 with ⟨φ,hφinj,-,hφE⟩
      have he' : e.image φ ∈ stdC3.edges:=hφE▸mem_image_of_mem _ hsplit.2.2.1;have hce : (e.image φ).card=e.card:=card_image_of_injOn (hφinj.mono (G₁.edge_sub e hsplit.2.2.1));have hle2 : ∀ f∈stdC3.edges,f.card<=2:=by decide
      have:=hle2 _ he';omega
    · rcases hW4 with ⟨φ,hφinj,hφV,hφE⟩
      have hadm':=iso_preserves_admissibleSplit hφinj hφV hφE
        ((hsplit.2.2.2.2.2.2.2.1 0).2.trans (G₁.edge_sub e hsplit.2.2.1))
        ((hsplit.2.2.2.2.2.2.2.1 1).2.trans (G₁.edge_sub e hsplit.2.2.1)) hadm
      exact stdW4_no_ge2_split (hφE▸mem_image_of_mem _ hsplit.2.2.1)
        (image_subset_image (hsplit.2.2.2.2.2.2.2.1 0).2)
        (image_subset_image (hsplit.2.2.2.2.2.2.2.1 1).2)
        (by rw [← image_union,hcov])
        (by rw [card_image_of_injOn (hφinj.mono ((hsplit.2.2.2.2.2.2.2.1 0).2.trans (G₁.edge_sub e hsplit.2.2.1)))];exact hge0)
        (by rw [card_image_of_injOn (hφinj.mono ((hsplit.2.2.2.2.2.2.2.1 1).2.trans (G₁.edge_sub e hsplit.2.2.1)))];exact hge1)
        hadm'
    · have:=(iso_card_eq hC5).1;have h5 : stdC5.verts.card=5:=(by decide);omega
    · have:=(iso_card_eq hW5).1;have h5 : stdW5.verts.card=5:=(by decide);omega
    · have:=(iso_card_eq hH3).1;have h5 : stdH3.verts.card=5:=(by decide);omega
  have hord : (G₁.verts.card=5∧G₂.verts.card=4)∨(G₁.verts.card=6∧G₂.verts.card=3):=by omega
  have hdeg:=toftSplit_vertexDeg hsplit;rcases hord with ⟨hc1,hc2⟩ | ⟨hc1,hc2⟩
  ·
    have hG2_W4 : HypergraphIso G₂ stdW4:=by
      rcases inC2_order_le_five hG2 (by omega) with h | h | h | h | h
      · exfalso;have:=(iso_card_eq h).1;have h3 : stdC3.verts.card=3:=(by decide);omega
      · exact h
      · exfalso;have:=(iso_card_eq h).1;have h5 : stdC5.verts.card=5:=(by decide);omega
      · exfalso;have:=(iso_card_eq h).1;have h5 : stdW5.verts.card=5:=(by decide);omega
      · exfalso;have:=(iso_card_eq h).1;have h5 : stdH3.verts.card=5:=(by decide);omega
    have hG2_norm : ∃ φ₂ : ℕ → ℕ,Set.InjOn φ₂ (G₂.verts : Set ℕ)∧G₂.verts.image φ₂=({5,6,7,8} : Finset ℕ)∧G₂.edges.image (fun f=>f.image φ₂)=({{5,6},{5,7},{5,8},{6,7,8}} : Finset (Finset ℕ)) ∧ φ₂ v=8:=by
      rcases hG2_W4 with ⟨ψ,hψinj,hψV,hψE⟩
      have hv_deg2 : vertexDeg G₂ v=2:=by
        unfold vertexDeg;rw [hsplit.2.2.2.2.2.2.1,card_image_of_injOn]
        · simp
        · intro i _ j _ heq
          apply hsplit.2.2.2.2.1;dsimp only at heq
          rw [← erase_insert (hsplit.2.2.2.2.2.1 i).1,heq,erase_insert (hsplit.2.2.2.2.2.1 j).1]
      have hψv_deg : vertexDeg stdW4 (ψ v)=2:=by
        rw [iso_preserves_vertexDeg hψinj hψE hsplit.2.2.2.1,hv_deg2]
      have hψv_in : ψ v∈stdW4.verts:=hψV▸mem_image_of_mem ψ hsplit.2.2.2.1
      have hψv_rim : ψ v=1 ∨ ψ v=2 ∨ ψ v=3:=by
        have hdec : ∀ y∈stdW4.verts,vertexDeg stdW4 y=2->y=1∨y=2∨y=3:=by decide
        exact hdec _ hψv_in hψv_deg
      let τ : ℕ → ℕ :=
        if ψ v=1 then fun y=>if y=0 then 5 else if y=1 then 8 else if y=2 then 6 else 7
        else if ψ v=2 then fun y=>if y=0 then 5 else if y=2 then 8 else if y=1 then 6 else 7
        else fun y=>if y=0 then 5 else if y=3 then 8 else if y=1 then 6 else 7
      refine ⟨τ ∘ ψ,?_,?_,?_,?_⟩
      · intro x hx y hy hxy
        have h1 : ψ x∈stdW4.verts:=hψV▸mem_image_of_mem ψ hx;have h2 : ψ y∈stdW4.verts:=hψV▸mem_image_of_mem ψ hy;apply hψinj hx hy;rcases hψv_rim with h | h | h <;> simp only [τ,h,↓reduceIte,Function.comp_apply] at hxy
        · exact (by decide : ∀ a∈stdW4.verts,∀ b∈stdW4.verts,(if a=0 then 5 else if a=1 then 8 else if a=2 then 6 else 7) =
            (if b=0 then 5 else if b=1 then 8 else if b=2 then 6 else 7)->a=b) _ h1 _ h2 hxy
        · exact (by decide : ∀ a∈stdW4.verts,∀ b∈stdW4.verts,(if a=0 then 5 else if a=2 then 8 else if a=1 then 6 else 7) =
            (if b=0 then 5 else if b=2 then 8 else if b=1 then 6 else 7)->a=b) _ h1 _ h2 hxy
        · exact (by decide : ∀ a∈stdW4.verts,∀ b∈stdW4.verts,(if a=0 then 5 else if a=3 then 8 else if a=1 then 6 else 7) =
            (if b=0 then 5 else if b=3 then 8 else if b=1 then 6 else 7)->a=b) _ h1 _ h2 hxy
      · rw [image_comp,hψV]
        rcases hψv_rim with h | h | h <;> simp only [τ,h,↓reduceIte] <;> decide
      · have hcomp : G₂.edges.image (fun f=>f.image (τ ∘ ψ)) =
            (G₂.edges.image (fun f=>f.image ψ)).image (fun f=>f.image τ):=by
          ext g;simp only [mem_image]
          constructor
          · rintro ⟨f,hf,rfl⟩;exact ⟨f.image ψ,⟨f,hf,rfl⟩,by rw [image_comp]⟩
          · rintro ⟨_,⟨f,hf,rfl⟩,rfl⟩;exact ⟨f,hf,by rw [image_comp]⟩
        rw [hcomp,hψE];rcases hψv_rim with h | h | h <;> simp only [τ,h,↓reduceIte] <;> decide
      · rcases hψv_rim with h | h | h <;> simp [τ,h]
    rcases hG2_norm with ⟨φ₂,hφ2_inj,hφ2V,hφ2E,hφ2v⟩
    let H₂ : Hypergraph :=
      { verts:={5,6,7,8}
        edges:={{5,6},{5,7},{5,8},{6,7,8}}
        edge_sub:=by decide
        edge_card:=by decide }
    change G₂.verts.image φ₂=H₂.verts at hφ2V;change G₂.edges.image (fun f=>f.image φ₂)=H₂.edges at hφ2E
    have hA_imgs : ((A 0).image φ₂={5}∧(A 1).image φ₂={6,7})∨((A 0).image φ₂={6,7}∧(A 1).image φ₂={5}):=by
      have hfilt2 : H₂.edges.filter (fun f=>8∈f)={{5,8},{6,7,8}}:=by decide
      have hG2v_img : (G₂.edges.filter (fun f=>v∈f)).image (fun f=>f.image φ₂) =
          H₂.edges.filter (fun f=>8∈f):=by
        rw [← hφ2E];ext g;simp only [mem_image,mem_filter];constructor
        · rintro ⟨f,⟨hfE,hvf⟩,rfl⟩
          exact ⟨⟨f,hfE,rfl⟩,hφ2v▸mem_image_of_mem φ₂ hvf⟩
        · rintro ⟨⟨f,hfE,rfl⟩,h8⟩
          rcases mem_image.mp h8 with ⟨b,hbf,hbv⟩;have hbv' : b=v:=hφ2_inj (G₂.edge_sub f hfE hbf) hsplit.2.2.2.1 (hbv.trans hφ2v.symm);exact ⟨f,⟨hfE,hbv'▸hbf⟩,rfl⟩
      rw [hsplit.2.2.2.2.2.2.1,hfilt2] at hG2v_img
      have hpair : ∀ i : Fin 2,insert 8 ((A i).image φ₂)∈({{5,8},{6,7,8}} : Finset (Finset ℕ)):=by
        intro i;rw [← hG2v_img]
        exact mem_image.mpr ⟨insert v (A i),mem_image_of_mem _ (mem_univ i),
          by rw [image_insert,hφ2v]⟩
      have h8_notA : ∀ i : Fin 2,8∉(A i).image φ₂:=by
        intro i hmem;rcases mem_image.mp hmem with ⟨y,hy,hyv⟩
        have hyV : y∈G₂.verts:=by
          have hm : insert v (A i)∈G₂.edges:=(mem_filter.mp (hsplit.2.2.2.2.2.2.1▸mem_image_of_mem _ (mem_univ i))).1;exact G₂.edge_sub _ hm (mem_insert_of_mem hy)
        exact (hsplit.2.2.2.2.2.1 i).1 (hφ2_inj hyV hsplit.2.2.2.1 (hyv.trans hφ2v.symm)▸hy)
      have hA_ne : (A 0).image φ₂≠(A 1).image φ₂:=by
        intro heq;apply absurd (hsplit.2.2.2.2.1 _) (by decide : (0 : Fin 2)≠1)
        ext y;constructor
        · intro hy
          have hmem : insert v (A 0)∈G₂.edges:=(mem_filter.mp (hsplit.2.2.2.2.2.2.1▸mem_image_of_mem _ (mem_univ 0))).1;have hmem1 : insert v (A 1)∈G₂.edges:=(mem_filter.mp (hsplit.2.2.2.2.2.2.1▸mem_image_of_mem _ (mem_univ 1))).1;rcases mem_image.mp (heq▸mem_image_of_mem φ₂ hy) with ⟨b,hb,hba⟩
          exact hφ2_inj (G₂.edge_sub _ hmem1 (mem_insert_of_mem hb))
            (G₂.edge_sub _ hmem (mem_insert_of_mem hy)) hba▸hb
        · intro hy
          have hmem : insert v (A 0)∈G₂.edges:=(mem_filter.mp (hsplit.2.2.2.2.2.2.1▸mem_image_of_mem _ (mem_univ 0))).1;have hmem1 : insert v (A 1)∈G₂.edges:=(mem_filter.mp (hsplit.2.2.2.2.2.2.1▸mem_image_of_mem _ (mem_univ 1))).1;rcases mem_image.mp (heq.symm▸mem_image_of_mem φ₂ hy) with ⟨b,hb,hba⟩
          exact hφ2_inj (G₂.edge_sub _ hmem (mem_insert_of_mem hb))
            (G₂.edge_sub _ hmem1 (mem_insert_of_mem hy)) hba▸hb
      have hget : ∀ i : Fin 2,(A i).image φ₂={5}∨(A i).image φ₂={6,7}:=by
        intro i;have hi:=hpair i;simp only [mem_insert,mem_singleton] at hi;rcases hi with h1 | h2
        · left;rw [← erase_insert (h8_notA i),h1];decide
        · right;rw [← erase_insert (h8_notA i),h2];decide
      rcases hget 0 with h0 | h0 <;> rcases hget 1 with h1 | h1
      · exact (hA_ne (h0.trans h1.symm)).elim
      · exact Or.inl ⟨h0,h1⟩
      · exact Or.inr ⟨h0,h1⟩
      · exact (hA_ne (h0.trans h1.symm)).elim
    rcases inC2_order_le_five hG1 (by omega) with hC3 | hW4 | hC5 | hW5 | hH3
    · exfalso;have:=(iso_card_eq hC3).1;have h3 : stdC3.verts.card=3:=(by decide);omega
    · exfalso;have:=(iso_card_eq hW4).1;have h4 : stdW4.verts.card=4:=(by decide);omega
    · exfalso
      rcases hC5 with ⟨φ,hφinj,-,hφE⟩;have he' : e.image φ ∈ stdC5.edges:=hφE▸mem_image_of_mem _ hsplit.2.2.1;have hce : (e.image φ).card=e.card:=card_image_of_injOn (hφinj.mono (G₁.edge_sub e hsplit.2.2.1));have hle2 : ∀ f∈stdC5.edges,f.card<=2:=by decide
      have:=hle2 _ he';omega
    ·
      rcases hW5 with ⟨φ₁,hφ1_inj,hφ1V,hφ1E⟩
      have hadm':=iso_preserves_admissibleSplit hφ1_inj hφ1V hφ1E
        ((hsplit.2.2.2.2.2.2.2.1 0).2.trans (G₁.edge_sub e hsplit.2.2.1))
        ((hsplit.2.2.2.2.2.2.2.1 1).2.trans (G₁.edge_sub e hsplit.2.2.1)) hadm
      have hW5c:=stdW5_ge2_split_disj (hφ1E▸mem_image_of_mem _ hsplit.2.2.1)
        (image_subset_image (hsplit.2.2.2.2.2.2.2.1 0).2)
        (image_subset_image (hsplit.2.2.2.2.2.2.2.1 1).2)
        (by rw [← image_union,hcov])
        (by rw [card_image_of_injOn (hφ1_inj.mono ((hsplit.2.2.2.2.2.2.2.1 0).2.trans (G₁.edge_sub e hsplit.2.2.1)))];exact hge0)
        (by rw [card_image_of_injOn (hφ1_inj.mono ((hsplit.2.2.2.2.2.2.2.1 1).2.trans (G₁.edge_sub e hsplit.2.2.1)))];exact hge1)
        hadm'
      rcases toftSplit_iso_concrete hsplit hφ1_inj hφ1V hφ1E hφ2_inj hφ2V hφ2E (by decide) with ⟨H,hGH,hHV,hHE⟩
      have hQ_iso : ∀ (T₁ T₂ : Finset ℕ),T₁⊆{1,2,3,4}->T₂⊆{1,2,3,4}->T₁∪T₂={1,2,3,4}->T₁.card=2->T₂.card=2->H.verts=stdW5.verts∪(H₂.verts.erase 8)->H.edges=(stdW5.edges.erase {1,2,3,4})∪(H₂.edges.filter (fun f=>8∉f)) ∪
            {T₁∪{5},T₂∪{6,7}} →
          HypergraphIso H obstructionQ:=by
        intro T₁ T₂ hT1 hT2 hTcov hT1c hT2c hV_H hE_H;rcases card_eq_two.mp hT1c with ⟨a,b,hab,rfl⟩;rcases card_eq_two.mp hT2c with ⟨c,d,hcd,rfl⟩
        let ρ : ℕ → ℕ := fun x =>
          if x=0 then 0 else if x=5 then 1 else if x=a then 2 else if x=b then 3
          else if x=c then 4 else if x=d then 5 else if x=6 then 6 else 7
        have hdec : ∀ a∈({1,2,3,4} : Finset ℕ),∀ b∈({1,2,3,4} : Finset ℕ),∀ c∈({1,2,3,4} : Finset ℕ),∀ d∈({1,2,3,4} : Finset ℕ),a≠b->c≠d->({a,b} : Finset ℕ)∪{c,d}={1,2,3,4}->let V : Finset ℕ := stdW5.verts∪(H₂.verts.erase 8)
            let E : Finset (Finset ℕ):=(stdW5.edges.erase {1,2,3,4})∪(H₂.edges.filter (fun f=>8∉f)) ∪
              {{a,b}∪{5},{c,d}∪{6,7}}
            let ρ : ℕ → ℕ := fun x =>
              if x=0 then 0 else if x=5 then 1 else if x=a then 2 else if x=b then 3
              else if x=c then 4 else if x=d then 5 else if x=6 then 6 else 7
            (∀ x∈V,∀ y∈V,ρ x = ρ y->x=y) ∧
            V.image ρ = obstructionQ.verts ∧
            E.image (fun f=>f.image ρ)=obstructionQ.edges:=by decide
        have ha : a∈({1,2,3,4} : Finset ℕ):=hT1 (mem_insert_self _ _);have hb : b∈({1,2,3,4} : Finset ℕ):=hT1 (mem_insert_of_mem (mem_singleton_self _));have hc : c∈({1,2,3,4} : Finset ℕ):=hT2 (mem_insert_self _ _);have hd : d∈({1,2,3,4} : Finset ℕ):=hT2 (mem_insert_of_mem (mem_singleton_self _));rcases hdec a ha b hb c hc d hd hab hcd hTcov with ⟨hinj,hV',hE'⟩;exact ⟨ρ,fun x hx y hy hxy=>hinj x (hV_H▸hx) y (hV_H▸hy) hxy,hV_H▸hV',hE_H▸hE'⟩
      rw [hφ2v] at hHV hHE;rw [hW5c.1] at hHE;have hS0sub : (S 0).image φ₁⊆{1,2,3,4}:=hW5c.1▸image_subset_image (hsplit.2.2.2.2.2.2.2.1 0).2;have hS1sub : (S 1).image φ₁⊆{1,2,3,4}:=hW5c.1▸image_subset_image (hsplit.2.2.2.2.2.2.2.1 1).2;have hScov' : (S 0).image φ₁∪(S 1).image φ₁={1,2,3,4}:=by rw [← image_union,hcov,hW5c.1]
      rcases hA_imgs with ⟨hA0,hA1⟩ | ⟨hA0,hA1⟩
      · rw [hA0,hA1] at hHE
        exact iso_trans hGH (hQ_iso _ _ hS0sub hS1sub hScov' hW5c.2.2.1 hW5c.2.2.2 hHV hHE)
      · rw [hA0,hA1] at hHE
        have hHE' : H.edges=(stdW5.edges.erase {1,2,3,4})∪(H₂.edges.filter (fun f=>8∉f)) ∪
            {(S 1).image φ₁∪{5},(S 0).image φ₁∪{6,7}}:=by
          rw [hHE];congr 1;ext f;simp [or_comm]
        exact iso_trans hGH (hQ_iso _ _ hS1sub hS0sub (by rw [union_comm];exact hScov')
          hW5c.2.2.2 hW5c.2.2.1 hHV hHE')
    ·
      exfalso
      rcases hH3 with ⟨φ₁,hφ1_inj,hφ1V,hφ1E⟩
      have hadm':=iso_preserves_admissibleSplit hφ1_inj hφ1V hφ1E
        ((hsplit.2.2.2.2.2.2.2.1 0).2.trans (G₁.edge_sub e hsplit.2.2.1))
        ((hsplit.2.2.2.2.2.2.2.1 1).2.trans (G₁.edge_sub e hsplit.2.2.1)) hadm
      have hH3c:=stdH3_ge2_split_cases (hφ1E▸mem_image_of_mem _ hsplit.2.2.1)
        (image_subset_image (hsplit.2.2.2.2.2.2.2.1 0).2)
        (image_subset_image (hsplit.2.2.2.2.2.2.2.1 1).2)
        (by rw [← image_union,hcov])
        (by rw [card_image_of_injOn (hφ1_inj.mono ((hsplit.2.2.2.2.2.2.2.1 0).2.trans (G₁.edge_sub e hsplit.2.2.1)))];exact hge0)
        (by rw [card_image_of_injOn (hφ1_inj.mono ((hsplit.2.2.2.2.2.2.2.1 1).2.trans (G₁.edge_sub e hsplit.2.2.1)))];exact hge1)
        hadm'
      rcases toftSplit_iso_concrete hsplit hφ1_inj hφ1V hφ1E hφ2_inj hφ2V hφ2E (by decide) with ⟨H,hGH,hHV,hHE⟩
      rw [hφ2v] at hHV hHE;rw [hH3c.1] at hHE
      have hcase_iso : ∀ (pA pB : Finset ℕ),((pA={0,3,5}∧pB={0,4,6,7})∨(pA={0,4,5}∧pB={0,3,6,7}))->H.verts=stdH3.verts∪(H₂.verts.erase 8)->H.edges=(stdH3.edges.erase {0,3,4})∪(H₂.edges.filter (fun f=>8∉f))∪{pA,pB}->HypergraphIso H caseH3W4:=by
        intro pA pB hAB hVH hEH;rcases hAB with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact ⟨id,Set.injOn_id _,by rw [hVH];decide,by rw [hEH];decide⟩
        · let sw : ℕ → ℕ := fun x=>if x=1 then 2 else if x=2 then 1 else if x=3 then 4 else if x=4 then 3 else x
          refine ⟨sw,?_,by rw [hVH];decide,by rw [hEH];decide⟩
          have hdec : ∀ x∈H.verts,∀ y∈H.verts,sw x=sw y->x=y:=by rw [hVH];decide
          exact fun x hx y hy hxy=>hdec x hx y hy hxy
      have hH_inH2 : InH2 H:=by
        rcases hH3c.2 with ⟨hS0,hS1⟩ | ⟨hS0,hS1⟩ <;> rcases hA_imgs with ⟨hA0,hA1⟩ | ⟨hA0,hA1⟩ <;> rw [hS0,hS1,hA0,hA1] at hHE
        · exact InH2.iso caseH3W4_inH2 (iso_symm (hcase_iso _ _ (Or.inl ⟨by decide,by decide⟩) hHV hHE))
        · have hHE' : H.edges=(stdH3.edges.erase {0,3,4})∪(H₂.edges.filter (fun f=>8∉f)) ∪
              {{0,4}∪{5},{0,3}∪{6,7}}:=by rw [hHE];congr 1;ext f;simp [or_comm]
          exact InH2.iso caseH3W4_inH2 (iso_symm (hcase_iso _ _ (Or.inr ⟨by decide,by decide⟩) hHV hHE'))
        · exact InH2.iso caseH3W4_inH2 (iso_symm (hcase_iso _ _ (Or.inr ⟨by decide,by decide⟩) hHV hHE))
        · have hHE' : H.edges=(stdH3.edges.erase {0,3,4})∪(H₂.edges.filter (fun f=>8∉f)) ∪
              {{0,3}∪{5},{0,4}∪{6,7}}:=by rw [hHE];congr 1;ext f;simp [or_comm]
          exact InH2.iso caseH3W4_inH2 (iso_symm (hcase_iso _ _ (Or.inl ⟨by decide,by decide⟩) hHV hHE'))
      exact hnotH2 (InH2.iso hH_inH2 (iso_symm hGH))
  ·
    exfalso
    have hG2_C3 : HypergraphIso G₂ stdC3:=by
      rcases inC2_order_le_five hG2 (by omega) with h | h | h | h | h
      · exact h
      · exfalso;have:=(iso_card_eq h).1;have h4 : stdW4.verts.card=4:=(by decide);omega
      · exfalso;have:=(iso_card_eq h).1;have h5 : stdC5.verts.card=5:=(by decide);omega
      · exfalso;have:=(iso_card_eq h).1;have h5 : stdW5.verts.card=5:=(by decide);omega
      · exfalso;have:=(iso_card_eq h).1;have h5 : stdH3.verts.card=5:=(by decide);omega
    have hG2_norm : ∃ φ₂ : ℕ → ℕ,Set.InjOn φ₂ (G₂.verts : Set ℕ)∧G₂.verts.image φ₂=({6,7,8} : Finset ℕ)∧G₂.edges.image (fun f=>f.image φ₂)=({{6,7},{6,8},{7,8}} : Finset (Finset ℕ)) ∧ φ₂ v=8:=by
      rcases hG2_C3 with ⟨ψ,hψinj,hψV,hψE⟩;have hψv_in : ψ v∈stdC3.verts:=hψV▸mem_image_of_mem ψ hsplit.2.2.2.1
      have hψv_cases : ψ v=0 ∨ ψ v=1 ∨ ψ v=2:=by
        simp only [stdC3,mem_insert,mem_singleton] at hψv_in;exact hψv_in
      let τ : ℕ → ℕ :=
        if ψ v=0 then fun y=>if y=0 then 8 else if y=1 then 6 else 7
        else if ψ v=1 then fun y=>if y=1 then 8 else if y=0 then 6 else 7
        else fun y=>if y=2 then 8 else if y=0 then 6 else 7
      refine ⟨τ ∘ ψ,?_,?_,?_,?_⟩
      · intro x hx y hy hxy
        have h1 : ψ x∈stdC3.verts:=hψV▸mem_image_of_mem ψ hx;have h2 : ψ y∈stdC3.verts:=hψV▸mem_image_of_mem ψ hy;apply hψinj hx hy;rcases hψv_cases with h | h | h <;> simp only [τ,h,↓reduceIte,Function.comp_apply] at hxy
        · exact (by decide : ∀ a∈stdC3.verts,∀ b∈stdC3.verts,(if a=0 then 8 else if a=1 then 6 else 7) =
            (if b=0 then 8 else if b=1 then 6 else 7)->a=b) _ h1 _ h2 hxy
        · exact (by decide : ∀ a∈stdC3.verts,∀ b∈stdC3.verts,(if a=1 then 8 else if a=0 then 6 else 7) =
            (if b=1 then 8 else if b=0 then 6 else 7)->a=b) _ h1 _ h2 hxy
        · exact (by decide : ∀ a∈stdC3.verts,∀ b∈stdC3.verts,(if a=2 then 8 else if a=0 then 6 else 7) =
            (if b=2 then 8 else if b=0 then 6 else 7)->a=b) _ h1 _ h2 hxy
      · rw [image_comp,hψV]
        rcases hψv_cases with h | h | h <;> simp only [τ,h,↓reduceIte] <;> decide
      · have hcomp : G₂.edges.image (fun f=>f.image (τ ∘ ψ)) =
            (G₂.edges.image (fun f=>f.image ψ)).image (fun f=>f.image τ):=by
          ext g;simp only [mem_image]
          constructor
          · rintro ⟨f,hf,rfl⟩;exact ⟨f.image ψ,⟨f,hf,rfl⟩,by rw [image_comp]⟩
          · rintro ⟨_,⟨f,hf,rfl⟩,rfl⟩;exact ⟨f,hf,by rw [image_comp]⟩
        rw [hcomp,hψE];rcases hψv_cases with h | h | h <;> simp only [τ,h,↓reduceIte] <;> decide
      · rcases hψv_cases with h | h | h <;> simp [τ,h]
    rcases hG2_norm with ⟨φ₂,hφ2_inj,hφ2V,hφ2E,hφ2v⟩
    let H₂ : Hypergraph :=
      { verts:={6,7,8}
        edges:={{6,7},{6,8},{7,8}}
        edge_sub:=by decide
        edge_card:=by decide }
    change G₂.verts.image φ₂=H₂.verts at hφ2V;change G₂.edges.image (fun f=>f.image φ₂)=H₂.edges at hφ2E
    have hA_imgs : ((A 0).image φ₂={6}∧(A 1).image φ₂={7})∨((A 0).image φ₂={7}∧(A 1).image φ₂={6}):=by
      have hfilt2 : H₂.edges.filter (fun f=>8∈f)={{6,8},{7,8}}:=by decide
      have hG2v_img : (G₂.edges.filter (fun f=>v∈f)).image (fun f=>f.image φ₂) =
          H₂.edges.filter (fun f=>8∈f):=by
        rw [← hφ2E];ext g;simp only [mem_image,mem_filter];constructor
        · rintro ⟨f,⟨hfE,hvf⟩,rfl⟩
          exact ⟨⟨f,hfE,rfl⟩,hφ2v▸mem_image_of_mem φ₂ hvf⟩
        · rintro ⟨⟨f,hfE,rfl⟩,h8⟩
          rcases mem_image.mp h8 with ⟨b,hbf,hbv⟩;have hbv' : b=v:=hφ2_inj (G₂.edge_sub f hfE hbf) hsplit.2.2.2.1 (hbv.trans hφ2v.symm);exact ⟨f,⟨hfE,hbv'▸hbf⟩,rfl⟩
      rw [hsplit.2.2.2.2.2.2.1,hfilt2] at hG2v_img
      have hpair : ∀ i : Fin 2,insert 8 ((A i).image φ₂)∈({{6,8},{7,8}} : Finset (Finset ℕ)):=by
        intro i;rw [← hG2v_img]
        exact mem_image.mpr ⟨insert v (A i),mem_image_of_mem _ (mem_univ i),
          by rw [image_insert,hφ2v]⟩
      have h8_notA : ∀ i : Fin 2,8∉(A i).image φ₂:=by
        intro i hmem;rcases mem_image.mp hmem with ⟨y,hy,hyv⟩
        have hyV : y∈G₂.verts:=by
          have hm : insert v (A i)∈G₂.edges:=(mem_filter.mp (hsplit.2.2.2.2.2.2.1▸mem_image_of_mem _ (mem_univ i))).1;exact G₂.edge_sub _ hm (mem_insert_of_mem hy)
        exact (hsplit.2.2.2.2.2.1 i).1 (hφ2_inj hyV hsplit.2.2.2.1 (hyv.trans hφ2v.symm)▸hy)
      have hA_ne : (A 0).image φ₂≠(A 1).image φ₂:=by
        intro heq;apply absurd (hsplit.2.2.2.2.1 _) (by decide : (0 : Fin 2)≠1)
        ext y;constructor
        · intro hy
          have hmem : insert v (A 0)∈G₂.edges:=(mem_filter.mp (hsplit.2.2.2.2.2.2.1▸mem_image_of_mem _ (mem_univ 0))).1;have hmem1 : insert v (A 1)∈G₂.edges:=(mem_filter.mp (hsplit.2.2.2.2.2.2.1▸mem_image_of_mem _ (mem_univ 1))).1;rcases mem_image.mp (heq▸mem_image_of_mem φ₂ hy) with ⟨b,hb,hba⟩
          exact hφ2_inj (G₂.edge_sub _ hmem1 (mem_insert_of_mem hb))
            (G₂.edge_sub _ hmem (mem_insert_of_mem hy)) hba▸hb
        · intro hy
          have hmem : insert v (A 0)∈G₂.edges:=(mem_filter.mp (hsplit.2.2.2.2.2.2.1▸mem_image_of_mem _ (mem_univ 0))).1;have hmem1 : insert v (A 1)∈G₂.edges:=(mem_filter.mp (hsplit.2.2.2.2.2.2.1▸mem_image_of_mem _ (mem_univ 1))).1;rcases mem_image.mp (heq.symm▸mem_image_of_mem φ₂ hy) with ⟨b,hb,hba⟩
          exact hφ2_inj (G₂.edge_sub _ hmem (mem_insert_of_mem hb))
            (G₂.edge_sub _ hmem1 (mem_insert_of_mem hy)) hba▸hb
      have hget : ∀ i : Fin 2,(A i).image φ₂={6}∨(A i).image φ₂={7}:=by
        intro i;have hi:=hpair i;simp only [mem_insert,mem_singleton] at hi;rcases hi with h1 | h2
        · left;rw [← erase_insert (h8_notA i),h1];decide
        · right;rw [← erase_insert (h8_notA i),h2];decide
      rcases hget 0 with h0 | h0 <;> rcases hget 1 with h1 | h1
      · exact (hA_ne (h0.trans h1.symm)).elim
      · exact Or.inl ⟨h0,h1⟩
      · exact Or.inr ⟨h0,h1⟩
      · exact (hA_ne (h0.trans h1.symm)).elim
    have hG2_deg2 : ∀ y∈G₂.verts.erase v,¬ (3<=vertexDeg G₂ y):=by
      intro y hy hdy;rw [← iso_preserves_vertexDeg hφ2_inj hφ2E (mem_of_mem_erase hy)] at hdy;have hyin : φ₂ y∈H₂.verts:=hφ2V▸mem_image_of_mem φ₂ (mem_of_mem_erase hy);have hdec : ∀ z∈H₂.verts,¬ (3<=vertexDeg H₂ z):=by decide
      exact hdec _ hyin hdy
    rcases inC2_order_six hG1 hc1 with hA | hB | hC | hD | hE
    ·
      rcases hA with ⟨φ₁,hφ1_inj,hφ1V,hφ1E⟩
      have hadm':=iso_preserves_admissibleSplit hφ1_inj hφ1V hφ1E
        ((hsplit.2.2.2.2.2.2.2.1 0).2.trans (G₁.edge_sub e hsplit.2.2.1))
        ((hsplit.2.2.2.2.2.2.2.1 1).2.trans (G₁.edge_sub e hsplit.2.2.1)) hadm
      have hdisj':=typeA_ge2_split_disj (hφ1E▸mem_image_of_mem _ hsplit.2.2.1)
        (image_subset_image (hsplit.2.2.2.2.2.2.2.1 0).2)
        (image_subset_image (hsplit.2.2.2.2.2.2.2.1 1).2)
        (by rw [← image_union,hcov])
        (by rw [card_image_of_injOn (hφ1_inj.mono ((hsplit.2.2.2.2.2.2.2.1 0).2.trans (G₁.edge_sub e hsplit.2.2.1)))];exact hge0)
        (by rw [card_image_of_injOn (hφ1_inj.mono ((hsplit.2.2.2.2.2.2.2.1 1).2.trans (G₁.edge_sub e hsplit.2.2.1)))];exact hge1)
        hadm'
      have huniq : ∀ x∈G.verts,3<=vertexDeg G x->x∈G₁.verts ∧ φ₁ x=0:=by
        intro x hx hdx;rw [hsplit.2.2.2.2.2.2.2.2.2.1] at hx;rcases mem_union.mp hx with hx1 | hx2
        · have hnotI : x∉S 0∩S 1:=fun h =>
            disjoint_left.mp hdisj' (mem_image_of_mem φ₁ (mem_inter.mp h).1)
              (mem_image_of_mem φ₁ (mem_inter.mp h).2)
          rw [hdeg.1 x hx1,if_neg hnotI,add_zero,← iso_preserves_vertexDeg hφ1_inj hφ1E hx1] at hdx;have hdec : ∀ z∈typeA.verts,3<=vertexDeg typeA z->z=0:=by decide
          exact ⟨hx1,hdec (φ₁ x) (hφ1V▸mem_image_of_mem φ₁ hx1) hdx⟩
        · rw [hdeg.2 x hx2] at hdx;exact (hG2_deg2 x hx2 hdx).elim
      have hu':=huniq u hu hdu;have hw':=huniq w hw hdw;exact huw (hφ1_inj hu'.1 hw'.1 (hu'.2.trans hw'.2.symm))
    ·
      rcases hB with ⟨φ₁,hφ1_inj,hφ1V,hφ1E⟩
      have hadm':=iso_preserves_admissibleSplit hφ1_inj hφ1V hφ1E
        ((hsplit.2.2.2.2.2.2.2.1 0).2.trans (G₁.edge_sub e hsplit.2.2.1))
        ((hsplit.2.2.2.2.2.2.2.1 1).2.trans (G₁.edge_sub e hsplit.2.2.1)) hadm
      have hsub':=typeB_ge2_split_inter_sub (hφ1E▸mem_image_of_mem _ hsplit.2.2.1)
        (image_subset_image (hsplit.2.2.2.2.2.2.2.1 0).2)
        (image_subset_image (hsplit.2.2.2.2.2.2.2.1 1).2)
        (by rw [← image_union,hcov])
        (by rw [card_image_of_injOn (hφ1_inj.mono ((hsplit.2.2.2.2.2.2.2.1 0).2.trans (G₁.edge_sub e hsplit.2.2.1)))];exact hge0)
        (by rw [card_image_of_injOn (hφ1_inj.mono ((hsplit.2.2.2.2.2.2.2.1 1).2.trans (G₁.edge_sub e hsplit.2.2.1)))];exact hge1)
        hadm'
      have huniq : ∀ x∈G.verts,3<=vertexDeg G x->x∈G₁.verts ∧ φ₁ x=1:=by
        intro x hx hdx;rw [hsplit.2.2.2.2.2.2.2.2.2.1] at hx;rcases mem_union.mp hx with hx1 | hx2
        · by_cases hxI : x∈S 0∩S 1
          · exact ⟨hx1,mem_singleton.mp (hsub' (mem_inter.mpr
              ⟨mem_image_of_mem φ₁ (mem_inter.mp hxI).1,mem_image_of_mem φ₁ (mem_inter.mp hxI).2⟩))⟩
          · rw [hdeg.1 x hx1,if_neg hxI,add_zero,← iso_preserves_vertexDeg hφ1_inj hφ1E hx1] at hdx
            have hdec : ∀ z∈typeB.verts,3<=vertexDeg typeB z->z=1:=by decide
            exact ⟨hx1,hdec (φ₁ x) (hφ1V▸mem_image_of_mem φ₁ hx1) hdx⟩
        · rw [hdeg.2 x hx2] at hdx;exact (hG2_deg2 x hx2 hdx).elim
      have hu':=huniq u hu hdu;have hw':=huniq w hw hdw;exact huw (hφ1_inj hu'.1 hw'.1 (hu'.2.trans hw'.2.symm))
    ·
      rcases hC with ⟨φ₁,hφ1_inj,hφ1V,hφ1E⟩
      have hadm':=iso_preserves_admissibleSplit hφ1_inj hφ1V hφ1E
        ((hsplit.2.2.2.2.2.2.2.1 0).2.trans (G₁.edge_sub e hsplit.2.2.1))
        ((hsplit.2.2.2.2.2.2.2.1 1).2.trans (G₁.edge_sub e hsplit.2.2.1)) hadm
      have hsub':=typeC_ge2_split_inter_sub (hφ1E▸mem_image_of_mem _ hsplit.2.2.1)
        (image_subset_image (hsplit.2.2.2.2.2.2.2.1 0).2)
        (image_subset_image (hsplit.2.2.2.2.2.2.2.1 1).2)
        (by rw [← image_union,hcov])
        (by rw [card_image_of_injOn (hφ1_inj.mono ((hsplit.2.2.2.2.2.2.2.1 0).2.trans (G₁.edge_sub e hsplit.2.2.1)))];exact hge0)
        (by rw [card_image_of_injOn (hφ1_inj.mono ((hsplit.2.2.2.2.2.2.2.1 1).2.trans (G₁.edge_sub e hsplit.2.2.1)))];exact hge1)
        hadm'
      have huniq : ∀ x∈G.verts,3<=vertexDeg G x->x∈G₁.verts ∧ φ₁ x=2:=by
        intro x hx hdx;rw [hsplit.2.2.2.2.2.2.2.2.2.1] at hx;rcases mem_union.mp hx with hx1 | hx2
        · by_cases hxI : x∈S 0∩S 1
          · exact ⟨hx1,mem_singleton.mp (hsub' (mem_inter.mpr
              ⟨mem_image_of_mem φ₁ (mem_inter.mp hxI).1,mem_image_of_mem φ₁ (mem_inter.mp hxI).2⟩))⟩
          · rw [hdeg.1 x hx1,if_neg hxI,add_zero,← iso_preserves_vertexDeg hφ1_inj hφ1E hx1] at hdx
            have hdec : ∀ z∈typeC.verts,3<=vertexDeg typeC z->z=2:=by decide
            exact ⟨hx1,hdec (φ₁ x) (hφ1V▸mem_image_of_mem φ₁ hx1) hdx⟩
        · rw [hdeg.2 x hx2] at hdx;exact (hG2_deg2 x hx2 hdx).elim
      have hu':=huniq u hu hdu;have hw':=huniq w hw hdw;exact huw (hφ1_inj hu'.1 hw'.1 (hu'.2.trans hw'.2.symm))
    ·
      rcases hD with ⟨φ₁,hφ1_inj,hφ1V,hφ1E⟩
      have hadm':=iso_preserves_admissibleSplit hφ1_inj hφ1V hφ1E
        ((hsplit.2.2.2.2.2.2.2.1 0).2.trans (G₁.edge_sub e hsplit.2.2.1))
        ((hsplit.2.2.2.2.2.2.2.1 1).2.trans (G₁.edge_sub e hsplit.2.2.1)) hadm
      have hDc:=typeD_ge2_split_cases (hφ1E▸mem_image_of_mem _ hsplit.2.2.1)
        (image_subset_image (hsplit.2.2.2.2.2.2.2.1 0).2)
        (image_subset_image (hsplit.2.2.2.2.2.2.2.1 1).2)
        (by rw [← image_union,hcov])
        (by rw [card_image_of_injOn (hφ1_inj.mono ((hsplit.2.2.2.2.2.2.2.1 0).2.trans (G₁.edge_sub e hsplit.2.2.1)))];exact hge0)
        (by rw [card_image_of_injOn (hφ1_inj.mono ((hsplit.2.2.2.2.2.2.2.1 1).2.trans (G₁.edge_sub e hsplit.2.2.1)))];exact hge1)
        hadm'
      rcases toftSplit_iso_concrete hsplit hφ1_inj hφ1V hφ1E hφ2_inj hφ2V hφ2E (by decide) with ⟨H,hGH,hHV,hHE⟩
      rw [hφ2v] at hHV hHE;rw [hDc.1] at hHE
      have hswap67 : ∀ (f₁ f₂ : Finset ℕ),H.verts=typeD.verts∪(H₂.verts.erase 8)->H.edges=(typeD.edges.erase {2,3,4,5})∪(H₂.edges.filter (fun f=>8∉f))∪{f₁,f₂}->((f₁={2,3,6}∧f₂={4,5,7})∨(f₁={2,3,7}∧f₂={4,5,6})∨(f₁={4,5,6}∧f₂={2,3,7})∨(f₁={4,5,7}∧f₂={2,3,6})∨(f₁={2,3,6}∧f₂={2,4,5,7})∨(f₁={2,3,7}∧f₂={2,4,5,6})∨(f₁={2,4,5,6}∧f₂={2,3,7})∨(f₁={2,4,5,7}∧f₂={2,3,6}))->InH2 H:=by
        intro f₁ f₂ hVH hEH hcases;let sw : ℕ → ℕ := fun x=>if x=6 then 7 else if x=7 then 6 else x
        have hsw_inj : Set.InjOn sw (H.verts : Set ℕ):=by
          have hdec : ∀ x∈H.verts,∀ y∈H.verts,sw x=sw y->x=y:=by rw [hVH];decide
          exact fun x hx y hy hxy=>hdec x hx y hy hxy
        rcases hcases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
            ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact InH2.iso caseD1_inH2 (iso_symm ⟨id,Set.injOn_id _,by rw [hVH];decide,by rw [hEH];decide⟩)
        · exact InH2.iso caseD1_inH2 (iso_symm ⟨sw,hsw_inj,by rw [hVH];decide,by rw [hEH];decide⟩)
        · exact InH2.iso caseD1_inH2 (iso_symm ⟨sw,hsw_inj,by rw [hVH];decide,by rw [hEH];decide⟩)
        · exact InH2.iso caseD1_inH2 (iso_symm ⟨id,Set.injOn_id _,by rw [hVH];decide,by rw [hEH];decide⟩)
        · exact InH2.iso caseD2_inH2 (iso_symm ⟨id,Set.injOn_id _,by rw [hVH];decide,by rw [hEH];decide⟩)
        · exact InH2.iso caseD2_inH2 (iso_symm ⟨sw,hsw_inj,by rw [hVH];decide,by rw [hEH];decide⟩)
        · exact InH2.iso caseD2_inH2 (iso_symm ⟨sw,hsw_inj,by rw [hVH];decide,by rw [hEH];decide⟩)
        · exact InH2.iso caseD2_inH2 (iso_symm ⟨id,Set.injOn_id _,by rw [hVH];decide,by rw [hEH];decide⟩)
      have hH_inH2 : InH2 H:=by
        rcases hDc.2 with ⟨hS0,hS1⟩ | ⟨hS0,hS1⟩ | ⟨hS0,hS1⟩ | ⟨hS0,hS1⟩ <;> rcases hA_imgs with ⟨hA0,hA1⟩ | ⟨hA0,hA1⟩ <;> rw [hS0,hS1,hA0,hA1] at hHE
        · exact hswap67 _ _ hHV hHE (Or.inl ⟨by decide,by decide⟩)
        · exact hswap67 _ _ hHV hHE (Or.inr (Or.inl ⟨by decide,by decide⟩))
        · exact hswap67 _ _ hHV hHE (Or.inr (Or.inr (Or.inl ⟨by decide,by decide⟩)))
        · exact hswap67 _ _ hHV hHE (Or.inr (Or.inr (Or.inr (Or.inl ⟨by decide,by decide⟩))))
        · exact hswap67 _ _ hHV hHE (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by decide,by decide⟩)))))
        · exact hswap67 _ _ hHV hHE (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by decide,by decide⟩))))))
        · exact hswap67 _ _ hHV hHE (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by decide,by decide⟩)))))))
        · exact hswap67 _ _ hHV hHE (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by decide,by decide⟩)))))))
      exact hnotH2 (InH2.iso hH_inH2 (iso_symm hGH))
    ·
      rcases hE with ⟨φ₁,hφ1_inj,hφ1V,hφ1E⟩
      have hadm':=iso_preserves_admissibleSplit hφ1_inj hφ1V hφ1E
        ((hsplit.2.2.2.2.2.2.2.1 0).2.trans (G₁.edge_sub e hsplit.2.2.1))
        ((hsplit.2.2.2.2.2.2.2.1 1).2.trans (G₁.edge_sub e hsplit.2.2.1)) hadm
      have hEc:=typeE_ge2_split_cases (hφ1E▸mem_image_of_mem _ hsplit.2.2.1)
        (image_subset_image (hsplit.2.2.2.2.2.2.2.1 0).2)
        (image_subset_image (hsplit.2.2.2.2.2.2.2.1 1).2)
        (by rw [← image_union,hcov])
        (by rw [card_image_of_injOn (hφ1_inj.mono ((hsplit.2.2.2.2.2.2.2.1 0).2.trans (G₁.edge_sub e hsplit.2.2.1)))];exact hge0)
        (by rw [card_image_of_injOn (hφ1_inj.mono ((hsplit.2.2.2.2.2.2.2.1 1).2.trans (G₁.edge_sub e hsplit.2.2.1)))];exact hge1)
        hadm'
      rcases toftSplit_iso_concrete hsplit hφ1_inj hφ1V hφ1E hφ2_inj hφ2V hφ2E (by decide) with ⟨H,hGH,hHV,hHE⟩
      rw [hφ2v] at hHV hHE;rw [hEc.1] at hHE
      have hswap67 : ∀ (f₁ f₂ : Finset ℕ),H.verts=typeE.verts∪(H₂.verts.erase 8)->H.edges=(typeE.edges.erase {1,2,5})∪(H₂.edges.filter (fun f=>8∉f))∪{f₁,f₂}->((f₁={1,5,6}∧f₂={2,5,7})∨(f₁={1,5,7}∧f₂={2,5,6})∨(f₁={2,5,6}∧f₂={1,5,7})∨(f₁={2,5,7}∧f₂={1,5,6}))->InH2 H:=by
        intro f₁ f₂ hVH hEH hcases;let sw : ℕ → ℕ := fun x=>if x=6 then 7 else if x=7 then 6 else x
        have hsw_inj : Set.InjOn sw (H.verts : Set ℕ):=by
          have hdec : ∀ x∈H.verts,∀ y∈H.verts,sw x=sw y->x=y:=by rw [hVH];decide
          exact fun x hx y hy hxy=>hdec x hx y hy hxy
        rcases hcases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact InH2.iso caseE_inH2 (iso_symm ⟨id,Set.injOn_id _,by rw [hVH];decide,by rw [hEH];decide⟩)
        · exact InH2.iso caseE_inH2 (iso_symm ⟨sw,hsw_inj,by rw [hVH];decide,by rw [hEH];decide⟩)
        · exact InH2.iso caseE_inH2 (iso_symm ⟨sw,hsw_inj,by rw [hVH];decide,by rw [hEH];decide⟩)
        · exact InH2.iso caseE_inH2 (iso_symm ⟨id,Set.injOn_id _,by rw [hVH];decide,by rw [hEH];decide⟩)
      have hH_inH2 : InH2 H:=by
        rcases hEc.2 with ⟨hS0,hS1⟩ | ⟨hS0,hS1⟩ <;> rcases hA_imgs with ⟨hA0,hA1⟩ | ⟨hA0,hA1⟩ <;> rw [hS0,hS1,hA0,hA1] at hHE
        · exact hswap67 _ _ hHV hHE (Or.inl ⟨by decide,by decide⟩)
        · exact hswap67 _ _ hHV hHE (Or.inr (Or.inl ⟨by decide,by decide⟩))
        · exact hswap67 _ _ hHV hHE (Or.inr (Or.inr (Or.inl ⟨by decide,by decide⟩)))
        · exact hswap67 _ _ hHV hHE (Or.inr (Or.inr (Or.inr ⟨by decide,by decide⟩)))
      exact hnotH2 (InH2.iso hH_inH2 (iso_symm hGH))
private lemma main_proof :
    (∀ (k : ℕ) (G₁ G₂ G : Hypergraph) (e : Finset ℕ) (v : ℕ) (A S : Fin k->Finset ℕ),IsCritical G₁ k->IsCritical G₂ k->IsToftSplitK k G₁ G₂ G e v A S->∀ U⊆G₁.verts,let p:=(Finset.univ.filter (fun i : Fin k=>S i⊆U)).card
        let q:=(Finset.univ.filter (fun i : Fin k=>S i⊆G₁.verts \ U)).card
        let val:=(edgeCut (delEdge G₁ e) U).card+k - max p q
        (∀ Z⊆G.verts,Z∩G₁.verts=U->val<=(edgeCut G Z).card) ∧
        (∃ Z⊆G.verts,Z∩G₁.verts=U∧(edgeCut G Z).card=val)) ∧
    (∀ (G₁ G₂ G : Hypergraph) (e : Finset ℕ) (v : ℕ) (A S : Fin 2->Finset ℕ),InC2 G₁->InC2 G₂->IsToftSplitK 2 G₁ G₂ G e v A S->(InC2 G↔IsAdmissibleSplit G₁ (S 0) (S 1))) ∧
    (∀ G : Hypergraph,InC2 G↔InRecC2 G) ∧
    (∀ G : Hypergraph,InC2 G->G.edges.card=G.verts.card) ∧
    (∀ G : Hypergraph,InH2 G->InC2 G) ∧
    (InC2 obstructionQ∧¬ InH2 obstructionQ) ∧
    (∀ G : Hypergraph,InC2 G->G.verts.card<=7->InH2 G) ∧
    (∀ G : Hypergraph,InC2 G->¬ InH2 G->G.verts.card=8->HypergraphIso G obstructionQ) :=
  ⟨fun _ _ _ _ _ _ _ _ h1 h2 hsp _ hU=>toftSplit_cut_transfer h1 h2 hsp hU,fun _ _ _ _ _ _ _ h1 h2 hsp=>toftSplit_admissible_iff h1 h2 hsp,inC2_iff_inRecC2,inC2_card_eq,fun G h=>inH2_sub_inC2 G h,⟨inC2_obstructionQ,not_inH2_obstructionQ⟩,inC2_le_seven_inH2,inC2_order_eight_unique⟩
end OMA.P_arxiv_2611_07856
theorem OMA.solution : type_of% @OMA.S_arxiv_2611_07856.main:=OMA.P_arxiv_2611_07856.main_proof
