import OMAReductions.R_arxiv_1812_05930_R1

/-!
# Induced matchings in regular graphs

For every finite d-regular simple graph of positive degree, an induced matching
M satisfies 2n ≤ 5d|M|. This proves H1 without the order or deletion hypotheses.

Choose a maximum induced matching minimizing the sum of its edge-conflict
neighborhood sizes. Its private edges at a selected edge induce a graph
without an induced pair of disjoint edges. We count conflict and private
edges together, then replace the selected edge by a suitable private edge.

The private-graph analysis uses the neighborhood-cover, dominating-clique and
linked-class arguments of F. R. K. Chung, A. Gyárfás, Zs. Tuza and W. T. Trotter,
“The maximum number of edges in 2K₂-free graphs of bounded degree”,
Discrete Mathematics 81 (1990), 129–135, Theorems 1–3 and the proof of Theorem 5.
The cost inequality and the regular-matching conclusion are proved below.
-/

namespace MatchGreedy
open OMA.S_arxiv_1812_05930 OMA.R_arxiv_1812_05930_R1

variable {n : ℕ}

noncomputable def conflicts (G : SimpleGraph (Fin n)) (e : Sym2 (Fin n)) :=
  (incidentBlock G e).biUnion (incidentBlock G)

theorem in_block {G : SimpleGraph (Fin n)} {e f : Sym2 (Fin n)} :
    f ∈ incidentBlock G e ↔ f ∈ edges G ∧ ∃ u, u ∈ e ∧ u ∈ f := by
  classical
  simp only [incidentBlock, Finset.mem_filter, ← Finset.nonempty_iff_ne_empty,
    Finset.Nonempty, Finset.mem_inter, Sym2.mem_toFinset]

theorem block_symm {G : SimpleGraph (Fin n)} {e f : Sym2 (Fin n)}
    (he : e ∈ edges G) (hf : f ∈ incidentBlock G e) : e ∈ incidentBlock G f := by
  obtain ⟨_,u,ue,uf⟩ := in_block.mp hf
  exact in_block.mpr ⟨he,u,uf,ue⟩

theorem block_self {G : SimpleGraph (Fin n)} {e : Sym2 (Fin n)} (he : e ∈ edges G) :
    e ∈ incidentBlock G e := by
  induction e using Sym2.inductionOn with
  | _ a b => exact in_block.mpr ⟨he,a,Sym2.mem_mk_left ..,Sym2.mem_mk_left ..⟩

theorem maximal_cover (G : SimpleGraph (Fin n)) :
    ∃ M, inducedMatching G M ∧ edges G ⊆ M.biUnion (conflicts G) := by
  classical
  let good := (edges G).powerset.filter (inducedMatching G)
  have hempty : ∅ ∈ good := by
    simp [good, inducedMatching]
  obtain ⟨M,hM,hmax⟩ := good.exists_max_image Finset.card ⟨∅,hempty⟩
  have hm := (Finset.mem_filter.mp hM).2
  refine ⟨M,hm,?_⟩
  intro e he
  by_contra hout
  have crosses (f) (hf : f ∈ M) (c) (hc : c ∈ edges G)
      (hcf : f ∈ incidentBlock G c) (hce : e ∈ incidentBlock G c) : False :=
    hout (Finset.mem_biUnion.mpr ⟨f,hf,
      Finset.mem_biUnion.mpr ⟨c,block_symm hc hcf,hce⟩⟩)
  have hnot : e ∉ M := fun h => crosses e h e he (block_self he) (block_self he)
  have hadd : inducedMatching G (insert e M) := by
    refine ⟨Finset.insert_subset he hm.1,?_⟩
    intro c hc
    apply Finset.card_le_one_iff.mpr
    intro f g hf hg
    obtain ⟨hcf,hfm⟩ := Finset.mem_inter.mp hf
    obtain ⟨hcg,hgm⟩ := Finset.mem_inter.mp hg
    rcases Finset.mem_insert.mp hfm with hfe|hfM
    · rcases Finset.mem_insert.mp hgm with hge|hgM
      · exact hfe.trans hge.symm
      · exact False.elim (crosses _ hgM c hc hcg (hfe ▸ hcf))
    · rcases Finset.mem_insert.mp hgm with hge|hgM
      · exact False.elim (crosses _ hfM c hc hcf (hge ▸ hcg))
      · exact Finset.card_le_one_iff.mp (hm.2 c hc) (Finset.mem_inter.mpr ⟨hcf,hfM⟩)
          (Finset.mem_inter.mpr ⟨hcg,hgM⟩)
  have upper := hmax (insert e M) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hadd.1,hadd⟩)
  rw [Finset.card_insert_of_notMem hnot] at upper
  omega

theorem cover_of_conflicts (G : SimpleGraph (Fin n)) (W : ℕ)
    (width : ∀ e ∈ edges G, (conflicts G e).card ≤ W) :
    ∃ M, inducedMatching G M ∧ (edges G).card ≤ M.card*W := by
  classical
  obtain ⟨M,hM,hcover⟩ := maximal_cover G
  refine ⟨M,hM, (Finset.card_le_card hcover).trans ?_⟩
  exact Finset.card_biUnion_le_card_mul _ _ _ (fun e he => width e (hM.1 he))


theorem regular_block (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (t : ℕ)
    (reg : ∀ v, G.degree v = t+1) (e) (he : e ∈ edges G) :
    (incidentBlock G e).card = 2*t+1 := by
  induction e using Sym2.inductionOn with
  | _ a b =>
    have hab : G.Adj a b := by simpa [edges] using he
    have h := incident_card_succ G hab
    rw [reg,reg] at h
    omega

theorem star_subset_block {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (v : Fin n) {e : Sym2 (Fin n)} (hv : v ∈ e) :
    G.incidenceFinset v ⊆ incidentBlock G e := by
  intro f hf
  rw [G.incidenceFinset_eq_filter] at hf
  obtain ⟨he,hv'⟩ := Finset.mem_filter.mp hf
  exact in_block.mpr ⟨by simpa [edges] using he,v,hv,hv'⟩

theorem regular_block_increment (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (t : ℕ)
    (reg : ∀ v, G.degree v = t+1) (e f) (hf : f ∈ incidentBlock G e) :
    (incidentBlock G f \ incidentBlock G e).card ≤ t := by
  obtain ⟨hf',v,ve,vf⟩ := in_block.mp hf
  have common : G.incidenceFinset v ⊆ incidentBlock G f ∩ incidentBlock G e :=
    Finset.subset_inter (star_subset_block v vf) (star_subset_block v ve)
  have hc := Finset.card_le_card common
  rw [G.card_incidenceFinset_eq_degree,reg] at hc
  have hsize := Finset.card_sdiff_add_card_inter (incidentBlock G f) (incidentBlock G e)
  rw [regular_block G t reg f hf'] at hsize
  omega

theorem regular_conflict_width (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (t : ℕ)
    (reg : ∀ v, G.degree v = t+1) (e) (he : e ∈ edges G) :
    (conflicts G e).card ≤ 2*t*t+2*t+1 := by
  classical
  let B := incidentBlock G e
  let R := (B.erase e).biUnion (fun f => incidentBlock G f \ B)
  have cover : conflicts G e ⊆ B ∪ R := by
    intro g hg
    obtain ⟨f,hf,hgf⟩ := Finset.mem_biUnion.mp hg
    by_cases hb : g ∈ B
    · exact Finset.mem_union_left _ hb
    · have hfe : f ≠ e := by intro eq; exact hb (by simpa [B,eq] using hgf)
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨f,Finset.mem_erase.mpr ⟨hfe,hf⟩,Finset.mem_sdiff.mpr ⟨hgf,hb⟩⟩)
  have hR : R.card ≤ (B.erase e).card * t :=
    Finset.card_biUnion_le_card_mul _ _ _ (fun f hf =>
      regular_block_increment G t reg e f (Finset.mem_erase.mp hf).2)
  have hB : B.card = 2*t+1 := regular_block G t reg e he
  have hEr : (B.erase e).card = 2*t := by
    rw [Finset.card_erase_of_mem (block_self he), hB]; omega
  rw [hEr] at hR
  have hcover := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
  omega

theorem regular_greedy (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (t : ℕ)
    (reg : ∀ v, G.degree v = t+1) :
    ∃ M, inducedMatching G M ∧ n*(t+1) ≤ 2*(2*t*t+2*t+1)*M.card := by
  obtain ⟨M,hM,hsize⟩ := cover_of_conflicts G _ (regular_conflict_width G t reg)
  have deg := G.sum_degrees_eq_twice_card_edges
  simp only [reg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at deg
  have hset : G.edgeFinset = edges G := by ext u; simp [edges]
  have deg' : n * (t + 1) = 2 * (edges G).card := by rw [← hset]; exact deg
  refine ⟨M,hM,?_⟩
  rw [deg']
  calc
    _ ≤ 2 * (M.card*(2*t*t+2*t+1)) := Nat.mul_le_mul_left _ hsize
    _ = _ := by ring

theorem target_degree_at_most_two (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : ℕ) (hd : 0 < d) (hsmall : d ≤ 2) (reg : ∀ v, G.degree v = d) :
    ∃ M, inducedMatching G M ∧ 2*n ≤ 5*d*M.card := by
  interval_cases d
  · obtain ⟨M,hm,h⟩ := regular_greedy G 0 reg
    exact ⟨M,hm,by omega⟩
  · obtain ⟨M,hm,h⟩ := regular_greedy G 1 reg
    exact ⟨M,hm,by omega⟩


theorem conflicts_self {G : SimpleGraph (Fin n)} {e} (he : e ∈ edges G) :
    e ∈ conflicts G e :=
  Finset.mem_biUnion.mpr ⟨e,block_self he,block_self he⟩

theorem conflicts_symm {G : SimpleGraph (Fin n)} {e f} (he : e ∈ edges G)
    (_hf : f ∈ edges G) (h : f ∈ conflicts G e) : e ∈ conflicts G f := by
  obtain ⟨c,hce,hfc⟩ := Finset.mem_biUnion.mp h
  exact Finset.mem_biUnion.mpr ⟨c, block_symm (in_block.mp hce).1 hfc,block_symm he hce⟩

theorem induced_iff_conflicts (G : SimpleGraph (Fin n)) (M) :
    inducedMatching G M ↔ M ⊆ edges G ∧
      ∀ e ∈ M, ∀ f ∈ M, f ∈ conflicts G e → e = f := by
  constructor
  · rintro ⟨hM,h⟩
    refine ⟨hM,?_⟩
    intro e he f hf hfe
    obtain ⟨c,hc,hfc⟩ := Finset.mem_biUnion.mp hfe
    exact Finset.card_le_one_iff.mp (h c (in_block.mp hc).1)
      (Finset.mem_inter.mpr ⟨block_symm (hM he) hc,he⟩) (Finset.mem_inter.mpr ⟨hfc,hf⟩)
  · rintro ⟨hM,h⟩
    refine ⟨hM,?_⟩
    intro c hc
    apply Finset.card_le_one_iff.mpr
    intro e f he hf
    obtain ⟨hce,hem⟩ := Finset.mem_inter.mp he
    obtain ⟨hcf,hfm⟩ := Finset.mem_inter.mp hf
    exact h e hem f hfm (Finset.mem_biUnion.mpr ⟨c,block_symm hc hce,hcf⟩)

theorem induced_insert {G : SimpleGraph (Fin n)} {M} (hm : inducedMatching G M)
    {e} (he : e ∈ edges G) (clear : ∀ f ∈ M, f ∉ conflicts G e) :
    inducedMatching G (insert e M) := by
  have old := (induced_iff_conflicts G M).mp hm
  apply (induced_iff_conflicts G _).mpr
  refine ⟨Finset.insert_subset he hm.1,?_⟩
  intro x hx y hy cross
  rcases Finset.mem_insert.mp hx with hxe|hxm <;> rcases Finset.mem_insert.mp hy with hye|hym
  · exact hxe.trans hye.symm
  · subst x; exact (clear y hym cross).elim
  · subst y; exact (clear x hxm (conflicts_symm (hm.1 hxm) he cross)).elim
  · exact old.2 x hxm y hym cross

def Maximum (G : SimpleGraph (Fin n)) (M : Finset (Sym2 (Fin n))) : Prop :=
  inducedMatching G M ∧ ∀ N, inducedMatching G N → N.card ≤ M.card

theorem exists_maximum (G : SimpleGraph (Fin n)) : ∃ M, Maximum G M := by
  classical
  let good := (edges G).powerset.filter (inducedMatching G)
  have hempty : ∅ ∈ good := by simp [good, inducedMatching]
  obtain ⟨M,hM,hmax⟩ := good.exists_max_image Finset.card ⟨∅,hempty⟩
  exact ⟨M,(Finset.mem_filter.mp hM).2, fun N hN =>
    hmax N (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hN.1,hN⟩)⟩

/-- Any two edges privately blocked by the same edge of a maximum matching conflict. -/
theorem private_pair_conflict (G : SimpleGraph (Fin n)) (M) (hm : Maximum G M)
    (e) (hem : e ∈ M) (f g) (hf : f ∈ edges G) (hg : g ∈ edges G)
    (pf : ∀ u ∈ M, u ∈ conflicts G f → u = e)
    (pg : ∀ u ∈ M, u ∈ conflicts G g → u = e) : g ∈ conflicts G f := by
  classical
  by_contra hfg
  have hne : f ≠ g := by rintro rfl; exact hfg (conflicts_self hf)
  have free_f (u) (hu : u ∈ M.erase e) : u ∉ conflicts G f := fun h =>
    (Finset.mem_erase.mp hu).1 (pf u (Finset.mem_erase.mp hu).2 h)
  have free_g (u) (hu : u ∈ M.erase e) : u ∉ conflicts G g := fun h =>
    (Finset.mem_erase.mp hu).1 (pg u (Finset.mem_erase.mp hu).2 h)
  have hin := (induced_iff_conflicts G M).mp hm.1
  have her : inducedMatching G (M.erase e) := (induced_iff_conflicts G _).mpr
    ⟨fun u hu => hm.1.1 (Finset.mem_erase.mp hu).2, fun u hu v hv =>
      hin.2 u (Finset.mem_erase.mp hu).2 v (Finset.mem_erase.mp hv).2⟩
  have first := induced_insert her hg free_g
  have second := induced_insert first hf (by
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl|hu'
    · exact hfg
    · exact free_f u hu')
  have hcard := hm.2 _ second
  have gnot : g ∉ M.erase e := fun h => free_g g h (conflicts_self hg)
  have fnot : f ∉ insert g (M.erase e) := by
    intro h
    rcases Finset.mem_insert.mp h with heq|hfM
    · exact hne heq
    · exact free_f f hfM (conflicts_self hf)
  rw [Finset.card_insert_of_notMem fnot,Finset.card_insert_of_notMem gnot,
    Finset.card_erase_of_mem hem] at hcard
  omega


noncomputable def privateEdges (G : SimpleGraph (Fin n)) (M : Finset (Sym2 (Fin n))) (e) :=
  (edges G).filter fun f => e ∈ conflicts G f ∧ ∀ u ∈ M, u ∈ conflicts G f → u=e

theorem privateEdges_pair {G : SimpleGraph (Fin n)} {M} (hm : Maximum G M) {e}
    (he : e ∈ M) {f g} (hf : f ∈ privateEdges G M e) (hg : g ∈ privateEdges G M e) :
    g ∈ conflicts G f := private_pair_conflict G M hm e he f g
      (Finset.mem_filter.mp hf).1 (Finset.mem_filter.mp hg).1
      (Finset.mem_filter.mp hf).2.2 (Finset.mem_filter.mp hg).2.2

theorem maximum_blocks {G : SimpleGraph (Fin n)} {M} (hm : Maximum G M)
    (f) (hf : f ∈ edges G) : ∃ e ∈ M, e ∈ conflicts G f := by
  classical
  by_contra! h
  have hnot : f ∉ M := fun hfM => h f hfM (conflicts_self hf)
  have had := induced_insert hm.1 hf h
  have hs := hm.2 _ had
  rw [Finset.card_insert_of_notMem hnot] at hs
  omega

theorem sum_filter_transpose {α β : Type*} (S : Finset α) (T : Finset β)
    (P : α → β → Prop) [DecidableRel P] :
    (∑ s ∈ S, (T.filter (fun t => P s t)).card) =
      ∑ t ∈ T, (S.filter (fun s => P s t)).card := by
  simp only [Finset.card_filter]
  exact Finset.sum_comm

theorem overlap_count (G : SimpleGraph (Fin n)) (M) (hm : Maximum G M) :
    2*(edges G).card ≤ ∑ e ∈ M, ((conflicts G e).card + (privateEdges G M e).card) := by
  classical
  let A (f : Sym2 (Fin n)) := M.filter fun e => e ∈ conflicts G f
  let B (f : Sym2 (Fin n)) := M.filter fun e => f ∈ privateEdges G M e
  have localCount (f) (hf : f ∈ edges G) : 2 ≤ (A f).card + (B f).card := by
    by_cases h : 2 ≤ (A f).card
    · omega
    obtain ⟨e,he,hef⟩ := maximum_blocks hm f hf
    have heA : e ∈ A f := Finset.mem_filter.mpr ⟨he,hef⟩
    have heP : f ∈ privateEdges G M e := Finset.mem_filter.mpr
      ⟨hf,hef,fun u hu huf => Finset.card_le_one_iff.mp (by omega : (A f).card ≤ 1)
        (Finset.mem_filter.mpr ⟨hu,huf⟩) heA⟩
    have heB : e ∈ B f := Finset.mem_filter.mpr ⟨he,heP⟩
    have ha := Finset.card_pos.mpr ⟨e,heA⟩
    have hb := Finset.card_pos.mpr ⟨e,heB⟩
    omega
  have hAterm (e) (he : e ∈ M) :
      ((edges G).filter fun f => e ∈ conflicts G f).card ≤ (conflicts G e).card := by
    apply Finset.card_le_card
    intro f hf
    obtain ⟨hf,hc⟩ := Finset.mem_filter.mp hf
    exact conflicts_symm hf (hm.1.1 he) hc
  have hBterm (e) : ((edges G).filter fun f => f ∈ privateEdges G M e).card ≤
      (privateEdges G M e).card := Finset.card_le_card fun _ h => (Finset.mem_filter.mp h).2
  calc
    _ = ∑ _f ∈ edges G, 2 := by simp [Nat.mul_comm]
    _ ≤ ∑ f ∈ edges G, ((A f).card + (B f).card) := Finset.sum_le_sum localCount
    _ = (∑ e ∈ M, ((edges G).filter fun f => e ∈ conflicts G f).card) +
          ∑ e ∈ M, ((edges G).filter fun f => f ∈ privateEdges G M e).card := by
      rw [Finset.sum_add_distrib]
      dsimp only [A,B]
      rw [sum_filter_transpose, sum_filter_transpose (edges G) M (fun f e => f ∈ privateEdges G M e)]
    _ ≤ ∑ e ∈ M, ((conflicts G e).card + (privateEdges G M e).card) := by
      rw [Finset.sum_add_distrib]
      exact Nat.add_le_add (Finset.sum_le_sum hAterm) (Finset.sum_le_sum fun e _ => hBterm e)


theorem target_of_combined_bound (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : ℕ) (hd : 0 < d) (reg : ∀ v, G.degree v = d)
    (M) (hm : Maximum G M)
    (leaf : ∀ e ∈ M, 2*((conflicts G e).card + (privateEdges G M e).card) ≤ 5*d*d) :
    2*n ≤ 5*d*M.card := by
  have deg := G.sum_degrees_eq_twice_card_edges
  simp only [reg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at deg
  have hset : G.edgeFinset = edges G := by ext u; simp [edges]
  have heq : n*d = 2*(edges G).card := by rw [← hset]; exact deg
  let cost (e : Sym2 (Fin n)) := (conflicts G e).card + (privateEdges G M e).card
  have ht : 2*(∑ e ∈ M, cost e) ≤ M.card*(5*d*d) := by
    rw [Finset.mul_sum]
    simpa [cost] using Finset.sum_le_sum leaf
  have h0 : 2*(edges G).card ≤ ∑ e ∈ M, cost e := overlap_count G M hm
  have h1 := (Nat.mul_le_mul_left 2 h0).trans ht
  apply (Nat.le_of_mul_le_mul_right · hd)
  calc
    2*n*d = 2*(2*(edges G).card) := by rw [← heq]; ring
    _ ≤ _ := h1
    _ = _ := by ring

theorem target_of_private_bound (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : ℕ) (hd : 0 < d) (reg : ∀ v, G.degree v = d)
    (M) (hm : Maximum G M)
    (priv : ∀ e ∈ M, 2*(privateEdges G M e).card ≤ d*d + 4*d - 2) :
    2*n ≤ 5*d*M.card := by
  apply target_of_combined_bound G d hd reg M hm
  intro e he
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  have hc := regular_conflict_width G t reg e (hm.1.1 he)
  have hp := priv e he
  have hsub : (t+1)*(t+1)+4*(t+1)-2+2 = (t+1)*(t+1)+4*(t+1) := by omega
  change 2*_ ≤ 5*(t+1)*(t+1)
  change 2*_ ≤ (t+1)*(t+1)+4*(t+1)-2 at hp
  nlinarith

end MatchGreedy

namespace MatchGreedy
open OMA.S_arxiv_1812_05930

variable {n : ℕ}

def MinimumCostMaximum (G : SimpleGraph (Fin n)) (M : Finset (Sym2 (Fin n))) : Prop :=
  Maximum G M ∧ ∀ N, Maximum G N →
    (∑ e ∈ M, (conflicts G e).card) ≤ ∑ e ∈ N, (conflicts G e).card

theorem exists_minimum_cost_maximum (G : SimpleGraph (Fin n)) : ∃ M, MinimumCostMaximum G M := by
  classical
  let S := (edges G).powerset.filter (Maximum G)
  obtain ⟨N,hN⟩ := exists_maximum G
  have hn : N ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hN.1.1,hN⟩
  obtain ⟨M,hM,hmin⟩ := S.exists_min_image (fun T => ∑ e ∈ T, (conflicts G e).card) ⟨N,hn⟩
  exact ⟨M,(Finset.mem_filter.mp hM).2, fun W hW =>
    hmin W (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hW.1.1,hW⟩)⟩

theorem private_swap {G : SimpleGraph (Fin n)} {M : Finset (Sym2 (Fin n))}
    (hm : Maximum G M) {e k} (he : e ∈ M) (hk : k ∈ privateEdges G M e) :
    Maximum G (insert k (M.erase e)) ∧ (insert k (M.erase e)).card = M.card := by
  classical
  obtain ⟨hkg,_,uniq⟩ := Finset.mem_filter.mp hk
  have noBlock (u) (hu : u ∈ M.erase e) : u ∉ conflicts G k := fun h =>
    (Finset.mem_erase.mp hu).1 (uniq u (Finset.mem_erase.mp hu).2 h)
  have hknot : k ∉ M.erase e := fun h => noBlock k h (conflicts_self hkg)
  have hcard : (insert k (M.erase e)).card = M.card := by
    rw [Finset.card_insert_of_notMem hknot,Finset.card_erase_of_mem he]
    have := Finset.card_pos.mpr ⟨e,he⟩
    omega
  have horig := (induced_iff_conflicts G M).mp hm.1
  have sub : inducedMatching G (M.erase e) := (induced_iff_conflicts G _).mpr
    ⟨fun _ h => hm.1.1 (Finset.mem_erase.mp h).2,
      fun u hu v hv => horig.2 u (Finset.mem_erase.mp hu).2 v (Finset.mem_erase.mp hv).2⟩
  exact ⟨⟨induced_insert sub hkg noBlock,fun W hW => (hm.2 W hW).trans_eq hcard.symm⟩,hcard⟩

theorem private_swap_width {G : SimpleGraph (Fin n)} {M : Finset (Sym2 (Fin n))}
    (hm : MinimumCostMaximum G M) {e k} (he : e ∈ M) (hk : k ∈ privateEdges G M e) :
    (conflicts G e).card ≤ (conflicts G k).card := by
  classical
  obtain ⟨hkg,_,uniq⟩ := Finset.mem_filter.mp hk
  have hknot : k ∉ M.erase e := fun h => (Finset.mem_erase.mp h).1
    (uniq k (Finset.mem_erase.mp h).2 (conflicts_self hkg))
  have hcost := hm.2 _ (private_swap hm.1 he hk).1
  have hold := Finset.sum_erase_add (s := M) (fun x => (conflicts G x).card) he
  rw [Finset.sum_insert hknot, ← hold] at hcost
  omega

end MatchGreedy

namespace MatchGreedy
open OMA.S_arxiv_1812_05930

variable {n : ℕ}

/-- Every graph edge supported on endpoints of the private edges is itself private. -/
theorem private_endpoint_closure {G : SimpleGraph (Fin n)} {M e h} (hm : Maximum G M)
    (hh : h ∈ edges G) (support : ∀ v ∈ h, ∃ f ∈ privateEdges G M e, v ∈ f) :
    h ∈ privateEdges G M e := by
  classical
  have onlyBlock (u) (hu : u ∈ M) (huh : u ∈ conflicts G h) : u = e := by
    obtain ⟨c,hch,huc⟩ := Finset.mem_biUnion.mp huh
    obtain ⟨hc,v,hvh,hvc⟩ := in_block.mp hch
    obtain ⟨f,hf,hvf⟩ := support v hvh
    have hcf : c ∈ incidentBlock G f := in_block.mpr ⟨hc,v,hvf,hvc⟩
    exact (Finset.mem_filter.mp hf).2.2 u hu (Finset.mem_biUnion.mpr ⟨c,hcf,huc⟩)
  obtain ⟨u,hu,huh⟩ := maximum_blocks hm h hh
  exact Finset.mem_filter.mpr ⟨hh,(onlyBlock u hu huh) ▸ huh,onlyBlock⟩

noncomputable def privateVertices (G : SimpleGraph (Fin n)) (M : Finset (Sym2 (Fin n)))
    (e : Sym2 (Fin n)) : Finset (Fin n) := (privateEdges G M e).biUnion Sym2.toFinset

theorem private_iff_on_vertices {G : SimpleGraph (Fin n)} {M e h} (hm : Maximum G M)
    (hh : h ∈ edges G) : h ∈ privateEdges G M e ↔ h.toFinset ⊆ privateVertices G M e := by
  constructor
  · intro he v hv
    exact Finset.mem_biUnion.mpr ⟨h,he,hv⟩
  · intro sub
    apply private_endpoint_closure hm hh
    intro v hv
    obtain ⟨f,hf,hv⟩ := Finset.mem_biUnion.mp (sub (Sym2.mem_toFinset.mpr hv))
    exact ⟨f,hf,Sym2.mem_toFinset.mp hv⟩

/-- The connecting edge for two private edges can be chosen in the private set itself. -/
theorem private_connector {G : SimpleGraph (Fin n)} {M e f g}
    (hm : Maximum G M) (he : e ∈ M)
    (hf : f ∈ privateEdges G M e) (hg : g ∈ privateEdges G M e) :
    ∃ c ∈ privateEdges G M e, c ∈ incidentBlock G f ∧ g ∈ incidentBlock G c := by
  classical
  have hcross := privateEdges_pair hm he hf hg
  obtain ⟨c,hcf,hgc⟩ := Finset.mem_biUnion.mp hcross
  obtain ⟨hc,u,huf,huc⟩ := in_block.mp hcf
  obtain ⟨_,v,hvc,hvg⟩ := in_block.mp hgc
  by_cases same : u=v
  · subst v
    exact ⟨f,hf,block_self (Finset.mem_filter.mp hf).1,
      in_block.mpr ⟨(Finset.mem_filter.mp hg).1,u,huf,hvg⟩⟩
  · have hp : c ∈ privateEdges G M e := by
      apply private_endpoint_closure hm hc
      intro x hx
      have hxu : x = u ∨ x = v := by
        induction c using Sym2.inductionOn with
        | _ a b =>
          rcases Sym2.mem_iff.mp hx with rfl|rfl <;>
            rcases Sym2.mem_iff.mp huc with rfl|rfl <;>
              rcases Sym2.mem_iff.mp hvc with rfl|rfl <;> tauto
      rcases hxu with rfl|rfl
      · exact ⟨f,hf,huf⟩
      · exact ⟨g,hg,hvg⟩
    exact ⟨c,hp,hcf,hgc⟩

end MatchGreedy


namespace MatchSparse
open OMA.S_arxiv_1812_05930 OMA.R_arxiv_1812_05930_R1 MatchGreedy
variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

theorem incidence_budget {d : ℕ} (reg : ∀ v, G.degree v = d)
    (C R : Finset (Sym2 (Fin n))) (S : Finset (Fin n))
    (Csub : C ⊆ edges G) (Rsub : R ⊆ edges G)
    (touch : ∀ {f}, f ∈ C → (S ∩ f.toFinset).Nonempty)
    (inside : ∀ {f}, f ∈ R → f.toFinset ⊆ S) : C.card + R.card ≤ S.card*d := by
  classical
  have two {f} (h : f ∈ R) : (S ∩ f.toFinset).card = 2 := by
    rw [Finset.inter_eq_right.mpr (inside h)]
    exact Sym2.card_toFinset_of_not_isDiag f (G.not_isDiag_of_mem_edgeFinset (by simpa [edges] using Rsub h))
  have sum_ind (T : Finset (Sym2 (Fin n))) (hs : T ⊆ edges G) :
      (∑ f ∈ edges G, if f ∈ T then 1 else 0) = T.card := by
    rw [← Finset.sum_filter]; simp [Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr hs]
  change C.card + R.card ≤ S.card*d
  rw [← sum_ind C Csub, ← sum_ind R Rsub, ← Finset.sum_add_distrib]
  calc
    _ ≤ ∑ f ∈ edges G, (S ∩ f.toFinset).card := by
      apply Finset.sum_le_sum
      intro f _
      by_cases hr : f ∈ R
      · rw [two hr]; split_ifs <;> omega
      · by_cases hc : f ∈ C
        · simpa [hr,hc] using Finset.card_pos.mpr (touch hc)
        · simp [hr,hc]
    _ = ∑ f ∈ edges G, ∑ v ∈ S, if v ∈ f then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro f _
      rw [← Finset.sum_filter]
      simp only [Finset.sum_const,smul_eq_mul,mul_one]
      congr 1
      ext v
      simp
    _ = ∑ v ∈ S, ∑ f ∈ edges G, if v ∈ f then 1 else 0 := Finset.sum_comm
    _ = S.card*d := by
      have deg (v : Fin n) : (∑ f ∈ edges G, if v ∈ f then 1 else 0) = d := by
        rw [← Finset.sum_filter]
        simpa [edges, ← G.incidenceFinset_eq_filter] using reg v
      simp only [deg,Finset.sum_const,smul_eq_mul]

end MatchSparse

namespace MatchGreedy
open OMA.S_arxiv_1812_05930

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

noncomputable def missedEdges (P : Finset (Sym2 (Fin n))) (a b : Fin n) :
    Finset (Sym2 (Fin n)) :=
  P.filter fun f => ¬f.toFinset ⊆ G.neighborFinset a ∪ G.neighborFinset b

theorem conflict_meets_neighbor_union {a b : Fin n} (hab : G.Adj a b)
    {f : Sym2 (Fin n)} (hf : f ∈ conflicts G s(a,b)) :
    ((G.neighborFinset a ∪ G.neighborFinset b) ∩ f.toFinset).Nonempty := by
  obtain ⟨g,hg,hfg⟩ := Finset.mem_biUnion.mp hf
  obtain ⟨_,w,hwg,hwf⟩ := in_block.mp hfg
  obtain ⟨hge,z,hz,hzg⟩ := in_block.mp hg
  obtain ⟨v,rfl⟩ := Sym2.mem_iff_exists.mp hzg
  have hadj : G.Adj z v := by simpa [edges] using hge
  refine ⟨w,Finset.mem_inter.mpr ⟨?_,Sym2.mem_toFinset.mpr hwf⟩⟩
  rcases Sym2.mem_iff.mp hz with rfl|rfl <;> rcases Sym2.mem_iff.mp hwg with rfl|rfl <;>
    simp [hab, hab.symm, hadj]

theorem local_miss_budget {d : ℕ} (reg : ∀ v, G.degree v = d)
    (P : Finset (Sym2 (Fin n))) (hP : P ⊆ edges G) {a b : Fin n} (hab : G.Adj a b) :
    (conflicts G s(a,b)).card + P.card ≤
      (G.neighborFinset a ∪ G.neighborFinset b).card * d + (missedEdges G P a b).card := by
  classical
  let S := G.neighborFinset a ∪ G.neighborFinset b
  let C := conflicts G s(a,b)
  let R := P.filter fun f => f.toFinset ⊆ S
  have hC : C ⊆ edges G := by
    intro f hf
    obtain ⟨c,_,hfc⟩ := Finset.mem_biUnion.mp hf
    exact (in_block.mp hfc).1
  have hb := MatchSparse.incidence_budget G reg C R S hC
    (fun _ h => hP (Finset.mem_filter.mp h).1) (conflict_meets_neighbor_union G hab)
    (fun h => (Finset.mem_filter.mp h).2)
  have hc : R.card + (missedEdges G P a b).card = P.card :=
    Finset.card_filter_add_card_filter_not _
  change C.card + P.card ≤ S.card * d + (missedEdges G P a b).card
  omega

theorem target_of_private_miss {d : ℕ} (hd : 0 < d) (reg : ∀ v, G.degree v = d)
    (M) (hm : MinimumCostMaximum G M)
    (witness : ∀ e ∈ M, ∃ a b : Fin n, s(a,b) ∈ privateEdges G M e ∧
      2*(missedEdges G (privateEdges G M e) a b).card ≤
        d*d+2*d*(G.neighborFinset a ∩ G.neighborFinset b).card) : 2*n ≤ 5*d*M.card := by
  apply target_of_combined_bound G d hd reg M hm.1
  intro e he
  obtain ⟨a,b,hk,hmiss⟩ := witness e he
  have hedge := (Finset.mem_filter.mp hk).1
  have hab : G.Adj a b := by simpa [edges] using hedge
  have hsw := private_swap_width hm he hk
  have hb := local_miss_budget G reg (privateEdges G M e) (Finset.filter_subset ..) hab
  have hu := Finset.card_union_add_card_inter (G.neighborFinset a) (G.neighborFinset b)
  simp only [SimpleGraph.card_neighborFinset_eq_degree,reg] at hu
  nlinarith only [hsw,hb,hmiss,congrArg (·*d) hu]

end MatchGreedy

namespace MatchK4
open OMA.S_arxiv_1812_05930

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

/-- Chung--Gyarfas--Tuza--Trotter, Theorem 1. The vertices in A are independent
for the private subgraph P, and the edges in Q all have an endpoint in A.
A maximum A-degree vertex y has a neighborhood meeting every edge of Q. -/
theorem cut_edge_bound {d : ℕ} (reg : ∀ v, G.degree v = d)
    (P : Finset (Sym2 (Fin n))) (sub : P ⊆ edges G)
    (closed : ∀ e ∈ P, ∀ f ∈ P, ∀ x ∈ e, ∀ y ∈ f, G.Adj x y → s(x,y) ∈ P)
    (strong : ∀ e ∈ P, ∀ f ∈ P, ∃ x ∈ e, ∃ y ∈ f, G.Adj x y)
    (A : Finset (Fin n)) (indep : ∀ x ∈ A, ∀ z ∈ A, s(x,z) ∉ P)
    (Q : Finset (Sym2 (Fin n))) (qsub : Q ⊆ P)
    (hit : ∀ f ∈ Q, ∃ x ∈ f, x ∈ A) : Q.card ≤ d*d := by
  classical
  by_cases hQ : Q.Nonempty
  · let NB (u : Fin n) := A.filter fun v => s(u,v) ∈ P
    obtain ⟨f0,hf0⟩ := hQ
    obtain ⟨v0,_,_⟩ := hit f0 hf0
    obtain ⟨y,_,hymax⟩ := Finset.univ.exists_max_image (fun u => (NB u).card)
      ⟨v0,Finset.mem_univ _⟩
    have cover {f} (hf : f ∈ Q) : (G.neighborFinset y ∩ f.toFinset).Nonempty := by
      by_contra hn
      have noedge (w) (hw : w ∈ f) : ¬ G.Adj y w := fun hw' => hn
        ⟨w,Finset.mem_inter.mpr ⟨(G.mem_neighborFinset ..).mpr hw',Sym2.mem_toFinset.mpr hw⟩⟩
      obtain ⟨p,hpf,hpA⟩ := hit f hf
      obtain ⟨z,rfl⟩ := Sym2.mem_iff_exists.mp hpf
      have hpz := qsub hf
      have hzN : NB y ⊆ NB z := by
        intro r hr
        obtain ⟨hrA,hyr⟩ := Finset.mem_filter.mp hr
        obtain ⟨a,ha,b,hb,hab⟩ := strong _ hyr _ hpz
        have hconnect := closed _ hyr _ hpz a ha b hb hab
        refine Finset.mem_filter.mpr ⟨hrA,?_⟩
        rcases Sym2.mem_iff.mp ha with rfl|rfl <;> rcases Sym2.mem_iff.mp hb with rfl|rfl
        · exact (noedge _ (Sym2.mem_mk_left ..) hab).elim
        · exact (noedge _ (Sym2.mem_mk_right ..) hab).elim
        · exact (indep _ hrA _ hpA hconnect).elim
        · rwa [Sym2.eq_swap]
      have hpNew : p ∈ NB z := Finset.mem_filter.mpr ⟨hpA,by rwa [Sym2.eq_swap]⟩
      have hpOld : p ∉ NB y := by
        intro hp
        have h := sub (Finset.mem_filter.mp hp).2
        exact noedge p (Sym2.mem_mk_left ..) (by simpa [edges] using h)
      have hcard := hymax z (Finset.mem_univ _)
      exact hpOld ((Finset.eq_of_subset_of_card_le hzN hcard).symm ▸ hpNew)
    have budget := MatchSparse.incidence_budget G reg Q ∅ (G.neighborFinset y)
      (qsub.trans sub) (by simp) cover (by simp)
    simpa [reg] using budget
  · simp [Finset.not_nonempty_iff_eq_empty.mp hQ]

theorem cut_bound {d : ℕ} (reg : ∀ v, G.degree v = d)
    (P : Finset (Sym2 (Fin n))) (sub : P ⊆ edges G)
    (closed : ∀ e ∈ P, ∀ f ∈ P, ∀ x ∈ e, ∀ y ∈ f, G.Adj x y → s(x,y) ∈ P)
    (strong : ∀ e ∈ P, ∀ f ∈ P, ∃ x ∈ e, ∃ y ∈ f, G.Adj x y)
    (A : Finset (Fin n)) (indep : ∀ x ∈ A, ∀ z ∈ A, s(x,z) ∉ P) :
    (P.filter (fun f => (f.toFinset ∩ A).Nonempty ∧ ¬f.toFinset ⊆ A)).card ≤ d*d := by
  apply cut_edge_bound G reg P sub closed strong A indep _ (Finset.filter_subset ..)
  intro f hf
  obtain ⟨v,hv⟩ := (Finset.mem_filter.mp hf).2.1
  exact ⟨v,Sym2.mem_toFinset.mp (Finset.mem_inter.mp hv).1,(Finset.mem_inter.mp hv).2⟩


/-- For K4 use the number of clique neighbors for t. The lower bound on all
edge weights makes the vertices weighing at most one an independent set. -/
theorem weight_three_bound {d : ℕ} (reg : ∀ v, G.degree v = d)
    (P : Finset (Sym2 (Fin n))) (sub : P ⊆ edges G)
    (closed : ∀ e ∈ P, ∀ f ∈ P, ∀ x ∈ e, ∀ y ∈ f, G.Adj x y → s(x,y) ∈ P)
    (strong : ∀ e ∈ P, ∀ f ∈ P, ∃ x ∈ e, ∃ y ∈ f, G.Adj x y)
    (t : Fin n → ℕ) (lower : ∀ a b, s(a,b) ∈ P → 3 ≤ t a + t b)
    (Q : Finset (Sym2 (Fin n))) (qsub : Q ⊆ P)
    (upper : ∀ a b, s(a,b) ∈ Q → t a + t b ≤ 3) : Q.card ≤ d*d := by
  classical
  let A := Finset.univ.filter fun a => t a ≤ 1
  apply cut_edge_bound G reg P sub closed strong A ?_ Q qsub ?_
  · intro x hx z hz he
    have hx' := (Finset.mem_filter.mp hx).2
    have hz' := (Finset.mem_filter.mp hz).2
    have h := lower x z he
    omega
  · intro f
    induction f using Sym2.inductionOn with
    | _ a b =>
      intro hf
      have h := upper a b hf
      by_cases ha : t a ≤ 1
      · exact ⟨a,Sym2.mem_mk_left ..,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩⟩
      · exact ⟨b,Sym2.mem_mk_right ..,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩⟩

end MatchK4

namespace MatchFiveClique
open OMA.S_arxiv_1812_05930 MatchGreedy
variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

private noncomputable def load (P : Finset (Sym2 (Fin n))) (S : Finset (Fin n)) :=
  ∑ f ∈ P, (S ∩ f.toFinset).card

private lemma load_bound {d : ℕ} (reg : ∀ v, G.degree v = d)
    {P : Finset (Sym2 (Fin n))} (sub : P ⊆ edges G) (S : Finset (Fin n)) :
    load P S ≤ S.card*d := by
  classical
  have h (f : Sym2 (Fin n)) :
      (S ∩ f.toFinset).card = ∑ v ∈ S, if v ∈ f then 1 else 0 := by
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const,smul_eq_mul,mul_one]
    congr 1
    ext v
    simp
  apply (Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)).trans
  change ∑ f ∈ edges G, (S ∩ f.toFinset).card ≤ _
  simp_rw [h]
  rw [Finset.sum_comm]
  have deg (v : Fin n) : (∑ f ∈ edges G, if v ∈ f then 1 else 0) = d := by
    rw [← Finset.sum_filter]
    simpa [edges, ← G.incidenceFinset_eq_filter] using reg v
  simp only [deg,Finset.sum_const,smul_eq_mul,le_refl]

private lemma lost_load {d : ℕ} (reg : ∀ v, G.degree v = d)
    {P : Finset (Sym2 (Fin n))} (sub : P ⊆ edges G) (a b : Fin n) :
    (missedEdges G P a b).card + load P (G.neighborFinset a) + load P (G.neighborFinset b) ≤
      2*P.card + (G.neighborFinset a ∩ G.neighborFinset b).card*d := by
  classical
  let A := G.neighborFinset a
  let B := G.neighborFinset b
  have each (f) (hf : f ∈ P) :
      (if ¬f.toFinset ⊆ A∪B then 1 else 0) + (A ∩ f.toFinset).card + (B ∩ f.toFinset).card ≤
        2 + ((A∩B) ∩ f.toFinset).card := by
    have two := Sym2.card_toFinset_of_not_isDiag f (G.not_isDiag_of_mem_edgeFinset (by simpa [edges] using sub hf))
    have sum := Finset.card_union_add_card_inter (A ∩ f.toFinset) (B ∩ f.toFinset)
    rw [← Finset.union_inter_distrib_right] at sum
    have eqn : (A ∩ f.toFinset) ∩ (B ∩ f.toFinset) = (A∩B) ∩ f.toFinset := by ext; simp
    rw [eqn] at sum
    by_cases hs : f.toFinset ⊆ A∪B
    · rw [Finset.inter_eq_right.mpr hs] at sum
      rw [if_neg (by exact fun h => h hs)]
      omega
    · have lt : ((A∪B)∩f.toFinset).card < f.toFinset.card := by
        apply Finset.card_lt_card
        refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_right, ?_⟩
        intro eq
        exact hs (eq ▸ Finset.inter_subset_left)
      rw [if_pos hs]
      omega
  have tot := Finset.sum_le_sum each
  simp only [Finset.sum_add_distrib, ← Finset.card_filter,Finset.sum_const,smul_eq_mul] at tot
  have final := load_bound G reg sub (A∩B)
  change _ + load P A + load P B ≤ 2*P.card + (A∩B).card*d
  change (P.filter _).card + load P A + load P B ≤ P.card*2 + load P (A∩B) at tot
  simpa [missedEdges,A,B,Nat.mul_comm] using tot.trans (Nat.add_le_add_left final _)

end MatchFiveClique

namespace MatchFiveClique
open OMA.S_arxiv_1812_05930 MatchGreedy
variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

private noncomputable def weight4 (v : Fin 4 → Fin n) (f : Sym2 (Fin n)) :=
  ∑ i : Fin 4, ((G.neighborFinset (v i)) ∩ f.toFinset).card

private def vertex4 (v : Fin 4 → Fin n) (x : Fin n) := (Finset.univ.filter fun i => G.Adj (v i) x).card

private lemma weight_pair (v : Fin 4 → Fin n) {x y : Fin n} (hne : x ≠ y) :
    weight4 G v s(x,y) = vertex4 G v x + vertex4 G v y := by
  classical
  simp only [weight4, vertex4, Finset.card_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hx : G.Adj (v i) x <;> by_cases hy : G.Adj (v i) y <;>
    simp [Sym2.toFinset_mk_eq,Finset.inter_comm _ ({x,y} : Finset (Fin n)),hx,hy,hne]

private lemma min_weight4 (P : Finset (Sym2 (Fin n)))
    (strong : ∀ e ∈ P, ∀ f ∈ P, ∃ x ∈ e, ∃ y ∈ f, G.Adj x y)
    (v : Fin 4 → Fin n) (clique : ∀ i j, i ≠ j → s(v i,v j) ∈ P)
    (f) (hf : f ∈ P) : 3 ≤ weight4 G v f := by
  classical
  let S := Finset.univ.filter fun i : Fin 4 => (G.neighborFinset (v i) ∩ f.toFinset).Nonempty
  have lemma4 : ∀ T : Finset (Fin 4), (∀ i j, i ≠ j → i ∈ T ∨ j ∈ T) → 3 ≤ T.card := by decide +kernel
  have hS : 3 ≤ S.card := by
    apply lemma4
    intro i j hij
    obtain ⟨x,hx,y,hy,xy⟩ := strong _ (clique i j hij) f hf
    rcases Sym2.mem_iff.mp hx with h|h
    · exact Or.inl (Finset.mem_filter.mpr ⟨by simp,y,Finset.mem_inter.mpr
        ⟨(G.mem_neighborFinset _ _).mpr (h ▸ xy),Sym2.mem_toFinset.mpr hy⟩⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨by simp,y,Finset.mem_inter.mpr
        ⟨(G.mem_neighborFinset _ _).mpr (h ▸ xy),Sym2.mem_toFinset.mpr hy⟩⟩)
  apply hS.trans
  change (Finset.univ.filter _).card ≤ _
  rw [Finset.card_filter]
  apply Finset.sum_le_sum
  intro i _
  split_ifs with h
  · exact Finset.card_pos.mpr h
  · omega

theorem four_clique_witness_via_cut {d : ℕ} (reg : ∀ v, G.degree v = d)
    (P : Finset (Sym2 (Fin n))) (sub : P ⊆ edges G)
    (strong : ∀ e ∈ P, ∀ f ∈ P, ∃ x ∈ e, ∃ y ∈ f, G.Adj x y)
    (v : Fin 4 → Fin n) (clique : ∀ i j, i ≠ j → s(v i,v j) ∈ P)
    (cut : ∀ (A : Finset (Fin n)) (Q : Finset (Sym2 (Fin n))), Q ⊆ P →
      (∀ x ∈ A, ∀ y ∈ A, s(x,y) ∉ P) →
      (∀ f ∈ Q, ∃ z ∈ f, z ∈ A) → Q.card ≤ d*d) :
    ∃ a b, s(a,b) ∈ P ∧ 2*(missedEdges G P a b).card ≤
      d*d + 2*d*(G.neighborFinset a ∩ G.neighborFinset b).card := by
  classical
  let Q := P.filter fun f => weight4 G v f = 3
  let A := Finset.univ.filter fun x => vertex4 G v x ≤ 1
  have hw f (hf : f ∈ P) := min_weight4 G P strong v clique f hf
  have independent : ∀ x ∈ A, ∀ y ∈ A, s(x,y) ∉ P := by
    intro x hx y hy hp
    have hxy : G.Adj x y := by simpa [edges] using sub hp
    have h := hw _ hp
    rw [weight_pair G v hxy.ne] at h
    have := (Finset.mem_filter.mp hx).2
    have := (Finset.mem_filter.mp hy).2
    omega
  have hit : ∀ f ∈ Q, ∃ z ∈ f, z ∈ A := by
    intro f
    induction f using Sym2.inductionOn with
    | _ x y =>
      intro hf
      obtain ⟨hp,h3⟩ := Finset.mem_filter.mp hf
      have hxy : G.Adj x y := by simpa [edges] using sub hp
      change weight4 G v s(x,y) = 3 at h3
      rw [weight_pair G v hxy.ne] at h3
      by_cases h : vertex4 G v x ≤ 1
      · exact ⟨x,Sym2.mem_mk_left ..,Finset.mem_filter.mpr ⟨by simp,h⟩⟩
      · exact ⟨y,Sym2.mem_mk_right ..,Finset.mem_filter.mpr ⟨by simp,by omega⟩⟩
  have bound := cut A Q (Finset.filter_subset ..) independent hit
  let w (i : Fin 4) := load P (G.neighborFinset (v i))
  have term (f) (hf : f ∈ P) : 4 ≤ weight4 G v f + (if weight4 G v f = 3 then 1 else 0) := by
    have := hw f hf
    split_ifs <;> omega
  have total : 4*P.card ≤ (∑ i, w i) + Q.card := by
    have hh := Finset.sum_le_sum term
    rw [Finset.sum_add_distrib, ← Finset.card_filter] at hh
    simpa only [Q,w,weight4,load,Finset.sum_comm (s := P) (t := Finset.univ),
      Finset.sum_const,smul_eq_mul,Nat.mul_comm 4] using hh
  have good : ∃ i j : Fin 4, i ≠ j ∧ (∑ k, w k) ≤ 2*(w i+w j) := by
    by_contra! h
    have h01 := h 0 1 (by decide)
    have h23 := h 2 3 (by decide)
    rw [Fin.sum_univ_four] at h01 h23
    omega
  obtain ⟨i,j,hij,lo⟩ := good
  have hh := lost_load G reg sub (v i) (v j)
  change _ + w i + w j ≤ _ at hh
  exact ⟨_,_,clique i j hij,by nlinarith only [total,bound,lo,hh]⟩

end MatchFiveClique


namespace MatchCycle.Pentagon
open OMA.S_arxiv_1812_05930

abbrev C (i j : Fin 5) : Prop := j = i+1 ∨ i = j+1

private instance : DecidableRel C := fun i j => by unfold C; infer_instance

private theorem diameter : ∀ i j : Fin 5, C i j ∨ i = j ∨ ∃ k, C i k ∧ C k j := by decide

private def independent (S : Finset (Fin 5)) : Prop := ∀ i, ¬ (i ∈ S ∧ i+1 ∈ S)
private instance (S : Finset (Fin 5)) : Decidable (independent S) := by unfold independent; infer_instance

private def cover (S T : Finset (Fin 5)) : Prop := ∀ i, i ∈ S ∨ i+1 ∈ S ∨ i ∈ T ∨ i+1 ∈ T
private def linked (S : Finset (Fin 5)) : Prop :=
  ∀ j ∈ S, ∀ i, i ∈ S ∨ i+1 ∈ S ∨ C j i ∨ C j (i+1)
private def classes (S : Finset (Fin 5)) : Prop :=
  (0 ∉ S → 1 ∉ S → 2 ∈ S ∧ 4 ∈ S) ∧ (2 ∉ S → 3 ∉ S → 1 ∈ S ∧ 4 ∈ S)

private instance (S T : Finset (Fin 5)) : Decidable (cover S T) := by unfold cover; infer_instance
private instance (S : Finset (Fin 5)) : Decidable (linked S) := by unfold linked; infer_instance
private instance (S : Finset (Fin 5)) : Decidable (classes S) := by unfold classes; infer_instance
set_option maxRecDepth 30000 in
set_option maxHeartbeats 1000000 in
private theorem profiles : ∀ S T : Finset (Fin 5),
    independent S → independent T → cover S T → linked S → classes S := by decide

variable {n : ℕ} {G : SimpleGraph (Fin n)} {P : Finset (Sym2 (Fin n))}

private theorem endpoints {x y z w : Fin n}
    (h : ∃ a ∈ s(x,y), ∃ b ∈ s(z,w), G.Adj a b) :
    G.Adj x z ∨ G.Adj x w ∨ G.Adj y z ∨ G.Adj y w := by
  obtain ⟨a,ha,b,hb,ab⟩ := h
  rcases Sym2.mem_iff.mp ha with rfl|rfl <;> rcases Sym2.mem_iff.mp hb with rfl|rfl <;> tauto

def endpoint (P : Finset (Sym2 (Fin n))) (x : Fin n) : Prop := ∃ e ∈ P, x ∈ e

theorem missed_vertices
    (sub : P ⊆ edges G)
    (closed : ∀ e ∈ P, ∀ f ∈ P, ∀ x ∈ e, ∀ y ∈ f, G.Adj x y → s(x,y) ∈ P)
    (strong : ∀ e ∈ P, ∀ f ∈ P, ∃ x ∈ e, ∃ y ∈ f, G.Adj x y)
    (tri : ∀ {a b c}, endpoint P a → endpoint P b → endpoint P c → G.Adj a b → G.Adj b c → ¬G.Adj c a)
    (v : Fin 5 → Fin n) (pc : ∀ i, s(v i,v (i+1)) ∈ P)
    {e : Sym2 (Fin n)} (he : e ∈ P) {x : Fin n} (hx : x ∈ e) :
    (¬G.Adj x (v 0) → ¬G.Adj x (v 1) → G.Adj x (v 2) ∧ G.Adj x (v 4)) ∧
    (¬G.Adj x (v 2) → ¬G.Adj x (v 3) → G.Adj x (v 1) ∧ G.Adj x (v 4)) := by
  classical
  obtain ⟨y,rfl⟩ := Sym2.mem_iff_exists.mp hx
  have inV (i : Fin 5) : endpoint P (v i) := ⟨_,pc i,Sym2.mem_mk_left ..⟩
  have step (i : Fin 5) : G.Adj (v i) (v (i+1)) := by simpa [edges] using sub (pc i)
  have cyc {i j} (h : C i j) : G.Adj (v i) (v j) := by
    rcases h with rfl|rfl
    · exact step _
    · exact (step _).symm
  have rev {i j} (h : G.Adj (v i) (v j)) : C i j := by
    rcases diameter i j with hij|rfl|⟨k,hk,hl⟩
    · exact hij
    · exact (G.loopless.irrefl _ h).elim
    · exact (tri (inV _) (inV _) (inV _) (cyc hk) (cyc hl) h.symm).elim
  let N (a : Fin n) := Finset.univ.filter (fun i => G.Adj a (v i))
  have mem (a i) : i ∈ N a ↔ G.Adj a (v i) := by simp [N]
  have ind (a) (ha : endpoint P a) : independent (N a) := by
    rintro i ⟨hi,hj⟩
    exact tri ha (inV _) (inV _) ((mem _ _).mp hi) (step _) ((mem _ _).mp hj).symm
  have cov (i) : i ∈ N x ∨ i+1 ∈ N x ∨ i ∈ N y ∨ i+1 ∈ N y := by
    simpa only [mem] using endpoints (strong _ he _ (pc i))
  have every (j) (hj : j ∈ N x) (i) : i ∈ N x ∨ i+1 ∈ N x ∨ C j i ∨ C j (i+1) := by
    have ex := closed _ he _ (pc j) x (Sym2.mem_mk_left ..) (v j) (Sym2.mem_mk_left ..) ((mem _ _).mp hj)
    rcases endpoints (strong _ ex _ (pc i)) with h|h|h|h
    · exact Or.inl ((mem _ _).mpr h)
    · exact Or.inr (Or.inl ((mem _ _).mpr h))
    · exact Or.inr (Or.inr (Or.inl (rev h)))
    · exact Or.inr (Or.inr (Or.inr (rev h)))
  simpa only [classes,mem] using profiles _ _ (ind x ⟨_,he,Sym2.mem_mk_left ..⟩)
    (ind y ⟨_,he,Sym2.mem_mk_right ..⟩) cov every

theorem sparse_outside_on_support [DecidableRel G.Adj] {d : ℕ} (reg : ∀ v, G.degree v = d)
    (sub : P ⊆ edges G)
    (closed : ∀ e ∈ P, ∀ f ∈ P, ∀ x ∈ e, ∀ y ∈ f, G.Adj x y → s(x,y) ∈ P)
    (strong : ∀ e ∈ P, ∀ f ∈ P, ∃ x ∈ e, ∃ y ∈ f, G.Adj x y)
    (tri : ∀ {a b c}, endpoint P a → endpoint P b → endpoint P c → G.Adj a b → G.Adj b c → ¬G.Adj c a)
    (v : Fin 5 → Fin n) (pc : ∀ i, s(v i,v (i+1)) ∈ P) :
    ∃ a b, s(a,b) ∈ P ∧
      2*(P.filter (fun f => ¬ f.toFinset ⊆ G.neighborFinset a ∪ G.neighborFinset b)).card ≤ d*d := by
  classical
  let V := P.biUnion Sym2.toFinset
  let D (i j : Fin 5) := G.neighborFinset (v i) ∪ G.neighborFinset (v j)
  let U (i j : Fin 5) := V \ D i j
  have detail {x i j} (hx : x ∈ U i j) :
      (∃ e ∈ P, x ∈ e) ∧ ¬G.Adj x (v i) ∧ ¬G.Adj x (v j) := by
    have h := Finset.mem_sdiff.mp hx
    obtain ⟨e,he,hx⟩ := Finset.mem_biUnion.mp h.1
    refine ⟨⟨e,he,Sym2.mem_toFinset.mp hx⟩,?_,?_⟩
    · exact fun h' => h.2 (Finset.mem_union_left _ ((G.mem_neighborFinset _ _).mpr h'.symm))
    · exact fun h' => h.2 (Finset.mem_union_right _ ((G.mem_neighborFinset _ _).mpr h'.symm))
  have left {x} (hx : x ∈ U 0 1) : G.Adj x (v 2) ∧ G.Adj x (v 4) := by
    obtain ⟨⟨e,he,hxe⟩,h0,h1⟩ := detail hx
    exact (missed_vertices sub closed strong tri v pc he hxe).1 h0 h1
  have right {x} (hx : x ∈ U 2 3) : G.Adj x (v 1) ∧ G.Adj x (v 4) := by
    obtain ⟨⟨e,he,hxe⟩,h2,h3⟩ := detail hx
    exact (missed_vertices sub closed strong tri v pc he hxe).2 h2 h3
  have dis : Disjoint (U 0 1) (U 2 3) := Finset.disjoint_left.mpr fun _ h1 h2 =>
    (detail h1).2.2 (right h2).1
  have cover : U 0 1 ∪ U 2 3 ⊆ G.neighborFinset (v 4) := by
    intro x hx
    apply (G.mem_neighborFinset _ _).mpr
    rcases Finset.mem_union.mp hx with h|h
    · exact (left h).2.symm
    · exact (right h).2.symm
  have size := Finset.card_le_card cover
  rw [Finset.card_union_of_disjoint dis,SimpleGraph.card_neighborFinset_eq_degree,reg] at size
  have bound (i j) (small : 2*(U i j).card ≤ d) :
      2*(P.filter fun f => ¬ f.toFinset ⊆ D i j).card ≤ d*d := by
    have subs : P.filter (fun f => ¬ f.toFinset ⊆ D i j) ⊆ (U i j).biUnion (fun x => G.incidenceFinset x) := by
      intro f hf
      obtain ⟨hP,hn⟩ := Finset.mem_filter.mp hf
      obtain ⟨x,hxf,hxD⟩ := Finset.not_subset.mp hn
      have hxU : x ∈ U i j := Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨f,hP,hxf⟩,hxD⟩
      apply Finset.mem_biUnion.mpr
      refine ⟨x,hxU,?_⟩
      rw [G.incidenceFinset_eq_filter, Finset.mem_filter]
      exact ⟨by simpa [edges] using sub hP, Sym2.mem_toFinset.mp hxf⟩
    have c : (P.filter fun f => ¬ f.toFinset ⊆ D i j).card ≤ (U i j).card*d :=
      (Finset.card_le_card subs).trans
        (Finset.card_biUnion_le_card_mul _ _ _ (fun x _ => (G.card_incidenceFinset_eq_degree x).le.trans (reg x).le))
    nlinarith only [c, Nat.mul_le_mul_right d small]
  by_cases h : 2*(U 0 1).card ≤ d
  · exact ⟨_,_,pc 0,bound 0 1 h⟩
  · exact ⟨_,_,pc 2,bound 2 3 (by omega)⟩

theorem sparse_outside [DecidableRel G.Adj] {d : ℕ} (reg : ∀ v, G.degree v = d)
    (sub : P ⊆ edges G)
    (closed : ∀ e ∈ P, ∀ f ∈ P, ∀ x ∈ e, ∀ y ∈ f, G.Adj x y → s(x,y) ∈ P)
    (strong : ∀ e ∈ P, ∀ f ∈ P, ∃ x ∈ e, ∃ y ∈ f, G.Adj x y)
    (tri : ∀ {a b c}, G.Adj a b → G.Adj b c → ¬G.Adj c a)
    (v : Fin 5 → Fin n) (pc : ∀ i, s(v i,v (i+1)) ∈ P) :
    ∃ a b, s(a,b) ∈ P ∧
      2*(P.filter (fun f => ¬ f.toFinset ⊆ G.neighborFinset a ∪ G.neighborFinset b)).card ≤ d*d :=
  sparse_outside_on_support reg sub closed strong (fun _ _ _ => tri) v pc

end MatchCycle.Pentagon


namespace MatchCycle
open OMA.S_arxiv_1812_05930

/-- In a strong clique closed under all edges between its endpoints, either there
is a 2-colouring or there is a closed walk of length five using edges of the clique. -/
theorem coloring_or_pentagon {n : ℕ} {G : SimpleGraph (Fin n)} {P : Finset (Sym2 (Fin n))}
    (closed : ∀ e ∈ P, ∀ f ∈ P, ∀ x ∈ e, ∀ y ∈ f, G.Adj x y → s(x,y) ∈ P)
    (strong : ∀ e ∈ P, ∀ f ∈ P, ∃ x ∈ e, ∃ y ∈ f, G.Adj x y) :
    (∃ c : Fin n → Fin 2, ∀ a b, s(a,b) ∈ P → c a ≠ c b) ∨
    ∃ v : Fin 5 → Fin n, ∀ i, s(v i,v (i+1)) ∈ P := by
  classical
  by_cases empty : P = ∅
  · left
    subst P
    exact ⟨fun _ => 0, by simp⟩
  obtain ⟨e,he⟩ := Finset.nonempty_iff_ne_empty.mpr empty
  induction e using Sym2.inductionOn with
  | _ x y =>
    let J (a b : Fin n) := s(a,b) ∈ P
    have sym {a b} (h : J a b) : J b a := by simpa only [J,Sym2.eq_swap] using h
    let red (v : Fin n) := ∃ p, J y p ∧ J p v
    have cover {a b} (hab : J a b) : red a ∨ red b := by
      obtain ⟨i,hi,j,hj,adj⟩ := strong _ he _ hab
      have hij : J i j := closed _ he _ hab i hi j hj adj
      rcases Sym2.mem_iff.mp hi with rfl|rfl <;> rcases Sym2.mem_iff.mp hj with rfl|rfl
      · exact Or.inl ⟨_,sym he,hij⟩
      · exact Or.inr ⟨_,sym he,hij⟩
      · exact Or.inr ⟨_,hij,hab⟩
      · exact Or.inl ⟨_,hij,sym hab⟩
    by_cases same : ∃ a b, J a b ∧ red a ∧ red b
    · right
      obtain ⟨a,b,ab,⟨p,yp,pa⟩,q,yq,qb⟩ := same
      let v : Fin 5 → Fin n := ![y,p,a,b,q]
      refine ⟨v,?_⟩
      intro i
      fin_cases i
      · exact yp
      · exact pa
      · exact ab
      · exact sym qb
      · exact sym yq
    · left
      let c (a : Fin n) : Fin 2 := if red a then 0 else 1
      refine ⟨c,?_⟩
      intro a b hab
      have one := cover hab
      have both : ¬ (red a ∧ red b) := fun h => same ⟨a,b,hab,h⟩
      by_cases ha : red a
      · have hb : ¬red b := fun h => both ⟨ha,h⟩
        simp [c,ha,hb]
      · have hb : red b := one.resolve_left ha
        simp [c,ha,hb]

end MatchCycle
namespace MatchChain
open OMA.S_arxiv_1812_05930

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
variable (P : Finset (Sym2 (Fin n)))

private def near (x : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun y => s(x,y) ∈ P

private theorem mem_near {x y : Fin n} : y ∈ near P x ↔ s(x,y) ∈ P := by simp [near]

private theorem near_sym {x y : Fin n} (h : y ∈ near P x) : x ∈ near P y := by
  rw [mem_near] at h ⊢
  rwa [Sym2.eq_swap]

theorem bipartite_private_dominating
    (sub : P ⊆ edges G) (hne : P.Nonempty)
    (closed : ∀ e ∈ P, ∀ f ∈ P, ∀ x ∈ e, ∀ y ∈ f, G.Adj x y → s(x,y) ∈ P)
    (strong : ∀ e ∈ P, ∀ f ∈ P, ∃ x ∈ e, ∃ y ∈ f, G.Adj x y)
    (c : Fin n → Fin 2) (proper : ∀ x y, s(x,y) ∈ P → c x ≠ c y) :
    ∃ a b, s(a,b) ∈ P ∧
      P.filter (fun f => ¬ f.toFinset ⊆ G.neighborFinset a ∪ G.neighborFinset b) = ∅ := by
  classical
  have nested (x y) (hxy : c x = c y) : near P x ⊆ near P y ∨ near P y ⊆ near P x := by
    by_contra! hh
    obtain ⟨z,hzx,hzy⟩ := Finset.not_subset.mp hh.1
    obtain ⟨t,hty,htx⟩ := Finset.not_subset.mp hh.2
    have hxz := (mem_near P).mp hzx
    have hyt := (mem_near P).mp hty
    obtain ⟨u,hu,v,hv,huv⟩ := strong _ hxz _ hyt
    have join := closed _ hxz _ hyt u hu v hv huv
    have hzcol := proper x z hxz
    have htcol := proper y t hyt
    rcases Sym2.mem_iff.mp hu with rfl|rfl <;> rcases Sym2.mem_iff.mp hv with rfl|rfl
    · exact (proper _ _ join) hxy
    · exact htx ((mem_near P).mpr join)
    · exact hzy (near_sym P ((mem_near P).mpr join))
    · exact (proper _ _ join) (by omega)
  obtain ⟨e,he⟩ := hne
  induction e using Sym2.inductionOn with
  | _ x y =>
    have hxy := proper x y he
    have top (z : Fin n) : ∃ z' : Fin n, c z' = c z ∧ ∀ v, c v = c z → near P v ⊆ near P z' := by
      let U := Finset.univ.filter fun u => c u = c z
      obtain ⟨z',hz,hmax⟩ := U.exists_max_image (fun u => (near P u).card)
        ⟨z,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩
      have hz' := (Finset.mem_filter.mp hz).2
      refine ⟨z',hz',?_⟩
      intro v hv
      have hc := hmax v (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩)
      rcases nested v z' (hv.trans hz'.symm) with hs|hs
      · exact hs
      · exact (Finset.eq_of_subset_of_card_le hs hc).symm.subset
    obtain ⟨a,ha,hcov_a⟩ := top x
    obtain ⟨b,hb,hcov_b⟩ := top y
    have hay : y ∈ near P a := hcov_a x rfl ((mem_near P).mpr he)
    have hab : a ∈ near P b := hcov_b y rfl (near_sym P hay)
    refine ⟨a,b,(mem_near P).mp (near_sym P hab), Finset.eq_empty_iff_forall_notMem.mpr ?_⟩
    intro f hf
    obtain ⟨hfP,hn⟩ := Finset.mem_filter.mp hf
    apply hn
    intro w hw
    obtain ⟨v,rfl⟩ := Sym2.mem_iff_exists.mp (Sym2.mem_toFinset.mp hw)
    have hvw : w ∈ near P v := near_sym P ((mem_near P).mpr hfP)
    by_cases hv : c v = c x
    · have hed := sub ((mem_near P).mp (hcov_a v hv hvw))
      exact Finset.mem_union_left _ ((G.mem_neighborFinset ..).mpr (by simpa [edges] using hed))
    · have hvy : c v = c y := by omega
      have hed := sub ((mem_near P).mp (hcov_b v hvy hvw))
      exact Finset.mem_union_right _ ((G.mem_neighborFinset ..).mpr (by simpa [edges] using hed))

theorem bipartite_private_graph
    (sub : P ⊆ edges G) (hne : P.Nonempty)
    (closed : ∀ e ∈ P, ∀ f ∈ P, ∀ x ∈ e, ∀ y ∈ f, G.Adj x y → s(x,y) ∈ P)
    (strong : ∀ e ∈ P, ∀ f ∈ P, ∃ x ∈ e, ∃ y ∈ f, G.Adj x y)
    (bip : (SimpleGraph.fromEdgeSet (P : Set (Sym2 (Fin n)))).IsBipartite) :
    ∃ a b, s(a,b) ∈ P ∧
      P.filter (fun f => ¬ f.toFinset ⊆ G.neighborFinset a ∪ G.neighborFinset b) = ∅ := by
  obtain ⟨c⟩ := bip
  apply bipartite_private_dominating G P sub hne closed strong c
  intro x y hxy
  have adj : G.Adj x y := by simpa [edges] using sub hxy
  exact c.valid ⟨hxy,adj.ne⟩

end MatchChain
namespace MatchCycle
open OMA.S_arxiv_1812_05930

theorem private_cover_of_triangle_free {n d : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (reg : ∀ v, G.degree v = d) {P : Finset (Sym2 (Fin n))} (sub : P ⊆ edges G) (hne : P.Nonempty)
    (closed : ∀ e ∈ P, ∀ f ∈ P, ∀ x ∈ e, ∀ y ∈ f, G.Adj x y → s(x,y) ∈ P)
    (strong : ∀ e ∈ P, ∀ f ∈ P, ∃ x ∈ e, ∃ y ∈ f, G.Adj x y)
    (tri : ∀ {a b c}, Pentagon.endpoint P a → Pentagon.endpoint P b → Pentagon.endpoint P c →
      G.Adj a b → G.Adj b c → ¬G.Adj c a) :
    ∃ a b, s(a,b) ∈ P ∧
      2*(P.filter (fun f => ¬ f.toFinset ⊆ G.neighborFinset a ∪ G.neighborFinset b)).card ≤ d*d := by
  rcases coloring_or_pentagon closed strong with ⟨c,hc⟩|⟨v,hv⟩
  · obtain ⟨a,b,hab,empty⟩ := MatchChain.bipartite_private_dominating G P sub hne closed strong c hc
    exact ⟨a,b,hab,by simp [empty]⟩
  · exact Pentagon.sparse_outside_on_support reg sub closed strong tri v hv

end MatchCycle

namespace RegularMatch
open OMA.S_arxiv_1812_05930 MatchGreedy
open MatchCycle.Pentagon (endpoint)
variable {n d : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]

abbrev Closed (P : Finset (Sym2 (Fin n))) :=
  ∀ e ∈ P, ∀ f ∈ P, ∀ x ∈ e, ∀ y ∈ f, G.Adj x y → s(x,y) ∈ P
abbrev Strong (P : Finset (Sym2 (Fin n))) :=
  ∀ e ∈ P, ∀ f ∈ P, ∃ x ∈ e, ∃ y ∈ f, G.Adj x y
abbrev Clique4 (P : Finset (Sym2 (Fin n))) :=
  ∃ v : Fin 4 → Fin n, ∀ i j, i ≠ j → s(v i,v j) ∈ P
abbrev NoTriangle (P : Finset (Sym2 (Fin n))) :=
  ∀ {a b c}, endpoint P a → endpoint P b → endpoint P c →
    G.Adj a b → G.Adj b c → ¬G.Adj c a
abbrev Good (P : Finset (Sym2 (Fin n))) (d : ℕ) :=
  ∃ a b, s(a,b) ∈ P ∧ 2*(missedEdges G P a b).card ≤
    d*d + 2*d*(G.neighborFinset a ∩ G.neighborFinset b).card

theorem cross_any {e f : Sym2 (Fin n)} (hef : f ∈ conflicts G e) :
    ∃ x ∈ e, ∃ y ∈ f, G.Adj x y := by
  obtain ⟨z,hz,hf⟩ := Finset.mem_biUnion.mp hef
  obtain ⟨valid,x,hxe,hxz⟩ := in_block.mp hz
  obtain ⟨vf,y,hyz,hyf⟩ := in_block.mp hf
  by_cases same : x = y
  · subst y
    obtain ⟨u,rfl⟩ := Sym2.mem_iff_exists.mp hyf
    exact ⟨x,hxe,u,Sym2.mem_mk_right ..,by simpa [edges] using vf⟩
  · exact ⟨x,hxe,y,hyf,by simpa [edges,(Sym2.mem_and_mem_iff same).mp ⟨hxz,hyz⟩] using valid⟩

theorem regular_from_triangle_case (hd : 0<d) (reg : ∀ v, G.degree v = d)
    (remaining : ∀ P, P ⊆ edges G → P.Nonempty → Closed (G:=G) P → Strong (G:=G) P →
      ¬Clique4 P → ¬NoTriangle (G:=G) P → Good (G:=G) P d) :
    ∃ M, inducedMatching G M ∧ 2*n ≤ 5*d*M.card := by
  classical
  obtain ⟨M,hm⟩ := exists_minimum_cost_maximum G
  refine ⟨M,hm.1.1,target_of_private_miss G hd reg M hm ?_⟩
  intro e he
  let P := privateEdges G M e
  have se : e ∈ edges G := hm.1.1.1 he
  have ne : P.Nonempty := ⟨e,Finset.mem_filter.mpr ⟨se,conflicts_self se,fun u hu h =>
    ((induced_iff_conflicts G M).mp hm.1.1).2 u hu e he (conflicts_symm se (hm.1.1.1 hu) h)⟩⟩
  have sub : P ⊆ edges G := Finset.filter_subset ..
  have closed : Closed (G:=G) P := by
    intro f hf k hk x hx y hy hxy
    apply private_endpoint_closure hm.1 (by simpa [edges] using hxy)
    intro z hz
    rcases Sym2.mem_iff.mp hz with rfl|rfl
    · exact ⟨f,hf,hx⟩
    · exact ⟨k,hk,hy⟩
  have strong : Strong (G:=G) P := fun _ hf _ hk => cross_any (privateEdges_pair hm.1 he hf hk)
  by_cases hc : Clique4 P
  · obtain ⟨v,hv⟩ := hc
    apply MatchFiveClique.four_clique_witness_via_cut G reg P sub strong v hv
    intro A Q hQ hA hit
    exact MatchK4.cut_edge_bound G reg P sub closed strong A hA Q hQ hit
  by_cases tri : NoTriangle (G:=G) P
  · obtain ⟨a,b,h,hb⟩ := MatchCycle.private_cover_of_triangle_free reg sub ne closed strong tri
    exact ⟨a,b,h,hb.trans (Nat.le_add_right ..)⟩
  exact remaining P sub ne closed strong hc tri

theorem triangle_free_regular (hd : 0<d) (reg : ∀ v, G.degree v = d)
    (tri : ∀ a b c, G.Adj a b → G.Adj b c → ¬G.Adj c a) :
    ∃ M, inducedMatching G M ∧ 2*n ≤ 5*d*M.card := by
  apply regular_from_triangle_case hd reg
  intro P _ _ _ _ _ h
  exact False.elim (h (fun {a b c} _ _ _ => tri a b c))

end RegularMatch


namespace MatchCycle
open OMA.S_arxiv_1812_05930

/-- A 2K₂-free symmetric edge relation containing a triangle but no K₄ has a
triangle dominating every nonisolated vertex. -/
theorem dominating_triangle_of_cross
    {V : Type*} [Fintype V] (J : V → V → Prop) (sym : ∀ {a b}, J a b → J b a)
    (cross : ∀ {a b c d}, J a b → J c d → J a c ∨ J a d ∨ J b c ∨ J b d)
    (triangle : ∃ a b c, J a b ∧ J b c ∧ J c a)
    (noFour : ∀ {a b c y}, J a b → J b c → J c a → J y a → J y b → ¬ J y c) :
    ∃ a b c, J a b ∧ J b c ∧ J c a ∧ ∀ z y, J z y → J a z ∨ J b z ∨ J c z := by
  classical
  let D (a b c : V) := Finset.univ.filter (fun w => J a w ∨ J b w ∨ J c w)
  have mem (a b c w) : w ∈ D a b c ↔ J a w ∨ J b w ∨ J c w := by simp [D]
  let tris := Finset.univ.filter (fun t : V × V × V => J t.1 t.2.1 ∧ J t.2.1 t.2.2 ∧ J t.2.2 t.1)
  have htr : tris.Nonempty := by
    obtain ⟨a,b,c,h⟩ := triangle
    exact ⟨(a,b,c),Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
  obtain ⟨⟨a,b,c⟩,inABC,best⟩ := tris.exists_max_image (fun t => (D t.1 t.2.1 t.2.2).card) htr
  obtain ⟨ab,bc,ca⟩ : J a b ∧ J b c ∧ J c a := (Finset.mem_filter.mp inABC).2
  have bound {r s t} (rs : J r s) (st : J s t) (tr : J t r) :
      (D r s t).card ≤ (D a b c).card := best (r,s,t) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,rs,st,tr⟩)
  refine ⟨a,b,c,ab,bc,ca,?_⟩
  intro z y zy
  by_contra none
  have separate {i j} (ij : J i j) (iz : ¬J i z) (jz : ¬J j z) : J y i ∨ J y j := by
    rcases cross zy ij with h|h|h|h
    · exact (iz (sym h)).elim
    · exact (jz (sym h)).elim
    · exact Or.inl h
    · exact Or.inr h
  have az : ¬J a z := fun h => none (Or.inl h)
  have bz : ¬J b z := fun h => none (Or.inr (Or.inl h))
  have cz : ¬J c z := fun h => none (Or.inr (Or.inr h))
  have exchange {r s t} (st : J s t) (yr : ¬J y r) (ys : J y s) (yt : J y t)
      (rz : ¬J r z) (sz : ¬J s z) (tz : ¬J t z) :
      (D r s t).card < (D y s t).card := by
    apply Finset.card_lt_card
    apply Finset.ssubset_iff_subset_ne.mpr
    constructor
    · intro w hw
      apply (mem _ _ _ _).mpr
      rcases (mem _ _ _ _).mp hw with rw'|sw|tw
      · by_contra missed
        have yw : ¬J y w := fun h => missed (Or.inl h)
        have sw : ¬J s w := fun h => missed (Or.inr (Or.inl h))
        have tw : ¬J t w := fun h => missed (Or.inr (Or.inr h))
        have zw : J z w := by
          rcases cross zy rw' with h|h|h|h
          · exact (rz (sym h)).elim
          · exact h
          · exact (yr h).elim
          · exact (yw h).elim
        rcases cross st zw with h|h|h|h
        · exact sz h
        · exact sw h
        · exact tz h
        · exact tw h
      · exact Or.inr (Or.inl sw)
      · exact Or.inr (Or.inr tw)
    · intro eqn
      have yes : z ∈ D y s t := (mem _ _ _ _).mpr (Or.inl (sym zy))
      have old := (mem _ _ _ _).mp (eqn.symm ▸ yes)
      tauto
  have rot (r s t) : D r s t = D s t r := by ext w; simp only [mem]; tauto
  by_cases ya : J y a
  · by_cases yb : J y b
    · have yc := noFour ab bc ca ya yb
      have less := exchange ab yc ya yb cz az bz
      rw [rot c a b] at less
      exact (Nat.not_lt_of_ge (bound ya ab (sym yb))) less
    · have yc := (separate bc bz cz).resolve_left yb
      have less := exchange ca yb yc ya bz cz az
      rw [← rot a b c] at less
      exact (Nat.not_lt_of_ge (bound yc ca (sym ya))) less
  · have yb := (separate ab az bz).resolve_left ya
    have yc := (separate ca cz az).resolve_right ya
    exact (Nat.not_lt_of_ge (bound yb bc (sym yc))) (exchange bc ya yb yc az bz cz)

theorem private_dominating_triangle {n : ℕ} {G : SimpleGraph (Fin n)} {P : Finset (Sym2 (Fin n))}
    (closed : ∀ e ∈ P, ∀ f ∈ P, ∀ x ∈ e, ∀ y ∈ f, G.Adj x y → s(x,y) ∈ P)
    (strong : ∀ e ∈ P, ∀ f ∈ P, ∃ x ∈ e, ∃ y ∈ f, G.Adj x y)
    (triangle : ∃ a b c, s(a,b) ∈ P ∧ s(b,c) ∈ P ∧ s(c,a) ∈ P)
    (noFour : ∀ {a b c y}, s(a,b) ∈ P → s(b,c) ∈ P → s(c,a) ∈ P →
      s(y,a) ∈ P → s(y,b) ∈ P → s(y,c) ∉ P) :
    ∃ a b c, s(a,b) ∈ P ∧ s(b,c) ∈ P ∧ s(c,a) ∈ P ∧
      ∀ e ∈ P, ∀ z ∈ e, s(a,z) ∈ P ∨ s(b,z) ∈ P ∨ s(c,z) ∈ P := by
  let J (a b : Fin n) := s(a,b) ∈ P
  have sym : ∀ {a b}, J a b → J b a := by intro a b h; simpa only [J,Sym2.eq_swap] using h
  have cross {a b c d} (h : J a b) (h' : J c d) : J a c ∨ J a d ∨ J b c ∨ J b d := by
    obtain ⟨x,hx,y,hy,hxy⟩ := strong _ h _ h'
    have edge := closed _ h _ h' x hx y hy hxy
    rcases Sym2.mem_iff.mp hx with rfl|rfl <;> rcases Sym2.mem_iff.mp hy with rfl|rfl <;>
      first | exact Or.inl edge | exact Or.inr (Or.inl edge) | exact Or.inr (Or.inr (Or.inl edge)) | exact Or.inr (Or.inr (Or.inr edge))
  obtain ⟨a,b,c,ab,bc,ca,dom⟩ := dominating_triangle_of_cross J sym cross triangle noFour
  refine ⟨a,b,c,ab,bc,ca,?_⟩
  intro e he z hz
  obtain ⟨y,rfl⟩ := Sym2.mem_iff_exists.mp hz
  exact dom z y he

end MatchCycle

namespace RegularMatch
open OMA.S_arxiv_1812_05930
open MatchCycle.Pentagon (endpoint)
variable {n d : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]

theorem no_four_of_not_clique4 {P : Finset (Sym2 (Fin n))} (no : ¬Clique4 P) :
    ∀ {a b c y}, s(a,b) ∈ P → s(b,c) ∈ P → s(c,a) ∈ P →
      s(y,a) ∈ P → s(y,b) ∈ P → s(y,c) ∉ P := by
  intro a b c y ab bc ca ya yb yc
  apply no
  refine ⟨![a,b,c,y],?_⟩
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [Sym2.eq_swap]

theorem dominating_of_remaining {P : Finset (Sym2 (Fin n))} (closed : Closed (G:=G) P)
    (strong : Strong (G:=G) P) (no : ¬Clique4 P) (tri : ¬NoTriangle (G:=G) P) :
    ∃ a b c, s(a,b) ∈ P ∧ s(b,c) ∈ P ∧ s(c,a) ∈ P ∧
      ∀ e ∈ P, ∀ z ∈ e, s(a,z) ∈ P ∨ s(b,z) ∈ P ∨ s(c,z) ∈ P := by
  unfold NoTriangle at tri
  push Not at tri
  obtain ⟨a,b,c,⟨e,he,ha⟩,⟨f,hf,hb⟩,⟨g,hg,hc⟩,hab,hbc,hca⟩ := tri
  exact MatchCycle.private_dominating_triangle closed strong
    ⟨a,b,c,closed e he f hf a ha b hb hab,closed f hf g hg b hb c hc hbc,
      closed g hg e he c hc a ha hca⟩ (no_four_of_not_clique4 no)

end RegularMatch

namespace MatchSubgraph

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {H G : SimpleGraph V} [DecidableRel H.Adj] [DecidableRel G.Adj]

omit [DecidableEq V] in
theorem neighbor_mono (sub : H ≤ G) (v : V) : H.neighborFinset v ⊆ G.neighborFinset v :=
  fun w hw => (G.mem_neighborFinset v w).mpr (sub ((H.mem_neighborFinset v w).mp hw))

theorem witness_mono (sub : H ≤ G) (P : Finset (Sym2 V)) (a b : V) (d : ℕ)
    (h : 2*(P.filter (fun f => ¬f.toFinset ⊆ H.neighborFinset a ∪ H.neighborFinset b)).card ≤
      d*d + 2*d*(H.neighborFinset a ∩ H.neighborFinset b).card) :
    2*(P.filter (fun f => ¬f.toFinset ⊆ G.neighborFinset a ∪ G.neighborFinset b)).card ≤
      d*d + 2*d*(G.neighborFinset a ∩ G.neighborFinset b).card := by
  have hU := Finset.union_subset_union (neighbor_mono sub a) (neighbor_mono sub b)
  have hI := Finset.inter_subset_inter (neighbor_mono sub a) (neighbor_mono sub b)
  have miss :
      (P.filter (fun f => ¬f.toFinset ⊆ G.neighborFinset a ∪ G.neighborFinset b)).card ≤
      (P.filter (fun f => ¬f.toFinset ⊆ H.neighborFinset a ∪ H.neighborFinset b)).card := by
    apply Finset.card_le_card
    intro f hf
    obtain ⟨hfP,hfG⟩ := Finset.mem_filter.mp hf
    exact Finset.mem_filter.mpr ⟨hfP,fun hs => hfG (hs.trans hU)⟩
  exact (Nat.mul_le_mul_left _ miss).trans
    (h.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Finset.card_le_card hI)) _))

theorem lift_witness (sub : H ≤ G) (P : Finset (Sym2 V)) (d : ℕ)
    (h : ∃ a b, s(a,b) ∈ P ∧
      2*(P.filter (fun f => ¬f.toFinset ⊆ H.neighborFinset a ∪ H.neighborFinset b)).card ≤
      d*d + 2*d*(H.neighborFinset a ∩ H.neighborFinset b).card) :
    ∃ a b, s(a,b) ∈ P ∧
      2*(P.filter (fun f => ¬f.toFinset ⊆ G.neighborFinset a ∪ G.neighborFinset b)).card ≤
      d*d + 2*d*(G.neighborFinset a ∩ G.neighborFinset b).card := by
  obtain ⟨a,b,hP,hAB⟩ := h
  exact ⟨a,b,hP,witness_mono sub P a b d hAB⟩

theorem missed_le_outside_degree (H : SimpleGraph V) [DecidableRel H.Adj]
    (P : Finset (Sym2 V)) (sub : P ⊆ H.edgeFinset) (a b : V) :
    (P.filter (fun f => ¬f.toFinset ⊆ H.neighborFinset a ∪ H.neighborFinset b)).card ≤
      ∑ z ∈ Finset.univ.filter (fun z => ¬H.Adj a z ∧ ¬H.Adj b z), H.degree z := by
  classical
  let U := Finset.univ.filter (fun z => ¬H.Adj a z ∧ ¬H.Adj b z)
  have incl : P.filter (fun f => ¬f.toFinset ⊆ H.neighborFinset a ∪ H.neighborFinset b) ⊆
      U.biUnion (fun z => H.incidenceFinset z) := by
    intro f h
    obtain ⟨hfP,missing⟩ := Finset.mem_filter.mp h
    obtain ⟨z,hz,hnot⟩ := Finset.not_subset.mp missing
    have hzU : z ∈ U := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_,?_⟩
      · intro ha
        exact hnot (Finset.mem_union_left _ ((H.mem_neighborFinset ..).mpr ha))
      · intro hb
        exact hnot (Finset.mem_union_right _ ((H.mem_neighborFinset ..).mpr hb))
    apply Finset.mem_biUnion.mpr
    refine ⟨z,hzU,?_⟩
    rw [H.incidenceFinset_eq_filter]
    exact Finset.mem_filter.mpr ⟨sub hfP,Sym2.mem_toFinset.mp hz⟩
  have h := (Finset.card_le_card incl).trans Finset.card_biUnion_le
  simpa only [U,H.card_incidenceFinset_eq_degree] using h

theorem subset_edgeFinset_of_adj (H : SimpleGraph V) [DecidableRel H.Adj]
    (P : Finset (Sym2 V)) (h : ∀ x y, s(x,y) ∈ P → H.Adj x y) : P ⊆ H.edgeFinset := by
  intro f
  induction f using Sym2.inductionOn with
  | _ x y => intro he; exact SimpleGraph.mem_edgeFinset.mpr (h x y he)

theorem lift_outside_general (hg : H ≤ G) (P : Finset (Sym2 V)) (hP : P ⊆ H.edgeFinset)
    (hp : ∀ a b, H.Adj a b → s(a,b) ∈ P) (d : ℕ)
    (h : ∃ a b, H.Adj a b ∧ 2*(∑ z ∈ Finset.univ.filter (fun z => ¬H.Adj a z ∧ ¬H.Adj b z), H.degree z) ≤
       d*d + 2*d*(H.neighborFinset a ∩ H.neighborFinset b).card) :
    ∃ a b, s(a,b) ∈ P ∧
      2*(P.filter (fun f => ¬f.toFinset ⊆ G.neighborFinset a ∪ G.neighborFinset b)).card ≤
      d*d + 2*d*(G.neighborFinset a ∩ G.neighborFinset b).card := by
  obtain ⟨a,b,hab,hw⟩ := h
  exact ⟨a,b,hp a b hab,witness_mono hg P a b d
    ((Nat.mul_le_mul_left 2 (missed_le_outside_degree H P hP a b)).trans hw)⟩

section
open OMA.S_arxiv_1812_05930
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {P : Finset (Sym2 (Fin n))}

omit [DecidableRel G.Adj] in
theorem privateGraph_le (sub : P ⊆ edges G) :
    SimpleGraph.fromEdgeSet (P : Set (Sym2 (Fin n))) ≤ G := by
  intro x y h
  simpa [edges] using sub h.1

omit [DecidableRel G.Adj] in
theorem privateGraph_adj (sub : P ⊆ edges G) {x y : Fin n} :
    (SimpleGraph.fromEdgeSet (P : Set (Sym2 (Fin n)))).Adj x y ↔ s(x,y) ∈ P := by
  refine ⟨fun h => h.1, fun h => ⟨h,?_⟩⟩
  exact (show G.Adj x y by simpa [edges] using sub h).ne

theorem privateGraph_cap (sub : P ⊆ edges G) (d : ℕ) (reg : ∀ v, G.degree v = d)
    (v : Fin n) : (SimpleGraph.fromEdgeSet (P : Set (Sym2 (Fin n)))).degree v ≤ d :=
  ((SimpleGraph.fromEdgeSet (P : Set (Sym2 (Fin n)))).degree_le_of_le (privateGraph_le sub)).trans_eq (reg v)

omit [DecidableRel G.Adj] in
theorem privateGraph_edges (sub : P ⊆ edges G) :
    P ⊆ (SimpleGraph.fromEdgeSet (P : Set (Sym2 (Fin n)))).edgeFinset := by
  intro f
  induction f using Sym2.inductionOn with
  | _ x y =>
    intro hf
    exact SimpleGraph.mem_edgeFinset.mpr ((privateGraph_adj sub).mpr hf)

set_option maxHeartbeats 2000000 in
theorem lift_outside_witness (sub : P ⊆ edges G) (d : ℕ)
    (wit : let H := SimpleGraph.fromEdgeSet (P : Set (Sym2 (Fin n)))
      ∃ a b, H.Adj a b ∧ 2*(∑ z ∈ Finset.univ.filter (fun z => ¬H.Adj a z ∧ ¬H.Adj b z), H.degree z) ≤
        d*d + 2*d*(H.neighborFinset a ∩ H.neighborFinset b).card) :
    ∃ a b, s(a,b) ∈ P ∧
      2*(P.filter (fun f => ¬f.toFinset ⊆ G.neighborFinset a ∪ G.neighborFinset b)).card ≤
      d*d + 2*d*(G.neighborFinset a ∩ G.neighborFinset b).card := by
  exact lift_outside_general (G := G) (H := SimpleGraph.fromEdgeSet (P : Set (Sym2 (Fin n))))
    (privateGraph_le sub) P (subset_edgeFinset_of_adj _ P (fun _ _ h => (privateGraph_adj sub).mpr h))
    (fun _ _ h => h.1) d wit


end
end MatchSubgraph

namespace RegularMatch
open OMA.S_arxiv_1812_05930
variable {n d : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]

theorem remaining_inputs (reg : ∀ v, G.degree v = d)
    {P : Finset (Sym2 (Fin n))} (sub : P ⊆ edges G)
    (closed : Closed (G:=G) P) (strong : Strong (G:=G) P)
    (no : ¬Clique4 P) (tri : ¬NoTriangle (G:=G) P) :
    let H := SimpleGraph.fromEdgeSet (P : Set (Sym2 (Fin n)))
    (∀ z, H.degree z ≤ d) ∧
    (∀ a b c e, H.Adj a b → H.Adj c e →
      H.Adj a c ∨ H.Adj a e ∨ H.Adj b c ∨ H.Adj b e) ∧
    ∃ t : Fin 3 → Fin n, (∀ {i j}, i ≠ j → H.Adj (t i) (t j)) ∧
      (∀ x y, H.Adj x y → ∃ i, H.Adj (t i) x) ∧
      (∀ x, ∃ i, ¬H.Adj (t i) x) := by
  classical
  let H := SimpleGraph.fromEdgeSet (P : Set (Sym2 (Fin n)))
  have mem {a b} : H.Adj a b ↔ s(a,b) ∈ P := MatchSubgraph.privateGraph_adj sub
  obtain ⟨a,b,c,ab,bc,ca,dom⟩ := dominating_of_remaining closed strong no tri
  refine ⟨MatchSubgraph.privateGraph_cap sub d reg,?_,![a,b,c],?_,?_,?_⟩
  · intro x y z w hxy hzw
    obtain ⟨r,hr,t,ht,hrt⟩ := strong _ (mem.mp hxy) _ (mem.mp hzw)
    have h := mem.mpr (closed _ (mem.mp hxy) _ (mem.mp hzw) r hr t ht hrt)
    rcases Sym2.mem_iff.mp hr with rfl|rfl <;> rcases Sym2.mem_iff.mp ht with rfl|rfl <;> tauto
  · intro i j hij
    change H.Adj (![a,b,c] i) (![a,b,c] j)
    apply mem.mpr
    fin_cases i <;> fin_cases j <;> simp_all [Sym2.eq_swap]
  · intro x y hxy
    rcases dom _ (mem.mp hxy) x (Sym2.mem_mk_left ..) with h|h|h
    · exact ⟨0,mem.mpr h⟩
    · exact ⟨1,mem.mpr h⟩
    · exact ⟨2,mem.mpr h⟩
  · intro x
    by_contra! hh
    have h0 := mem.mp (hh 0)
    have h1 := mem.mp (hh 1)
    have h2 := mem.mp (hh 2)
    change s(a,x) ∈ P at h0
    change s(b,x) ∈ P at h1
    change s(c,x) ∈ P at h2
    exact no_four_of_not_clique4 no ab bc ca (by simpa only [Sym2.eq_swap] using h0)
       (by simpa only [Sym2.eq_swap] using h1) (by simpa only [Sym2.eq_swap] using h2)

end RegularMatch


namespace MatchStructure

variable {V : Type*} [Fintype V] [DecidableEq V]

def Full (H : SimpleGraph V) (A B : Finset V) : Prop :=
  ∃ a ∈ A, ∀ b ∈ B, H.Adj a b

def Between (H : SimpleGraph V) (A B : Finset V) : Prop :=
  ∃ a ∈ A, ∃ b ∈ B, H.Adj a b

/-- The set of neighborhoods of B in a stable class A is linearly ordered
whenever B is stable and the graph is induced-two-edge-free. -/
theorem full_or_isolated (H : SimpleGraph V) [DecidableRel H.Adj] (A B : Finset V)
    (alive : A.Nonempty)
    (stabA : ∀ a ∈ A, ∀ b ∈ A, ¬H.Adj a b)
    (stabB : ∀ a ∈ B, ∀ b ∈ B, ¬H.Adj a b)
    (cross : ∀ a b c d, H.Adj a b → H.Adj c d →
      H.Adj a c ∨ H.Adj a d ∨ H.Adj b c ∨ H.Adj b d) :
    Full H A B ∨ ∃ b ∈ B, ∀ a ∈ A, ¬H.Adj a b := by
  classical
  by_cases h : ∃ b ∈ B, ∀ a ∈ A, ¬H.Adj a b
  · exact Or.inr h
  left
  let S (a : V) := B.filter (H.Adj a)
  obtain ⟨a,ha,maxa⟩ := A.exists_max_image (fun a => (S a).card) alive
  refine ⟨a,ha,?_⟩
  intro b hb
  by_contra nab
  push Not at h
  obtain ⟨a',ha',a'b⟩ := h b hb
  have sub : S a ⊆ S a' := by
    intro t ht
    obtain ⟨htB,at'⟩ := Finset.mem_filter.mp ht
    refine Finset.mem_filter.mpr ⟨htB,?_⟩
    rcases cross a t a' b at' a'b with z|z|z|z
    · exact (stabA a ha a' ha' z).elim
    · exact (nab z).elim
    · exact z.symm
    · exact (stabB t htB b hb z).elim
  have ss : S a ⊂ S a' := Finset.ssubset_iff_subset_ne.mpr ⟨sub,by
    intro eq
    have m : b ∈ S a := eq ▸ Finset.mem_filter.mpr ⟨hb,a'b⟩
    exact nab (Finset.mem_filter.mp m).2⟩
  exact (Nat.not_lt_of_ge (maxa _ ha')) (Finset.card_lt_card ss)

/-- The finite orientation argument: every missing direction forces the two
incoming directions at the other class, so at least one pair is linked. -/
private theorem orientation (F : Fin 3 → Fin 3 → Prop)
    (force : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → ¬F j i → F i j ∧ F k j) :
    ∃ i j, i ≠ j ∧ F i j ∧ F j i := by
  classical
  by_contra! bad
  have ab := force 0 1 2 (by decide) (by decide) (by decide)
  have ba := force 1 0 2 (by decide) (by decide) (by decide)
  have ac := force 0 2 1 (by decide) (by decide) (by decide)
  have ca := force 2 0 1 (by decide) (by decide) (by decide)
  have bc := force 1 2 0 (by decide) (by decide) (by decide)
  have cb := force 2 1 0 (by decide) (by decide) (by decide)
  have ab' := bad 0 1 (by decide)
  have ac' := bad 0 2 (by decide)
  have bc' := bad 1 2 (by decide)
  tauto

/-- Linked singleton-neighbor classes in a dominating triangle. The hypotheses
`cover` and `width` are respectively the 2K₂-free condition with one fixing
triangle edge-endpoint, and the degree obstruction for two large classes. -/
theorem linked (H : SimpleGraph V) [DecidableRel H.Adj] (A : Fin 3 → Finset V)
    (neA : ∀ i, (A i).Nonempty)
    (stable : ∀ i, ∀ a ∈ A i, ∀ b ∈ A i, ¬H.Adj a b)
    (cross : ∀ a b c d, H.Adj a b → H.Adj c d →
      H.Adj a c ∨ H.Adj a d ∨ H.Adj b c ∨ H.Adj b d)
    (cover : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ∀ a ∈ A i, ∀ b ∈ A j, H.Adj a b → ∀ z ∈ A k, H.Adj a z ∨ H.Adj b z)
    (width : ∀ i j, i ≠ j → ∀ v : V,
      (∀ a ∈ A i, H.Adj v a) → (∀ b ∈ A j, H.Adj v b) → False)
    (some_edge : ∃ i j, i ≠ j ∧ Between H (A i) (A j)) :
    ∃ i j, i ≠ j ∧ Full H (A i) (A j) ∧ Full H (A j) (A i) := by
  classical
  let E (i j : Fin 3) := Between H (A i) (A j)
  have sym {i j} (h : E i j) : E j i := by
    obtain ⟨a,ha,b,hb,e⟩ := h
    exact ⟨b,hb,a,ha,e.symm⟩
  have transfer {i j k} (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k)
      (h : E i j) : E i k := by
    by_contra h0
    have absent {x y} (hx : x ∈ A i) (hy : y ∈ A k) : ¬H.Adj x y :=
      fun e => h0 ⟨x,hx,y,hy,e⟩
    obtain ⟨a,ha,b,hb,ab⟩ := h
    have allk (z) (hz : z ∈ A k) : H.Adj b z :=
      (cover i j k ij jk ik a ha b hb ab z hz).resolve_left (absent ha hz)
    obtain ⟨z,hz⟩ := neA k
    apply width i k ik b _ allk
    intro t ht
    exact (cover j k i jk ik.symm ij.symm b hb z hz (allk z hz) t ht).resolve_right
      (fun h => absent ht hz h.symm)
  have allE : ∀ i j, i ≠ j → E i j := by
    obtain ⟨a,b,ab,eab⟩ := some_edge
    obtain ⟨c,ac,bc⟩ : ∃ c : Fin 3, a ≠ c ∧ b ≠ c := by
      fin_cases a <;> fin_cases b <;> decide
    have eac := transfer ab bc ac eab
    have ebc := transfer ab.symm ac bc (sym eab)
    have all (z : Fin 3) : z = a ∨ z = b ∨ z = c := by omega
    intro i j ij
    rcases all i with rfl|rfl|rfl <;> rcases all j with rfl|rfl|rfl <;>
      first | exact (ij rfl).elim | exact eab | exact eac | exact ebc |
        exact sym eab | exact sym eac | exact sym ebc
  apply orientation (fun i j => Full H (A i) (A j))
  intro i j k ij jk ik nji
  obtain ⟨a,ha,none⟩ := (full_or_isolated H (A j) (A i) (neA j) (stable j) (stable i) cross).resolve_left nji
  obtain ⟨b,hb,c,hc,bc⟩ := allE j k jk
  have ca : H.Adj c a :=
    (cover j k i jk ik.symm ij.symm b hb c hc bc a ha).resolve_left (none b hb)
  have cj (z) (hz : z ∈ A j) : H.Adj c z :=
    (cover k i j ik.symm ij jk.symm c hc a ha ca z hz).resolve_right (fun h => none z hz h.symm)
  have miss : ∃ a' ∈ A i, ¬H.Adj c a' := by
    by_contra! h
    exact width i j ij c h cj
  obtain ⟨a',ha',nca⟩ := miss
  refine ⟨⟨a',ha',?_⟩,c,hc,cj⟩
  intro b' hb'
  exact ((cover k j i jk.symm ij.symm ik.symm c hc b' hb' (cj b' hb') a' ha').resolve_left nca).symm

end MatchStructure
namespace MatchK3Counts

theorem local_lower {d a b : ℕ} (h : d*d+2*d*(1+b) < 2*d*a) :
    d+2*(1+b) < 2*a := by
  apply Nat.lt_of_mul_lt_mul_left (a := d)
  calc
    d*(d+2*(1+b)) = d*d+2*d*(1+b) := by ring
    _ < 2*d*a := h
    _ = d*(2*a) := by ring

theorem counts (d : ℕ) (A B : Fin 3 → ℕ)
    (fail : ∀ i, d*d+2*d*(1+B i) < 2*d*A i)
    (total : (∑ i, A i) + 2*(∑ i, B i) + 6 ≤ 3*d)
    (cap : ∀ i, A i ≤ d) :
    (∀ i, d < 2 * A i) ∧
    2*(1 + ∑ i, B i) ≤ d ∧
    (∀ i, 2 * A i * (1 + ∑ j, B j) ≤ d*d) ∧
    (∀ i, 2 * d * (1+B i) ≤ d*d) := by
  have lo (i : Fin 3) := local_lower (fail i)
  have wide (i : Fin 3) : d < 2*A i := by have := lo i; omega
  have small : 2*(1+∑ i, B i) ≤ d := by
    have h0 := lo 0
    have h1 := lo 1
    have h2 := lo 2
    rw [Fin.sum_univ_three, Fin.sum_univ_three] at total
    rw [Fin.sum_univ_three]
    omega
  refine ⟨wide,small,?_,?_⟩
  · intro i
    calc
      _ = A i * (2*(1+∑ j, B j)) := by ring
      _ ≤ d*d := Nat.mul_le_mul (cap i) small
  · intro i
    have hb : B i ≤ ∑ j, B j :=
      Finset.single_le_sum (f := B) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    calc
      _ = d*(2*(1+B i)) := by ring
      _ ≤ d*d := Nat.mul_le_mul_left _ (by omega)

theorem inclusive_lower {d a b : ℕ} (h : d*d+2*d*b < 2*d*a) :
    d+2*b < 2*a := by
  apply Nat.lt_of_mul_lt_mul_left (a := d)
  calc
    d*(d+2*b) = d*d+2*d*b := by ring
    _ < 2*d*a := h
    _ = d*(2*a) := by ring

theorem counts_inclusive (d : ℕ) (A B : Fin 3 → ℕ)
    (fail : ∀ i, d*d+2*d*(B i) < 2*d*A i)
    (total : (∑ i, A i) + 2*(∑ i, B i) ≤ 3*d)
    (cap : ∀ i, A i ≤ d) :
    (∀ i, d < 2 * A i) ∧
    2*(∑ i, B i) ≤ d ∧
    (∀ i, 2 * A i * (∑ j, B j) ≤ d*d) ∧
    (∀ i, 2 * d * (B i) ≤ d*d) := by
  have lo (i : Fin 3) := inclusive_lower (fail i)
  have wide (i : Fin 3) : d < 2*A i := by have := lo i; omega
  have small : 2*(∑ i, B i) ≤ d := by
    have h0 := lo 0
    have h1 := lo 1
    have h2 := lo 2
    rw [Fin.sum_univ_three, Fin.sum_univ_three] at total
    rw [Fin.sum_univ_three]
    omega
  refine ⟨wide,small,?_,?_⟩
  · intro i
    calc
      _ = A i * (2*(∑ j, B j)) := by ring
      _ ≤ d*d := Nat.mul_le_mul (cap i) small
  · intro i
    have hb : B i ≤ ∑ j, B j :=
      Finset.single_le_sum (f := B) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    calc
      _ = d*(2*(B i)) := by ring
      _ ≤ d*d := Nat.mul_le_mul_left _ (by omega)

end MatchK3Counts
namespace MatchK3Counts

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (H : SimpleGraph V) [DecidableRel H.Adj] (c : Fin 3 → V)

def profile (v : V) : Finset (Fin 3) := Finset.univ.filter (fun j => H.Adj (c j) v)
def singles (i : Fin 3) : Finset V := Finset.univ.filter (fun v => profile H c v = {i})
def doubles (i : Fin 3) : Finset V := Finset.univ.filter (fun v => profile H c v = Finset.univ.erase i)

theorem profile_degree_budget (d : ℕ) (cap : ∀ v, H.degree v ≤ d) :
    (∑ i, (singles H c i).card) + 2*(∑ i, (doubles H c i).card) ≤ 3*d := by
  have memprof {v i} : i ∈ profile H c v ↔ H.Adj (c i) v := by simp [profile]
  have ms {v i} : v ∈ singles H c i ↔ profile H c v = {i} := by simp [singles]
  have md {v i} : v ∈ doubles H c i ↔ profile H c v = Finset.univ.erase i := by simp [doubles]
  have ds (i j : Fin 3) : Disjoint (singles H c i) (doubles H c j) := by
    apply Finset.disjoint_left.mpr
    intro v hv h'
    have eq := (ms.mp hv).symm.trans (md.mp h')
    have hn := congrArg Finset.card eq
    simp at hn
  have dd (j k : Fin 3) (hj : j ≠ k) : Disjoint (doubles H c j) (doubles H c k) := by
    apply Finset.disjoint_left.mpr
    intro v hv h'
    have eq := (md.mp hv).symm.trans (md.mp h')
    have hjk : j ∈ (Finset.univ : Finset (Fin 3)).erase k := by simp [hj]
    rw [← eq] at hjk
    simp at hjk
  have loadRow (i j k : Fin 3) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
      (singles H c i).card + (doubles H c j).card + (doubles H c k).card ≤ d := by
    let S := (singles H c i ∪ doubles H c j) ∪ doubles H c k
    have cover : S ⊆ H.neighborFinset (c i) := by
      intro v hv
      apply (H.mem_neighborFinset ..).mpr
      apply memprof.mp
      rcases Finset.mem_union.mp hv with hv|hv
      · rcases Finset.mem_union.mp hv with hv|hv
        · simp [ms.mp hv]
        · simp [md.mp hv, ij]
      · simp [md.mp hv, ik]
    have h := (Finset.card_le_card cover).trans ((H.card_neighborFinset_eq_degree _).le.trans (cap _))
    dsimp only [S] at h
    rwa [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨ds i k,dd j k jk⟩),
      Finset.card_union_of_disjoint (ds i j)] at h
  have h0 := loadRow 0 1 2 (by decide) (by decide) (by decide)
  have h1 := loadRow 1 2 0 (by decide) (by decide) (by decide)
  have h2 := loadRow 2 0 1 (by decide) (by decide) (by decide)
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  omega

end MatchK3Counts
namespace MatchStructure
open Finset MatchK3Counts
variable {V : Type*} [Fintype V] [DecidableEq V]

def outside (H : SimpleGraph V) [DecidableRel H.Adj] (u v : V) :=
  univ.filter fun z => ¬H.Adj u z ∧ ¬H.Adj v z

def LocalGood (H : SimpleGraph V) [DecidableRel H.Adj] (d : ℕ) (u v : V) : Prop :=
  2*(∑ z ∈ outside H u v, H.degree z) ≤
    d*d + 2*d*(H.neighborFinset u ∩ H.neighborFinset v).card

private theorem weighted_cap (H : SimpleGraph V) [DecidableRel H.Adj] (U S : Finset V) (b : ℕ)
    (support : ∀ z ∈ U, 0 < H.degree z → z ∈ S) (bound : ∀ z ∈ S, H.degree z ≤ b) :
    (∑ z ∈ U, H.degree z) ≤ S.card*b := by
  calc (∑ z ∈ U, H.degree z) = ∑ z ∈ U ∩ S, H.degree z := by
         symm
         apply Finset.sum_subset (Finset.inter_subset_left)
         intro z hz nz
         by_contra! pos
         exact nz (Finset.mem_inter.mpr ⟨hz,support z hz (by omega)⟩)
    _ ≤ ∑ _z ∈ U ∩ S, b := sum_le_sum fun z hz => bound z (mem_inter.mp hz).2
    _ ≤ S.card*b := by simpa using Nat.mul_le_mul_right b (Finset.card_le_card (Finset.inter_subset_right (s₁:=U) (s₂:=S)))

private theorem third_idx : ∀ i j : Fin 3, i ≠ j → ∃ k, i ≠ k ∧ j ≠ k := by decide
private theorem others : ∀ k : Fin 3, ∃ i j, i ≠ j ∧ i ≠ k ∧ j ≠ k := by decide
set_option synthInstance.maxSize 512 in
private theorem missing_pair : ∀ (S : Finset (Fin 3)) (i j k : Fin 3), i ≠ j → i ≠ k → j ≠ k →
  S.Nonempty → i ∉ S → j ∉ S → S = {k} := by decide
private theorem sizes : ∀ (S : Finset (Fin 3)), S.Nonempty → S ≠ univ →
  (∃ i, S = {i}) ∨ (∃ i, S = univ.erase i) := by decide
private theorem missing_one : ∀ (S : Finset (Fin 3)) (i j k : Fin 3), i ≠ j → i ≠ k → j ≠ k →
  S.Nonempty → k ∉ S → S = {i} ∨ S = {j} ∨ S = univ.erase k := by decide

/-- A dominating triangle in an induced-two-edge-free graph with clique number
three admits the private-edge bound, with a credit for common neighbors. -/
theorem triangle_local (H : SimpleGraph V) [DecidableRel H.Adj] (d : ℕ) (cap : ∀ z, H.degree z ≤ d)
    (cross : ∀ a b c e, H.Adj a b → H.Adj c e →
      H.Adj a c ∨ H.Adj a e ∨ H.Adj b c ∨ H.Adj b e)
    (c : Fin 3 → V) (clique : ∀ {i j}, i ≠ j → H.Adj (c i) (c j))
    (dom : ∀ x y, H.Adj x y → ∃ i, H.Adj (c i) x)
    (maxCl : ∀ v : V, ∃ i, ¬H.Adj (c i) v) :
    ∃ u v, H.Adj u v ∧ LocalGood H d u v := by
  classical
  by_contra! fail
  let N := profile H c
  let A := singles H c
  let B := doubles H c
  have memN {v i} : i ∈ N v ↔ H.Adj (c i) v := by simp [N,profile]
  have memA {i v} : v ∈ A i ↔ N v = {i} := by simp [N,A, singles]
  have memB {i v} : v ∈ B i ↔ N v = univ.erase i := by simp [N,B,doubles]
  have live {v} (hv : 0 < H.degree v) : (N v).Nonempty := by
    obtain ⟨w,vw⟩ := (H.degree_pos_iff_exists_adj v).mp hv
    obtain ⟨i,hi⟩ := dom v w vw
    exact ⟨i,memN.mpr hi⟩
  have nonfull (v) : N v ≠ univ := by
    intro eq
    obtain ⟨i,hi⟩ := maxCl v
    exact hi (memN.mp (eq ▸ mem_univ i))
  have singleAdj {i x} (hx : x ∈ A i) (j) : H.Adj (c j) x ↔ j = i := by
    rw [← memN, memA.mp hx, mem_singleton]
  have occ {a b z} (hz : z ∈ outside H a b) : ¬H.Adj a z ∧ ¬H.Adj b z := (mem_filter.mp hz).2
  have low {x y} (xy : H.Adj x y) := Nat.lt_of_not_ge (fail x y xy)
  have capA (i) : (A i).card ≤ d := by
    apply le_trans _ (cap (c i))
    rw [← H.card_neighborFinset_eq_degree]
    exact card_le_card fun x hx => (H.mem_neighborFinset _ _).mpr ((singleAdj hx i).mpr rfl)
  have boundOut {i j k} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) {b : ℕ}
      (bound : ∀ z ∈ A k, H.degree z ≤ b) :
      (∑ z ∈ outside H (c i) (c j), H.degree z) ≤ (A k).card * b := by
    apply weighted_cap H _ _ _ _ bound
    intro z hz hpos
    exact memA.mpr (missing_pair _ i j k ij ik jk (live hpos)
      (fun h => (occ hz).1 (memN.mp h)) (fun h => (occ hz).2 (memN.mp h)))
  have failing (k) : d*d+2*d*(B k).card < 2*d*(A k).card := by
    obtain ⟨i,j,ij,ik,jk⟩ := others k
    have sb : B k ⊆ H.neighborFinset (c i) ∩ H.neighborFinset (c j) := by
      intro z hz
      have ni : i ∈ N z := by rw [memB.mp hz]; simp [ik]
      have nj : j ∈ N z := by rw [memB.mp hz]; simp [jk]
      exact mem_inter.mpr ⟨(H.mem_neighborFinset _ _).mpr (memN.mp ni),
        (H.mem_neighborFinset _ _).mpr (memN.mp nj)⟩
    have lc := low (clique ij)
    change d*d+2*d*_ < 2*(∑ z ∈ outside H (c i) (c j), H.degree z) at lc
    calc d*d+2*d*(B k).card ≤ d*d+2*d*_ := Nat.add_le_add_left (Nat.mul_le_mul_left _ (card_le_card sb)) _
      _ < _ := lc
      _ ≤ 2*((A k).card*d) := Nat.mul_le_mul_left 2 (boundOut ij ik jk (fun z _ => cap z))
      _ = _ := by ring
  obtain ⟨wide,small,prod,prodB⟩ := counts_inclusive d (fun i => (A i).card) (fun i => (B i).card)
    failing (profile_degree_budget H c d cap) capA
  have neA (i) : (A i).Nonempty := card_pos.mp (by have := wide i; omega)
  have stable (i) (a) (ha : a ∈ A i) (b) (hb : b ∈ A i) : ¬H.Adj a b := by
    obtain ⟨j,k,jk,ji,ki⟩ := others i
    intro ab
    rcases cross (c j) (c k) a b (clique jk) ab with h|h|h|h
    · exact ji ((singleAdj ha j).mp h)
    · exact ji ((singleAdj hb j).mp h)
    · exact ki ((singleAdj ha k).mp h)
    · exact ki ((singleAdj hb k).mp h)
  have cover (i j k : Fin 3) (_ : i ≠ j) (jk : j ≠ k) (ik : i ≠ k)
      (a) (ha : a ∈ A i) (b) (hb : b ∈ A j) (ab : H.Adj a b)
      (z) (hz : z ∈ A k) : H.Adj a z ∨ H.Adj b z := by
    have cz := (singleAdj hz k).mpr rfl
    rcases cross a b (c k) z ab cz with h|h|h|h
    · exact (ik ((singleAdj ha k).mp h.symm).symm).elim
    · exact Or.inl h
    · exact (jk ((singleAdj hb k).mp h.symm).symm).elim
    · exact Or.inr h
  have width (i j : Fin 3) (ij : i ≠ j) (v : V)
      (hi : ∀ a ∈ A i, H.Adj v a) (hj : ∀ b ∈ A j, H.Adj v b) : False := by
    have sep : Disjoint (A i) (A j) := Finset.disjoint_left.mpr fun z zi zj =>
      ij (by simpa using (memA.mp zi).symm.trans (memA.mp zj))
    have sub : A i ∪ A j ⊆ H.neighborFinset v := by
      intro z hz
      exact (H.mem_neighborFinset _ _).mpr ((mem_union.mp hz).elim (hi z) (hj z))
    have h := (card_le_card sub).trans (cap v)
    rw [card_union_of_disjoint sep] at h
    have hi := wide i
    have hj := wide j
    omega
  have e : ∃ i j, i ≠ j ∧ Between H (A i) (A j) := by
    by_contra no
    have degA {i z} (hz : z ∈ A i) : H.degree z ≤ ∑ j, (B j).card := by
      have sub : H.neighborFinset z ⊆ univ.biUnion B := by
        intro w hw
        have zw := (H.mem_neighborFinset _ _).mp hw
        have pos := (H.degree_pos_iff_exists_adj w).mpr ⟨z,zw.symm⟩
        rcases sizes (N w) (live pos) (nonfull w) with ⟨j,eq⟩|⟨j,eq⟩
        · have jw := memA.mpr eq
          by_cases ij : i = j
          · subst j; exact (stable i z hz w jw zw).elim
          · exact (no ⟨i,j,ij,z,hz,w,jw,zw⟩).elim
        · exact mem_biUnion.mpr ⟨j,mem_univ _,memB.mpr eq⟩
      exact (card_le_card sub).trans (Finset.card_biUnion_le ..)
    obtain ⟨i,j,ij,ik,jk⟩ := others 0
    have out := boundOut ij ik jk (fun _ hz => degA hz)
    have good : 2*(∑ z ∈ outside H (c i) (c j), H.degree z) ≤ d*d := by
      calc _ ≤ 2 * ((A 0).card*(∑ j,(B j).card)) := Nat.mul_le_mul_left 2 out
           _ = 2 * (A 0).card*(∑ j,(B j).card) := by ring
           _ ≤ _ := prod 0
    exact (fail (c i) (c j) (clique ij)) (le_trans good (Nat.le_add_right ..))
  obtain ⟨i,j,ij,⟨a,ha,allb⟩,⟨b,hb,alla⟩⟩ := linked H A neA stable cross cover width e
  obtain ⟨k,ik,jk⟩ := third_idx i j ij
  have out : (∑ z ∈ outside H a b, H.degree z) ≤ (B k).card*d := by
    apply weighted_cap H _ _ _ _ (fun z _ => cap z)
    intro z hz hpos
    have nk : k ∉ N z := by
      intro hk
      rcases cross a b (c k) z (allb b hb) (memN.mp hk) with h|h|h|h
      · exact ik ((singleAdj ha k).mp h.symm).symm
      · exact (occ hz).1 h
      · exact jk ((singleAdj hb k).mp h.symm).symm
      · exact (occ hz).2 h
    rcases missing_one _ i j k ij ik jk (live hpos) nk with eq|eq|eq
    · exact ((occ hz).2 (alla z (memA.mpr eq))).elim
    · exact ((occ hz).1 (allb z (memA.mpr eq))).elim
    · exact memB.mpr eq
  apply fail a b (allb b hb)
  calc 2*(∑ z ∈ outside H a b, H.degree z) ≤ 2*((B k).card*d) := Nat.mul_le_mul_left 2 out
     _ = 2*d*(B k).card := by ring
     _ ≤ d*d := prodB k
     _ ≤ _ := Nat.le_add_right ..

end MatchStructure

namespace RegularMatch
open OMA.S_arxiv_1812_05930
theorem regular_density {n d : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hd : 0 < d) (reg : ∀ x, G.degree x = d) :
    ∃ M, inducedMatching G M ∧ 2*n ≤ 5*d*M.card := by
  apply regular_from_triangle_case hd reg
  intro P sub _ closed strong no tri
  obtain ⟨cap,cross,c,clique,dom,maxCl⟩ := remaining_inputs reg sub closed strong no tri
  apply MatchSubgraph.lift_outside_witness sub d
  exact MatchStructure.triangle_local _ d cap cross c clique dom maxCl
end RegularMatch

theorem OMA.solution : OMA.R_arxiv_1812_05930_R1.H1 := by
  intro n d G inst hd reg _ _
  exact RegularMatch.regular_density G hd reg
