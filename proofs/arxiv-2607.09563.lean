import OMAStatements.S_arxiv_2607_09563

open scoped BigOperators

namespace BinghamUnicyclic

noncomputable def chrom {α : Type*} [Fintype α] (q : ℕ) (G : SimpleGraph α) :
    MvPolynomial (Fin q) ℕ :=
  ∑ f : G.Coloring (Fin q), ∏ v : α, MvPolynomial.X (f v)

lemma mvpoly_add_right_cancel {q : ℕ} {a b c : MvPolynomial (Fin q) ℕ}
    (h : a + c = b + c) : a = b := by
  ext m
  have hm := congrArg (MvPolynomial.coeff m) h
  simp only [MvPolynomial.coeff_add] at hm
  exact Nat.add_right_cancel hm

lemma chrom_congr {α β : Type*} [Fintype α] [Fintype β]
    {G : SimpleGraph α} {H : SimpleGraph β} (e : G ≃g H) (q : ℕ) :
    chrom q G = chrom q H := by
  classical
  let eqv : G.Coloring (Fin q) ≃ H.Coloring (Fin q) :=
    ⟨fun f => f.comp e.symm.toHom, fun g => g.comp e.toHom,
      fun f => by ext v; simp, fun g => by ext v; simp⟩
  exact Fintype.sum_equiv eqv _ _ fun f => Fintype.prod_equiv e.toEquiv _ _ fun v => by simp [eqv]

lemma chrom_eq_sum_ite {α : Type*} [Fintype α] [DecidableEq α] (q : ℕ) (G : SimpleGraph α) :
    chrom q G = @Finset.sum (α → Fin q) (MvPolynomial (Fin q) ℕ) _ Finset.univ
      (fun f => @ite _ (∀ x y, G.Adj x y → f x ≠ f y) (Classical.propDecidable _)
        (∏ v : α, MvPolynomial.X (f v)) 0) := by
  classical
  let P : (α → Fin q) → Prop := fun f => ∀ x y, G.Adj x y → f x ≠ f y
  let eqv : G.Coloring (Fin q) ≃ { f : α → Fin q // P f } :=
    ⟨fun f => ⟨f, fun _ _ h => f.valid h⟩, fun f => SimpleGraph.Coloring.mk f.1 (fun h => f.2 _ _ h),
      fun f => by ext v; rfl, fun f => by ext v; rfl⟩
  unfold chrom
  rw [Fintype.sum_equiv eqv (fun f : G.Coloring (Fin q) => ∏ v : α, MvPolynomial.X (f v))
    (fun f : { f : α → Fin q // P f } => ∏ v : α, MvPolynomial.X (f.1 v)) (fun _ => rfl)]
  rw [← Finset.sum_subtype (Finset.univ.filter P) (fun x => by simp)
    (fun f => ∏ v : α, MvPolynomial.X (f v)), Finset.sum_filter]
  refine Finset.sum_congr rfl fun f _ => ?_
  by_cases hf : P f <;> simp [P, hf]

def addEdge {α : Type*} (G : SimpleGraph α) (u v : α) : SimpleGraph α :=
  G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}

lemma addEdge_adj {α : Type*} (G : SimpleGraph α) (u v x y : α) :
    (addEdge G u v).Adj x y ↔ G.Adj x y ∨ (s(x, y) = s(u, v) ∧ x ≠ y) := by
  simp [addEdge, SimpleGraph.fromEdgeSet_adj]

lemma addEdge_fromEdgeSet {α : Type*} (S : Set (Sym2 α)) (u v : α) :
    addEdge (SimpleGraph.fromEdgeSet S) u v = SimpleGraph.fromEdgeSet (insert s(u, v) S) := by
  ext x y; simp only [addEdge_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_insert_iff]; tauto

lemma valid_addEdge_iff {α : Type*} {G : SimpleGraph α} {u v : α} (huv : u ≠ v)
    {q : ℕ} (f : α → Fin q) :
    (∀ x y, (addEdge G u v).Adj x y → f x ≠ f y) ↔
      (∀ x y, G.Adj x y → f x ≠ f y) ∧ f u ≠ f v := by
  constructor
  · intro h
    exact ⟨fun x y hxy => h x y ((addEdge_adj G u v x y).mpr (Or.inl hxy)),
      h u v ((addEdge_adj G u v u v).mpr (Or.inr ⟨rfl, huv⟩))⟩
  · rintro ⟨hG, hfu⟩ x y hxy
    rcases (addEdge_adj G u v x y).mp hxy with h1 | ⟨h2, _⟩
    · exact hG x y h1
    · rcases Sym2.eq_iff.mp h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hfu; exact hfu.symm]

lemma chrom_slide_edgeSet {α : Type*} [Fintype α] [DecidableEq α] (q : ℕ) (S : Set (Sym2 α))
    {u v w : α} (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w) :
    chrom q (SimpleGraph.fromEdgeSet (insert s(v, w) (insert s(u, v) S))) +
      chrom q (SimpleGraph.fromEdgeSet (insert s(u, w) S)) =
    chrom q (SimpleGraph.fromEdgeSet (insert s(v, w) (insert s(u, w) S))) +
      chrom q (SimpleGraph.fromEdgeSet (insert s(u, v) S)) := by
  classical
  simp only [← addEdge_fromEdgeSet, chrom_eq_sum_ite, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun f _ => ?_
  simp only [valid_addEdge_iff huv, valid_addEdge_iff hvw, valid_addEdge_iff huw]
  by_cases hF : ∀ x y, (SimpleGraph.fromEdgeSet S).Adj x y → f x ≠ f y
  · by_cases h1 : f v = f w
    · simp [h1]
    · by_cases h2 : f u = f v <;> by_cases h3 : f u = f w <;> simp [h1, h2, h3, add_comm]
  · simp only [hF, false_and, ↓reduceIte, add_zero]

lemma chrom_triangle_del_edgeSet {α : Type*} [Fintype α] [DecidableEq α] (q : ℕ) (S : Set (Sym2 α))
    {u v w : α} (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w) :
    chrom q (SimpleGraph.fromEdgeSet (insert s(u, w) (insert s(v, w) (insert s(u, v) S)))) +
      chrom q (SimpleGraph.fromEdgeSet (insert s(u, w) S)) =
    chrom q (SimpleGraph.fromEdgeSet (insert s(u, w) (insert s(u, v) S))) +
      chrom q (SimpleGraph.fromEdgeSet (insert s(u, w) (insert s(v, w) S))) := by
  classical
  simp only [← addEdge_fromEdgeSet, chrom_eq_sum_ite, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun f _ => ?_
  simp only [valid_addEdge_iff huv, valid_addEdge_iff hvw, valid_addEdge_iff huw]
  by_cases hF : ∀ x y, (SimpleGraph.fromEdgeSet S).Adj x y → f x ≠ f y
  · by_cases h3 : f u = f w
    · simp [h3]
    · by_cases h1 : f u = f v
      · have h2 : f v ≠ f w := fun h => h3 (h1.trans h)
        simp [h1, h2]
      · by_cases h2 : f v = f w <;> simp [h1, h2, h3]
  · simp only [hF, false_and, ↓reduceIte, add_zero]

def isoOfSym2 {α : Type*} (S₁ S₂ : Set (Sym2 α)) (e : α ≃ α)
    (h1 : ∀ p ∈ S₁, Sym2.map e p ∈ S₂)
    (h2 : ∀ q ∈ S₂, Sym2.map e.symm q ∈ S₁) :
    SimpleGraph.fromEdgeSet S₁ ≃g SimpleGraph.fromEdgeSet S₂ where
  toEquiv := e
  map_rel_iff' := by
    intro a b
    simp only [SimpleGraph.fromEdgeSet_adj, e.injective.ne_iff]
    refine ⟨fun ⟨hab, hne⟩ => ⟨?_, hne⟩, fun ⟨hab, hne⟩ => ⟨?_, hne⟩⟩
    · simpa using h2 s(e a, e b) hab
    · simpa using h1 s(a, b) hab

lemma transport_to_fin {α : Type*} [Fintype α] {c : ℕ} (G H : SimpleGraph α)
    (hG : G.Connected ∧ G.edgeSet.ncard = Fintype.card α ∧ G.girth = c)
    (hH : H.Connected ∧ H.edgeSet.ncard = Fintype.card α ∧ H.girth = c)
    (hneq : ¬ Nonempty (G ≃g H)) (hchrom : ∀ q : ℕ, chrom q G = chrom q H) :
    ∃ (n : ℕ) (G' H' : SimpleGraph (Fin n)),
      OMA.S_arxiv_2607_09563.UnicyclicOfGirth G' c ∧
      OMA.S_arxiv_2607_09563.UnicyclicOfGirth H' c ∧
      ¬ Nonempty (G' ≃g H') ∧
      ∀ q : ℕ, OMA.S_arxiv_2607_09563.chromaticTruncation q G' =
        OMA.S_arxiv_2607_09563.chromaticTruncation q H' := by
  let e := Fintype.equivFin α
  let G' := SimpleGraph.comap e.symm G
  let H' := SimpleGraph.comap e.symm H
  have eG : G ≃g G' := ⟨e, by intro a b; simp [G']⟩
  have eH : H ≃g H' := ⟨e, by intro a b; simp [H']⟩
  refine ⟨Fintype.card α, G', H', ⟨eG.connected_iff.mp hG.1, ?_, by rw [← eG.girth_eq, hG.2.2]⟩,
    ⟨eH.connected_iff.mp hH.1, ?_, by rw [← eH.girth_eq, hH.2.2]⟩,
    fun ⟨φ⟩ => hneq ⟨eG.trans (φ.trans eH.symm)⟩, fun q => ?_⟩
  · calc G'.edgeSet.ncard = G.edgeSet.ncard := by
          rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]; exact Nat.card_congr eG.mapEdgeSet.symm
      _ = Fintype.card α := hG.2.1
  · calc H'.edgeSet.ncard = H.edgeSet.ncard := by
          rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]; exact Nat.card_congr eH.mapEdgeSet.symm
      _ = Fintype.card α := hH.2.1
  · exact (chrom_congr eG q).symm.trans ((hchrom q).trans (chrom_congr eH q))

lemma walk_isCycle_three_le_length {α : Type*} {G : SimpleGraph α} {a : α}
    {w : G.Walk a a} (hw : w.IsCycle) : 3 ≤ w.length := by
  obtain ⟨htrail, hne, _⟩ := (SimpleGraph.Walk.isCycle_def w).mp hw
  have hpos : 0 < w.length := by cases w <;> simp at hne ⊢
  by_contra hlt
  have hle : w.length ≤ 2 := by omega
  interval_cases hlen : w.length
  · have hadj := w.adj_getVert_succ (i := 0) (by omega)
    rw [SimpleGraph.Walk.getVert_zero, show (0 + 1 : ℕ) = w.length by omega,
      SimpleGraph.Walk.getVert_length] at hadj
    exact G.ne_of_adj hadj rfl
  · have hnodup := htrail.edges_nodup
    have h0 : 0 < w.edges.length := by rw [SimpleGraph.Walk.length_edges]; omega
    have h1 : 1 < w.edges.length := by rw [SimpleGraph.Walk.length_edges]; omega
    have hne_e : w.edges[0]'h0 ≠ w.edges[1]'h1 := fun heq => by
      have := (List.nodup_iff_injective_getElem.mp hnodup) (a₁ := ⟨0, h0⟩) (a₂ := ⟨1, h1⟩) heq
      simp at this
    rw [SimpleGraph.Walk.getElem_edges h0, SimpleGraph.Walk.getElem_edges h1,
      show (1 + 1 : ℕ) = w.length by omega, SimpleGraph.Walk.getVert_length,
      SimpleGraph.Walk.getVert_zero, Sym2.eq_swap] at hne_e
    exact hne_e rfl

lemma walk_adj_edges_ne {α : Type*} {G : SimpleGraph α} {a : α} {w : G.Walk a a}
    (hw : w.IsCycle) {i j : ℕ} (hi : i < w.length) (hj : j < w.length) (hij : i ≠ j) :
    w.getVert i ≠ w.getVert (j + 1) ∨ w.getVert (i + 1) ≠ w.getVert j := by
  obtain ⟨htrail, _, _⟩ := (SimpleGraph.Walk.isCycle_def w).mp hw
  have hi' : i < w.edges.length := by rw [SimpleGraph.Walk.length_edges]; exact hi
  have hj' : j < w.edges.length := by rw [SimpleGraph.Walk.length_edges]; exact hj
  have hne_e : w.edges[i]'hi' ≠ w.edges[j]'hj' := fun heq =>
    hij (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp htrail.edges_nodup)
      (a₁ := ⟨i, hi'⟩) (a₂ := ⟨j, hj'⟩) heq))
  rw [SimpleGraph.Walk.getElem_edges hi', SimpleGraph.Walk.getElem_edges hj'] at hne_e
  by_contra h; push Not at h
  exact hne_e (by rw [h.1, h.2, Sym2.eq_swap])

lemma build_cyc_path {α : Type*} {G : SimpleGraph α} {c : ℕ} (hc : 3 ≤ c)
    (cyc : Fin c → α)
    (hadj : ∀ i : Fin c, G.Adj (cyc i) (cyc ⟨(i.val + 1) % c, Nat.mod_lt _ (by omega)⟩))
    (k : ℕ) (hk : k < c) :
    ∃ p : G.Walk (cyc ⟨k, hk⟩) (cyc ⟨0, by omega⟩), p.length = c - k ∧
      p.support.tail = (List.range (c - k)).map
        (fun j => cyc ⟨(k + j + 1) % c, Nat.mod_lt _ (by omega)⟩) := by
  induction hm : c - k generalizing k with
  | zero => omega
  | succ m ih =>
    by_cases hlast : k + 1 = c
    · have hm0 : m = 0 := by omega
      subst hm0
      have h0 : (k + 1) % c = 0 := by rw [hlast, Nat.mod_self]
      refine ⟨SimpleGraph.Walk.cons (by simpa [h0] using hadj ⟨k, hk⟩) .nil, by simp, ?_⟩
      simp [h0]
    · have hk1 : k + 1 < c := by omega
      have hmod : (k + 1) % c = k + 1 := Nat.mod_eq_of_lt hk1
      obtain ⟨q, hqlen, hqsupp⟩ := ih (k + 1) hk1 (by omega)
      refine ⟨SimpleGraph.Walk.cons (by simpa [hmod] using hadj ⟨k, hk⟩) q, by simp [hqlen], ?_⟩
      change q.support = _
      rw [← SimpleGraph.Walk.cons_tail_support q, hqsupp, List.range_succ_eq_map,
        List.map_cons, List.map_map]
      congr 1
      · simp [hmod]
      · refine List.map_congr_left fun j _ => ?_
        congr 1; exact Fin.ext (by dsimp; rw [show k + (j + 1) + 1 = k + 1 + j + 1 by omega])

lemma cyc_step_inj {α : Type*} {c : ℕ} (hc : 3 ≤ c) (cyc : Fin c → α)
    (hcyc_inj : Function.Injective cyc) (i₁ i₂ : Fin c)
    (h : s(cyc i₁, cyc ⟨(i₁.val + 1) % c, Nat.mod_lt _ (by omega)⟩) =
         s(cyc i₂, cyc ⟨(i₂.val + 1) % c, Nat.mod_lt _ (by omega)⟩)) :
    i₁ = i₂ := by
  rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact hcyc_inj h1
  · have hv1 : i₁.val = (i₂.val + 1) % c := congrArg Fin.val (hcyc_inj h1)
    have hv2 : (i₁.val + 1) % c = i₂.val := congrArg Fin.val (hcyc_inj h2)
    have : NeZero c := ⟨by omega⟩
    have hz1 : (i₁.val : ZMod c) = (i₂.val : ZMod c) + 1 := by
      simpa [ZMod.natCast_mod] using congrArg (fun n : ℕ => (n : ZMod c)) hv1
    have hz2 : (i₂.val : ZMod c) = (i₁.val : ZMod c) + 1 := by
      simpa [ZMod.natCast_mod] using congrArg (fun n : ℕ => (n : ZMod c)) hv2.symm
    have hadd : (i₁.val : ZMod c) = (i₁.val : ZMod c) + ((2 : ℕ) : ZMod c) := by
      calc (i₁.val : ZMod c) = (i₂.val : ZMod c) + 1 := hz1
        _ = (i₁.val : ZMod c) + 1 + 1 := by rw [hz2]
        _ = (i₁.val : ZMod c) + ((2 : ℕ) : ZMod c) := by norm_num; ring
    have h2eq : ((2 : ℕ) : ZMod c) = 0 := by
      have := congrArg (fun x => x - (i₁.val : ZMod c)) hadd; simpa using this.symm
    have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff 2 c).mp h2eq)
    omega

lemma girth_eq_of_peeling {α : Type*} [DecidableEq α] (G : SimpleGraph α) {c : ℕ} (hc : 3 ≤ c)
    (cyc : Fin c → α) (hcyc_inj : Function.Injective cyc)
    (hcyc_adj : ∀ i : Fin c, G.Adj (cyc i) (cyc ⟨(i.val + 1) % c, Nat.mod_lt _ (by omega)⟩))
    (rank : α → ℕ) (parent : α → α) (hrank0 : ∀ x, rank x = 0 ↔ ∃ i : Fin c, x = cyc i)
    (hpeel : ∀ x y, 0 < rank x → G.Adj x y → rank y ≤ rank x → y = parent x)
    (hcyc_only : ∀ i j : Fin c, G.Adj (cyc i) (cyc j) →
      (j.val : ZMod c) = (i.val : ZMod c) + 1 ∨ (j.val : ZMod c) = (i.val : ZMod c) - 1) :
    G.girth = c := by
  have : NeZero c := ⟨by omega⟩
  have hegirth : G.egirth = c := by
    apply le_antisymm
    · obtain ⟨w, hwlen, hwsupp⟩ := build_cyc_path hc cyc hcyc_adj 0 (by omega)
      have hwlen' : w.length = c := by simpa using hwlen
      have hwsupp' : w.support.tail =
          (List.range c).map (fun j => cyc ⟨(j + 1) % c, Nat.mod_lt _ (by omega)⟩) := by
        simpa using hwsupp
      have hnodup_supp : w.support.tail.Nodup := by
        rw [hwsupp']
        refine List.Nodup.map_on (fun j1 hj1 j2 hj2 heq => ?_) List.nodup_range
        rw [List.mem_range] at hj1 hj2
        have hv := congrArg Fin.val (hcyc_inj heq); dsimp only at hv
        have h1 : (j1 + 1) % c = if j1 + 1 = c then 0 else j1 + 1 := by
          split_ifs with h <;> [rw [h, Nat.mod_self]; exact Nat.mod_eq_of_lt (by omega)]
        have h2 : (j2 + 1) % c = if j2 + 1 = c then 0 else j2 + 1 := by
          split_ifs with h <;> [rw [h, Nat.mod_self]; exact Nat.mod_eq_of_lt (by omega)]
        rw [h1, h2] at hv; split_ifs at hv <;> omega
      have hgetVert : ∀ t ≤ c, w.getVert t = cyc ⟨t % c, Nat.mod_lt _ (by omega)⟩ := by
        intro t ht
        cases t with
        | zero => rw [SimpleGraph.Walk.getVert_zero]; congr 1
        | succ k =>
          have hklt : k < w.support.tail.length := by rw [hwsupp', List.length_map, List.length_range]; omega
          have h1 : w.getVert (k + 1) = w.support.tail[k]'hklt := by
            rw [SimpleGraph.Walk.getVert_eq_support_getElem w (by omega : k + 1 ≤ w.length)]
            cases w with | nil => simp at hwlen'; omega | cons _ _ => rfl
          rw [h1]; simp only [hwsupp', List.getElem_map, List.getElem_range]
      have hlen_e : w.edges.length = c := by rw [SimpleGraph.Walk.length_edges, hwlen']
      have htrail : w.IsTrail := by
        rw [SimpleGraph.Walk.isTrail_def]
        refine List.nodup_iff_injective_getElem.mpr fun i j hij => ?_
        have hi : i.val < c := by omega
        have hj : j.val < c := by omega
        dsimp only at hij
        rw [SimpleGraph.Walk.getElem_edges i.isLt, SimpleGraph.Walk.getElem_edges j.isLt,
          hgetVert i.val (by omega), hgetVert (i.val + 1) (by omega),
          hgetVert j.val (by omega), hgetVert (j.val + 1) (by omega)] at hij
        ext
        have := congrArg Fin.val (cyc_step_inj hc cyc hcyc_inj ⟨i.val, hi⟩ ⟨j.val, hj⟩ (by
          simpa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using hij))
        exact this
      have hne : w ≠ .nil := fun h => by rw [h] at hwlen'; simp at hwlen'; omega
      exact iInf_le_of_le (cyc ⟨0, by omega⟩) (iInf_le_of_le w
        (iInf_le_of_le ((SimpleGraph.Walk.isCycle_def w).mpr ⟨htrail, hne, hnodup_supp⟩) (by rw [hwlen'])))
    · refine le_iInf fun a => le_iInf fun w => le_iInf fun hw => Nat.cast_le.mpr ?_
      have hlen3 := walk_isCycle_three_le_length hw
      have hall0 : ∀ x ∈ w.support, rank x = 0 := by
        obtain ⟨xm, hxm_mem, hxm_max⟩ := Finset.exists_max_image w.support.toFinset rank
          ⟨a, List.mem_toFinset.mpr (SimpleGraph.Walk.start_mem_support w)⟩
        have hxm_supp := List.mem_toFinset.mp hxm_mem
        have hmax0 : rank xm = 0 := by
          by_contra hpos
          let w' := w.rotate xm hxm_supp
          have hw' : w'.IsCycle := hw.rotate hxm_supp
          have hlen' := SimpleGraph.Walk.length_rotate w xm hxm_supp
          have h3' : 3 ≤ w'.length := by rw [hlen']; exact hlen3
          have hadj1 : G.Adj xm (w'.getVert 1) := by
            have := w'.adj_getVert_succ (i := 0) (Nat.zero_lt_of_lt h3')
            rwa [SimpleGraph.Walk.getVert_zero] at this
          have hadj2 : G.Adj xm (w'.getVert (w'.length - 1)) := by
            have := w'.adj_getVert_succ (i := w'.length - 1) (by omega)
            rw [show w'.length - 1 + 1 = w'.length by omega, SimpleGraph.Walk.getVert_length] at this
            exact this.symm
          have heq1 := hpeel xm (w'.getVert 1) (Nat.pos_of_ne_zero hpos) hadj1
            (hxm_max _ (List.mem_toFinset.mpr ((SimpleGraph.Walk.mem_support_rotate_iff w xm hxm_supp).mp
              (SimpleGraph.Walk.getVert_mem_support w' 1))))
          have heq2 := hpeel xm (w'.getVert (w'.length - 1)) (Nat.pos_of_ne_zero hpos) hadj2
            (hxm_max _ (List.mem_toFinset.mpr ((SimpleGraph.Walk.mem_support_rotate_iff w xm hxm_supp).mp
              (SimpleGraph.Walk.getVert_mem_support w' (w'.length - 1)))))
          rcases walk_adj_edges_ne hw' (i := 0) (j := w'.length - 1) (Nat.zero_lt_of_lt h3') (by omega) (by omega) with h | h
          · exact h (by rw [SimpleGraph.Walk.getVert_zero, show w'.length - 1 + 1 = w'.length by omega,
              SimpleGraph.Walk.getVert_length])
          · exact h (by rw [heq1, heq2])
        intro x hx; have := hxm_max x (List.mem_toFinset.mpr hx); omega
      choose idx hidx using fun k => (hrank0 _).mp (hall0 _ (SimpleGraph.Walk.getVert_mem_support w k))
      have hstep : ∀ k < w.length,
          ((idx (k + 1)).val : ZMod c) = ((idx k).val : ZMod c) + 1 ∨
          ((idx (k + 1)).val : ZMod c) = ((idx k).val : ZMod c) - 1 := by
        intro k hk
        have hadj := w.adj_getVert_succ hk
        rw [hidx k, hidx (k + 1)] at hadj
        exact hcyc_only (idx k) (idx (k + 1)) hadj
      have hne_two : ∀ k, k + 1 < w.length → ((idx (k + 2)).val : ZMod c) ≠ ((idx k).val : ZMod c) := by
        intro k hk heq
        have hfin : idx (k + 2) = idx k := by
          ext; have := congrArg ZMod.val heq
          rwa [ZMod.val_natCast_of_lt (idx (k + 2)).isLt, ZMod.val_natCast_of_lt (idx k).isLt] at this
        rcases walk_adj_edges_ne hw (i := k) (j := k + 1) (by omega) hk (by omega) with h | h
        · exact h (by rw [hidx k, hidx (k + 2), hfin])
        · exact h rfl
      have hdir : (∀ k < w.length, ((idx (k + 1)).val : ZMod c) = ((idx k).val : ZMod c) + 1) ∨
          (∀ k < w.length, ((idx (k + 1)).val : ZMod c) = ((idx k).val : ZMod c) - 1) := by
        rcases hstep 0 (by omega) with hplus | hminus
        · left; intro k; induction k with
          | zero => intro _; exact hplus
          | succ m ih =>
            intro hm
            rcases hstep (m + 1) hm with h1 | h2
            · exact h1
            · exfalso; apply hne_two m (by omega); rw [h2, ih (by omega)]; ring
        · right; intro k; induction k with
          | zero => intro _; exact hminus
          | succ m ih =>
            intro hm
            rcases hstep (m + 1) hm with h1 | h2
            · exfalso; apply hne_two m (by omega); rw [h1, ih (by omega)]; ring
            · exact h2
      have hend : idx w.length = idx 0 := hcyc_inj (by
        rw [← hidx w.length, ← hidx 0, SimpleGraph.Walk.getVert_length, SimpleGraph.Walk.getVert_zero])
      have hzero : (w.length : ZMod c) = 0 := by
        rcases hdir with hplus | hminus
        · have hsum : ∀ k ≤ w.length, ((idx k).val : ZMod c) = ((idx 0).val : ZMod c) + (k : ZMod c) := by
            intro k; induction k with
            | zero => intro _; simp
            | succ m ih => intro hm; rw [hplus m (by omega), ih (by omega), Nat.cast_succ]; ring
          have h := hsum w.length le_rfl; rw [hend] at h
          exact add_eq_left.mp h.symm
        · have hsum : ∀ k ≤ w.length, ((idx k).val : ZMod c) = ((idx 0).val : ZMod c) - (k : ZMod c) := by
            intro k; induction k with
            | zero => intro _; simp
            | succ m ih => intro hm; rw [hminus m (by omega), ih (by omega), Nat.cast_succ]; ring
          have h := hsum w.length le_rfl; rw [hend] at h
          exact add_eq_left.mp (eq_sub_iff_add_eq.mp h)
      exact Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff w.length c).mp hzero)
  rw [SimpleGraph.girth, hegirth]; simp

lemma cyc_adj_iff_zmod {α : Type*} {c : ℕ} (hc : 3 ≤ c) (cyc : Fin c → α)
    (hcyc_inj : Function.Injective cyc) {i j k : Fin c}
    (h : s(cyc i, cyc j) = s(cyc k, cyc ⟨(k.val + 1) % c, Nat.mod_lt _ (by omega)⟩)) :
    (j.val : ZMod c) = (i.val : ZMod c) + 1 ∨ (j.val : ZMod c) = (i.val : ZMod c) - 1 := by
  have : NeZero c := ⟨by omega⟩
  rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    have hv1 : i.val = k.val := congrArg Fin.val (hcyc_inj h1)
    have hv2 : j.val = (k.val + 1) % c := congrArg Fin.val (hcyc_inj h2)
    simpa [hv1, ZMod.natCast_mod] using congrArg (fun n : ℕ => (n : ZMod c)) hv2
  · right
    have hv1 : i.val = (k.val + 1) % c := congrArg Fin.val (hcyc_inj h1)
    have hv2 : j.val = k.val := congrArg Fin.val (hcyc_inj h2)
    have hz : (i.val : ZMod c) = (j.val : ZMod c) + 1 := by
      simpa [hv2, ZMod.natCast_mod] using congrArg (fun n : ℕ => (n : ZMod c)) hv1
    rw [hz]; ring

lemma unicyclic_of_tree {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α)
    {c : ℕ} (hc : 3 ≤ c) (cyc : Fin c → α) (hcyc_inj : Function.Injective cyc)
    (hcyc_adj : ∀ i : Fin c, G.Adj (cyc i) (cyc ⟨(i.val + 1) % c, Nat.mod_lt _ (by omega)⟩))
    (rank : α → ℕ) (par : α → α)
    (hrank0 : ∀ x, rank x = 0 ↔ ∃ i : Fin c, x = cyc i)
    (hpar_adj : ∀ x, 0 < rank x → G.Adj (par x) x)
    (hpar_lt : ∀ x, 0 < rank x → rank (par x) < rank x)
    (hG_only : ∀ x y, G.Adj x y →
      (∃ k : Fin c, s(x, y) = s(cyc k, cyc ⟨(k.val + 1) % c, Nat.mod_lt _ (by omega)⟩)) ∨
      (0 < rank x ∧ y = par x) ∨ (0 < rank y ∧ x = par y)) :
    G.Connected ∧ G.edgeSet.ncard = Fintype.card α ∧ G.girth = c := by
  classical
  have hconn : G.Connected := by
    have hcyc_reach : ∀ (m : ℕ) (hm : m < c), G.Reachable (cyc ⟨0, by omega⟩) (cyc ⟨m, hm⟩) := by
      intro m; induction m with
      | zero => intro _; exact .refl _
      | succ k ih =>
        intro hk
        exact (ih (by omega)).trans (by simpa [Nat.mod_eq_of_lt hk] using (hcyc_adj ⟨k, by omega⟩).reachable)
    have hreach : ∀ n x, rank x ≤ n → G.Reachable (cyc ⟨0, by omega⟩) x := by
      intro n; induction n with
      | zero =>
        intro x hx; obtain ⟨i, rfl⟩ := (hrank0 x).mp (by omega); exact hcyc_reach i.val i.isLt
      | succ m ih =>
        intro x hx
        by_cases h0 : rank x = 0
        · obtain ⟨i, rfl⟩ := (hrank0 x).mp h0; exact hcyc_reach i.val i.isLt
        · have hxpos : 0 < rank x := Nat.pos_of_ne_zero h0
          have := hpar_lt x hxpos
          exact (ih (par x) (by omega)).trans (hpar_adj x hxpos).reachable
    have : Nonempty α := ⟨cyc ⟨0, by omega⟩⟩
    exact SimpleGraph.Connected.mk fun u v => (hreach (rank u) u le_rfl).symm.trans (hreach (rank v) v le_rfl)
  have hncard : G.edgeSet.ncard = Fintype.card α := by
    let idxOf (x : α) (hx : rank x = 0) : Fin c := Classical.choose ((hrank0 x).mp hx)
    have hidxOf : ∀ x hx, x = cyc (idxOf x hx) := fun x hx => Classical.choose_spec ((hrank0 x).mp hx)
    have hidx_cyc : ∀ i : Fin c, ∀ hx, idxOf (cyc i) hx = i := fun i hx => hcyc_inj (hidxOf _ hx).symm
    let f : α → Sym2 α := fun x => if hx : rank x = 0 then
      let i := idxOf x hx; s(cyc i, cyc ⟨(i.val + 1) % c, Nat.mod_lt _ (by omega)⟩)
      else s(par x, x)
    have hrange : G.edgeSet = Set.range f := by
      ext e; induction e using Sym2.ind with
      | _ x y =>
        simp only [SimpleGraph.mem_edgeSet, Set.mem_range]
        refine ⟨fun hadj => ?_, ?_⟩
        · rcases hG_only x y hadj with ⟨k, hk⟩ | ⟨hx, rfl⟩ | ⟨hy, rfl⟩
          · refine ⟨cyc k, ?_⟩
            have hk0 : rank (cyc k) = 0 := (hrank0 _).mpr ⟨k, rfl⟩
            simp [f, hk0, hidx_cyc k hk0, hk]
          · exact ⟨x, by simp [f, show rank x ≠ 0 by omega, Sym2.eq_swap]⟩
          · exact ⟨y, by simp [f, show rank y ≠ 0 by omega]⟩
        · rintro ⟨u, hu⟩
          dsimp only [f] at hu; split_ifs at hu with hu0
          · rw [← SimpleGraph.mem_edgeSet, ← hu, SimpleGraph.mem_edgeSet]; exact hcyc_adj (idxOf u hu0)
          · rw [← SimpleGraph.mem_edgeSet, ← hu, SimpleGraph.mem_edgeSet]; exact hpar_adj u (Nat.pos_of_ne_zero hu0)
    have hinj : Function.Injective f := by
      intro u v huv
      by_cases hu : rank u = 0 <;> by_cases hv : rank v = 0
      · simp only [f, hu, hv, ↓reduceDIte] at huv
        rw [hidxOf u hu, hidxOf v hv]
        exact congrArg cyc (cyc_step_inj hc cyc hcyc_inj _ _ huv)
      · simp only [f, hu, hv, ↓reduceDIte] at huv
        rcases Sym2.eq_iff.mp huv with ⟨_, h⟩ | ⟨h, _⟩ <;>
        · have := (hrank0 v).mpr ⟨_, h.symm⟩; omega
      · simp only [f, hu, hv, ↓reduceDIte] at huv
        rcases Sym2.eq_iff.mp huv with ⟨_, h⟩ | ⟨_, h⟩ <;>
        · have := (hrank0 u).mpr ⟨_, h⟩; omega
      · simp only [f, hu, hv, ↓reduceDIte] at huv
        have hpu := hpar_lt u (Nat.pos_of_ne_zero hu)
        have hpv := hpar_lt v (Nat.pos_of_ne_zero hv)
        rcases Sym2.eq_iff.mp huv with ⟨_, h⟩ | ⟨h1, h2⟩
        · exact h
        · rw [h1] at hpu; rw [← h2] at hpv; omega
    rw [hrange, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card]
  have hgirth : G.girth = c := by
    refine girth_eq_of_peeling G hc cyc hcyc_inj hcyc_adj rank par hrank0 ?_ ?_
    · intro x y hr hadj hle
      rcases hG_only x y hadj with ⟨k, hk⟩ | ⟨_, rfl⟩ | ⟨hy, rfl⟩
      · exfalso
        rcases Sym2.eq_iff.mp hk with ⟨h, _⟩ | ⟨h, _⟩ <;>
        · have := (hrank0 x).mpr ⟨_, h⟩; omega
      · rfl
      · have := hpar_lt y hy; omega
    · intro i j hadj
      rcases hG_only (cyc i) (cyc j) hadj with ⟨k, hk⟩ | ⟨hi, _⟩ | ⟨hj, _⟩
      · exact cyc_adj_iff_zmod hc cyc hcyc_inj hk
      · have := (hrank0 (cyc i)).mpr ⟨i, rfl⟩; omega
      · have := (hrank0 (cyc j)).mpr ⟨j, rfl⟩; omega
  exact ⟨hconn, hncard, hgirth⟩

/-! ## Section 3: The Girth c = 3 Pair (n = 6) -/

def S_FG3 : Set (Sym2 (Fin 6)) := {s(0, 3), s(1, 4), s(2, 5)}
def S_FH3 : Set (Sym2 (Fin 6)) := {s(2, 5), s(2, 4), s(4, 3)}
def S_G3 : Set (Sym2 (Fin 6)) := insert s(0, 2) (insert s(1, 2) (insert s(0, 1) S_FG3))
def S_H3 : Set (Sym2 (Fin 6)) := insert s(0, 2) (insert s(1, 2) (insert s(0, 1) S_FH3))
def G3 : SimpleGraph (Fin 6) := SimpleGraph.fromEdgeSet S_G3
def H3 : SimpleGraph (Fin 6) := SimpleGraph.fromEdgeSet S_H3

lemma case_girth_three :
    ∃ (n : ℕ) (G H : SimpleGraph (Fin n)),
      OMA.S_arxiv_2607_09563.UnicyclicOfGirth G 3 ∧
      OMA.S_arxiv_2607_09563.UnicyclicOfGirth H 3 ∧
      ¬ Nonempty (G ≃g H) ∧
      ∀ q : ℕ, OMA.S_arxiv_2607_09563.chromaticTruncation q G =
        OMA.S_arxiv_2607_09563.chromaticTruncation q H := by
  let cyc3 : Fin 3 → Fin 6 := fun i => ⟨i.val, by omega⟩
  have hcyc_inj : Function.Injective cyc3 := fun _ _ h => Fin.ext (congrArg (Fin.val : Fin 6 → ℕ) h)
  have hG3 : G3.Connected ∧ G3.edgeSet.ncard = Fintype.card (Fin 6) ∧ G3.girth = 3 :=
    unicyclic_of_tree G3 (by omega) cyc3 hcyc_inj
      (fun i => by fin_cases i <;> simp [cyc3, G3, S_G3, S_FG3])
      (fun x => if x.val < 3 then 0 else 1) (fun x => ⟨x.val - 3, by omega⟩)
      (fun x => by fin_cases x <;> simp [cyc3] <;> decide)
      (fun x hr => by fin_cases x <;> simp at hr ⊢ <;> simp [G3, S_G3, S_FG3])
      (fun x hr => by fin_cases x <;> simp at hr ⊢)
      (fun x y h => by
        simp only [G3, SimpleGraph.fromEdgeSet_adj, S_G3, S_FG3, Set.mem_insert_iff,
          Set.mem_singleton_iff, Sym2.eq_iff] at h
        fin_cases x <;> fin_cases y <;> simp at h ⊢ <;> decide)
  have hH3 : H3.Connected ∧ H3.edgeSet.ncard = Fintype.card (Fin 6) ∧ H3.girth = 3 :=
    unicyclic_of_tree H3 (by omega) cyc3 hcyc_inj
      (fun i => by fin_cases i <;> simp [cyc3, H3, S_H3, S_FH3])
      (fun x => match x.val with | 0 => 0 | 1 => 0 | 2 => 0 | 4 => 1 | 5 => 1 | _ => 2)
      (fun x => match x.val with | 4 => 2 | 5 => 2 | 3 => 4 | _ => 0)
      (fun x => by fin_cases x <;> simp [cyc3] <;> decide)
      (fun x hr => by fin_cases x <;> simp at hr ⊢ <;> simp [H3, S_H3, S_FH3])
      (fun x hr => by fin_cases x <;> simp at hr ⊢)
      (fun x y h => by
        simp only [H3, SimpleGraph.fromEdgeSet_adj, S_H3, S_FH3, Set.mem_insert_iff,
          Set.mem_singleton_iff, Sym2.eq_iff] at h
        fin_cases x <;> fin_cases y <;> simp at h ⊢ <;> decide)
  have hnot : ¬ Nonempty (G3 ≃g H3) := by
    rintro ⟨φ⟩
    have ha : G3.Adj (φ.symm 2) (φ.symm 0) := φ.symm.map_rel_iff.mpr (by simp [H3, S_H3, S_FH3])
    have hb : G3.Adj (φ.symm 2) (φ.symm 1) := φ.symm.map_rel_iff.mpr (by simp [H3, S_H3, S_FH3])
    have hd : G3.Adj (φ.symm 2) (φ.symm 4) := φ.symm.map_rel_iff.mpr (by simp [H3, S_H3, S_FH3])
    have he : G3.Adj (φ.symm 2) (φ.symm 5) := φ.symm.map_rel_iff.mpr (by simp [H3, S_H3, S_FH3])
    have hdeg3 : ∃ p q r : Fin 6, ∀ t : Fin 6, G3.Adj (φ.symm 2) t → t = p ∨ t = q ∨ t = r := by
      generalize φ.symm 2 = x
      fin_cases x
      · exact ⟨1, 2, 3, fun t ht => by simp only [G3, SimpleGraph.fromEdgeSet_adj, S_G3, S_FG3, Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff] at ht; fin_cases t <;> simp at ht ⊢⟩
      · exact ⟨0, 2, 4, fun t ht => by simp only [G3, SimpleGraph.fromEdgeSet_adj, S_G3, S_FG3, Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff] at ht; fin_cases t <;> simp at ht ⊢⟩
      · exact ⟨0, 1, 5, fun t ht => by simp only [G3, SimpleGraph.fromEdgeSet_adj, S_G3, S_FG3, Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff] at ht; fin_cases t <;> simp at ht ⊢⟩
      · exact ⟨0, 0, 0, fun t ht => by simp only [G3, SimpleGraph.fromEdgeSet_adj, S_G3, S_FG3, Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff] at ht; fin_cases t <;> simp at ht ⊢⟩
      · exact ⟨1, 1, 1, fun t ht => by simp only [G3, SimpleGraph.fromEdgeSet_adj, S_G3, S_FG3, Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff] at ht; fin_cases t <;> simp at ht ⊢⟩
      · exact ⟨2, 2, 2, fun t ht => by simp only [G3, SimpleGraph.fromEdgeSet_adj, S_G3, S_FG3, Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff] at ht; fin_cases t <;> simp at ht ⊢⟩
    obtain ⟨p, q, r, hn⟩ := hdeg3
    have hab : φ.symm 0 ≠ φ.symm 1 := fun h => absurd (φ.symm.injective h) (by decide)
    have had : φ.symm 0 ≠ φ.symm 4 := fun h => absurd (φ.symm.injective h) (by decide)
    have hae : φ.symm 0 ≠ φ.symm 5 := fun h => absurd (φ.symm.injective h) (by decide)
    have hbd : φ.symm 1 ≠ φ.symm 4 := fun h => absurd (φ.symm.injective h) (by decide)
    have hbe : φ.symm 1 ≠ φ.symm 5 := fun h => absurd (φ.symm.injective h) (by decide)
    have hde : φ.symm 4 ≠ φ.symm 5 := fun h => absurd (φ.symm.injective h) (by decide)
    rcases hn _ ha with rfl | rfl | rfl <;> rcases hn _ hb with _ | _ | _ <;>
      rcases hn _ hd with _ | _ | _ <;> rcases hn _ he with _ | _ | _ <;> simp_all
  refine ⟨6, G3, H3, ⟨hG3.1, by simpa using hG3.2.1, hG3.2.2⟩,
    ⟨hH3.1, by simpa using hH3.2.1, hH3.2.2⟩, hnot, fun q => ?_⟩
  change chrom q G3 = chrom q H3
  have eq1 := chrom_triangle_del_edgeSet q S_FG3 (u := 0) (v := 1) (w := 2) (by decide) (by decide) (by decide)
  have eq2 := chrom_triangle_del_edgeSet q S_FH3 (u := 0) (v := 1) (w := 2) (by decide) (by decide) (by decide)
  have eq3 := chrom_slide_edgeSet q S_FH3 (u := 1) (v := 2) (w := 0) (by decide) (by decide) (by decide)
  rw [show s((2 : Fin 6), 0) = s(0, 2) from Sym2.eq_swap, show s((1 : Fin 6), 0) = s(0, 1) from Sym2.eq_swap] at eq3
  have mkIso6 : ∀ (A B : Set (Sym2 (Fin 6))) (f g : Fin 6 → Fin 6),
      (∀ i, g (f i) = i) → (∀ i, f (g i) = i) →
      (∀ p ∈ A, Sym2.map f p ∈ B) → (∀ p ∈ B, Sym2.map g p ∈ A) →
      SimpleGraph.fromEdgeSet A ≃g SimpleGraph.fromEdgeSet B :=
    fun A B f g hl hr h1 h2 => isoOfSym2 A B ⟨f, g, hl, hr⟩ h1 h2
  have iso1 := mkIso6 (insert s(0, 2) (insert s(0, 1) S_FG3)) (insert s(0, 2) (insert s(0, 1) S_FH3))
    ![2, 4, 0, 5, 3, 1] ![2, 5, 0, 4, 1, 3]
    (fun i => by fin_cases i <;> rfl) (fun i => by fin_cases i <;> rfl)
    (fun p hp => by simp only [S_FG3, S_FH3, Set.mem_insert_iff, Set.mem_singleton_iff] at hp ⊢; rcases hp with rfl | rfl | rfl | rfl | rfl <;> (simp only [Sym2.map_mk]; decide))
    (fun p hp => by simp only [S_FG3, S_FH3, Set.mem_insert_iff, Set.mem_singleton_iff] at hp ⊢; rcases hp with rfl | rfl | rfl | rfl | rfl <;> (simp only [Sym2.map_mk]; decide))
  have iso2 := mkIso6 (insert s(0, 2) (insert s(1, 2) S_FG3)) (insert s(0, 2) (insert s(0, 1) S_FH3))
    ![4, 0, 2, 3, 1, 5] ![1, 4, 2, 3, 0, 5]
    (fun i => by fin_cases i <;> rfl) (fun i => by fin_cases i <;> rfl)
    (fun p hp => by simp only [S_FG3, S_FH3, Set.mem_insert_iff, Set.mem_singleton_iff] at hp ⊢; rcases hp with rfl | rfl | rfl | rfl | rfl <;> (simp only [Sym2.map_mk]; decide))
    (fun p hp => by simp only [S_FG3, S_FH3, Set.mem_insert_iff, Set.mem_singleton_iff] at hp ⊢; rcases hp with rfl | rfl | rfl | rfl | rfl <;> (simp only [Sym2.map_mk]; decide))
  have iso3 := mkIso6 (insert s(0, 1) S_FH3) (insert s(0, 2) S_FG3)
    ![1, 4, 0, 5, 2, 3] ![2, 0, 4, 5, 1, 3]
    (fun i => by fin_cases i <;> rfl) (fun i => by fin_cases i <;> rfl)
    (fun p hp => by simp only [S_FH3, S_FG3, Set.mem_insert_iff, Set.mem_singleton_iff] at hp ⊢; rcases hp with rfl | rfl | rfl | rfl <;> (simp only [Sym2.map_mk]; decide))
    (fun p hp => by simp only [S_FG3, S_FH3, Set.mem_insert_iff, Set.mem_singleton_iff] at hp ⊢; rcases hp with rfl | rfl | rfl | rfl <;> (simp only [Sym2.map_mk]; decide))
  have iso4 := mkIso6 (insert s(1, 2) S_FH3) (insert s(0, 2) S_FH3)
    ![1, 0, 2, 3, 4, 5] ![1, 0, 2, 3, 4, 5]
    (fun i => by fin_cases i <;> rfl) (fun i => by fin_cases i <;> rfl)
    (fun p hp => by simp only [S_FH3, Set.mem_insert_iff, Set.mem_singleton_iff] at hp ⊢; rcases hp with rfl | rfl | rfl | rfl <;> (simp only [Sym2.map_mk]; decide))
    (fun p hp => by simp only [S_FH3, Set.mem_insert_iff, Set.mem_singleton_iff] at hp ⊢; rcases hp with rfl | rfl | rfl | rfl <;> (simp only [Sym2.map_mk]; decide))
  rw [chrom_congr iso1 q, chrom_congr iso2 q] at eq1
  rw [chrom_congr iso3 q, chrom_congr iso4 q] at eq3
  set a := chrom q G3; set b := chrom q H3
  set x1 := chrom q (SimpleGraph.fromEdgeSet (insert s((0 : Fin 6), 2) S_FG3))
  set x2 := chrom q (SimpleGraph.fromEdgeSet (insert s((0 : Fin 6), 2) S_FH3))
  set y1 := chrom q (SimpleGraph.fromEdgeSet (insert s((0 : Fin 6), 2) (insert s(0, 1) S_FH3)))
  set y2 := chrom q (SimpleGraph.fromEdgeSet (insert s((0 : Fin 6), 2) (insert s(1, 2) S_FH3)))
  change a + x1 = y1 + y1 at eq1
  change b + x2 = y1 + y2 at eq2
  change y2 + x1 = y1 + x2 at eq3
  have hsum : a + (x1 + y1 + y2 + x2) = b + (x1 + y1 + y2 + x2) := by
    calc a + (x1 + y1 + y2 + x2) = (a + x1) + (y1 + x2) + y2 := by abel
      _ = (y1 + y1) + (y2 + x1) + y2 := by rw [eq1, ← eq3]
      _ = (y1 + y2) + (y1 + x1 + y2) := by abel
      _ = (b + x2) + (y1 + x1 + y2) := by rw [← eq2]
      _ = b + (x1 + y1 + y2 + x2) := by abel
  exact mvpoly_add_right_cancel hsum

/-! ## Section 4: The Arbitrary Girth c >= 4 Family -/

inductive V (c : ℕ) : Type
  | cyc (i : Fin c) | leaf (k : Fin (c - 2)) | pMid | pLeaf | comb (j : Fin (c - 2)) | combLeaf (j : Fin (c - 2))
  deriving DecidableEq

def VEquiv (c : ℕ) : V c ≃ Fin c ⊕ Fin (c - 2) ⊕ Bool ⊕ Fin (c - 2) ⊕ Fin (c - 2) where
  toFun
    | .cyc i => .inl i | .leaf k => .inr (.inl k)
    | .pMid => .inr (.inr (.inl false)) | .pLeaf => .inr (.inr (.inl true))
    | .comb j => .inr (.inr (.inr (.inl j))) | .combLeaf j => .inr (.inr (.inr (.inr j)))
  invFun
    | .inl i => .cyc i | .inr (.inl k) => .leaf k
    | .inr (.inr (.inl false)) => .pMid | .inr (.inr (.inl true)) => .pLeaf
    | .inr (.inr (.inr (.inl j))) => .comb j | .inr (.inr (.inr (.inr j))) => .combLeaf j
  left_inv x := by cases x <;> rfl
  right_inv y := by rcases y with i | k | b | j | j <;> first | rfl | cases b <;> rfl

instance (c : ℕ) : Fintype (V c) := Fintype.ofEquiv _ (VEquiv c).symm

def v0 {c : ℕ} (hc : 4 ≤ c) : V c := .cyc ⟨0, by omega⟩
def v1 {c : ℕ} (hc : 4 ≤ c) : V c := .cyc ⟨1, by omega⟩
def vcm2 {c : ℕ} (hc : 4 ≤ c) : V c := .cyc ⟨c - 2, by omega⟩
def vcm1 {c : ℕ} (hc : 4 ≤ c) : V c := .cyc ⟨c - 1, by omega⟩
def a0 {c : ℕ} (hc : 4 ≤ c) : V c := .leaf ⟨0, by omega⟩
def acm3 {c : ℕ} (hc : 4 ≤ c) : V c := .leaf ⟨c - 3, by omega⟩
def w0 {c : ℕ} (hc : 4 ≤ c) : V c := .comb ⟨0, by omega⟩

def E_cyc (c : ℕ) (hc : 4 ≤ c) : Set (Sym2 (V c)) :=
  { e | ∃ i : Fin c, e = s(.cyc i, .cyc ⟨(i.val + 1) % c, Nat.mod_lt _ (by omega)⟩) }

def E_comb (c : ℕ) (hc : 4 ≤ c) : Set (Sym2 (V c)) :=
  {s(vcm1 hc, w0 hc)} ∪
  { e | ∃ (j : ℕ) (hj : j + 1 < c - 2), e = s(.comb ⟨j, by omega⟩, .comb ⟨j + 1, hj⟩) } ∪
  { e | ∃ j : Fin (c - 2), e = s(.comb j, .combLeaf j) }

def E_leavesG (c : ℕ) (hc : 4 ≤ c) : Set (Sym2 (V c)) :=
  { e | ∃ k : Fin (c - 2), e = s(.cyc ⟨k.val + 1, by omega⟩, .leaf k) }

def E_leavesH (c : ℕ) (hc : 4 ≤ c) : Set (Sym2 (V c)) :=
  { e | ∃ k : Fin (c - 2), e = s(.cyc ⟨k.val + 2, by omega⟩, .leaf k) }

def S_UG {c : ℕ} (hc : 4 ≤ c) (lr : Fin (c - 2) → V c) (pr : V c) : Set (Sym2 (V c)) :=
  E_cyc c hc ∪ E_comb c hc ∪ { e | ∃ k : Fin (c - 2), e = s(lr k, .leaf k) } ∪ {s(pr, .pMid), s(.pMid, .pLeaf)}

def S_Gc (c : ℕ) (hc : 4 ≤ c) : Set (Sym2 (V c)) := S_UG hc (fun k => .cyc ⟨k.val + 1, by omega⟩) (vcm2 hc)
def S_Hc (c : ℕ) (hc : 4 ≤ c) : Set (Sym2 (V c)) := S_UG hc (fun k => .cyc ⟨k.val + 2, by omega⟩) (v1 hc)
def Gc (c : ℕ) (hc : 4 ≤ c) : SimpleGraph (V c) := SimpleGraph.fromEdgeSet (S_Gc c hc)
def Hc (c : ℕ) (hc : 4 ≤ c) : SimpleGraph (V c) := SimpleGraph.fromEdgeSet (S_Hc c hc)

def rankV {c : ℕ} : V c → ℕ
  | .cyc _ => 0 | .leaf _ => 1 | .pMid => 1 | .pLeaf => 2 | .comb j => j.val + 1 | .combLeaf j => j.val + 2

lemma UG_unicyclic {c : ℕ} (hc : 4 ≤ c) (lr : Fin (c - 2) → V c) (pr : V c)
    (hlr : ∀ k, rankV (lr k) = 0) (hpr : rankV pr = 0) :
    let G := SimpleGraph.fromEdgeSet (S_UG hc lr pr)
    G.Connected ∧ G.edgeSet.ncard = Fintype.card (V c) ∧ G.girth = c := by
  intro G
  let par : V c → V c := fun x => match x with
    | .cyc _ => v0 hc | .leaf k => lr k | .pMid => pr | .pLeaf => .pMid
    | .comb j => if j.val = 0 then vcm1 hc else .comb ⟨j.val - 1, by omega⟩ | .combLeaf j => .comb j
  refine unicyclic_of_tree G (by omega) V.cyc (fun _ _ h => V.cyc.inj h) (fun i => ?_) rankV par
    (fun x => by cases x <;> simp [rankV]) (fun x hr => ?_) (fun x hr => ?_) (fun x y hadj => ?_)
  · refine (SimpleGraph.fromEdgeSet_adj _).mpr ⟨Or.inl (Or.inl (Or.inl ⟨i, rfl⟩)), fun h => ?_⟩
    have hv := congrArg Fin.val (V.cyc.inj h); dsimp only at hv
    have hi := i.isLt
    by_cases hlast : i.val + 1 = c
    · have hm : (i.val + 1) % c = 0 := by rw [hlast, Nat.mod_self]
      rw [hm] at hv; omega
    · have hm : (i.val + 1) % c = i.val + 1 := Nat.mod_eq_of_lt (by omega)
      rw [hm] at hv; omega
  · rw [SimpleGraph.fromEdgeSet_adj]
    cases x with
    | cyc => simp [rankV] at hr
    | leaf k =>
      refine ⟨Or.inl (Or.inr ⟨k, rfl⟩), fun h => ?_⟩
      change lr k = .leaf k at h; have := hlr k; rw [h] at this; simp [rankV] at this
    | pMid =>
      refine ⟨Or.inr (Or.inl rfl), fun h => ?_⟩
      change pr = .pMid at h; have := hpr; rw [h] at this; simp [rankV] at this
    | pLeaf => exact ⟨Or.inr (Or.inr rfl), by simp⟩
    | comb j =>
      dsimp [par]; split_ifs with h0
      · have hjw : V.comb j = w0 hc := congrArg V.comb (Fin.ext h0)
        exact ⟨hjw ▸ Or.inl (Or.inl (Or.inr (Or.inl (Or.inl rfl)))), by simp [vcm1]⟩
      · refine ⟨Or.inl (Or.inl (Or.inr (Or.inl (Or.inr ⟨j.val - 1, by omega, by
          congr 2; ext; dsimp; omega⟩)))), fun h => by have := congrArg Fin.val (V.comb.inj h); dsimp at this; omega⟩
    | combLeaf j => exact ⟨Or.inl (Or.inl (Or.inr (Or.inr ⟨j, rfl⟩))), by simp⟩
  · cases x with
    | cyc => simp [rankV] at hr
    | leaf k => change rankV (lr k) < _; rw [hlr k]; simp [rankV]
    | pMid => change rankV pr < _; rw [hpr]; simp [rankV]
    | pLeaf => simp [par, rankV]
    | comb j => dsimp [par, rankV]; split_ifs <;> simp [rankV, vcm1] <;> omega
    | combLeaf j => simp [par, rankV]
  · rw [SimpleGraph.fromEdgeSet_adj] at hadj
    rcases hadj with ⟨hmem, _⟩
    simp only [S_UG, E_cyc, E_comb, Set.mem_union, Set.mem_ofPred, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hmem
    rcases hmem with (((⟨k, hk⟩ | ((h0 | ⟨j, hj, hjj⟩) | ⟨j, hj⟩)) | ⟨k, hk⟩) | (hp1 | hp2))
    · exact Or.inl ⟨k, hk⟩
    · rcases Sym2.eq_iff.mp h0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (Or.inr ⟨by simp [rankV, w0], by simp [par, w0]⟩)
      · exact Or.inr (Or.inl ⟨by simp [rankV, w0], by simp [par, w0]⟩)
    · rcases Sym2.eq_iff.mp hjj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (Or.inr ⟨by simp [rankV], by simp [par]⟩)
      · exact Or.inr (Or.inl ⟨by simp [rankV], by simp [par]⟩)
    · rcases Sym2.eq_iff.mp hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (Or.inr ⟨by simp [rankV], rfl⟩)
      · exact Or.inr (Or.inl ⟨by simp [rankV], rfl⟩)
    · rcases Sym2.eq_iff.mp hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (Or.inr ⟨by simp [rankV], rfl⟩)
      · exact Or.inr (Or.inl ⟨by simp [rankV], rfl⟩)
    · rcases Sym2.eq_iff.mp hp1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (Or.inr ⟨by simp [rankV], rfl⟩)
      · exact Or.inr (Or.inl ⟨by simp [rankV], rfl⟩)
    · rcases Sym2.eq_iff.mp hp2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (Or.inr ⟨by simp [rankV], rfl⟩)
      · exact Or.inr (Or.inl ⟨by simp [rankV], rfl⟩)

lemma mem_UG_iff {c : ℕ} (hc : 4 ≤ c) (lr : Fin (c - 2) → V c) (pr : V c) (x y : V c) :
    (SimpleGraph.fromEdgeSet (S_UG hc lr pr)).Adj x y ↔
      ((∃ i : Fin c, s(x, y) = s(.cyc i, .cyc ⟨(i.val + 1) % c, Nat.mod_lt _ (by omega)⟩)) ∨
      s(x, y) = s(vcm1 hc, w0 hc) ∨
      (∃ (j : ℕ) (hj : j + 1 < c - 2), s(x, y) = s(.comb ⟨j, by omega⟩, .comb ⟨j + 1, hj⟩)) ∨
      (∃ j : Fin (c - 2), s(x, y) = s(.comb j, .combLeaf j)) ∨
      (∃ k : Fin (c - 2), s(x, y) = s(lr k, .leaf k)) ∨
      s(x, y) = s(pr, .pMid) ∨ s(x, y) = s(.pMid, .pLeaf)) ∧ x ≠ y := by
  rw [SimpleGraph.fromEdgeSet_adj]
  refine and_congr_left fun _ => ?_
  simp only [S_UG, E_cyc, E_comb, Set.mem_union, Set.mem_ofPred, Set.mem_insert_iff,
    Set.mem_singleton_iff, or_assoc]

lemma Gc_not_iso_Hc {c : ℕ} (hc : 4 ≤ c) : ¬ Nonempty (Gc c hc ≃g Hc c hc) := by
  rintro ⟨φ⟩
  let x := φ (vcm2 hc)
  let y := φ .pMid
  let z := φ .pLeaf
  have hx1 : (Hc c hc).Adj x (φ (.cyc ⟨c - 3, by omega⟩)) := φ.map_rel_iff.mpr <|
    (mem_UG_iff hc _ _ _ _).mpr ⟨Or.inl ⟨⟨c - 3, by omega⟩, by simp [vcm2, Nat.mod_eq_of_lt (by omega : c - 2 < c), show c - 3 + 1 = c - 2 by omega]⟩,
      fun h => by have := congrArg Fin.val (V.cyc.inj h); dsimp [vcm2] at this; omega⟩
  have hx2 : (Hc c hc).Adj x (φ (vcm1 hc)) := φ.map_rel_iff.mpr <|
    (mem_UG_iff hc _ _ _ _).mpr ⟨Or.inl ⟨⟨c - 2, by omega⟩, by simp [vcm2, vcm1, Nat.mod_eq_of_lt (by omega : c - 1 < c), show c - 2 + 1 = c - 1 by omega]⟩,
      fun h => by have := congrArg Fin.val (V.cyc.inj h); dsimp [vcm2, vcm1] at this; omega⟩
  have hx3 : (Hc c hc).Adj x (φ (acm3 hc)) := φ.map_rel_iff.mpr <|
    (mem_UG_iff hc _ _ _ _).mpr ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨c - 3, by omega⟩,
      by simp [vcm2, acm3, show c - 3 + 1 = c - 2 by omega]⟩)))), by simp [vcm2, acm3]⟩
  have hx4 : (Hc c hc).Adj x y := φ.map_rel_iff.mpr <|
    (mem_UG_iff hc _ _ _ _).mpr ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), by simp [vcm2]⟩
  have hyz : (Hc c hc).Adj y z := φ.map_rel_iff.mpr <|
    (mem_UG_iff hc _ _ _ _).mpr ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))), by simp⟩
  have hy_nbr : ∀ t : V c, (Hc c hc).Adj y t → t = x ∨ t = z := fun t ht => by
    have ht' := (mem_UG_iff hc _ _ _ _).mp (φ.symm.map_rel_iff.mpr ht)
    simp only [y] at ht'
    rcases ht'.1 with ⟨_, h⟩ | h | ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | h | h
    · simp at h
    · simp [vcm1, w0] at h
    · simp at h
    · simp at h
    · simp at h
    · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
      · simp [vcm2] at h1
      · exact Or.inl (by simp [x, ← h2])
    · rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact Or.inr (by simp [z, ← h2])
      · simp at h1
  have hz_nbr : ∀ t : V c, (Hc c hc).Adj z t → t = y := fun t ht => by
    have ht' := (mem_UG_iff hc _ _ _ _).mp (φ.symm.map_rel_iff.mpr ht)
    simp only [z] at ht'
    rcases ht'.1 with ⟨_, h⟩ | h | ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | h | h
    · simp at h
    · simp [vcm1, w0] at h
    · simp at h
    · simp at h
    · simp at h
    · simp [vcm2] at h
    · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
      · simp at h1
      · simp [y, ← h2]
  have h4in3 : ∀ {p1 p2 p3 p4 a b d : V c}, p1 ≠ p2 → p1 ≠ p3 → p1 ≠ p4 → p2 ≠ p3 → p2 ≠ p4 → p3 ≠ p4 →
      (∀ t, (Hc c hc).Adj x t → t = a ∨ t = b ∨ t = d) →
      (Hc c hc).Adj x p1 → (Hc c hc).Adj x p2 → (Hc c hc).Adj x p3 → (Hc c hc).Adj x p4 → False := by
    intro p1 p2 p3 p4 a b d _ _ _ _ _ _ hn hp1 hp2 hp3 hp4
    rcases hn p1 hp1 with rfl | rfl | rfl <;> rcases hn p2 hp2 with _ | _ | _ <;>
    rcases hn p3 hp3 with _ | _ | _ <;> rcases hn p4 hp4 with _ | _ | _ <;> simp_all
  have hx_eq : x = vcm1 hc := by
    by_contra hne
    have hle3 : ∃ a b d : V c, ∀ t : V c, (Hc c hc).Adj x t → t = a ∨ t = b ∨ t = d := by
      cases hx : x with
      | cyc i =>
        have hi : i.val ≠ c - 1 := fun hv => hne (hx ▸ congrArg V.cyc (Fin.ext hv))
        have hc0 : ∀ {t : V c} {k : Fin c}, s((V.cyc i : V c), t) = s(.cyc k, .cyc ⟨(k.val + 1) % c, Nat.mod_lt _ (by omega)⟩) →
            t = .cyc ⟨(i.val + 1) % c, Nat.mod_lt _ (by omega)⟩ ∨ t = .cyc ⟨(i.val + c - 1) % c, Nat.mod_lt _ (by omega)⟩ := by
          intro t k hk
          rcases Sym2.eq_iff.mp hk with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
          · obtain rfl := V.cyc.inj h1; exact Or.inl rfl
          · right; have hv := congrArg Fin.val (V.cyc.inj h1); dsimp only at hv; congr 1; ext; dsimp
            by_cases hlast : k.val + 1 = c
            · have hm : (k.val + 1) % c = 0 := by rw [hlast, Nat.mod_self]
              rw [hm] at hv; rw [hv, show 0 + c - 1 = c - 1 by omega, Nat.mod_eq_of_lt (by omega)]; omega
            · have hm : (k.val + 1) % c = k.val + 1 := Nat.mod_eq_of_lt (by omega)
              rw [hm] at hv; rw [show i.val + c - 1 = k.val + c by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        by_cases hi1 : i.val = 1
        · refine ⟨.cyc ⟨(i.val + 1) % c, Nat.mod_lt _ (by omega)⟩,
            .cyc ⟨(i.val + c - 1) % c, Nat.mod_lt _ (by omega)⟩, .pMid, fun t ht => ?_⟩
          rcases ((mem_UG_iff hc _ _ _ _).mp ht).1 with ⟨k, h⟩ | h | ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨k, h⟩ | h | h
          · exact (hc0 h).elim Or.inl (Or.inr ∘ Or.inl)
          · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
            · have := congrArg Fin.val (V.cyc.inj h1); dsimp [vcm1] at this; omega
            · simp [w0] at h1
          · simp at h
          · simp at h
          · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
            · have := congrArg Fin.val (V.cyc.inj h1); dsimp at this; omega
            · simp at h1
          · rcases Sym2.eq_iff.mp h with ⟨_, rfl⟩ | ⟨h1, _⟩ <;> [exact Or.inr (Or.inr rfl); simp at h1]
          · simp at h
        · by_cases hi0 : i.val = 0
          · refine ⟨.cyc ⟨(i.val + 1) % c, Nat.mod_lt _ (by omega)⟩,
              .cyc ⟨(i.val + c - 1) % c, Nat.mod_lt _ (by omega)⟩, v0 hc, fun t ht => ?_⟩
            rcases ((mem_UG_iff hc _ _ _ _).mp ht).1 with ⟨k, h⟩ | h | ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨k, h⟩ | h | h
            · exact (hc0 h).elim Or.inl (Or.inr ∘ Or.inl)
            · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
              · have := congrArg Fin.val (V.cyc.inj h1); dsimp [vcm1] at this; omega
              · simp [w0] at h1
            · simp at h
            · simp at h
            · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
              · have := congrArg Fin.val (V.cyc.inj h1); dsimp at this; omega
              · simp at h1
            · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
              · have := congrArg Fin.val (V.cyc.inj h1); dsimp [v1] at this; omega
              · simp at h1
            · simp at h
          · refine ⟨.cyc ⟨(i.val + 1) % c, Nat.mod_lt _ (by omega)⟩,
              .cyc ⟨(i.val + c - 1) % c, Nat.mod_lt _ (by omega)⟩, .leaf ⟨i.val - 2, by omega⟩, fun t ht => ?_⟩
            rcases ((mem_UG_iff hc _ _ _ _).mp ht).1 with ⟨k, h⟩ | h | ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨k, h⟩ | h | h
            · exact (hc0 h).elim Or.inl (Or.inr ∘ Or.inl)
            · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
              · have := congrArg Fin.val (V.cyc.inj h1); dsimp [vcm1] at this; omega
              · simp [w0] at h1
            · simp at h
            · simp at h
            · rcases Sym2.eq_iff.mp h with ⟨h1, rfl⟩ | ⟨h1, _⟩
              · right; right; congr 1; ext; dsimp; have := congrArg Fin.val (V.cyc.inj h1); dsimp at this; omega
              · simp at h1
            · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
              · have := congrArg Fin.val (V.cyc.inj h1); dsimp [v1] at this; omega
              · simp at h1
            · simp at h
      | leaf k =>
        refine ⟨.cyc ⟨k.val + 2, by omega⟩, v0 hc, v0 hc, fun t ht => ?_⟩
        rcases ((mem_UG_iff hc _ _ _ _).mp ht).1 with ⟨_, h⟩ | h | ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | h | h <;> simp [vcm1, v1, w0] at h
        exact Or.inl (by cases h.1; exact h.2)
      | pMid =>
        refine ⟨v1 hc, .pLeaf, v0 hc, fun t ht => ?_⟩
        rcases ((mem_UG_iff hc _ _ _ _).mp ht).1 with ⟨_, h⟩ | h | ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | h | h <;> simp [vcm1, v1, w0] at h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      | pLeaf =>
        refine ⟨.pMid, v0 hc, v0 hc, fun t ht => ?_⟩
        rcases ((mem_UG_iff hc _ _ _ _).mp ht).1 with ⟨_, h⟩ | h | ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | h | h <;> simp [vcm1, v1, w0] at h
        exact Or.inl h
      | comb j =>
        refine ⟨if j.val = 0 then vcm1 hc else .comb ⟨j.val - 1, by omega⟩,
          if hj1 : j.val + 1 < c - 2 then .comb ⟨j.val + 1, hj1⟩ else v0 hc, .combLeaf j, fun t ht => ?_⟩
        rcases ((mem_UG_iff hc _ _ _ _).mp ht).1 with ⟨_, h⟩ | h | ⟨j', hj', h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | h | h <;> simp [vcm1, v1, w0] at h
        · have hj0 : j.val = 0 := congrArg Fin.val h.1
          exact Or.inl (by simp [hj0, h.2]; rfl)
        · rcases h with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
          · have hv := congrArg Fin.val h1; dsimp at hv
            have hj1 : j.val + 1 < c - 2 := by omega
            right; left; simp [hj1]; omega
          · have hv := congrArg Fin.val h1; dsimp at hv
            left; have hj0 : j.val ≠ 0 := by omega
            simp [hj0]; omega
        · exact Or.inr (Or.inr (by cases h.1; exact h.2))
      | combLeaf j =>
        refine ⟨.comb j, v0 hc, v0 hc, fun t ht => ?_⟩
        rcases ((mem_UG_iff hc _ _ _ _).mp ht).1 with ⟨_, h⟩ | h | ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | h | h <;> simp [vcm1, v1, w0] at h
        exact Or.inl (by cases h.1; exact h.2)
    obtain ⟨a, b, d, hn⟩ := hle3
    exact h4in3 (fun h => by have := congrArg Fin.val (V.cyc.inj (φ.injective h)); dsimp [vcm1] at this; omega)
      (fun h => by have := φ.injective h; simp [acm3] at this) (fun h => by have := φ.injective h; simp at this)
      (fun h => by have := φ.injective h; simp [vcm1, acm3] at this) (fun h => by have := φ.injective h; simp [vcm1] at this)
      (fun h => by have := φ.injective h; simp [acm3] at this) hn hx1 hx2 hx3 hx4
  rw [hx_eq] at hx4 hy_nbr
  have hy_mem : (Hc c hc).Adj (vcm1 hc) y := hx4
  rcases ((mem_UG_iff hc _ _ _ _).mp hy_mem).1 with ⟨k, h⟩ | h | ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨k, h⟩ | h | h
  · have hy2 : y = v0 hc ∨ y = vcm2 hc := by
      rcases Sym2.eq_iff.mp h with ⟨h1, hyk⟩ | ⟨h1, hyk⟩
      · have hv := congrArg Fin.val (V.cyc.inj h1); dsimp [vcm1] at hv
        left; exact hyk.trans (congrArg V.cyc (Fin.ext (by dsimp [v0]; rw [← hv, show c - 1 + 1 = c by omega, Nat.mod_self])))
      · have hv := congrArg Fin.val (V.cyc.inj h1); dsimp [vcm1] at hv
        right; have : k.val = c - 2 := by
          have := k.isLt
          by_cases hl : k.val + 1 = c
          · have hm : (k.val + 1) % c = 0 := by rw [hl, Nat.mod_self]
            rw [hm] at hv; omega
          · have hm : (k.val + 1) % c = k.val + 1 := Nat.mod_eq_of_lt (by omega)
            rw [hm] at hv; omega
        exact hyk.trans (congrArg V.cyc (Fin.ext (by dsimp [vcm2]; omega)))
    rcases hy2 with hy0 | hy2
    · have ha : (Hc c hc).Adj y (v1 hc) := hy0 ▸ (mem_UG_iff hc _ _ _ _).mpr ⟨Or.inl ⟨⟨0, by omega⟩, by
        simp [v0, v1, Nat.mod_eq_of_lt (by omega : 1 < c)]⟩, fun h => by have := congrArg Fin.val (V.cyc.inj h); dsimp [v0, v1] at this; omega⟩
      rcases hy_nbr _ ha with h1 | h1
      · have := congrArg Fin.val (V.cyc.inj h1); dsimp [v1, vcm1] at this; omega
      · have hbad : (Hc c hc).Adj z .pMid := h1.symm ▸ (mem_UG_iff hc _ _ _ _).mpr
          ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), by simp [v1]⟩
        have := hz_nbr .pMid hbad; simp [hy0, v0] at this
    · have ha : (Hc c hc).Adj y (.cyc ⟨c - 3, by omega⟩) := hy2 ▸ (mem_UG_iff hc _ _ _ _).mpr ⟨Or.inl ⟨⟨c - 3, by omega⟩, by
        rw [Sym2.eq_swap]; simp [vcm2, Nat.mod_eq_of_lt (by omega : c - 2 < c), show c - 3 + 1 = c - 2 by omega]⟩,
        fun h => by have := congrArg Fin.val (V.cyc.inj h); dsimp [vcm2] at this; omega⟩
      have hb : (Hc c hc).Adj y (.leaf ⟨c - 4, by omega⟩) := hy2 ▸ (mem_UG_iff hc _ _ _ _).mpr ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨c - 4, by omega⟩, by
        simp [vcm2, show c - 4 + 2 = c - 2 by omega]⟩)))), by simp [vcm2]⟩
      rcases hy_nbr _ ha with h1 | h1
      · have := congrArg Fin.val (V.cyc.inj h1); dsimp [vcm1] at this; omega
      · rcases hy_nbr _ hb with h2 | h2
        · simp [vcm1] at h2
        · have := h1.trans h2.symm; simp at this
  · rcases Sym2.eq_iff.mp h with ⟨_, hyw⟩ | ⟨h1, _⟩
    · have ha : (Hc c hc).Adj y (.comb ⟨1, by omega⟩) := hyw ▸ (mem_UG_iff hc _ _ _ _).mpr
        ⟨Or.inr (Or.inr (Or.inl ⟨0, by omega, rfl⟩)), fun h => by have := congrArg Fin.val (V.comb.inj h); dsimp [w0] at this; omega⟩
      have hb : (Hc c hc).Adj y (.combLeaf ⟨0, by omega⟩) := hyw ▸ (mem_UG_iff hc _ _ _ _).mpr
        ⟨Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨0, by omega⟩, rfl⟩))), by simp [w0]⟩
      rcases hy_nbr _ ha with h1 | h1 <;> [simp [vcm1] at h1; rcases hy_nbr _ hb with h2 | h2 <;> [simp [vcm1] at h2; exact absurd (h1.trans h2.symm) (by simp)]]
    · simp [vcm1, w0] at h1
  · simp [vcm1] at h
  · simp [vcm1] at h
  · rcases Sym2.eq_iff.mp h with ⟨h1, hyk⟩ | ⟨h1, _⟩
    · have hya : y = acm3 hc := hyk.trans (congrArg V.leaf (Fin.ext (by
        have hv := congrArg Fin.val (V.cyc.inj h1); dsimp [vcm1, acm3] at hv ⊢; omega)))
      have hyz' : (Hc c hc).Adj (acm3 hc) z := hya ▸ hyz
      rcases ((mem_UG_iff hc _ _ _ _).mp hyz').1 with ⟨_, hz⟩ | hz | ⟨_, _, hz⟩ | ⟨_, hz⟩ | ⟨k', hz⟩ | hz | hz <;>
        simp [acm3, vcm1, v1, w0] at hz
      rcases hz with ⟨h2, h3⟩
      have hz_eq : z = vcm1 hc := h3.symm ▸ congrArg V.cyc (Fin.ext (by
        have hv := congrArg Fin.val h2; dsimp [vcm1, acm3] at hv ⊢; omega))
      exact absurd (φ.injective (hz_eq.trans hx_eq.symm)) (by simp [vcm2])
    · simp [vcm1] at h1
  · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
    · have := congrArg Fin.val (V.cyc.inj h1); dsimp [vcm1, v1] at this; omega
    · simp [vcm1] at h1
  · simp [vcm1] at h

/-! ## Section 4B: The 6-Slide, 7-Isomorphism Proof of X(Gc) = X(Hc) -/

def E_midCyc (c : ℕ) (hc : 4 ≤ c) : Set (Sym2 (V c)) :=
  { e | ∃ (i : ℕ) (hi : 1 ≤ i ∧ i + 1 ≤ c - 2), e = s(.cyc ⟨i, by omega⟩, .cyc ⟨i + 1, by omega⟩) }
def E_combSpine (c : ℕ) (_ : 4 ≤ c) : Set (Sym2 (V c)) :=
  { e | ∃ (j : ℕ) (hj : j + 1 < c - 2), e = s(.comb ⟨j, by omega⟩, .comb ⟨j + 1, hj⟩) }
def E_combLeaves (c : ℕ) : Set (Sym2 (V c)) :=
  { e | ∃ j : Fin (c - 2), e = s(.comb j, .combLeaf j) }
def E_core (c : ℕ) (hc : 4 ≤ c) : Set (Sym2 (V c)) :=
  E_midCyc c hc ∪ E_combSpine c hc ∪ E_combLeaves c ∪ {s(.pMid, .pLeaf)}
def E_lg_noLast (c : ℕ) (hc : 4 ≤ c) : Set (Sym2 (V c)) :=
  { e | ∃ (k : ℕ) (hk : k < c - 3), e = s(.cyc ⟨k + 1, by omega⟩, .leaf ⟨k, by omega⟩) }
def E_lg_noFirst (c : ℕ) (hc : 4 ≤ c) : Set (Sym2 (V c)) :=
  { e | ∃ (k : ℕ) (hk : 1 ≤ k ∧ k < c - 2), e = s(.cyc ⟨k + 1, by omega⟩, .leaf ⟨k, hk.2⟩) }
def E_lh_noLast (c : ℕ) (hc : 4 ≤ c) : Set (Sym2 (V c)) :=
  { e | ∃ (k : ℕ) (hk : k < c - 3), e = s(.cyc ⟨k + 2, by omega⟩, .leaf ⟨k, by omega⟩) }

lemma E_cyc_eq {c : ℕ} (hc : 4 ≤ c) :
    E_cyc c hc = insert s(v1 hc, v0 hc)
      (insert s(v0 hc, vcm1 hc) (insert s(vcm2 hc, vcm1 hc) (E_midCyc c hc))) := by
  ext e; simp only [E_cyc, E_midCyc, Set.mem_insert_iff, Set.mem_ofPred]
  constructor
  · rintro ⟨i, rfl⟩; have hi := i.isLt
    by_cases h0 : i.val = 0
    · left; have hi0 : i = ⟨0, by omega⟩ := Fin.ext h0; rw [hi0, Sym2.eq_swap]
      congr 1; exact congrArg V.cyc (Fin.ext (by dsimp [v1]; rw [Nat.mod_eq_of_lt (by omega)]))
    · by_cases hm1 : i.val = c - 1
      · right; left; have him : i = ⟨c - 1, by omega⟩ := Fin.ext hm1; rw [him, Sym2.eq_swap]
        congr 1; exact congrArg V.cyc (Fin.ext (by dsimp [v0]; rw [show c - 1 + 1 = c by omega, Nat.mod_self]))
      · by_cases hm2 : i.val = c - 2
        · right; right; left; have him : i = ⟨c - 2, by omega⟩ := Fin.ext hm2; rw [him]
          congr 1; exact congrArg V.cyc (Fin.ext (by dsimp [vcm1]; rw [show c - 2 + 1 = c - 1 by omega, Nat.mod_eq_of_lt (by omega)]))
        · right; right; right; refine ⟨i.val, ⟨by omega, by omega⟩, ?_⟩
          congr 2; exact Fin.ext (by dsimp; exact Nat.mod_eq_of_lt (by omega))
  · rintro (rfl | rfl | rfl | ⟨i, hi, rfl⟩)
    · refine ⟨⟨0, by omega⟩, ?_⟩; rw [Sym2.eq_swap]
      have hmod : (0 + 1) % c = 1 := Nat.mod_eq_of_lt (by omega)
      exact congrArg (fun x => s(v0 hc, V.cyc x)) (Fin.ext (by dsimp [v1]; exact hmod.symm))
    · refine ⟨⟨c - 1, by omega⟩, ?_⟩; rw [Sym2.eq_swap]
      have hmod : (c - 1 + 1) % c = 0 := by rw [show c - 1 + 1 = c by omega, Nat.mod_self]
      exact congrArg (fun x => s(vcm1 hc, V.cyc x)) (Fin.ext (by dsimp [v0]; exact hmod.symm))
    · refine ⟨⟨c - 2, by omega⟩, ?_⟩
      have hmod : (c - 2 + 1) % c = c - 1 := by rw [show c - 2 + 1 = c - 1 by omega, Nat.mod_eq_of_lt (by omega)]
      exact congrArg (fun x => s(vcm2 hc, V.cyc x)) (Fin.ext (by dsimp [vcm1]; exact hmod.symm))
    · refine ⟨⟨i, by omega⟩, ?_⟩; congr 2; exact Fin.ext (by dsimp; rw [Nat.mod_eq_of_lt (by omega)])

lemma E_leavesG_eq_noLast {c : ℕ} (hc : 4 ≤ c) :
    E_leavesG c hc = insert s(acm3 hc, vcm2 hc) (E_lg_noLast c hc) := by
  ext e; simp only [E_leavesG, E_lg_noLast, Set.mem_insert_iff, Set.mem_ofPred]
  refine ⟨?_, ?_⟩
  · rintro ⟨k, rfl⟩
    by_cases h : k.val = c - 3
    · left; have hk : k = ⟨c - 3, by omega⟩ := Fin.ext h; rw [hk, Sym2.eq_swap]
      simp [vcm2, acm3, show c - 3 + 1 = c - 2 by omega]
    · right; exact ⟨k.val, by omega, rfl⟩
  · rintro (rfl | ⟨k, hk, rfl⟩)
    · refine ⟨⟨c - 3, by omega⟩, ?_⟩; rw [Sym2.eq_swap]; simp [vcm2, acm3, show c - 3 + 1 = c - 2 by omega]
    · exact ⟨⟨k, by omega⟩, rfl⟩

lemma E_leavesG_eq_noFirst {c : ℕ} (hc : 4 ≤ c) :
    E_leavesG c hc = insert s(v1 hc, a0 hc) (E_lg_noFirst c hc) := by
  ext e; simp only [E_leavesG, E_lg_noFirst, Set.mem_insert_iff, Set.mem_ofPred]
  refine ⟨?_, ?_⟩
  · rintro ⟨k, rfl⟩
    by_cases h : k.val = 0
    · left; have hk : k = ⟨0, by omega⟩ := Fin.ext h; rw [hk]; rfl
    · right; exact ⟨k.val, ⟨by omega, k.isLt⟩, rfl⟩
  · rintro (rfl | ⟨k, hk, rfl⟩)
    · exact ⟨⟨0, by omega⟩, rfl⟩
    · exact ⟨⟨k, hk.2⟩, rfl⟩

lemma E_leavesH_eq_noLast {c : ℕ} (hc : 4 ≤ c) :
    E_leavesH c hc = insert s(acm3 hc, vcm1 hc) (E_lh_noLast c hc) := by
  ext e; simp only [E_leavesH, E_lh_noLast, Set.mem_insert_iff, Set.mem_ofPred]
  refine ⟨?_, ?_⟩
  · rintro ⟨k, rfl⟩
    by_cases h : k.val = c - 3
    · left; have hk : k = ⟨c - 3, by omega⟩ := Fin.ext h; rw [hk, Sym2.eq_swap]
      simp [vcm1, acm3, show c - 3 + 2 = c - 1 by omega]
    · right; exact ⟨k.val, by omega, rfl⟩
  · rintro (rfl | ⟨k, hk, rfl⟩)
    · refine ⟨⟨c - 3, by omega⟩, ?_⟩; rw [Sym2.eq_swap]; simp [vcm1, acm3, show c - 3 + 2 = c - 1 by omega]
    · exact ⟨⟨k, by omega⟩, rfl⟩

def S_F1 (c : ℕ) (hc : 4 ≤ c) : Set (Sym2 (V c)) :=
  E_core c hc ∪ E_leavesG c hc ∪ {s(vcm1 hc, w0 hc), s(vcm2 hc, vcm1 hc), s(vcm2 hc, .pMid)}
def S_F2 (c : ℕ) (hc : 4 ≤ c) : Set (Sym2 (V c)) :=
  E_core c hc ∪ E_leavesH c hc ∪ {s(vcm1 hc, w0 hc), s(vcm2 hc, vcm1 hc), s(v1 hc, .pMid)}
def S_F3 (c : ℕ) (hc : 4 ≤ c) : Set (Sym2 (V c)) :=
  E_core c hc ∪ E_lg_noLast c hc ∪ {s(vcm1 hc, w0 hc), s(vcm2 hc, .pMid), s(v1 hc, vcm1 hc)}
def S_F4 (c : ℕ) (hc : 4 ≤ c) : Set (Sym2 (V c)) :=
  E_core c hc ∪ E_leavesG c hc ∪ {s(vcm1 hc, w0 hc), s(v1 hc, v0 hc)}
def S_F5 (c : ℕ) (hc : 4 ≤ c) : Set (Sym2 (V c)) :=
  E_core c hc ∪ E_lg_noFirst c hc ∪ {s(vcm1 hc, w0 hc), s(vcm2 hc, .pMid), s(vcm1 hc, .pMid)}
def S_F6 (c : ℕ) (hc : 4 ≤ c) : Set (Sym2 (V c)) :=
  E_core c hc ∪ E_leavesH c hc ∪ {s(vcm2 hc, vcm1 hc), s(v1 hc, .pMid)}

lemma midCyc_rev {c : ℕ} (hc : 4 ≤ c) (i : ℕ) (hi : 1 ≤ i ∧ i + 1 ≤ c - 2) :
    s((V.cyc ⟨c - 1 - i, by omega⟩ : V c), .cyc ⟨c - 1 - (i + 1), by omega⟩) ∈ E_midCyc c hc := by
  refine ⟨c - 2 - i, ⟨by omega, by omega⟩, ?_⟩
  rw [Sym2.eq_swap]; congr 1 <;> exact congrArg V.cyc (Fin.ext (by dsimp; omega))

lemma map_comb_eq {c : ℕ} (hc : 4 ≤ c) (f : V c → V c)
    (h1 : ∀ j, f (.comb j) = .comb j) (h2 : ∀ j, f (.combLeaf j) = .combLeaf j) :
    (∀ p ∈ E_combSpine c hc, Sym2.map f p ∈ E_combSpine c hc) ∧
    (∀ p ∈ E_combLeaves c, Sym2.map f p ∈ E_combLeaves c) :=
  ⟨fun _ ⟨j, hj, hp⟩ => ⟨j, hj, by subst hp; simp [Sym2.map_mk, h1]⟩,
   fun _ ⟨j, hp⟩ => ⟨j, by subst hp; simp [Sym2.map_mk, h1, h2]⟩⟩

lemma mem_core_l {c : ℕ} {hc : 4 ≤ c} {p : Sym2 (V c)} (h : p ∈ E_midCyc c hc) : p ∈ E_core c hc :=
  Or.inl (Or.inl (Or.inl h))
lemma mem_core_s {c : ℕ} {hc : 4 ≤ c} {p : Sym2 (V c)} (h : p ∈ E_combSpine c hc) : p ∈ E_core c hc :=
  Or.inl (Or.inl (Or.inr h))
lemma mem_core_c {c : ℕ} {hc : 4 ≤ c} {p : Sym2 (V c)} (h : p ∈ E_combLeaves c) : p ∈ E_core c hc :=
  Or.inl (Or.inr h)
lemma mem_core_p {c : ℕ} {hc : 4 ≤ c} : s((V.pMid : V c), .pLeaf) ∈ E_core c hc := Or.inr rfl

lemma map_core_rev {c : ℕ} (hc : 4 ≤ c) (f : V c → V c)
    (hmid : ∀ (i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ c - 2), f (.cyc ⟨i, by omega⟩) = .cyc ⟨c - 1 - i, by omega⟩)
    (h1 : ∀ j, f (.comb j) = .comb j) (h2 : ∀ j, f (.combLeaf j) = .combLeaf j)
    (hp1 : f .pMid = .pMid) (hp2 : f .pLeaf = .pLeaf) :
    ∀ p ∈ E_core c hc, Sym2.map f p ∈ E_core c hc := by
  rintro p (((⟨i, hi, rfl⟩ | hsp) | hcl) | rfl)
  · exact mem_core_l (by simpa [Sym2.map_mk, hmid i hi.1 (by omega), hmid (i + 1) (by omega) hi.2] using midCyc_rev hc i hi)
  · exact mem_core_s ((map_comb_eq hc f h1 h2).1 _ hsp)
  · exact mem_core_c ((map_comb_eq hc f h1 h2).2 _ hcl)
  · simp [Sym2.map_mk, hp1, hp2]; exact mem_core_p

def iso1_G {c : ℕ} (hc : 4 ≤ c) :
    SimpleGraph.fromEdgeSet (insert s(v0 hc, vcm1 hc) (insert s(v1 hc, vcm1 hc) (S_F1 c hc))) ≃g
      SimpleGraph.fromEdgeSet (insert s(v0 hc, v1 hc) (insert s(vcm1 hc, v1 hc) (S_F2 c hc))) := by
  let e1f : V c → V c := fun x => match x with
    | .cyc i => if i.val = 0 then acm3 hc else if i.val = c - 1 then vcm1 hc else .cyc ⟨c - 1 - i.val, by omega⟩
    | .leaf k => if k.val = c - 3 then v0 hc else .leaf ⟨c - 4 - k.val, by omega⟩ | _ => x
  have he1 : ∀ x, e1f (e1f x) = x := fun x => by
    cases x with
    | cyc i =>
      dsimp [e1f]; by_cases h0 : i.val = 0
      · rw [if_pos h0]; simp [acm3, v0, Fin.ext_iff] <;> omega
      · by_cases hm : i.val = c - 1
        · rw [if_neg h0, if_pos hm]; simp [vcm1, show c - 1 ≠ 0 by omega, Fin.ext_iff] <;> omega
        · rw [if_neg h0, if_neg hm]; simp [show c - 1 - i.val ≠ 0 by omega, show c - 1 - i.val ≠ c - 1 by omega, Fin.ext_iff]; omega
    | leaf k =>
      dsimp [e1f]; by_cases hl : k.val = c - 3
      · rw [if_pos hl]; simp [v0, acm3, Fin.ext_iff] <;> omega
      · rw [if_neg hl]; simp [show c - 4 - k.val ≠ c - 3 by omega, Fin.ext_iff]; omega
    | _ => rfl
  have e1_0 : e1f (v0 hc) = acm3 hc := by simp [e1f, v0]
  have e1_m1 : e1f (vcm1 hc) = vcm1 hc := by simp [e1f, vcm1, show c - 1 ≠ 0 by omega]
  have e1_1 : e1f (v1 hc) = vcm2 hc := by
    dsimp [e1f, v1, vcm2]; rw [if_neg (by omega)]; exact congrArg V.cyc (Fin.ext (by dsimp; omega))
  have e1_m2 : e1f (vcm2 hc) = v1 hc := by rw [← e1_1, he1]
  have e1_a3 : e1f (acm3 hc) = v0 hc := by simp [e1f, acm3]
  have e1_mid : ∀ (i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ c - 2), e1f (.cyc ⟨i, by omega⟩) = .cyc ⟨c - 1 - i, by omega⟩ := fun i h1 h2 => by
    dsimp only [e1f]; rw [if_neg (by omega), if_neg (by omega)]
  have e1_lf : ∀ (k : ℕ) (hk : k < c - 3), e1f (.leaf ⟨k, by omega⟩) = .leaf ⟨c - 4 - k, by omega⟩ := fun k hk => by
    dsimp only [e1f]; rw [if_neg (by omega)]
  have hc1 := map_core_rev hc e1f e1_mid (fun _ => rfl) (fun _ => rfl) rfl rfl
  refine isoOfSym2 _ _ ⟨e1f, e1f, he1, he1⟩ (fun p hp => ?_) (fun p hp => ?_)
  · simp only [S_F1, S_F2, E_leavesG_eq_noLast hc, E_leavesH_eq_noLast hc, Equiv.coe_fn_mk,
      Set.mem_insert_iff, Set.mem_union, Set.mem_singleton_iff] at hp ⊢
    rcases hp with rfl | rfl | (((hcore | (rfl | ⟨k, hk, rfl⟩)) | (rfl | rfl | rfl)))
    · have h : Sym2.map e1f s(v0 hc, vcm1 hc) = s(acm3 hc, vcm1 hc) := by simp [Sym2.map_mk, e1_0, e1_m1]
      simp only [h, true_or, or_true]
    · have h : Sym2.map e1f s(v1 hc, vcm1 hc) = s(vcm2 hc, vcm1 hc) := by simp [Sym2.map_mk, e1_1, e1_m1]
      simp only [h, true_or, or_true]
    · simp only [hc1 _ hcore, true_or, or_true]
    · have h : Sym2.map e1f s(acm3 hc, vcm2 hc) = s(v0 hc, v1 hc) := by simp [Sym2.map_mk, e1_a3, e1_m2]
      simp only [h, true_or, or_true]
    · have hk' : Sym2.map e1f s(.cyc ⟨k + 1, by omega⟩, .leaf ⟨k, by omega⟩) ∈ E_lh_noLast c hc :=
        ⟨c - 4 - k, by omega, by simp [Sym2.map_mk, e1_mid (k + 1) (by omega) (by omega), e1_lf k hk, show c - 1 - (k + 1) = c - 4 - k + 2 by omega]⟩
      simp only [hk', true_or, or_true]
    · have h : Sym2.map e1f s(vcm1 hc, w0 hc) = s(vcm1 hc, w0 hc) := by simp [Sym2.map_mk, e1_m1, show e1f (w0 hc) = w0 hc from rfl]
      simp only [h, true_or, or_true]
    · have h : Sym2.map e1f s(vcm2 hc, vcm1 hc) = s(vcm1 hc, v1 hc) := by simp [Sym2.map_mk, e1_m2, e1_m1, Sym2.eq_swap]
      simp only [h, true_or, or_true]
    · have h : Sym2.map e1f s(vcm2 hc, .pMid) = s(v1 hc, .pMid) := by simp [Sym2.map_mk, e1_m2, show e1f .pMid = .pMid from rfl]
      simp only [h, true_or, or_true]
  · simp only [S_F1, S_F2, E_leavesG_eq_noLast hc, E_leavesH_eq_noLast hc, Equiv.coe_fn_mk, Equiv.symm_mk,
      Set.mem_insert_iff, Set.mem_union, Set.mem_singleton_iff] at hp ⊢
    rcases hp with rfl | rfl | (((hcore | (rfl | ⟨k, hk, rfl⟩)) | (rfl | rfl | rfl)))
    · have h : Sym2.map e1f s(v0 hc, v1 hc) = s(acm3 hc, vcm2 hc) := by simp [Sym2.map_mk, e1_0, e1_1]
      simp only [h, true_or, or_true]
    · have h : Sym2.map e1f s(vcm1 hc, v1 hc) = s(vcm2 hc, vcm1 hc) := by simp [Sym2.map_mk, e1_m1, e1_1, Sym2.eq_swap]
      simp only [h, true_or, or_true]
    · simp only [hc1 _ hcore, true_or, or_true]
    · have h : Sym2.map e1f s(acm3 hc, vcm1 hc) = s(v0 hc, vcm1 hc) := by simp [Sym2.map_mk, e1_a3, e1_m1]
      simp only [h, true_or, or_true]
    · have hk' : Sym2.map e1f s(.cyc ⟨k + 2, by omega⟩, .leaf ⟨k, by omega⟩) ∈ E_lg_noLast c hc :=
        ⟨c - 4 - k, by omega, by simp [Sym2.map_mk, e1_mid (k + 2) (by omega) (by omega), e1_lf k hk, show c - 1 - (k + 2) = c - 4 - k + 1 by omega]⟩
      simp only [hk', true_or, or_true]
    · have h : Sym2.map e1f s(vcm1 hc, w0 hc) = s(vcm1 hc, w0 hc) := by simp [Sym2.map_mk, e1_m1, show e1f (w0 hc) = w0 hc from rfl]
      simp only [h, true_or, or_true]
    · have h : Sym2.map e1f s(vcm2 hc, vcm1 hc) = s(v1 hc, vcm1 hc) := by simp [Sym2.map_mk, e1_m2, e1_m1]
      simp only [h, true_or, or_true]
    · have h : Sym2.map e1f s(v1 hc, .pMid) = s(vcm2 hc, .pMid) := by simp [Sym2.map_mk, e1_1, show e1f .pMid = .pMid from rfl]
      simp only [h, true_or, or_true]

def e2f {c : ℕ} (hc : 4 ≤ c) : V c → V c
  | .cyc i => if i.val = 0 ∨ i.val = c - 1 then .cyc i else .cyc ⟨c - 1 - i.val, by omega⟩
  | .leaf k => if k.val = c - 3 then .leaf k else .leaf ⟨c - 4 - k.val, by omega⟩ | x => x

lemma he2 {c : ℕ} (hc : 4 ≤ c) (x : V c) : e2f hc (e2f hc x) = x := by
  cases x with
  | cyc i =>
    dsimp [e2f]; by_cases h : i.val = 0 ∨ i.val = c - 1
    · simp [h]
    · simp [h, show ¬ (c - 1 - i.val = 0 ∨ c - 1 - i.val = c - 1) by omega, Fin.ext_iff]; omega
  | leaf k =>
    dsimp [e2f]; by_cases h : k.val = c - 3
    · simp [h]
    · simp [h, show c - 4 - k.val ≠ c - 3 by omega, Fin.ext_iff]; omega
  | _ => rfl

def iso2_G {c : ℕ} (hc : 4 ≤ c) :
    SimpleGraph.fromEdgeSet (insert s(vcm2 hc, vcm1 hc) (insert s(acm3 hc, vcm1 hc) (S_F3 c hc))) ≃g
      SimpleGraph.fromEdgeSet (insert s(vcm1 hc, v1 hc) (S_F2 c hc)) := by
  have e2_m1 : e2f hc (vcm1 hc) = vcm1 hc := by simp [e2f, vcm1]
  have e2_1 : e2f hc (v1 hc) = vcm2 hc := by
    dsimp [e2f, v1, vcm2]; rw [if_neg (by (try dsimp); omega)]; exact congrArg V.cyc (Fin.ext (by dsimp; omega))
  have e2_m2 : e2f hc (vcm2 hc) = v1 hc := by rw [← e2_1, he2]
  have e2_a3 : e2f hc (acm3 hc) = acm3 hc := by simp [e2f, acm3]
  have e2_mid : ∀ (i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ c - 2), e2f hc (.cyc ⟨i, by omega⟩) = .cyc ⟨c - 1 - i, by omega⟩ := fun i h1 h2 => by
    dsimp only [e2f]; rw [if_neg (by omega)]
  have e2_lf : ∀ (k : ℕ) (hk : k < c - 3), e2f hc (.leaf ⟨k, by omega⟩) = .leaf ⟨c - 4 - k, by omega⟩ := fun k hk => by
    dsimp only [e2f]; rw [if_neg (by omega)]
  have hc2 := map_core_rev hc (e2f hc) e2_mid (fun _ => rfl) (fun _ => rfl) rfl rfl
  refine isoOfSym2 _ _ ⟨e2f hc, e2f hc, he2 hc, he2 hc⟩ (fun p hp => ?_) (fun p hp => ?_)
  · simp only [S_F2, S_F3, E_leavesH_eq_noLast hc, Equiv.coe_fn_mk,
      Set.mem_insert_iff, Set.mem_union, Set.mem_singleton_iff] at hp ⊢
    rcases hp with rfl | rfl | ((hcore | ⟨k, hk, rfl⟩) | (rfl | rfl | rfl))
    · have h : Sym2.map (e2f hc) s(vcm2 hc, vcm1 hc) = s(vcm1 hc, v1 hc) := by simp [Sym2.map_mk, e2_m2, e2_m1, Sym2.eq_swap]
      simp only [h, true_or, or_true]
    · have h : Sym2.map (e2f hc) s(acm3 hc, vcm1 hc) = s(acm3 hc, vcm1 hc) := by simp [Sym2.map_mk, e2_a3, e2_m1]
      simp only [h, true_or, or_true]
    · simp only [hc2 _ hcore, true_or, or_true]
    · have hk' : Sym2.map (e2f hc) s(.cyc ⟨k + 1, by omega⟩, .leaf ⟨k, by omega⟩) ∈ E_lh_noLast c hc :=
        ⟨c - 4 - k, by omega, by simp [Sym2.map_mk, e2_mid (k + 1) (by omega) (by omega), e2_lf k hk, show c - 1 - (k + 1) = c - 4 - k + 2 by omega]⟩
      simp only [hk', true_or, or_true]
    · have h : Sym2.map (e2f hc) s(vcm1 hc, w0 hc) = s(vcm1 hc, w0 hc) := by simp [Sym2.map_mk, e2_m1, show e2f hc (w0 hc) = w0 hc from rfl]
      simp only [h, true_or, or_true]
    · have h : Sym2.map (e2f hc) s(vcm2 hc, .pMid) = s(v1 hc, .pMid) := by simp [Sym2.map_mk, e2_m2, show e2f hc .pMid = .pMid from rfl]
      simp only [h, true_or, or_true]
    · have h : Sym2.map (e2f hc) s(v1 hc, vcm1 hc) = s(vcm2 hc, vcm1 hc) := by simp [Sym2.map_mk, e2_1, e2_m1]
      simp only [h, true_or, or_true]
  · simp only [S_F2, S_F3, E_leavesH_eq_noLast hc, Equiv.coe_fn_mk, Equiv.symm_mk,
      Set.mem_insert_iff, Set.mem_union, Set.mem_singleton_iff] at hp ⊢
    rcases hp with rfl | ((hcore | (rfl | ⟨k, hk, rfl⟩)) | (rfl | rfl | rfl))
    · have h : Sym2.map (e2f hc) s(vcm1 hc, v1 hc) = s(vcm2 hc, vcm1 hc) := by simp [Sym2.map_mk, e2_m1, e2_1, Sym2.eq_swap]
      simp only [h, true_or, or_true]
    · simp only [hc2 _ hcore, true_or, or_true]
    · have h : Sym2.map (e2f hc) s(acm3 hc, vcm1 hc) = s(acm3 hc, vcm1 hc) := by simp [Sym2.map_mk, e2_a3, e2_m1]
      simp only [h, true_or, or_true]
    · have hk' : Sym2.map (e2f hc) s(.cyc ⟨k + 2, by omega⟩, .leaf ⟨k, by omega⟩) ∈ E_lg_noLast c hc :=
        ⟨c - 4 - k, by omega, by simp [Sym2.map_mk, e2_mid (k + 2) (by omega) (by omega), e2_lf k hk, show c - 1 - (k + 2) = c - 4 - k + 1 by omega]⟩
      simp only [hk', true_or, or_true]
    · have h : Sym2.map (e2f hc) s(vcm1 hc, w0 hc) = s(vcm1 hc, w0 hc) := by simp [Sym2.map_mk, e2_m1, show e2f hc (w0 hc) = w0 hc from rfl]
      simp only [h, true_or, or_true]
    · have h : Sym2.map (e2f hc) s(vcm2 hc, vcm1 hc) = s(v1 hc, vcm1 hc) := by simp [Sym2.map_mk, e2_m2, e2_m1]
      simp only [h, true_or, or_true]
    · have h : Sym2.map (e2f hc) s(v1 hc, .pMid) = s(vcm2 hc, .pMid) := by simp [Sym2.map_mk, e2_1, show e2f hc .pMid = .pMid from rfl]
      simp only [h, true_or, or_true]

def iso6_G {c : ℕ} (hc : 4 ≤ c) :
    SimpleGraph.fromEdgeSet (insert s(w0 hc, vcm1 hc) (S_F6 c hc)) ≃g
      SimpleGraph.fromEdgeSet (insert s(acm3 hc, vcm1 hc) (S_F3 c hc)) := by
  have e2_m1 : e2f hc (vcm1 hc) = vcm1 hc := by simp [e2f, vcm1]
  have e2_1 : e2f hc (v1 hc) = vcm2 hc := by
    dsimp [e2f, v1, vcm2]; rw [if_neg (by (try dsimp); omega)]; exact congrArg V.cyc (Fin.ext (by dsimp; omega))
  have e2_m2 : e2f hc (vcm2 hc) = v1 hc := by rw [← e2_1, he2]
  have e2_a3 : e2f hc (acm3 hc) = acm3 hc := by simp [e2f, acm3]
  have e2_mid : ∀ (i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ c - 2), e2f hc (.cyc ⟨i, by omega⟩) = .cyc ⟨c - 1 - i, by omega⟩ := fun i h1 h2 => by
    dsimp only [e2f]; rw [if_neg (by omega)]
  have e2_lf : ∀ (k : ℕ) (hk : k < c - 3), e2f hc (.leaf ⟨k, by omega⟩) = .leaf ⟨c - 4 - k, by omega⟩ := fun k hk => by
    dsimp only [e2f]; rw [if_neg (by omega)]
  have hc2 := map_core_rev hc (e2f hc) e2_mid (fun _ => rfl) (fun _ => rfl) rfl rfl
  refine isoOfSym2 _ _ ⟨e2f hc, e2f hc, he2 hc, he2 hc⟩ (fun p hp => ?_) (fun p hp => ?_)
  · simp only [S_F6, S_F3, E_leavesH_eq_noLast hc, Equiv.coe_fn_mk,
      Set.mem_insert_iff, Set.mem_union, Set.mem_singleton_iff] at hp ⊢
    rcases hp with rfl | ((hcore | (rfl | ⟨k, hk, rfl⟩)) | (rfl | rfl))
    · have h : Sym2.map (e2f hc) s(w0 hc, vcm1 hc) = s(vcm1 hc, w0 hc) := by simp [Sym2.map_mk, e2_m1, show e2f hc (w0 hc) = w0 hc from rfl, Sym2.eq_swap]
      simp only [h, true_or, or_true]
    · simp only [hc2 _ hcore, true_or, or_true]
    · have h : Sym2.map (e2f hc) s(acm3 hc, vcm1 hc) = s(acm3 hc, vcm1 hc) := by simp [Sym2.map_mk, e2_a3, e2_m1]
      simp only [h, true_or, or_true]
    · have hk' : Sym2.map (e2f hc) s(.cyc ⟨k + 2, by omega⟩, .leaf ⟨k, by omega⟩) ∈ E_lg_noLast c hc :=
        ⟨c - 4 - k, by omega, by simp [Sym2.map_mk, e2_mid (k + 2) (by omega) (by omega), e2_lf k hk, show c - 1 - (k + 2) = c - 4 - k + 1 by omega]⟩
      simp only [hk', true_or, or_true]
    · have h : Sym2.map (e2f hc) s(vcm2 hc, vcm1 hc) = s(v1 hc, vcm1 hc) := by simp [Sym2.map_mk, e2_m2, e2_m1]
      simp only [h, true_or, or_true]
    · have h : Sym2.map (e2f hc) s(v1 hc, .pMid) = s(vcm2 hc, .pMid) := by simp [Sym2.map_mk, e2_1, show e2f hc .pMid = .pMid from rfl]
      simp only [h, true_or, or_true]
  · simp only [S_F6, S_F3, E_leavesH_eq_noLast hc, Equiv.coe_fn_mk, Equiv.symm_mk,
      Set.mem_insert_iff, Set.mem_union, Set.mem_singleton_iff] at hp ⊢
    rcases hp with rfl | ((hcore | ⟨k, hk, rfl⟩) | (rfl | rfl | rfl))
    · have h : Sym2.map (e2f hc) s(acm3 hc, vcm1 hc) = s(acm3 hc, vcm1 hc) := by simp [Sym2.map_mk, e2_a3, e2_m1]
      simp only [h, true_or, or_true]
    · simp only [hc2 _ hcore, true_or, or_true]
    · have hk' : Sym2.map (e2f hc) s(.cyc ⟨k + 1, by omega⟩, .leaf ⟨k, by omega⟩) ∈ E_lh_noLast c hc :=
        ⟨c - 4 - k, by omega, by simp [Sym2.map_mk, e2_mid (k + 1) (by omega) (by omega), e2_lf k hk, show c - 1 - (k + 1) = c - 4 - k + 2 by omega]⟩
      simp only [hk', true_or, or_true]
    · have h : Sym2.map (e2f hc) s(vcm1 hc, w0 hc) = s(w0 hc, vcm1 hc) := by simp [Sym2.map_mk, e2_m1, show e2f hc (w0 hc) = w0 hc from rfl, Sym2.eq_swap]
      simp only [h, true_or, or_true]
    · have h : Sym2.map (e2f hc) s(vcm2 hc, .pMid) = s(v1 hc, .pMid) := by simp [Sym2.map_mk, e2_m2, show e2f hc .pMid = .pMid from rfl]
      simp only [h, true_or, or_true]
    · have h : Sym2.map (e2f hc) s(v1 hc, vcm1 hc) = s(vcm2 hc, vcm1 hc) := by simp [Sym2.map_mk, e2_1, e2_m1]
      simp only [h, true_or, or_true]

def iso3_G {c : ℕ} (hc : 4 ≤ c) :
    SimpleGraph.fromEdgeSet (insert s(v0 hc, v1 hc) (S_F5 c hc)) ≃g
      SimpleGraph.fromEdgeSet (insert s(acm3 hc, vcm2 hc) (S_F3 c hc)) := by
  let e3f : V c → V c := fun x => match x with
    | .cyc i => if i.val = 0 then .pLeaf else if i.val = 1 then .pMid else if i.val = c - 1 then vcm1 hc else .cyc ⟨min (c - i.val) (c - 1), by omega⟩
    | .leaf k => if k.val = 0 then v0 hc else .leaf ⟨min (c - 2 - k.val) (c - 3), by omega⟩ | .pMid => v1 hc | .pLeaf => a0 hc | _ => x
  let e3i : V c → V c := fun x => match x with
    | .cyc i => if i.val = 0 then a0 hc else if i.val = 1 then .pMid else if i.val = c - 1 then vcm1 hc else .cyc ⟨min (c - i.val) (c - 1), by omega⟩
    | .leaf k => if k.val = 0 then .pLeaf else .leaf ⟨min (c - 2 - k.val) (c - 3), by omega⟩ | .pMid => v1 hc | .pLeaf => v0 hc | _ => x
  have e3lr : ∀ x, e3i (e3f x) = x := fun x => by
    cases x with
    | cyc i =>
      dsimp [e3f, e3i]; by_cases h0 : i.val = 0
      · rw [if_pos h0]; simp [v0, Fin.ext_iff] <;> omega
      · by_cases h1 : i.val = 1
        · rw [if_neg h0, if_pos h1]; simp [v1, Fin.ext_iff] <;> omega
        · by_cases hm : i.val = c - 1
          · rw [if_neg h0, if_neg h1, if_pos hm]; simp [vcm1, show c - 1 ≠ 0 by omega, show c - 1 ≠ 1 by omega, Fin.ext_iff] <;> omega
          · rw [if_neg h0, if_neg h1, if_neg hm]; dsimp [e3i]
            rw [if_neg (by (try dsimp); omega), if_neg (by (try dsimp); omega), if_neg (by (try dsimp); omega)]
            exact congrArg V.cyc (Fin.ext (by dsimp; omega))
    | leaf k =>
      dsimp [e3f, e3i]; by_cases h0 : k.val = 0
      · rw [if_pos h0]; simp [v0, a0, Fin.ext_iff] <;> omega
      · rw [if_neg h0]; dsimp [e3i]; rw [if_neg (by (try dsimp); omega)]; exact congrArg V.leaf (Fin.ext (by dsimp; omega))
    | pMid => simp [e3f, e3i, v1, show (1 : ℕ) ≠ 0 by omega]
    | pLeaf => simp [e3f, e3i, a0]
    | _ => rfl
  have e3rl : ∀ x, e3f (e3i x) = x := fun x => by
    cases x with
    | cyc i =>
      dsimp [e3f, e3i]; by_cases h0 : i.val = 0
      · rw [if_pos h0]; simp [a0, v0, Fin.ext_iff] <;> omega
      · by_cases h1 : i.val = 1
        · rw [if_neg h0, if_pos h1]; simp [v1, Fin.ext_iff] <;> omega
        · by_cases hm : i.val = c - 1
          · rw [if_neg h0, if_neg h1, if_pos hm]; simp [vcm1, show c - 1 ≠ 0 by omega, show c - 1 ≠ 1 by omega, Fin.ext_iff] <;> omega
          · rw [if_neg h0, if_neg h1, if_neg hm]; dsimp [e3f]
            rw [if_neg (by (try dsimp); omega), if_neg (by (try dsimp); omega), if_neg (by (try dsimp); omega)]
            exact congrArg V.cyc (Fin.ext (by dsimp; omega))
    | leaf k =>
      dsimp [e3f, e3i]; by_cases h0 : k.val = 0
      · rw [if_pos h0]; simp [a0, Fin.ext_iff] <;> omega
      · rw [if_neg h0]; dsimp [e3f]; rw [if_neg (by (try dsimp); omega)]; exact congrArg V.leaf (Fin.ext (by dsimp; omega))
    | pMid => simp [e3f, e3i, v1, show (1 : ℕ) ≠ 0 by omega]
    | pLeaf => simp [e3f, e3i, v0]
    | _ => rfl
  have mc3 := map_comb_eq hc e3f (fun _ => rfl) (fun _ => rfl)
  have mc3i := map_comb_eq hc e3i (fun _ => rfl) (fun _ => rfl)
  have e3_0 : e3f (v0 hc) = .pLeaf := by simp [e3f, v0]
  have e3_1 : e3f (v1 hc) = .pMid := by simp [e3f, v1]
  have e3_m1 : e3f (vcm1 hc) = vcm1 hc := by simp [e3f, vcm1, show c - 1 ≠ 0 by omega, show c - 1 ≠ 1 by omega]
  have e3_mid : ∀ (i : ℕ) (h1 : 2 ≤ i) (h2 : i ≤ c - 2), e3f (.cyc ⟨i, by omega⟩) = .cyc ⟨c - i, by omega⟩ := fun i h1 h2 => by
    dsimp only [e3f]; rw [if_neg (by (try dsimp); omega), if_neg (by (try dsimp); omega), if_neg (by (try dsimp); omega)]; exact congrArg V.cyc (Fin.ext (by dsimp; omega))
  have e3_lf : ∀ (k : ℕ) (h1 : 1 ≤ k) (h2 : k < c - 2), e3f (.leaf ⟨k, by omega⟩) = .leaf ⟨c - 2 - k, by omega⟩ := fun k h1 h2 => by
    dsimp only [e3f]; rw [if_neg (by (try dsimp); omega)]; exact congrArg V.leaf (Fin.ext (by dsimp; omega))
  have e3i_1 : e3i (v1 hc) = .pMid := by simp [e3i, v1]
  have e3i_m1 : e3i (vcm1 hc) = vcm1 hc := by simp [e3i, vcm1, show c - 1 ≠ 0 by omega, show c - 1 ≠ 1 by omega]
  have e3i_mid : ∀ (i : ℕ) (h1 : 2 ≤ i) (h2 : i ≤ c - 2), e3i (.cyc ⟨i, by omega⟩) = .cyc ⟨c - i, by omega⟩ := fun i h1 h2 => by
    dsimp only [e3i]; rw [if_neg (by (try dsimp); omega), if_neg (by (try dsimp); omega), if_neg (by (try dsimp); omega)]; exact congrArg V.cyc (Fin.ext (by dsimp; omega))
  have e3i_l0 : e3i (a0 hc) = .pLeaf := by simp [e3i, a0]
  have e3i_lf : ∀ (k : ℕ) (h1 : 1 ≤ k) (h2 : k < c - 2), e3i (.leaf ⟨k, by omega⟩) = .leaf ⟨c - 2 - k, by omega⟩ := fun k h1 h2 => by
    dsimp only [e3i]; rw [if_neg (by (try dsimp); omega)]; exact congrArg V.leaf (Fin.ext (by dsimp; omega))
  have e3_2 : e3f (.cyc ⟨2, by omega⟩) = vcm2 hc := by
    have := e3_mid 2 (by omega) (by omega); simpa [vcm2] using this
  have e3i_2 : e3i (.cyc ⟨2, by omega⟩) = vcm2 hc := by
    have := e3i_mid 2 (by omega) (by omega); simpa [vcm2] using this
  have e3_m2 : e3f (vcm2 hc) = .cyc ⟨2, by omega⟩ := by
    have := e3_mid (c - 2) (by omega) le_rfl; simpa [vcm2, show c - (c - 2) = 2 by omega] using this
  have e3i_m2 : e3i (vcm2 hc) = .cyc ⟨2, by omega⟩ := by
    have := e3i_mid (c - 2) (by omega) le_rfl; simpa [vcm2, show c - (c - 2) = 2 by omega] using this
  refine isoOfSym2 _ _ ⟨e3f, e3i, e3lr, e3rl⟩ (fun p hp => ?_) (fun p hp => ?_)
  · simp only [S_F5, S_F3, Equiv.coe_fn_mk, Set.mem_insert_iff, Set.mem_union, Set.mem_singleton_iff] at hp ⊢
    rcases hp with rfl | ((hcore | ⟨k, hk, rfl⟩) | (rfl | rfl | rfl))
    · have h : Sym2.map e3f s(v0 hc, v1 hc) ∈ E_core c hc := by
        simp [Sym2.map_mk, e3_0, e3_1]; rw [Sym2.eq_swap]; exact mem_core_p
      simp only [h, true_or, or_true]
    · simp only [E_core, Set.mem_union, Set.mem_singleton_iff] at hcore
      rcases hcore with ((⟨i, hi, rfl⟩ | hsp) | hcl) | rfl
      · by_cases hi1 : i = 1
        · subst hi1
          have h : Sym2.map e3f s(.cyc ⟨1, by omega⟩, .cyc ⟨1 + 1, by omega⟩) = s(vcm2 hc, .pMid) := by
            simp [Sym2.map_mk, show e3f (.cyc ⟨1, by omega⟩) = .pMid from e3_1, e3_2, Sym2.eq_swap]
          simp only [h, true_or, or_true]
        · have h : Sym2.map e3f s(.cyc ⟨i, by omega⟩, .cyc ⟨i + 1, by omega⟩) ∈ E_core c hc := mem_core_l ⟨c - 1 - i, ⟨by omega, by omega⟩, by
            simp [Sym2.map_mk, e3_mid i (by omega) (by omega), e3_mid (i + 1) (by omega) hi.2, Sym2.eq_swap,
              show c - (i + 1) = c - 1 - i by omega, show c - 1 - i + 1 = c - i by omega]⟩
          simp only [h, true_or, or_true]
      · simp only [mem_core_s (mc3.1 _ hsp), true_or, or_true]
      · simp only [mem_core_c (mc3.2 _ hcl), true_or, or_true]
      · have hk' : Sym2.map e3f s((V.pMid : V c), .pLeaf) ∈ E_lg_noLast c hc :=
          ⟨0, by omega, by simp [Sym2.map_mk, show e3f .pMid = v1 hc from rfl, show e3f .pLeaf = a0 hc from rfl, v1, a0]⟩
        simp only [hk', true_or, or_true]
    · by_cases hk1 : k = 1
      · subst hk1
        have h : Sym2.map e3f s(.cyc ⟨1 + 1, by omega⟩, .leaf ⟨1, by omega⟩) = s(acm3 hc, vcm2 hc) := by
          have hl1 : e3f (.leaf ⟨1, hk.2⟩) = acm3 hc := by
            have := e3_lf 1 (by omega) hk.2; simpa [acm3, show c - 2 - 1 = c - 3 by omega] using this
          simp [Sym2.map_mk, e3_2, hl1, Sym2.eq_swap]
        simp only [h, true_or, or_true]
      · have hk' : Sym2.map e3f s(.cyc ⟨k + 1, by omega⟩, .leaf ⟨k, by omega⟩) ∈ E_lg_noLast c hc :=
          ⟨c - 2 - k, by omega, by simp [Sym2.map_mk, e3_mid (k + 1) (by omega) hk.2, e3_lf k hk.1 hk.2, show c - (k + 1) = c - 2 - k + 1 by omega]⟩
        simp only [hk', true_or, or_true]
    · have h : Sym2.map e3f s(vcm1 hc, w0 hc) = s(vcm1 hc, w0 hc) := by simp [Sym2.map_mk, e3_m1, show e3f (w0 hc) = w0 hc from rfl]
      simp only [h, true_or, or_true]
    · have h : Sym2.map e3f s(vcm2 hc, .pMid) ∈ E_core c hc := mem_core_l ⟨1, ⟨by omega, by omega⟩, by
        simp [Sym2.map_mk, e3_m2, show e3f .pMid = v1 hc from rfl, v1, Sym2.eq_swap]⟩
      simp only [h, true_or, or_true]
    · have h : Sym2.map e3f s(vcm1 hc, .pMid) = s(v1 hc, vcm1 hc) := by simp [Sym2.map_mk, e3_m1, show e3f .pMid = v1 hc from rfl, Sym2.eq_swap]
      simp only [h, true_or, or_true]
  · simp only [S_F5, S_F3, Equiv.coe_fn_mk, Equiv.symm_mk, Set.mem_insert_iff, Set.mem_union, Set.mem_singleton_iff] at hp ⊢
    rcases hp with rfl | ((hcore | ⟨k, hk, rfl⟩) | (rfl | rfl | rfl))
    · have hk' : Sym2.map e3i s(acm3 hc, vcm2 hc) ∈ E_lg_noFirst c hc := ⟨1, ⟨by omega, by omega⟩, by
        have ha : e3i (acm3 hc) = .leaf ⟨1, by omega⟩ := by
          have := e3i_lf (c - 3) (by omega) (by omega); simpa [acm3, show c - 2 - (c - 3) = 1 by omega] using this
        simp [Sym2.map_mk, ha, e3i_m2, Sym2.eq_swap]⟩
      simp only [hk', true_or, or_true]
    · simp only [E_core, Set.mem_union, Set.mem_singleton_iff] at hcore
      rcases hcore with ((⟨i, hi, rfl⟩ | hsp) | hcl) | rfl
      · by_cases hi1 : i = 1
        · subst hi1
          have h : Sym2.map e3i s(.cyc ⟨1, by omega⟩, .cyc ⟨1 + 1, by omega⟩) = s(vcm2 hc, .pMid) := by
            simp [Sym2.map_mk, show e3i (.cyc ⟨1, by omega⟩) = .pMid from e3i_1, e3i_2, Sym2.eq_swap]
          simp only [h, true_or, or_true]
        · have h : Sym2.map e3i s(.cyc ⟨i, by omega⟩, .cyc ⟨i + 1, by omega⟩) ∈ E_core c hc := mem_core_l ⟨c - 1 - i, ⟨by omega, by omega⟩, by
            simp [Sym2.map_mk, e3i_mid i (by omega) (by omega), e3i_mid (i + 1) (by omega) hi.2, Sym2.eq_swap,
              show c - (i + 1) = c - 1 - i by omega, show c - 1 - i + 1 = c - i by omega]⟩
          simp only [h, true_or, or_true]
      · simp only [mem_core_s (mc3i.1 _ hsp), true_or, or_true]
      · simp only [mem_core_c (mc3i.2 _ hcl), true_or, or_true]
      · have h : Sym2.map e3i s((V.pMid : V c), .pLeaf) = s(v0 hc, v1 hc) := by
          simp [Sym2.map_mk, show e3i .pMid = v1 hc from rfl, show e3i .pLeaf = v0 hc from rfl, Sym2.eq_swap]
        simp only [h, true_or, or_true]
    · by_cases hk0 : k = 0
      · subst hk0
        have h : Sym2.map e3i s(.cyc ⟨0 + 1, by omega⟩, .leaf ⟨0, by omega⟩) ∈ E_core c hc := by
          simp [Sym2.map_mk, show e3i (.cyc ⟨1, by omega⟩) = .pMid from e3i_1, show e3i (.leaf ⟨0, by omega⟩) = .pLeaf from e3i_l0]; exact mem_core_p
        simp only [h, true_or, or_true]
      · have hk' : Sym2.map e3i s(.cyc ⟨k + 1, by omega⟩, .leaf ⟨k, by omega⟩) ∈ E_lg_noFirst c hc := ⟨c - 2 - k, ⟨by omega, by omega⟩, by
          simp [Sym2.map_mk, e3i_mid (k + 1) (by omega) (by omega), e3i_lf k (by omega) (by omega), show c - (k + 1) = c - 2 - k + 1 by omega]⟩
        simp only [hk', true_or, or_true]
    · have h : Sym2.map e3i s(vcm1 hc, w0 hc) = s(vcm1 hc, w0 hc) := by simp [Sym2.map_mk, e3i_m1, show e3i (w0 hc) = w0 hc from rfl]
      simp only [h, true_or, or_true]
    · have h : Sym2.map e3i s(vcm2 hc, .pMid) ∈ E_core c hc := mem_core_l ⟨1, ⟨by omega, by omega⟩, by
        simp [Sym2.map_mk, e3i_m2, show e3i .pMid = v1 hc from rfl, v1, Sym2.eq_swap]⟩
      simp only [h, true_or, or_true]
    · have h : Sym2.map e3i s(v1 hc, vcm1 hc) = s(vcm1 hc, .pMid) := by simp [Sym2.map_mk, e3i_1, e3i_m1, Sym2.eq_swap]
      simp only [h, true_or, or_true]

def iso4_G {c : ℕ} (hc : 4 ≤ c) :
    SimpleGraph.fromEdgeSet (insert s(v0 hc, a0 hc) (S_F5 c hc)) ≃g
      SimpleGraph.fromEdgeSet (insert s(vcm1 hc, vcm2 hc) (S_F4 c hc)) := by
  let e4f : V c → V c := fun x => match x with
    | .cyc i => if i.val = 0 then .pMid else if i.val = c - 1 then vcm1 hc else .cyc ⟨i.val - 1, by omega⟩
    | .leaf k => if k.val = 0 then .pLeaf else .leaf ⟨k.val - 1, by omega⟩ | .pMid => vcm2 hc | .pLeaf => acm3 hc | _ => x
  let e4i : V c → V c := fun x => match x with
    | .cyc i => if i.val = c - 2 then .pMid else if i.val = c - 1 then vcm1 hc else .cyc ⟨min (i.val + 1) (c - 1), by omega⟩
    | .leaf k => if k.val = c - 3 then .pLeaf else .leaf ⟨min (k.val + 1) (c - 3), by omega⟩ | .pMid => v0 hc | .pLeaf => a0 hc | _ => x
  have e4lr : ∀ x, e4i (e4f x) = x := fun x => by
    cases x with
    | cyc i =>
      dsimp [e4f, e4i]; by_cases h0 : i.val = 0
      · rw [if_pos h0]; simp [v0, Fin.ext_iff] <;> omega
      · by_cases hm : i.val = c - 1
        · rw [if_neg h0, if_pos hm]; simp [vcm1, show c - 1 ≠ c - 2 by omega, Fin.ext_iff] <;> omega
        · rw [if_neg h0, if_neg hm]; dsimp [e4i]
          rw [if_neg (by (try dsimp); omega), if_neg (by (try dsimp); omega)]
          exact congrArg V.cyc (Fin.ext (by dsimp; omega))
    | leaf k =>
      dsimp [e4f, e4i]; by_cases h0 : k.val = 0
      · rw [if_pos h0]; simp [a0, Fin.ext_iff] <;> omega
      · rw [if_neg h0]; dsimp [e4i]; rw [if_neg (by (try dsimp); omega)]; exact congrArg V.leaf (Fin.ext (by dsimp; omega))
    | pMid => simp [e4f, e4i, vcm2] | pLeaf => simp [e4f, e4i, acm3] | _ => rfl
  have e4rl : ∀ x, e4f (e4i x) = x := fun x => by
    cases x with
    | cyc i =>
      dsimp [e4f, e4i]; by_cases hm2 : i.val = c - 2
      · rw [if_pos hm2]; simp [vcm2, Fin.ext_iff] <;> omega
      · by_cases hm : i.val = c - 1
        · rw [if_neg hm2, if_pos hm]; simp [vcm1, show c - 1 ≠ 0 by omega, Fin.ext_iff] <;> omega
        · rw [if_neg hm2, if_neg hm]; dsimp [e4f]
          rw [if_neg (by (try dsimp); omega), if_neg (by (try dsimp); omega)]
          exact congrArg V.cyc (Fin.ext (by dsimp; omega))
    | leaf k =>
      dsimp [e4f, e4i]; by_cases hl : k.val = c - 3
      · rw [if_pos hl]; simp [acm3, Fin.ext_iff] <;> omega
      · rw [if_neg hl]; dsimp [e4f]; rw [if_neg (by (try dsimp); omega)]; exact congrArg V.leaf (Fin.ext (by dsimp; omega))
    | pMid => simp [e4f, e4i, v0] | pLeaf => simp [e4f, e4i, a0] | _ => rfl
  have mc4 := map_comb_eq hc e4f (fun _ => rfl) (fun _ => rfl)
  have mc4i := map_comb_eq hc e4i (fun _ => rfl) (fun _ => rfl)
  have e4_0 : e4f (v0 hc) = .pMid := by simp [e4f, v0]
  have e4_m1 : e4f (vcm1 hc) = vcm1 hc := by simp [e4f, vcm1, show c - 1 ≠ 0 by omega]
  have e4_mid : ∀ (i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ c - 2), e4f (.cyc ⟨i, by omega⟩) = .cyc ⟨i - 1, by omega⟩ := fun i h1 h2 => by
    dsimp only [e4f]; rw [if_neg (by (try dsimp); omega), if_neg (by (try dsimp); omega)]
  have e4_lf : ∀ (k : ℕ) (h1 : 1 ≤ k) (h2 : k < c - 2), e4f (.leaf ⟨k, by omega⟩) = .leaf ⟨k - 1, by omega⟩ := fun k h1 h2 => by
    dsimp only [e4f]; rw [if_neg (by (try dsimp); omega)]
  have e4i_m2 : e4i (vcm2 hc) = .pMid := by simp [e4i, vcm2]
  have e4i_m1 : e4i (vcm1 hc) = vcm1 hc := by simp [e4i, vcm1, show c - 1 ≠ c - 2 by omega]
  have e4i_mid : ∀ (i : ℕ) (hi : i < c - 2), e4i (.cyc ⟨i, by omega⟩) = .cyc ⟨i + 1, by omega⟩ := fun i hi => by
    dsimp only [e4i]; rw [if_neg (by (try dsimp); omega), if_neg (by (try dsimp); omega)]; exact congrArg V.cyc (Fin.ext (by dsimp; omega))
  have e4i_lf : ∀ (k : ℕ) (hk : k < c - 3), e4i (.leaf ⟨k, by omega⟩) = .leaf ⟨k + 1, by omega⟩ := fun k hk => by
    dsimp only [e4i]; rw [if_neg (by (try dsimp); omega)]; exact congrArg V.leaf (Fin.ext (by dsimp; omega))
  have e4_m2 : e4f (vcm2 hc) = .cyc ⟨c - 3, by omega⟩ := by
    have := e4_mid (c - 2) (by omega) le_rfl; simpa [vcm2, show c - 2 - 1 = c - 3 by omega] using this
  refine isoOfSym2 _ _ ⟨e4f, e4i, e4lr, e4rl⟩ (fun p hp => ?_) (fun p hp => ?_)
  · simp only [S_F5, S_F4, Equiv.coe_fn_mk, Set.mem_insert_iff, Set.mem_union, Set.mem_singleton_iff] at hp ⊢
    rcases hp with rfl | ((hcore | ⟨k, hk, rfl⟩) | (rfl | rfl | rfl))
    · have h : Sym2.map e4f s(v0 hc, a0 hc) ∈ E_core c hc := by
        simp [Sym2.map_mk, e4_0, show e4f (a0 hc) = .pLeaf from by simp [e4f, a0]]; exact mem_core_p
      simp only [h, true_or, or_true]
    · simp only [E_core, Set.mem_union, Set.mem_singleton_iff] at hcore
      rcases hcore with ((⟨i, hi, rfl⟩ | hsp) | hcl) | rfl
      · by_cases hi1 : i = 1
        · subst hi1
          have h : Sym2.map e4f s(.cyc ⟨1, by omega⟩, .cyc ⟨1 + 1, by omega⟩) = s(v1 hc, v0 hc) := by
            simp [Sym2.map_mk, e4_mid 1 le_rfl (by omega), e4_mid 2 (by omega) hi.2, v0, v1, Sym2.eq_swap]
          simp only [h, true_or, or_true]
        · have h : Sym2.map e4f s(.cyc ⟨i, by omega⟩, .cyc ⟨i + 1, by omega⟩) ∈ E_core c hc := mem_core_l ⟨i - 1, ⟨by omega, by omega⟩, by
            simp [Sym2.map_mk, e4_mid i (by omega) (by omega), e4_mid (i + 1) (by omega) hi.2, show i - 1 + 1 = i by omega]⟩
          simp only [h, true_or, or_true]
      · simp only [mem_core_s (mc4.1 _ hsp), true_or, or_true]
      · simp only [mem_core_c (mc4.2 _ hcl), true_or, or_true]
      · have hk' : Sym2.map e4f s((V.pMid : V c), .pLeaf) ∈ E_leavesG c hc := ⟨⟨c - 3, by omega⟩, by
          simp [Sym2.map_mk, show e4f .pMid = vcm2 hc from rfl, show e4f .pLeaf = acm3 hc from rfl, vcm2, acm3, show c - 3 + 1 = c - 2 by omega]⟩
        simp only [hk', true_or, or_true]
    · have hk' : Sym2.map e4f s(.cyc ⟨k + 1, by omega⟩, .leaf ⟨k, by omega⟩) ∈ E_leavesG c hc := ⟨⟨k - 1, by omega⟩, by
        simp [Sym2.map_mk, e4_mid (k + 1) (by omega) hk.2, e4_lf k hk.1 hk.2, show k - 1 + 1 = k by omega]⟩
      simp only [hk', true_or, or_true]
    · have h : Sym2.map e4f s(vcm1 hc, w0 hc) = s(vcm1 hc, w0 hc) := by simp [Sym2.map_mk, e4_m1, show e4f (w0 hc) = w0 hc from rfl]
      simp only [h, true_or, or_true]
    · have h : Sym2.map e4f s(vcm2 hc, .pMid) ∈ E_core c hc := mem_core_l ⟨c - 3, ⟨by omega, by omega⟩, by
        rw [Sym2.map_mk, e4_m2, show e4f .pMid = vcm2 hc from rfl]; simp [vcm2, show c - 3 + 1 = c - 2 by omega]⟩
      simp only [h, true_or, or_true]
    · have h : Sym2.map e4f s(vcm1 hc, .pMid) = s(vcm1 hc, vcm2 hc) := by simp [Sym2.map_mk, e4_m1, show e4f .pMid = vcm2 hc from rfl]
      simp only [h, true_or, or_true]
  · simp only [S_F5, S_F4, Equiv.coe_fn_mk, Equiv.symm_mk, Set.mem_insert_iff, Set.mem_union, Set.mem_singleton_iff] at hp ⊢
    rcases hp with rfl | ((hcore | ⟨k, rfl⟩) | (rfl | rfl))
    · have h : Sym2.map e4i s(vcm1 hc, vcm2 hc) = s(vcm1 hc, .pMid) := by simp [Sym2.map_mk, e4i_m1, e4i_m2]
      simp only [h, true_or, or_true]
    · simp only [E_core, Set.mem_union, Set.mem_singleton_iff] at hcore
      rcases hcore with ((⟨i, hi, rfl⟩ | hsp) | hcl) | rfl
      · by_cases hl : i + 1 = c - 2
        · have hm : e4i (.cyc ⟨i + 1, by omega⟩) = .pMid := by simp [e4i, hl]
          have h : Sym2.map e4i s(.cyc ⟨i, by omega⟩, .cyc ⟨i + 1, by omega⟩) = s(vcm2 hc, .pMid) := by
            rw [Sym2.map_mk, e4i_mid i (by omega), hm]; simp [vcm2, show i + 1 = c - 2 by omega]
          simp only [h, true_or, or_true]
        · have h : Sym2.map e4i s(.cyc ⟨i, by omega⟩, .cyc ⟨i + 1, by omega⟩) ∈ E_core c hc := mem_core_l ⟨i + 1, ⟨by omega, by omega⟩, by
            simp [Sym2.map_mk, e4i_mid i (by omega), e4i_mid (i + 1) (by omega)]⟩
          simp only [h, true_or, or_true]
      · simp only [mem_core_s (mc4i.1 _ hsp), true_or, or_true]
      · simp only [mem_core_c (mc4i.2 _ hcl), true_or, or_true]
      · have h : Sym2.map e4i s((V.pMid : V c), .pLeaf) = s(v0 hc, a0 hc) := by
          simp [Sym2.map_mk, show e4i .pMid = v0 hc from rfl, show e4i .pLeaf = a0 hc from rfl]
        simp only [h, true_or, or_true]
    · by_cases hl : k.val = c - 3
      · have hk1 : k.val + 1 = c - 2 := by omega
        have h : Sym2.map e4i s(.cyc ⟨k.val + 1, by omega⟩, .leaf k) ∈ E_core c hc := by
          simp [Sym2.map_mk, show e4i (.cyc ⟨k.val + 1, by omega⟩) = .pMid from by simp [e4i, hk1],
            show e4i (.leaf k) = .pLeaf from by simp [e4i, hl]]; exact mem_core_p
        simp only [h, true_or, or_true]
      · have hk' : Sym2.map e4i s(.cyc ⟨k.val + 1, by omega⟩, .leaf k) ∈ E_lg_noFirst c hc := ⟨k.val + 1, ⟨by omega, by omega⟩, by
          simp [Sym2.map_mk, e4i_mid (k.val + 1) (by omega), e4i_lf k.val (by omega), show k.val + 1 + 1 = k.val + 2 by omega]⟩
        simp only [hk', true_or, or_true]
    · have h : Sym2.map e4i s(vcm1 hc, w0 hc) = s(vcm1 hc, w0 hc) := by simp [Sym2.map_mk, e4i_m1, show e4i (w0 hc) = w0 hc from rfl]
      simp only [h, true_or, or_true]
    · have h : Sym2.map e4i s(v1 hc, v0 hc) ∈ E_core c hc := mem_core_l ⟨1, ⟨by omega, by omega⟩, by
        have hv0 : e4i (v0 hc) = v1 hc := by dsimp [v0, v1]; exact e4i_mid 0 (by omega)
        rw [Sym2.map_mk, hv0, v1, e4i_mid 1 (by omega)]; exact Sym2.eq_swap⟩
      simp only [h, true_or, or_true]

def iso5_G {c : ℕ} (hc : 4 ≤ c) :
    SimpleGraph.fromEdgeSet (insert s(v1 hc, a0 hc) (insert s(v0 hc, a0 hc) (S_F5 c hc))) ≃g
      SimpleGraph.fromEdgeSet (insert s(vcm1 hc, v0 hc) (insert s(w0 hc, v0 hc) (S_F6 c hc))) := by
  let e5f : V c → V c := fun x => match x with
    | .cyc i => if i.val = 0 then .pLeaf else if i.val = c - 1 then v0 hc else .cyc i
    | .leaf k => if k.val = 0 then .pMid else .leaf ⟨k.val - 1, by omega⟩ | .pMid => vcm1 hc | .pLeaf => acm3 hc | _ => x
  let e5i : V c → V c := fun x => match x with
    | .cyc i => if i.val = 0 then vcm1 hc else if i.val = c - 1 then .pMid else .cyc i
    | .leaf k => if k.val = c - 3 then .pLeaf else .leaf ⟨min (k.val + 1) (c - 3), by omega⟩ | .pMid => a0 hc | .pLeaf => v0 hc | _ => x
  have e5lr : ∀ x, e5i (e5f x) = x := fun x => by
    cases x with
    | cyc i =>
      dsimp [e5f, e5i]; by_cases h0 : i.val = 0
      · rw [if_pos h0]; simp [v0, Fin.ext_iff] <;> omega
      · by_cases hm : i.val = c - 1
        · rw [if_neg h0, if_pos hm]; simp [v0, vcm1, Fin.ext_iff] <;> omega
        · rw [if_neg h0, if_neg hm]; dsimp [e5i]; rw [if_neg h0, if_neg hm]
    | leaf k =>
      dsimp [e5f, e5i]; by_cases h0 : k.val = 0
      · rw [if_pos h0]; simp [a0, Fin.ext_iff] <;> omega
      · rw [if_neg h0]; dsimp [e5i]; rw [if_neg (by (try dsimp); omega)]; exact congrArg V.leaf (Fin.ext (by dsimp; omega))
    | pMid => simp [e5f, e5i, vcm1, show c - 1 ≠ 0 by omega] | pLeaf => simp [e5f, e5i, acm3] | _ => rfl
  have e5rl : ∀ x, e5f (e5i x) = x := fun x => by
    cases x with
    | cyc i =>
      dsimp [e5f, e5i]; by_cases h0 : i.val = 0
      · rw [if_pos h0]; simp [vcm1, v0, show c - 1 ≠ 0 by omega, Fin.ext_iff] <;> omega
      · by_cases hm : i.val = c - 1
        · rw [if_neg h0, if_pos hm]; simp [vcm1, Fin.ext_iff] <;> omega
        · rw [if_neg h0, if_neg hm]; dsimp [e5f]; rw [if_neg h0, if_neg hm]
    | leaf k =>
      dsimp [e5f, e5i]; by_cases hl : k.val = c - 3
      · rw [if_pos hl]; simp [acm3, Fin.ext_iff] <;> omega
      · rw [if_neg hl]; dsimp [e5f]; rw [if_neg (by (try dsimp); omega)]; exact congrArg V.leaf (Fin.ext (by dsimp; omega))
    | pMid => simp [e5f, e5i, a0] | pLeaf => simp [e5f, e5i, v0] | _ => rfl
  have e5_mid : ∀ (i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ c - 2), e5f (.cyc ⟨i, by omega⟩) = .cyc ⟨i, by omega⟩ := fun i h1 h2 => by
    dsimp only [e5f]; rw [if_neg (by (try dsimp); omega), if_neg (by (try dsimp); omega)]
  have e5i_mid : ∀ (i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ c - 2), e5i (.cyc ⟨i, by omega⟩) = .cyc ⟨i, by omega⟩ := fun i h1 h2 => by
    dsimp only [e5i]; rw [if_neg (by (try dsimp); omega), if_neg (by (try dsimp); omega)]
  have mc5 := map_comb_eq hc e5f (fun _ => rfl) (fun _ => rfl)
  have mc5i := map_comb_eq hc e5i (fun _ => rfl) (fun _ => rfl)
  refine isoOfSym2 _ _ ⟨e5f, e5i, e5lr, e5rl⟩ (fun p hp => ?_) (fun p hp => ?_)
  · simp only [S_F5, S_F6, Equiv.coe_fn_mk, Set.mem_insert_iff, Set.mem_union, Set.mem_singleton_iff] at hp ⊢
    rcases hp with rfl | rfl | ((hcore | ⟨k, hk, rfl⟩) | (rfl | rfl | rfl))
    · have h : Sym2.map e5f s(v1 hc, a0 hc) = s(v1 hc, .pMid) := by
        simp [Sym2.map_mk, e5_mid 1 le_rfl (by omega), v1, show e5f (a0 hc) = .pMid from by simp [e5f, a0]]
      simp only [h, true_or, or_true]
    · have h : Sym2.map e5f s(v0 hc, a0 hc) ∈ E_core c hc := by
        simp [Sym2.map_mk, show e5f (v0 hc) = .pLeaf from by simp [e5f, v0],
          show e5f (a0 hc) = .pMid from by simp [e5f, a0]]; rw [Sym2.eq_swap]; exact mem_core_p
      simp only [h, true_or, or_true]
    · simp only [E_core, Set.mem_union, Set.mem_singleton_iff] at hcore
      rcases hcore with ((⟨i, hi, rfl⟩ | hsp) | hcl) | rfl
      · have h : Sym2.map e5f s(.cyc ⟨i, by omega⟩, .cyc ⟨i + 1, by omega⟩) ∈ E_core c hc := mem_core_l ⟨i, hi, by
          simp [Sym2.map_mk, e5_mid i hi.1 (by omega), e5_mid (i + 1) (by omega) hi.2]⟩
        simp only [h, true_or, or_true]
      · simp only [mem_core_s (mc5.1 _ hsp), true_or, or_true]
      · simp only [mem_core_c (mc5.2 _ hcl), true_or, or_true]
      · have hk' : Sym2.map e5f s((V.pMid : V c), .pLeaf) ∈ E_leavesH c hc := ⟨⟨c - 3, by omega⟩, by
          simp [Sym2.map_mk, show e5f .pMid = vcm1 hc from rfl, show e5f .pLeaf = acm3 hc from rfl,
            vcm1, acm3, show c - 3 + 2 = c - 1 by omega]⟩
        simp only [hk', true_or, or_true]
    · have hk' : Sym2.map e5f s(.cyc ⟨k + 1, by omega⟩, .leaf ⟨k, by omega⟩) ∈ E_leavesH c hc := ⟨⟨k - 1, by omega⟩, by
        simp [Sym2.map_mk, e5_mid (k + 1) (by omega) hk.2,
          show e5f (.leaf ⟨k, hk.2⟩) = .leaf ⟨k - 1, by omega⟩ from by dsimp only [e5f]; rw [if_neg (by (try dsimp); omega)],
          show k - 1 + 2 = k + 1 by omega]⟩
      simp only [hk', true_or, or_true]
    · have h : Sym2.map e5f s(vcm1 hc, w0 hc) = s(w0 hc, v0 hc) := by
        simp [Sym2.map_mk, show e5f (vcm1 hc) = v0 hc from by simp [e5f, vcm1, show c - 1 ≠ 0 by omega],
          show e5f (w0 hc) = w0 hc from rfl, Sym2.eq_swap]
      simp only [h, true_or, or_true]
    · have h : Sym2.map e5f s(vcm2 hc, .pMid) = s(vcm2 hc, vcm1 hc) := by
        simp [Sym2.map_mk, e5_mid (c - 2) (by omega) le_rfl, show e5f .pMid = vcm1 hc from rfl, vcm2]
      simp only [h, true_or, or_true]
    · have h : Sym2.map e5f s(vcm1 hc, .pMid) = s(vcm1 hc, v0 hc) := by
        simp [Sym2.map_mk, show e5f (vcm1 hc) = v0 hc from by simp [e5f, vcm1, show c - 1 ≠ 0 by omega],
          show e5f .pMid = vcm1 hc from rfl, Sym2.eq_swap]
      simp only [h, true_or, or_true]
  · simp only [S_F5, S_F6, Equiv.coe_fn_mk, Equiv.symm_mk, Set.mem_insert_iff, Set.mem_union, Set.mem_singleton_iff] at hp ⊢
    rcases hp with rfl | rfl | ((hcore | ⟨k, rfl⟩) | (rfl | rfl))
    · have h : Sym2.map e5i s(vcm1 hc, v0 hc) = s(vcm1 hc, .pMid) := by
        simp [Sym2.map_mk, show e5i (vcm1 hc) = .pMid from by simp [e5i, vcm1, show c - 1 ≠ 0 by omega],
          show e5i (v0 hc) = vcm1 hc from by simp [e5i, v0], Sym2.eq_swap]
      simp only [h, true_or, or_true]
    · have h : Sym2.map e5i s(w0 hc, v0 hc) = s(vcm1 hc, w0 hc) := by
        simp [Sym2.map_mk, show e5i (w0 hc) = w0 hc from rfl, show e5i (v0 hc) = vcm1 hc from by simp [e5i, v0], Sym2.eq_swap]
      simp only [h, true_or, or_true]
    · simp only [E_core, Set.mem_union, Set.mem_singleton_iff] at hcore
      rcases hcore with ((⟨i, hi, rfl⟩ | hsp) | hcl) | rfl
      · have h : Sym2.map e5i s(.cyc ⟨i, by omega⟩, .cyc ⟨i + 1, by omega⟩) ∈ E_core c hc := mem_core_l ⟨i, hi, by
          simp [Sym2.map_mk, e5i_mid i hi.1 (by omega), e5i_mid (i + 1) (by omega) hi.2]⟩
        simp only [h, true_or, or_true]
      · simp only [mem_core_s (mc5i.1 _ hsp), true_or, or_true]
      · simp only [mem_core_c (mc5i.2 _ hcl), true_or, or_true]
      · have h : Sym2.map e5i s((V.pMid : V c), .pLeaf) = s(v0 hc, a0 hc) := by
          simp [Sym2.map_mk, show e5i .pMid = a0 hc from rfl, show e5i .pLeaf = v0 hc from rfl, Sym2.eq_swap]
        simp only [h, true_or, or_true]
    · by_cases hl : k.val = c - 3
      · have h : Sym2.map e5i s(.cyc ⟨k.val + 2, by omega⟩, .leaf k) ∈ E_core c hc := by
          simp [Sym2.map_mk, show e5i (.cyc ⟨k.val + 2, by omega⟩) = .pMid from by simp [e5i, show k.val + 2 = c - 1 by omega, show c - 1 ≠ 0 by omega],
            show e5i (.leaf k) = .pLeaf from by simp [e5i, hl]]; exact mem_core_p
        simp only [h, true_or, or_true]
      · have hk' : Sym2.map e5i s(.cyc ⟨k.val + 2, by omega⟩, .leaf k) ∈ E_lg_noFirst c hc := ⟨k.val + 1, ⟨by omega, by omega⟩, by
          simp [Sym2.map_mk, e5i_mid (k.val + 2) (by omega) (by omega),
            show e5i (.leaf k) = .leaf ⟨k.val + 1, by omega⟩ from by dsimp only [e5i]; rw [if_neg hl]; exact congrArg V.leaf (Fin.ext (by dsimp; omega)),
            show k.val + 1 + 1 = k.val + 2 by omega]⟩
        simp only [hk', true_or, or_true]
    · have h : Sym2.map e5i s(vcm2 hc, vcm1 hc) = s(vcm2 hc, .pMid) := by
        simp [Sym2.map_mk, e5i_mid (c - 2) (by omega) le_rfl,
          show e5i (vcm1 hc) = .pMid from by simp [e5i, vcm1, show c - 1 ≠ 0 by omega], vcm2]
      simp only [h, true_or, or_true]
    · have h : Sym2.map e5i s(v1 hc, .pMid) = s(v1 hc, a0 hc) := by
        simp [Sym2.map_mk, e5i_mid 1 le_rfl (by omega), v1, show e5i .pMid = a0 hc from rfl]
      simp only [h, true_or, or_true]

def iso7_G {c : ℕ} (hc : 4 ≤ c) :
    SimpleGraph.fromEdgeSet (insert s(w0 hc, v0 hc) (S_F6 c hc)) ≃g
      SimpleGraph.fromEdgeSet (insert s(vcm1 hc, .pMid) (S_F4 c hc)) := by
  let e7f : V c → V c := fun x => match x with
    | .cyc i => if i.val = 0 then v0 hc else if i.val = 1 then vcm1 hc else .comb ⟨i.val - 2, by omega⟩
    | .leaf k => .combLeaf k | .comb j => .cyc ⟨j.val + 1, by omega⟩ | .combLeaf j => .leaf j | _ => x
  let e7i : V c → V c := fun x => match x with
    | .cyc i => if i.val = 0 then v0 hc else if i.val = c - 1 then v1 hc else .comb ⟨min (i.val - 1) (c - 3), by omega⟩
    | .leaf k => .combLeaf k | .comb j => .cyc ⟨j.val + 2, by omega⟩ | .combLeaf j => .leaf j | _ => x
  have e7lr : ∀ x, e7i (e7f x) = x := fun x => by
    cases x with
    | cyc i =>
      dsimp [e7f, e7i]; by_cases h0 : i.val = 0
      · rw [if_pos h0]; simp [v0, Fin.ext_iff] <;> omega
      · by_cases h1 : i.val = 1
        · rw [if_neg h0, if_pos h1]; simp [vcm1, v1, show c - 1 ≠ 0 by omega, Fin.ext_iff] <;> omega
        · rw [if_neg h0, if_neg h1]; dsimp [e7i]; exact congrArg V.cyc (Fin.ext (by dsimp; omega))
    | comb j => dsimp [e7f, e7i]; simp [show j.val + 1 ≠ 0 by omega, show j.val + 1 ≠ c - 1 by omega, Fin.ext_iff]; omega
    | _ => rfl
  have e7rl : ∀ x, e7f (e7i x) = x := fun x => by
    cases x with
    | cyc i =>
      dsimp [e7f, e7i]; by_cases h0 : i.val = 0
      · rw [if_pos h0]; simp [v0, Fin.ext_iff] <;> omega
      · by_cases hm : i.val = c - 1
        · rw [if_neg h0, if_pos hm]; simp [v1, vcm1, show (1 : ℕ) ≠ 0 by omega, Fin.ext_iff] <;> omega
        · rw [if_neg h0, if_neg hm]; dsimp [e7f]; exact congrArg V.cyc (Fin.ext (by dsimp; omega))
    | comb j => dsimp [e7f, e7i]; simp [show j.val + 2 ≠ 0 by omega, show j.val + 2 ≠ 1 by omega, Fin.ext_iff]
    | _ => rfl
  have e7_mid : ∀ (i : ℕ) (h1 : 2 ≤ i) (h2 : i ≤ c - 1), e7f (.cyc ⟨i, by omega⟩) = .comb ⟨i - 2, by omega⟩ := fun i h1 h2 => by
    dsimp only [e7f]; rw [if_neg (by (try dsimp); omega), if_neg (by (try dsimp); omega)]
  have e7i_mid : ∀ (i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ c - 2), e7i (.cyc ⟨i, by omega⟩) = .comb ⟨i - 1, by omega⟩ := fun i h1 h2 => by
    dsimp only [e7i]; rw [if_neg (by (try dsimp); omega), if_neg (by (try dsimp); omega)]; exact congrArg V.comb (Fin.ext (by dsimp; omega))
  refine isoOfSym2 _ _ ⟨e7f, e7i, e7lr, e7rl⟩ (fun p hp => ?_) (fun p hp => ?_)
  · simp only [S_F6, S_F4, Equiv.coe_fn_mk, Set.mem_insert_iff, Set.mem_union, Set.mem_singleton_iff] at hp ⊢
    rcases hp with rfl | ((hcore | ⟨k, rfl⟩) | (rfl | rfl))
    · have h : Sym2.map e7f s(w0 hc, v0 hc) = s(v1 hc, v0 hc) := by
        simp [Sym2.map_mk, show e7f (w0 hc) = v1 hc from rfl, show e7f (v0 hc) = v0 hc from by simp [e7f, v0]]
      simp only [h, true_or, or_true]
    · simp only [E_core, Set.mem_union, Set.mem_singleton_iff] at hcore
      rcases hcore with ((⟨i, hi, rfl⟩ | hsp) | hcl) | rfl
      · by_cases hi1 : i = 1
        · subst hi1
          have h : Sym2.map e7f s(.cyc ⟨1, by omega⟩, .cyc ⟨1 + 1, by omega⟩) = s(vcm1 hc, w0 hc) := by
            simp [Sym2.map_mk, show e7f (.cyc ⟨1, by omega⟩) = vcm1 hc from by simp [e7f], e7_mid 2 (by omega) (by omega), w0]
          simp only [h, true_or, or_true]
        · have h : Sym2.map e7f s(.cyc ⟨i, by omega⟩, .cyc ⟨i + 1, by omega⟩) ∈ E_core c hc := mem_core_s ⟨i - 2, by omega, by
            simp [Sym2.map_mk, e7_mid i (by omega) (by omega), e7_mid (i + 1) (by omega) (by omega), show i + 1 - 2 = i - 2 + 1 by omega]⟩
          simp only [h, true_or, or_true]
      · rcases hsp with ⟨j, hj, rfl⟩
        have h : Sym2.map e7f s(.comb ⟨j, by omega⟩, .comb ⟨j + 1, hj⟩) ∈ E_core c hc :=
          mem_core_l ⟨j + 1, ⟨by omega, by omega⟩, by simp [Sym2.map_mk, e7f]⟩
        simp only [h, true_or, or_true]
      · rcases hcl with ⟨j, rfl⟩
        have hk' : Sym2.map e7f s(.comb j, .combLeaf j) ∈ E_leavesG c hc := ⟨j, by simp [Sym2.map_mk, e7f]⟩
        simp only [hk', true_or, or_true]
      · have h : Sym2.map e7f s((V.pMid : V c), .pLeaf) ∈ E_core c hc := by
          simp [Sym2.map_mk, show e7f .pMid = .pMid from rfl, show e7f .pLeaf = .pLeaf from rfl]; exact mem_core_p
        simp only [h, true_or, or_true]
    · have h : Sym2.map e7f s(.cyc ⟨k.val + 2, by omega⟩, .leaf k) ∈ E_core c hc := mem_core_c ⟨k, by
        simp [Sym2.map_mk, e7_mid (k.val + 2) (by omega) (by omega), show e7f (.leaf k) = .combLeaf k from rfl]⟩
      simp only [h, true_or, or_true]
    · have h : Sym2.map e7f s(vcm2 hc, vcm1 hc) ∈ E_core c hc := mem_core_s ⟨c - 4, by omega, by
        simp [Sym2.map_mk, e7_mid (c - 2) (by omega) (by omega), e7_mid (c - 1) (by omega) le_rfl,
          vcm2, vcm1, show c - 2 - 2 = c - 4 by omega, show c - 1 - 2 = c - 4 + 1 by omega]⟩
      simp only [h, true_or, or_true]
    · have h : Sym2.map e7f s(v1 hc, .pMid) = s(vcm1 hc, .pMid) := by
        simp [Sym2.map_mk, show e7f (v1 hc) = vcm1 hc from by simp [e7f, v1], show e7f .pMid = .pMid from rfl]
      simp only [h, true_or, or_true]
  · simp only [S_F6, S_F4, Equiv.coe_fn_mk, Equiv.symm_mk, Set.mem_insert_iff, Set.mem_union, Set.mem_singleton_iff] at hp ⊢
    rcases hp with rfl | ((hcore | ⟨k, rfl⟩) | (rfl | rfl))
    · have h : Sym2.map e7i s(vcm1 hc, .pMid) = s(v1 hc, .pMid) := by
        simp [Sym2.map_mk, show e7i (vcm1 hc) = v1 hc from by simp [e7i, vcm1, show c - 1 ≠ 0 by omega], show e7i .pMid = .pMid from rfl]
      simp only [h, true_or, or_true]
    · simp only [E_core, Set.mem_union, Set.mem_singleton_iff] at hcore
      rcases hcore with ((⟨i, hi, rfl⟩ | hsp) | hcl) | rfl
      · have h : Sym2.map e7i s(.cyc ⟨i, by omega⟩, .cyc ⟨i + 1, by omega⟩) ∈ E_core c hc := mem_core_s ⟨i - 1, by omega, by
          simp [Sym2.map_mk, e7i_mid i hi.1 (by omega), e7i_mid (i + 1) (by omega) hi.2, show i + 1 - 1 = i - 1 + 1 by omega]⟩
        simp only [h, true_or, or_true]
      · rcases hsp with ⟨j, hj, rfl⟩
        by_cases hl : j + 1 = c - 3
        · have h : Sym2.map e7i s(.comb ⟨j, by omega⟩, .comb ⟨j + 1, hj⟩) = s(vcm2 hc, vcm1 hc) := by
            simp [Sym2.map_mk, e7i, vcm2, vcm1, show j + 2 = c - 2 by omega, show j + 1 + 2 = c - 1 by omega]
          simp only [h, true_or, or_true]
        · have h : Sym2.map e7i s(.comb ⟨j, by omega⟩, .comb ⟨j + 1, hj⟩) ∈ E_core c hc := mem_core_l ⟨j + 2, ⟨by omega, by omega⟩, by
            simp [Sym2.map_mk, e7i, show j + 1 + 2 = j + 2 + 1 by omega]⟩
          simp only [h, true_or, or_true]
      · rcases hcl with ⟨j, rfl⟩
        have hk' : Sym2.map e7i s(.comb j, .combLeaf j) ∈ E_leavesH c hc := ⟨j, by simp [Sym2.map_mk, e7i]⟩
        simp only [hk', true_or, or_true]
      · have h : Sym2.map e7i s((V.pMid : V c), .pLeaf) ∈ E_core c hc := by
          simp [Sym2.map_mk, show e7i .pMid = .pMid from rfl, show e7i .pLeaf = .pLeaf from rfl]; exact mem_core_p
        simp only [h, true_or, or_true]
    · have h : Sym2.map e7i s(.cyc ⟨k.val + 1, by omega⟩, .leaf k) ∈ E_core c hc := mem_core_c ⟨k, by
        simp [Sym2.map_mk, e7i_mid (k.val + 1) (by omega) (by omega), show e7i (.leaf k) = .combLeaf k from rfl]⟩
      simp only [h, true_or, or_true]
    · have h : Sym2.map e7i s(vcm1 hc, w0 hc) ∈ E_core c hc := mem_core_l ⟨1, ⟨by omega, by omega⟩, by
        simp [Sym2.map_mk, show e7i (vcm1 hc) = v1 hc from by simp [e7i, vcm1, show c - 1 ≠ 0 by omega],
          show e7i (w0 hc) = .cyc ⟨2, by omega⟩ from rfl, v1]⟩
      simp only [h, true_or, or_true]
    · have h : Sym2.map e7i s(v1 hc, v0 hc) = s(w0 hc, v0 hc) := by
        simp [Sym2.map_mk, show e7i (v1 hc) = w0 hc from by dsimp only [e7i, v1, w0]; rw [if_neg (by (try dsimp); omega), if_neg (by (try dsimp); omega)]; exact congrArg V.comb (Fin.ext (by dsimp; omega)),
          show e7i (v0 hc) = v0 hc from by simp [e7i, v0]]
      simp only [h, true_or, or_true]

lemma Gc_chrom_eq_Hc {c : ℕ} (hc : 4 ≤ c) (q : ℕ) : chrom q (Gc c hc) = chrom q (Hc c hc) := by
  have hv10 : v1 hc ≠ v0 hc := by simp [v1, v0, Fin.ext_iff]
  have hv0m1 : v0 hc ≠ vcm1 hc := fun h => by have := congrArg Fin.val (V.cyc.inj h); dsimp [v0, vcm1] at this; omega
  have hv1m1 : v1 hc ≠ vcm1 hc := fun h => by have := congrArg Fin.val (V.cyc.inj h); dsimp [v1, vcm1] at this; omega
  have ha3m2 : acm3 hc ≠ vcm2 hc := by simp [acm3, vcm2]
  have hvm2m1 : vcm2 hc ≠ vcm1 hc := fun h => by have := congrArg Fin.val (V.cyc.inj h); dsimp [vcm2, vcm1] at this; omega
  have ha3m1 : acm3 hc ≠ vcm1 hc := by simp [acm3, vcm1]
  have hvm2p : vcm2 hc ≠ .pMid := by simp [vcm2]
  have hvm1p : vcm1 hc ≠ .pMid := by simp [vcm1]
  have hv1a0 : v1 hc ≠ a0 hc := by simp [v1, a0]
  have hv0a0 : v0 hc ≠ a0 hc := by simp [v0, a0]
  have hw0m1 : w0 hc ≠ vcm1 hc := by simp [w0, vcm1]
  have hw00 : w0 hc ≠ v0 hc := by simp [w0, v0]
  have eq1 := chrom_slide_edgeSet q (S_F1 c hc) hv10 hv0m1 hv1m1
  have eq2 := chrom_slide_edgeSet q (S_F2 c hc) hv0m1.symm hv10.symm hv1m1.symm
  have eq3 := chrom_slide_edgeSet q (S_F3 c hc) ha3m2 hvm2m1 ha3m1
  have eq4 := chrom_slide_edgeSet q (S_F4 c hc) hvm2m1.symm hvm2p hvm1p
  have eq5 := chrom_slide_edgeSet q (S_F5 c hc) hv10.symm hv1a0 hv0a0
  have eq6 := chrom_slide_edgeSet q (S_F6 c hc) hw0m1 hv0m1.symm hw00
  have e_comb : E_comb c hc = {s(vcm1 hc, w0 hc)} ∪ E_combSpine c hc ∪ E_combLeaves c := rfl
  have sGc : S_Gc c hc = E_cyc c hc ∪ E_comb c hc ∪ E_leavesG c hc ∪ {s(vcm2 hc, .pMid), s(.pMid, .pLeaf)} := rfl
  have sHc : S_Hc c hc = E_cyc c hc ∪ E_comb c hc ∪ E_leavesH c hc ∪ {s(v1 hc, .pMid), s(.pMid, .pLeaf)} := rfl
  have sF1 : insert s(v0 hc, vcm1 hc) (insert s(v1 hc, v0 hc) (S_F1 c hc)) = S_Gc c hc := by
    ext e; simp only [sGc, S_F1, E_cyc_eq hc, e_comb, E_core, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have sF2 : insert s(v0 hc, v1 hc) (insert s(vcm1 hc, v0 hc) (S_F2 c hc)) = S_Hc c hc := by
    ext e; simp only [sHc, S_F2, E_cyc_eq hc, e_comb, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (rfl | rfl | ((hcore | h) | (rfl | rfl | rfl)))
      · exact Or.inl (Or.inl (Or.inl (Or.inl Sym2.eq_swap)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inl Sym2.eq_swap))))
      · simp only [E_core, Set.mem_union, Set.mem_singleton_iff] at hcore
        rcases hcore with ((h | h) | h) | rfl
        · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr h)))))
        · exact Or.inl (Or.inl (Or.inr (Or.inl (Or.inr h))))
        · exact Or.inl (Or.inl (Or.inr (Or.inr h)))
        · exact Or.inr (Or.inr rfl)
      · exact Or.inl (Or.inr h)
      · exact Or.inl (Or.inl (Or.inr (Or.inl (Or.inl rfl))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inl rfl)
    · rintro ((((rfl | rfl | rfl | h) | ((rfl | h) | h)) | h) | (rfl | rfl))
      · exact Or.inl Sym2.eq_swap
      · exact Or.inr (Or.inl Sym2.eq_swap)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inl (Or.inl (mem_core_l h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl (Or.inl (mem_core_s h))))
      · exact Or.inr (Or.inr (Or.inl (Or.inl (mem_core_c h))))
      · exact Or.inr (Or.inr (Or.inl (Or.inr h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      · exact Or.inr (Or.inr (Or.inl (Or.inl mem_core_p)))
  have sF3 : insert s(vcm2 hc, vcm1 hc) (insert s(acm3 hc, vcm2 hc) (S_F3 c hc)) = insert s(v1 hc, vcm1 hc) (S_F1 c hc) := by
    ext e; simp only [S_F1, S_F3, E_leavesG_eq_noLast hc, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (rfl | rfl | ((h | h) | (rfl | rfl | rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inl (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inl (Or.inl h))
      · exact Or.inr (Or.inl (Or.inr (Or.inr h)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
      · exact Or.inl rfl
    · rintro (rfl | ((h | (rfl | h)) | (rfl | rfl | rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      · exact Or.inr (Or.inr (Or.inl (Or.inl h)))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl (Or.inr h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have sF4 : insert s(vcm2 hc, .pMid) (insert s(vcm1 hc, vcm2 hc) (S_F4 c hc)) = insert s(v1 hc, v0 hc) (S_F1 c hc) := by
    rw [show s(vcm1 hc, vcm2 hc) = s(vcm2 hc, vcm1 hc) from Sym2.eq_swap]
    ext e; simp only [S_F1, S_F4, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (rfl | rfl | ((h | h) | (rfl | rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inl (Or.inl h))
      · exact Or.inr (Or.inl (Or.inr h))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inl rfl
    · rintro (rfl | ((h | h) | (rfl | rfl | rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
      · exact Or.inr (Or.inr (Or.inl (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inl (Or.inr h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
  have sF5 : insert s(v1 hc, a0 hc) (insert s(v0 hc, v1 hc) (S_F5 c hc)) = insert s(vcm2 hc, .pMid) (insert s(vcm1 hc, .pMid) (S_F4 c hc)) := by
    rw [show s(v0 hc, v1 hc) = s(v1 hc, v0 hc) from Sym2.eq_swap]
    ext e; simp only [S_F4, S_F5, E_leavesG_eq_noFirst hc, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (rfl | rfl | ((h | h) | (rfl | rfl | rfl)))
      · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
      · exact Or.inr (Or.inr (Or.inl (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · rintro (rfl | rfl | ((h | (rfl | h)) | (rfl | rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      · exact Or.inr (Or.inr (Or.inl (Or.inl h)))
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl (Or.inr h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inl rfl)
  have sF6 : insert s(vcm1 hc, v0 hc) (insert s(w0 hc, vcm1 hc) (S_F6 c hc)) = insert s(vcm1 hc, v0 hc) (S_F2 c hc) := by
    rw [show s(w0 hc, vcm1 hc) = s(vcm1 hc, w0 hc) from Sym2.eq_swap]
    ext e; simp only [S_F2, S_F6, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (rfl | rfl | ((h | h) | (rfl | rfl)))
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl (Or.inl h))
      · exact Or.inr (Or.inl (Or.inr h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    · rintro (rfl | ((h | h) | (rfl | rfl | rfl)))
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inl (Or.inr h)))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  rw [sF1] at eq1; rw [sF2] at eq2; rw [sF3] at eq3; rw [sF4] at eq4; rw [sF5] at eq5; rw [sF6] at eq6
  rw [chrom_congr (iso1_G hc) q] at eq1
  rw [chrom_congr (iso2_G hc) q] at eq3
  rw [chrom_congr (iso3_G hc) q, chrom_congr (iso4_G hc) q, chrom_congr (iso5_G hc) q] at eq5
  rw [chrom_congr (iso6_G hc) q, chrom_congr (iso7_G hc) q] at eq6
  set g := chrom q (Gc c hc)
  set h := chrom q (Hc c hc)
  set ac := chrom q (SimpleGraph.fromEdgeSet (insert s(v0 hc, v1 hc) (insert s(vcm1 hc, v1 hc) (S_F2 c hc))))
  set d1g := chrom q (SimpleGraph.fromEdgeSet (insert s(v1 hc, v0 hc) (S_F1 c hc)))
  set d2g := chrom q (SimpleGraph.fromEdgeSet (insert s(v1 hc, vcm1 hc) (S_F1 c hc)))
  set d1h := chrom q (SimpleGraph.fromEdgeSet (insert s(vcm1 hc, v0 hc) (S_F2 c hc)))
  set d2h := chrom q (SimpleGraph.fromEdgeSet (insert s(vcm1 hc, v1 hc) (S_F2 c hc)))
  set tg := chrom q (SimpleGraph.fromEdgeSet (insert s(acm3 hc, vcm2 hc) (S_F3 c hc)))
  set th := chrom q (SimpleGraph.fromEdgeSet (insert s(acm3 hc, vcm1 hc) (S_F3 c hc)))
  set p1 := chrom q (SimpleGraph.fromEdgeSet (insert s(vcm2 hc, .pMid) (insert s(vcm1 hc, .pMid) (S_F4 c hc))))
  set p2 := chrom q (SimpleGraph.fromEdgeSet (insert s(vcm1 hc, vcm2 hc) (S_F4 c hc)))
  set p3 := chrom q (SimpleGraph.fromEdgeSet (insert s(vcm1 hc, .pMid) (S_F4 c hc)))
  set mp := chrom q (SimpleGraph.fromEdgeSet (insert s(vcm1 hc, v0 hc) (insert s(w0 hc, v0 hc) (S_F6 c hc))))
  change g + d2g = ac + d1g at eq1
  change h + d2h = ac + d1h at eq2
  set K := d2g + ac + d1h + d2h + tg + d1g + p3 + p1 + p2 + mp + th
  have hsum : g + K = h + K := by
    calc g + K = (g + d2g) + (ac + d1h) + (d2h + tg) + (d1g + p3) + (p1 + p2) + (mp + th) := by ring
      _ = (ac + d1g) + (h + d2h) + (d2g + th) + (p1 + p2) + (mp + tg) + (d1h + p3) := by
          rw [eq1, ← eq2, ← eq3, eq4, eq5, ← eq6]
      _ = h + K := by ring
  exact mvpoly_add_right_cancel hsum

end BinghamUnicyclic

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_09563.main := by
  intro c hc
  by_cases h3 : c = 3
  · subst h3; exact BinghamUnicyclic.case_girth_three
  · exact BinghamUnicyclic.transport_to_fin (BinghamUnicyclic.Gc c (by omega)) (BinghamUnicyclic.Hc c (by omega))
      (BinghamUnicyclic.UG_unicyclic (by omega) _ _ (fun k => by simp [BinghamUnicyclic.rankV]) (by simp [BinghamUnicyclic.rankV, BinghamUnicyclic.vcm2]))
      (BinghamUnicyclic.UG_unicyclic (by omega) _ _ (fun k => by simp [BinghamUnicyclic.rankV]) (by simp [BinghamUnicyclic.rankV, BinghamUnicyclic.v1]))
      (BinghamUnicyclic.Gc_not_iso_Hc (by omega)) (BinghamUnicyclic.Gc_chrom_eq_Hc (by omega))
