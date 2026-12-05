import OMAStatements.S_arxiv_2602_07331

/-!
Gorsky and Kuske, Conjectures 1.4 and 1.5, arXiv:2602.07331.

H1 asks for a four-vertex separator with three terminals of small attachment
in one shore and at least two opposite-shore neighbors of the fourth. It
concerns all cycle-conformal braces of minimum degree at least five in which
a four-vertex cut exists. The proof rules out
each mixed four-vertex separator in every cycle-conformal brace of minimum
degree at least five. Its two-terminal linkage argument uses elementary
path detours. The proof also excludes four independent edges as an edge
cut in a cycle-conformal brace of minimum degree at least four. H2 is the wheel classification of Aboulker, Theorem 4.3 and
the observation following its proof in "Excluding 4-wheels", arXiv:1202.3549.
H3 retains degrees two and three and the regular cases of degree at least six
with a separator of size between five and d-1. H4 treats the irregular cases.
The four-connectivity argument uses the two-unit Hall surplus of Brualdi
and Perfect, derived here from the brace matching-extension property.
-/
open SimpleGraph OMA.S_arxiv_2602_07331

namespace OMA.R_arxiv_2602_07331_R1

def H1 : Prop :=
  ∀ n : ℕ, ∀ G : SimpleGraph (Fin n), IsBrace G → IsCycleConformal G →
    (∀ z, 5 ≤ (G.neighborSet z).ncard) →
    (∃ W : Finset (Fin n), W.card = 4 ∧ ¬(G.induce {v | v ∉ W}).Connected) →
    ∃ C D W : Finset (Fin n), (C.Nonempty ∧ D.Nonempty ∧ Disjoint C D ∧ Disjoint C W ∧ Disjoint D W ∧ (∀ z, z ∈ C ∨ z ∈ D ∨ z ∈ W) ∧ (∀ z ∈ C, ∀ t ∈ D, ¬ G.Adj z t)) ∧ W.card = 4 ∧ ∃ a ∈ W,
      (∀ t ∈ W, t ≠ a → {z | z ∈ C ∧ G.Adj t z}.ncard ≤ 2) ∧
        2 ≤ {z | z ∈ D ∧ G.Adj a z}.ncard

def H2 : Prop :=
  ∀ n d : ℕ, 4 ≤ d → d < n → ∀ G : SimpleGraph (Fin n),
    (∀ W : Finset (Fin n), W.card < d → (G.induce {v | v ∉ W}).Connected) →
    (∀ (v : Fin n) (p : G.Walk v v), p.IsCycle → ∀ z ∉ p.support,
      {u | G.Adj z u ∧ u ∈ p.support}.ncard < d) →
    IsCompleteBipartite G d d

def H3 : Prop :=
  ∀ n : ℕ, ∀ G : SimpleGraph (Fin n), IsBrace G → IsCycleConformal G →
    ∀ d : ℕ, 2 ≤ d → (∀ v, (G.neighborSet v).ncard = d) →
      (d = 2 ∨ d = 3 ∨ (6 ≤ d ∧ ∃ W : Finset (Fin n), 5 ≤ W.card ∧ W.card < d ∧
        ¬(G.induce {v | v ∉ W}).Connected)) → IsCompleteBipartite G d d

def H4 : Prop :=
  ∀ n : ℕ, ∀ G : SimpleGraph (Fin n), IsBrace G → IsCycleConformal G →
    (¬∃ d : ℕ, 2 ≤ d ∧ ∀ v, (G.neighborSet v).ncard = d) →
    ((∀ v, 4 ≤ (G.neighborSet v).ncard) → ∀ W : Finset (Fin n), W.card ≤ 3 →
      (G.induce {v | v ∉ W}).Connected) →
    ((∀ v, 5 ≤ (G.neighborSet v).ncard) →
      ∀ A B : Set (Fin n), G.IsBipartiteWith A B → ∀ W : Finset (Fin n), W.card = 4 →
      ¬(G.induce {v | v ∉ W}).Connected →
      (↑W : Set (Fin n)) ⊆ A ∨ (↑W : Set (Fin n)) ⊆ B) →
    ∃ a b : ℕ, IsCompleteBipartite G a b

section

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1800000 in
private theorem canonical_four_connected {n : ℕ} {G : SimpleGraph (Fin n)}
    (hG : IsBrace G) (minimum : ∀ v, 4 ≤ (G.neighborSet v).ncard) :
    ∀ W : Finset (Fin n), W.card ≤ 3 → (G.induce {v | v ∉ W}).Connected := by
  classical
  let neighbors {V : Type} [Fintype V] (G : SimpleGraph V)
      (X : Finset V) : Finset V := by
    classical
    exact Finset.univ.filter fun y => ∃ x ∈ X, G.Adj x y

  have mem_neighbors {V : Type} [Fintype V] {G : SimpleGraph V}
      {X : Finset V} {y : V} : y ∈ neighbors G X ↔ ∃ x ∈ X, G.Adj x y := by
    classical
    simp [neighbors]

  have disjoint_boundary {V : Type} {G : SimpleGraph V} (S : Set V) (v₀ : V)
      (hc : ∀ z : V, (G.induce {w | w ≠ z}).Connected)
      (hin : ∀ z : V, ∃ x ∈ S, x ≠ z) (hout : ∀ z : V, ∃ y ∉ S, y ≠ z) :
      ∃ u ∈ S, ∃ v ∉ S, ∃ a ∈ S, ∃ b ∉ S,
        u ≠ a ∧ v ≠ b ∧ G.Adj u v ∧ G.Adj a b := by
    have cross (z : V) : ∃ u ∈ S, ∃ v ∉ S, G.Adj u v ∧ u ≠ z ∧ v ≠ z := by
      obtain ⟨x,hx,hxz⟩ := hin z
      obtain ⟨y,hy,hyz⟩ := hout z
      obtain ⟨p⟩ := (hc z).preconnected (⟨x,hxz⟩ : {w : V // w ≠ z}) ⟨y,hyz⟩
      obtain ⟨d,_,hf,ht⟩ := p.exists_boundary_dart (Subtype.val ⁻¹' S) hx hy
      exact ⟨d.fst.val,hf,d.snd.val,ht,d.adj,d.fst.property,d.snd.property⟩
    obtain ⟨u,hu,v,hv,huv,_,_⟩ := cross v₀
    obtain ⟨a,ha,b,hb,hab,hau,_⟩ := cross u
    by_cases hvb : v = b
    · subst b
      obtain ⟨r,hr,s,hs,hrs,_,hsv⟩ := cross v
      by_cases hur : u = r
      · subst r
        exact ⟨a,ha,v,hv,u,hu,s,hs,hau,hsv.symm,hab,hrs⟩
      · exact ⟨u,hu,v,hv,r,hr,s,hs,hur,hsv.symm,huv,hrs⟩
    · exact ⟨u,hu,v,hv,a,ha,b,hb,hau.symm,hvb,huv,hab⟩

  have extend_two {n : ℕ} {G : SimpleGraph (Fin n)} (hG : IsBrace G)
      {u v a b : Fin n} (h : G.Adj u v) (k : G.Adj a b)
      (hua : u ≠ a) (hub : u ≠ b) (hva : v ≠ a) (hvb : v ≠ b) :
      ∃ P : G.Subgraph, P.IsPerfectMatching ∧ P.Adj u v ∧ P.Adj a b := by
    classical
    let M := G.subgraphOfAdj h
    let N := G.subgraphOfAdj k
    have hdis : Disjoint M.verts N.verts := by
      simp only [M,N,subgraphOfAdj_verts,Set.disjoint_left,Set.mem_insert_iff,
        Set.mem_singleton_iff]
      grind
    have hm := (Subgraph.IsMatching.subgraphOfAdj h).sup
        (Subgraph.IsMatching.subgraphOfAdj k)
        (hdis.mono M.support_subset_verts N.support_subset_verts)
    have hcard : (M ⊔ N).edgeSet.ncard ≤ 2 := by
      simpa [M,N,Subgraph.edgeSet_sup] using
        (Set.ncard_insert_le s(a,b) ({s(u,v)} : Set (Sym2 (Fin n))))
    obtain ⟨P,hP,hsub⟩ := hG.2.2.2.2 (M ⊔ N) hm hcard
    exact ⟨P,hP,hsub.2 (Or.inl (subgraphOfAdj_adj_self h)),
      hsub.2 (Or.inr (subgraphOfAdj_adj_self k))⟩

  have surplus_of_matching {V : Type} [Fintype V] {G : SimpleGraph V}
      {P : G.Subgraph} (hP : P.IsPerfectMatching) (X : Finset V)
      {a b r s : V} (ha : a ∉ X) (hb : b ∉ X) (hne : a ≠ b)
      (har : P.Adj a r) (hbs : P.Adj b s)
      (hr : r ∈ neighbors G X) (hs : s ∈ neighbors G X) :
      X.card + 2 ≤ (neighbors G X).card := by
    classical
    let f (v : V) := Classical.choose ((Subgraph.isPerfectMatching_iff.mp hP v).exists)
    have hf (v : V) : P.Adj v (f v) :=
      Classical.choose_spec ((Subgraph.isPerfectMatching_iff.mp hP v).exists)
    have finj : Function.Injective f := by
      intro u v huv
      exact hP.1.eq_of_adj_right (huv ▸ hf u) (hf v)
    have hmaps : Set.MapsTo f (↑(insert a (insert b X)) : Set V) (↑(neighbors G X)) := by
      intro z hz
      simp only [Finset.coe_insert, Set.mem_insert_iff] at hz
      rcases hz with rfl | rfl | hX
      · exact hP.1.eq_of_adj_left (hf _) har ▸ hr
      · exact hP.1.eq_of_adj_left (hf _) hbs ▸ hs
      · exact mem_neighbors.mpr ⟨z,hX,P.adj_sub (hf z)⟩
    have hc := Finset.card_le_card_of_injOn f hmaps finj.injOn
    simp [Finset.card_insert_of_notMem,hne,ha,hb] at hc
    omega

  have brace_hall_surplus {n : ℕ} {G : SimpleGraph (Fin n)} (hG : IsBrace G)
      {A B : Finset (Fin n)} (hAB : G.IsBipartiteWith A B)
      {X : Finset (Fin n)} (hX : X.Nonempty) (hXA : X ⊆ A)
      (hsize : X.card + 2 ≤ A.card) : X.card + 2 ≤ (neighbors G X).card := by
    classical
    obtain ⟨x,hx⟩ := hX
    have hn : 4 ≤ n := hG.1
    have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
    obtain ⟨y,hxy⟩ := hG.2.2.1.preconnected.exists_adj_of_nontrivial x
    let T := neighbors G X
    let U := (↑(X ∪ T) : Set (Fin n))
    have hTy {z} (hz : z ∈ T) : z ∈ B := by
      obtain ⟨q,hq,hqz⟩ := mem_neighbors.mp hz
      exact hAB.mem_of_mem_adj (hXA hq) hqz
    have hy : y ∈ T := mem_neighbors.mpr ⟨x,hx,hxy⟩
    have hU {z} : z ∈ U ↔ z ∈ X ∨ z ∈ T := Finset.mem_union
    have hin (z : Fin n) : ∃ v ∈ U, v ≠ z := by
      by_cases hxz : x = z
      · exact ⟨y,hU.mpr (.inr hy),hxz ▸ hxy.ne.symm⟩
      · exact ⟨x,hU.mpr (.inl hx),hxz⟩
    have hout (z : Fin n) : ∃ v ∉ U, v ≠ z := by
      have hc := Finset.card_sdiff_add_card_eq_card hXA
      obtain ⟨v,hv,hvz⟩ := Finset.exists_mem_ne (s:= A \ X) (by omega) z
      obtain ⟨hvA,hvX⟩ := Finset.mem_sdiff.mp hv
      exact ⟨v, fun h => (hU.mp h).elim hvX (fun ht => Set.disjoint_left.mp hAB.disjoint hvA (hTy ht)), hvz⟩
    obtain ⟨u,hu,v,hv,a,ha,b,hb,hua,hvb,huv,hab⟩ :=
      disjoint_boundary U x hG.2.2.2.1 hin hout
    have hit {i j} (hi : i ∈ U) (hj : j ∉ U) (hij : G.Adj i j) : i ∈ T := by
      rcases hU.mp hi with h | h
      · exact (hj (hU.mpr (.inr (mem_neighbors.mpr ⟨i,h,hij⟩)))).elim
      · exact h
    obtain ⟨P,hP,huv',hab'⟩ := extend_two hG huv hab hua (fun he => hb (he ▸ hu))
      (fun he => hv (he ▸ ha)) hvb
    exact surplus_of_matching hP X (fun h => hv (hU.mpr (.inl h)))
      (fun h => hb (hU.mpr (.inl h))) hvb huv'.symm hab'.symm
      (hit hu hv huv) (hit ha hb hab)

  have cut_shore_internal_edge {V : Type} [Fintype V] {G : SimpleGraph V} {C D W : Finset V} (hc : C.Nonempty)
      (hcover : ∀ z, z ∈ C ∨ z ∈ D ∨ z ∈ W)
      (hsep : ∀ u ∈ C, ∀ v ∈ D, ¬ G.Adj u v)
      (hdeg : ∀ u, W.card < (G.neighborSet u).ncard) :
      ∃ u ∈ C, ∃ v ∈ C, G.Adj u v := by
    classical
    obtain ⟨u,hu⟩ := hc
    by_contra! hno
    have sub : (G.neighborSet u).toFinset ⊆ W := by
      intro v hv
      have hadj : G.Adj u v := Set.mem_toFinset.mp hv
      rcases hcover v with hc | hd | hw
      · exact (hno u hu v hc hadj).elim
      · exact (hsep u hu v hd hadj).elim
      · exact hw
    have h := Finset.card_le_card sub
    have hd := hdeg u
    rw [Set.ncard_eq_toFinset_card'] at hd
    omega

  have brace_shore {n : ℕ} {G : SimpleGraph (Fin n)} (hG : IsBrace G)
      {A B : Finset (Fin n)} (hAB : G.IsBipartiteWith A B)
      {C D W : Finset (Fin n)} (_hCD : Disjoint C D)
      (hcover : ∀ z, z ∈ C ∨ z ∈ D ∨ z ∈ W)
      (hsep : ∀ u ∈ C, ∀ v ∈ D, ¬ G.Adj u v)
      (hC : (A ∩ C).Nonempty) (hD : (B ∩ D).Nonempty)
      (hdeg : ∀ u, 2 ≤ (G.neighborSet u).ncard) :
      (A ∩ C).card + 2 ≤ (B ∩ C).card + (B ∩ W).card := by
    classical
    obtain ⟨z,hz⟩ := hD
    obtain ⟨hzB,hzD⟩ := Finset.mem_inter.mp hz
    have hnsub : (G.neighborSet z).toFinset ⊆ A \ (A ∩ C) := by
      intro v hv
      have hadj : G.Adj z v := Set.mem_toFinset.mp hv
      refine Finset.mem_sdiff.mpr ⟨hAB.symm.mem_of_mem_adj hzB hadj, ?_⟩
      intro hv'
      exact hsep _ (Finset.mem_inter.mp hv').2 _ hzD hadj.symm
    have hle := Finset.card_le_card hnsub
    have hdz := hdeg z
    rw [Set.ncard_eq_toFinset_card'] at hdz
    have hsum := Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_left (s₁:=A) (s₂:=C))
    have hall := brace_hall_surplus hG hAB hC Finset.inter_subset_left (by omega)
    have hneighbors : neighbors G (A ∩ C) ⊆ (B ∩ C) ∪ (B ∩ W) := by
      intro v hv
      obtain ⟨u,hu,hadj⟩ := mem_neighbors.mp hv
      obtain ⟨huA,huC⟩ := Finset.mem_inter.mp hu
      have hvB := hAB.mem_of_mem_adj huA hadj
      rcases hcover v with hc | hd | hw
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hvB,hc⟩)
      · exact (hsep u huC v hd hadj).elim
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hvB,hw⟩)
    exact hall.trans ((Finset.card_le_card hneighbors).trans (Finset.card_union_le _ _))

  have brace_cut_size {n : ℕ} {G : SimpleGraph (Fin n)} (hG : IsBrace G)
      {C D W : Finset (Fin n)} (hc : C.Nonempty) (hd : D.Nonempty)
      (hCD : Disjoint C D) (hcover : ∀ z, z ∈ C ∨ z ∈ D ∨ z ∈ W)
      (hsep : ∀ u ∈ C, ∀ v ∈ D, ¬ G.Adj u v)
      (hdeg : ∀ u, 4 ≤ (G.neighborSet u).ncard) : 4 ≤ W.card := by
    classical
    by_contra! hw
    have hmargin u := lt_of_lt_of_le hw (hdeg u)
    obtain ⟨s,t,h⟩ := hG.2.1.exists_isBipartiteWith
    let A := s.toFinset
    let B := t.toFinset
    have hAB : G.IsBipartiteWith A B := by simpa [A,B] using h
    obtain ⟨u,hu,v,hv,huv⟩ := cut_shore_internal_edge hc hcover hsep hmargin
    obtain ⟨r,hr,z,hz,hrz⟩ := cut_shore_internal_edge hd (C:=D) (D:=C) (W:=W)
      (fun i => by rcases hcover i with hc|hd|hw <;> tauto)
      (fun x hx y hy hadj => hsep y hy x hx hadj.symm) hmargin
    have colors {E : Finset (Fin n)} {i j : Fin n} (hi : i ∈ E) (hj : j ∈ E)
        (he : G.Adj i j) : (A ∩ E).Nonempty ∧ (B ∩ E).Nonempty := by
      rcases hAB.mem_of_adj he with ⟨ha,hb⟩|⟨hb,ha⟩
      · exact ⟨⟨_,Finset.mem_inter.mpr ⟨ha,hi⟩⟩,⟨_,Finset.mem_inter.mpr ⟨hb,hj⟩⟩⟩
      · exact ⟨⟨_,Finset.mem_inter.mpr ⟨ha,hj⟩⟩,⟨_,Finset.mem_inter.mpr ⟨hb,hi⟩⟩⟩
    obtain ⟨ca,cb⟩ := colors hu hv huv
    obtain ⟨da,db⟩ := colors hr hz hrz
    have hm i : 2 ≤ (G.neighborSet i).ncard := by have := hdeg i; omega
    have h1 := brace_shore hG hAB hCD hcover hsep ca db hm
    have h2 := brace_shore hG hAB.symm hCD hcover hsep cb da hm
    have dis : Disjoint (A ∩ W) (B ∩ W) := by
      apply Finset.disjoint_left.mpr
      intro i ha hb
      exact Set.disjoint_left.mp hAB.disjoint (Finset.mem_inter.mp ha).1 (Finset.mem_inter.mp hb).1
    have sub : (A ∩ W) ∪ (B ∩ W) ⊆ W :=
      Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
    have hle := Finset.card_le_card sub
    rw [Finset.card_union_of_disjoint dis] at hle
    omega

  have brace_connected_delete_three {n : ℕ} {G : SimpleGraph (Fin n)} (hG : IsBrace G)
      (hdeg : ∀ u, 4 ≤ (G.neighborSet u).ncard) (W : Finset (Fin n)) (hW : W.card ≤ 3) :
      (G.induce {u | u ∉ W}).Connected := by
    classical
    let H := G.induce {u | u ∉ W}
    have hn : 4 ≤ n := hG.1
    have hlt : W.card < (Finset.univ : Finset (Fin n)).card := by
      simp only [Finset.card_univ,Fintype.card_fin]
      omega
    obtain ⟨v,hv⟩ := Finset.sdiff_nonempty_of_card_lt_card hlt
    rw [SimpleGraph.connected_iff]
    refine ⟨?_,⟨⟨v,(Finset.mem_sdiff.mp hv).2⟩⟩⟩
    intro a b
    change H.Reachable a b
    by_contra hab
    let C := Finset.univ.filter (fun u => ∃ h : u ∉ W, H.Reachable a ⟨u,h⟩)
    let D := Finset.univ.filter (fun u => u ∉ W ∧ u ∉ C)
    have memC {u} : u ∈ C ↔ ∃ h : u ∉ W, H.Reachable a ⟨u,h⟩ := by simp [C]
    have memD {u} : u ∈ D ↔ u ∉ W ∧ u ∉ C := by simp [D]
    have hc : C.Nonempty := ⟨a.val,memC.mpr ⟨a.property,Reachable.refl _⟩⟩
    have hd : D.Nonempty := ⟨b.val,memD.mpr ⟨b.property,fun hb =>
      (memC.mp hb).elim (fun _ hr => hab hr)⟩⟩
    have hdis : Disjoint C D := Finset.disjoint_left.mpr (fun _ hc hd => (memD.mp hd).2 hc)
    have hcover (z : Fin n) : z ∈ C ∨ z ∈ D ∨ z ∈ W := by
      by_cases h₁ : z ∈ W
      · exact .inr (.inr h₁)
      by_cases h₂ : z ∈ C
      · exact .inl h₂
      exact .inr (.inl (memD.mpr ⟨h₁,h₂⟩))
    have hsep : ∀ u ∈ C, ∀ v ∈ D, ¬ G.Adj u v := by
      intro u hu v hv he
      obtain ⟨huw,hru⟩ := memC.mp hu
      obtain ⟨hvw,hvc⟩ := memD.mp hv
      have e : H.Adj ⟨u,huw⟩ ⟨v,hvw⟩ := he
      exact hvc (memC.mpr ⟨hvw,hru.trans e.reachable⟩)
    have := brace_cut_size hG hc hd hdis hcover hsep hdeg
    omega

  exact brace_connected_delete_three hG minimum



set_option maxRecDepth 12000 in
set_option maxHeartbeats 1800000 in
private theorem general_cut_size {n : ℕ} {G : SimpleGraph (Fin n)} (hG : IsBrace G)
      {C D W : Finset (Fin n)} (hc : C.Nonempty) (hd : D.Nonempty)
      (hCD : Disjoint C D) (hcover : ∀ z, z ∈ C ∨ z ∈ D ∨ z ∈ W)
      (hsep : ∀ u ∈ C, ∀ v ∈ D, ¬ G.Adj u v)
      (hdeg : ∀ u, 4 ≤ (G.neighborSet u).ncard) : 4 ≤ W.card := by
  classical
  let neighbors {V : Type} [Fintype V] (G : SimpleGraph V)
      (X : Finset V) : Finset V := by
    classical
    exact Finset.univ.filter fun y => ∃ x ∈ X, G.Adj x y

  have mem_neighbors {V : Type} [Fintype V] {G : SimpleGraph V}
      {X : Finset V} {y : V} : y ∈ neighbors G X ↔ ∃ x ∈ X, G.Adj x y := by
    classical
    simp [neighbors]

  have disjoint_boundary {V : Type} {G : SimpleGraph V} (S : Set V) (v₀ : V)
      (hc : ∀ z : V, (G.induce {w | w ≠ z}).Connected)
      (hin : ∀ z : V, ∃ x ∈ S, x ≠ z) (hout : ∀ z : V, ∃ y ∉ S, y ≠ z) :
      ∃ u ∈ S, ∃ v ∉ S, ∃ a ∈ S, ∃ b ∉ S,
        u ≠ a ∧ v ≠ b ∧ G.Adj u v ∧ G.Adj a b := by
    have cross (z : V) : ∃ u ∈ S, ∃ v ∉ S, G.Adj u v ∧ u ≠ z ∧ v ≠ z := by
      obtain ⟨x,hx,hxz⟩ := hin z
      obtain ⟨y,hy,hyz⟩ := hout z
      obtain ⟨p⟩ := (hc z).preconnected (⟨x,hxz⟩ : {w : V // w ≠ z}) ⟨y,hyz⟩
      obtain ⟨d,_,hf,ht⟩ := p.exists_boundary_dart (Subtype.val ⁻¹' S) hx hy
      exact ⟨d.fst.val,hf,d.snd.val,ht,d.adj,d.fst.property,d.snd.property⟩
    obtain ⟨u,hu,v,hv,huv,_,_⟩ := cross v₀
    obtain ⟨a,ha,b,hb,hab,hau,_⟩ := cross u
    by_cases hvb : v = b
    · subst b
      obtain ⟨r,hr,s,hs,hrs,_,hsv⟩ := cross v
      by_cases hur : u = r
      · subst r
        exact ⟨a,ha,v,hv,u,hu,s,hs,hau,hsv.symm,hab,hrs⟩
      · exact ⟨u,hu,v,hv,r,hr,s,hs,hur,hsv.symm,huv,hrs⟩
    · exact ⟨u,hu,v,hv,a,ha,b,hb,hau.symm,hvb,huv,hab⟩

  have extend_two {n : ℕ} {G : SimpleGraph (Fin n)} (hG : IsBrace G)
      {u v a b : Fin n} (h : G.Adj u v) (k : G.Adj a b)
      (hua : u ≠ a) (hub : u ≠ b) (hva : v ≠ a) (hvb : v ≠ b) :
      ∃ P : G.Subgraph, P.IsPerfectMatching ∧ P.Adj u v ∧ P.Adj a b := by
    classical
    let M := G.subgraphOfAdj h
    let N := G.subgraphOfAdj k
    have hdis : Disjoint M.verts N.verts := by
      simp only [M,N,subgraphOfAdj_verts,Set.disjoint_left,Set.mem_insert_iff,
        Set.mem_singleton_iff]
      grind
    have hm := (Subgraph.IsMatching.subgraphOfAdj h).sup
        (Subgraph.IsMatching.subgraphOfAdj k)
        (hdis.mono M.support_subset_verts N.support_subset_verts)
    have hcard : (M ⊔ N).edgeSet.ncard ≤ 2 := by
      simpa [M,N,Subgraph.edgeSet_sup] using
        (Set.ncard_insert_le s(a,b) ({s(u,v)} : Set (Sym2 (Fin n))))
    obtain ⟨P,hP,hsub⟩ := hG.2.2.2.2 (M ⊔ N) hm hcard
    exact ⟨P,hP,hsub.2 (Or.inl (subgraphOfAdj_adj_self h)),
      hsub.2 (Or.inr (subgraphOfAdj_adj_self k))⟩

  have surplus_of_matching {V : Type} [Fintype V] {G : SimpleGraph V}
      {P : G.Subgraph} (hP : P.IsPerfectMatching) (X : Finset V)
      {a b r s : V} (ha : a ∉ X) (hb : b ∉ X) (hne : a ≠ b)
      (har : P.Adj a r) (hbs : P.Adj b s)
      (hr : r ∈ neighbors G X) (hs : s ∈ neighbors G X) :
      X.card + 2 ≤ (neighbors G X).card := by
    classical
    let f (v : V) := Classical.choose ((Subgraph.isPerfectMatching_iff.mp hP v).exists)
    have hf (v : V) : P.Adj v (f v) :=
      Classical.choose_spec ((Subgraph.isPerfectMatching_iff.mp hP v).exists)
    have finj : Function.Injective f := by
      intro u v huv
      exact hP.1.eq_of_adj_right (huv ▸ hf u) (hf v)
    have hmaps : Set.MapsTo f (↑(insert a (insert b X)) : Set V) (↑(neighbors G X)) := by
      intro z hz
      simp only [Finset.coe_insert, Set.mem_insert_iff] at hz
      rcases hz with rfl | rfl | hX
      · exact hP.1.eq_of_adj_left (hf _) har ▸ hr
      · exact hP.1.eq_of_adj_left (hf _) hbs ▸ hs
      · exact mem_neighbors.mpr ⟨z,hX,P.adj_sub (hf z)⟩
    have hc := Finset.card_le_card_of_injOn f hmaps finj.injOn
    simp [Finset.card_insert_of_notMem,hne,ha,hb] at hc
    omega

  have brace_hall_surplus {n : ℕ} {G : SimpleGraph (Fin n)} (hG : IsBrace G)
      {A B : Finset (Fin n)} (hAB : G.IsBipartiteWith A B)
      {X : Finset (Fin n)} (hX : X.Nonempty) (hXA : X ⊆ A)
      (hsize : X.card + 2 ≤ A.card) : X.card + 2 ≤ (neighbors G X).card := by
    classical
    obtain ⟨x,hx⟩ := hX
    have hn : 4 ≤ n := hG.1
    have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
    obtain ⟨y,hxy⟩ := hG.2.2.1.preconnected.exists_adj_of_nontrivial x
    let T := neighbors G X
    let U := (↑(X ∪ T) : Set (Fin n))
    have hTy {z} (hz : z ∈ T) : z ∈ B := by
      obtain ⟨q,hq,hqz⟩ := mem_neighbors.mp hz
      exact hAB.mem_of_mem_adj (hXA hq) hqz
    have hy : y ∈ T := mem_neighbors.mpr ⟨x,hx,hxy⟩
    have hU {z} : z ∈ U ↔ z ∈ X ∨ z ∈ T := Finset.mem_union
    have hin (z : Fin n) : ∃ v ∈ U, v ≠ z := by
      by_cases hxz : x = z
      · exact ⟨y,hU.mpr (.inr hy),hxz ▸ hxy.ne.symm⟩
      · exact ⟨x,hU.mpr (.inl hx),hxz⟩
    have hout (z : Fin n) : ∃ v ∉ U, v ≠ z := by
      have hc := Finset.card_sdiff_add_card_eq_card hXA
      obtain ⟨v,hv,hvz⟩ := Finset.exists_mem_ne (s:= A \ X) (by omega) z
      obtain ⟨hvA,hvX⟩ := Finset.mem_sdiff.mp hv
      exact ⟨v, fun h => (hU.mp h).elim hvX (fun ht => Set.disjoint_left.mp hAB.disjoint hvA (hTy ht)), hvz⟩
    obtain ⟨u,hu,v,hv,a,ha,b,hb,hua,hvb,huv,hab⟩ :=
      disjoint_boundary U x hG.2.2.2.1 hin hout
    have hit {i j} (hi : i ∈ U) (hj : j ∉ U) (hij : G.Adj i j) : i ∈ T := by
      rcases hU.mp hi with h | h
      · exact (hj (hU.mpr (.inr (mem_neighbors.mpr ⟨i,h,hij⟩)))).elim
      · exact h
    obtain ⟨P,hP,huv',hab'⟩ := extend_two hG huv hab hua (fun he => hb (he ▸ hu))
      (fun he => hv (he ▸ ha)) hvb
    exact surplus_of_matching hP X (fun h => hv (hU.mpr (.inl h)))
      (fun h => hb (hU.mpr (.inl h))) hvb huv'.symm hab'.symm
      (hit hu hv huv) (hit ha hb hab)

  have cut_shore_internal_edge {V : Type} [Fintype V] {G : SimpleGraph V} {C D W : Finset V} (hc : C.Nonempty)
      (hcover : ∀ z, z ∈ C ∨ z ∈ D ∨ z ∈ W)
      (hsep : ∀ u ∈ C, ∀ v ∈ D, ¬ G.Adj u v)
      (hdeg : ∀ u, W.card < (G.neighborSet u).ncard) :
      ∃ u ∈ C, ∃ v ∈ C, G.Adj u v := by
    classical
    obtain ⟨u,hu⟩ := hc
    by_contra! hno
    have sub : (G.neighborSet u).toFinset ⊆ W := by
      intro v hv
      have hadj : G.Adj u v := Set.mem_toFinset.mp hv
      rcases hcover v with hc | hd | hw
      · exact (hno u hu v hc hadj).elim
      · exact (hsep u hu v hd hadj).elim
      · exact hw
    have h := Finset.card_le_card sub
    have hd := hdeg u
    rw [Set.ncard_eq_toFinset_card'] at hd
    omega

  have brace_shore {n : ℕ} {G : SimpleGraph (Fin n)} (hG : IsBrace G)
      {A B : Finset (Fin n)} (hAB : G.IsBipartiteWith A B)
      {C D W : Finset (Fin n)} (_hCD : Disjoint C D)
      (hcover : ∀ z, z ∈ C ∨ z ∈ D ∨ z ∈ W)
      (hsep : ∀ u ∈ C, ∀ v ∈ D, ¬ G.Adj u v)
      (hC : (A ∩ C).Nonempty) (hD : (B ∩ D).Nonempty)
      (hdeg : ∀ u, 2 ≤ (G.neighborSet u).ncard) :
      (A ∩ C).card + 2 ≤ (B ∩ C).card + (B ∩ W).card := by
    classical
    obtain ⟨z,hz⟩ := hD
    obtain ⟨hzB,hzD⟩ := Finset.mem_inter.mp hz
    have hnsub : (G.neighborSet z).toFinset ⊆ A \ (A ∩ C) := by
      intro v hv
      have hadj : G.Adj z v := Set.mem_toFinset.mp hv
      refine Finset.mem_sdiff.mpr ⟨hAB.symm.mem_of_mem_adj hzB hadj, ?_⟩
      intro hv'
      exact hsep _ (Finset.mem_inter.mp hv').2 _ hzD hadj.symm
    have hle := Finset.card_le_card hnsub
    have hdz := hdeg z
    rw [Set.ncard_eq_toFinset_card'] at hdz
    have hsum := Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_left (s₁:=A) (s₂:=C))
    have hall := brace_hall_surplus hG hAB hC Finset.inter_subset_left (by omega)
    have hneighbors : neighbors G (A ∩ C) ⊆ (B ∩ C) ∪ (B ∩ W) := by
      intro v hv
      obtain ⟨u,hu,hadj⟩ := mem_neighbors.mp hv
      obtain ⟨huA,huC⟩ := Finset.mem_inter.mp hu
      have hvB := hAB.mem_of_mem_adj huA hadj
      rcases hcover v with hc | hd | hw
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hvB,hc⟩)
      · exact (hsep u huC v hd hadj).elim
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hvB,hw⟩)
    exact hall.trans ((Finset.card_le_card hneighbors).trans (Finset.card_union_le _ _))

  have brace_cut_size {n : ℕ} {G : SimpleGraph (Fin n)} (hG : IsBrace G)
      {C D W : Finset (Fin n)} (hc : C.Nonempty) (hd : D.Nonempty)
      (hCD : Disjoint C D) (hcover : ∀ z, z ∈ C ∨ z ∈ D ∨ z ∈ W)
      (hsep : ∀ u ∈ C, ∀ v ∈ D, ¬ G.Adj u v)
      (hdeg : ∀ u, 4 ≤ (G.neighborSet u).ncard) : 4 ≤ W.card := by
    classical
    by_contra! hw
    have hmargin u := lt_of_lt_of_le hw (hdeg u)
    obtain ⟨s,t,h⟩ := hG.2.1.exists_isBipartiteWith
    let A := s.toFinset
    let B := t.toFinset
    have hAB : G.IsBipartiteWith A B := by simpa [A,B] using h
    obtain ⟨u,hu,v,hv,huv⟩ := cut_shore_internal_edge hc hcover hsep hmargin
    obtain ⟨r,hr,z,hz,hrz⟩ := cut_shore_internal_edge hd (C:=D) (D:=C) (W:=W)
      (fun i => by rcases hcover i with hc|hd|hw <;> tauto)
      (fun x hx y hy hadj => hsep y hy x hx hadj.symm) hmargin
    have colors {E : Finset (Fin n)} {i j : Fin n} (hi : i ∈ E) (hj : j ∈ E)
        (he : G.Adj i j) : (A ∩ E).Nonempty ∧ (B ∩ E).Nonempty := by
      rcases hAB.mem_of_adj he with ⟨ha,hb⟩|⟨hb,ha⟩
      · exact ⟨⟨_,Finset.mem_inter.mpr ⟨ha,hi⟩⟩,⟨_,Finset.mem_inter.mpr ⟨hb,hj⟩⟩⟩
      · exact ⟨⟨_,Finset.mem_inter.mpr ⟨ha,hj⟩⟩,⟨_,Finset.mem_inter.mpr ⟨hb,hi⟩⟩⟩
    obtain ⟨ca,cb⟩ := colors hu hv huv
    obtain ⟨da,db⟩ := colors hr hz hrz
    have hm i : 2 ≤ (G.neighborSet i).ncard := by have := hdeg i; omega
    have h1 := brace_shore hG hAB hCD hcover hsep ca db hm
    have h2 := brace_shore hG hAB.symm hCD hcover hsep cb da hm
    have dis : Disjoint (A ∩ W) (B ∩ W) := by
      apply Finset.disjoint_left.mpr
      intro i ha hb
      exact Set.disjoint_left.mp hAB.disjoint (Finset.mem_inter.mp ha).1 (Finset.mem_inter.mp hb).1
    have sub : (A ∩ W) ∪ (B ∩ W) ⊆ W :=
      Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
    have hle := Finset.card_le_card sub
    rw [Finset.card_union_of_disjoint dis] at hle
    omega

  exact brace_cut_size hG hc hd hCD hcover hsep hdeg

private theorem matching_shore_two_connected {n : ℕ} {G : SimpleGraph (Fin n)} (hG : IsBrace G)
    (hg : ∀ x, 4 ≤ (G.neighborSet x).ncard) (I F : Finset (Fin n))
    (order : 2 ≤ I.card) (bounds : F.card ≤ 4)
    (external : ∀ x ∈ I, ∀ y ∉ I, G.Adj x y → y ∈ F)
    (unique : ∀ x ∈ I, ∀ x' ∈ I, ∀ y ∉ I, G.Adj x y → G.Adj x' y → x = x') :
    ∀ U : Finset I, U.card < 2 → ((G.induce (I : Set (Fin n))).induce {z | z ∉ U}).Connected := by
  classical
  let neighbors {V : Type} [Fintype V] (G : SimpleGraph V)
      (X : Finset V) : Finset V := by
    classical
    exact Finset.univ.filter fun y => ∃ x ∈ X, G.Adj x y

  have mem_neighbors {V : Type} [Fintype V] {G : SimpleGraph V}
      {X : Finset V} {y : V} : y ∈ neighbors G X ↔ ∃ x ∈ X, G.Adj x y := by
    classical
    simp [neighbors]

  have component_frontier {n : ℕ} {G : SimpleGraph (Fin n)} (hG : IsBrace G)
      (hg : ∀ x, 4 ≤ (G.neighborSet x).ncard)
      {I P Z : Finset (Fin n)} (hp : P.Nonempty) {q : Fin n}
      (qi : q ∈ I) (qp : q ∉ P) (qz : q ∉ Z)
      (closed : ∀ x ∈ P, ∀ y ∈ I, y ∉ Z → G.Adj x y → y ∈ P) :
      4 ≤ Z.card + (neighbors G P \ I).card := by
    classical
    let F := neighbors G P \ I
    let T := Z ∪ F
    let Q := Finset.univ \ (P ∪ T)
    have qF : q ∉ F := fun h => (Finset.mem_sdiff.mp h).2 qi
    have qQ : q ∈ Q := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun h =>
      (Finset.mem_union.mp h).elim qp (fun v => (Finset.mem_union.mp v).elim qz qF)⟩
    have dis : Disjoint P Q := Finset.disjoint_left.mpr (fun _ p z =>
      (Finset.mem_sdiff.mp z).2 (Finset.mem_union_left _ p))
    have cov (t : Fin n) : t ∈ P ∨ t ∈ Q ∨ t ∈ T := by
      by_cases p : t ∈ P
      · exact .inl p
      by_cases z : t ∈ T
      · exact .inr (.inr z)
      exact .inr (.inl (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun h => (Finset.mem_union.mp h).elim p z⟩))
    have sep : ∀ x ∈ P, ∀ y ∈ Q, ¬G.Adj x y := by
      intro x xp y yq e
      have yn := (Finset.mem_sdiff.mp yq).2
      have yz : y ∉ Z := fun h => yn (Finset.mem_union_right _ (Finset.mem_union_left _ h))
      by_cases yi : y ∈ I
      · exact yn (Finset.mem_union_left _ (closed x xp y yi yz e))
      · have yf : y ∈ F := Finset.mem_sdiff.mpr ⟨mem_neighbors.mpr ⟨x,xp,e⟩,yi⟩
        exact yn (Finset.mem_union_right _ (Finset.mem_union_right _ yf))
    exact (general_cut_size hG hp ⟨q,qQ⟩ dis cov sep hg).trans (Finset.card_union_le _ _)
  intro U hu
  let Z := U.image Subtype.val
  have cardZ : Z.card = U.card := Finset.card_image_of_injective _ Subtype.val_injective
  have memZ {z : I} : z.val ∈ Z ↔ z ∈ U := by
    constructor
    · intro h
      obtain ⟨w,hw,he⟩ := Finset.mem_image.mp h
      exact Subtype.ext he ▸ hw
    · exact Finset.mem_image_of_mem _
  let K := (G.induce (I : Set (Fin n))).induce {z | z ∉ U}
  rw [SimpleGraph.connected_iff]
  have existsVertex : Nonempty {z : I // z ∉ U} := by
    obtain ⟨z,hz⟩ := Finset.sdiff_nonempty_of_card_lt_card (s:=Z) (t:=I) (by omega)
    obtain ⟨zi,zn⟩ := Finset.mem_sdiff.mp hz
    exact ⟨⟨⟨z,zi⟩,fun h => zn (memZ.mpr h)⟩⟩
  refine ⟨?_,existsVertex⟩
  intro a b
  change K.Reachable a b
  by_contra nreach
  let part (a : {z : I // z ∉ U}) := I.filter fun x => ∃ z : {z : I // z ∉ U},
    z.val.val = x ∧ K.Reachable a z
  have mem {t} {x} : x ∈ part t ↔ x ∈ I ∧ ∃ z : {z : I // z ∉ U},
      z.val.val = x ∧ K.Reachable t z := Finset.mem_filter
  have self (t : {z : I // z ∉ U}) : t.val.val ∈ part t :=
    mem.mpr ⟨t.val.property,t,rfl,Reachable.refl _⟩
  have same {x y : {z : I // z ∉ U}} (eq : x.val.val = y.val.val) : x = y :=
    Subtype.ext (Subtype.ext eq)
  have shut (t) : ∀ x ∈ part t, ∀ y ∈ I, y ∉ Z → G.Adj x y → y ∈ part t := by
    rintro x hx y yi yz e
    obtain ⟨_,z,rfl,path⟩ := mem.mp hx
    let v : {z : I // z ∉ U} := ⟨⟨y,yi⟩,fun h => yz (memZ.mpr h)⟩
    exact mem.mpr ⟨yi,v,rfl,path.trans (show K.Adj z v from e).reachable⟩
  have dis : Disjoint (part a) (part b) := by
    apply Finset.disjoint_left.mpr
    intro y ya yb
    obtain ⟨_,i,rfl,ai⟩ := mem.mp ya
    obtain ⟨_,j,ji,bj⟩ := mem.mp yb
    exact nreach (ai.trans (same ji ▸ bj.symm))
  let frontier (t : {z : I // z ∉ U}) := neighbors G (part t) \ I
  have large (t v : {z : I // z ∉ U}) (np : v.val.val ∉ part t) :
      4 ≤ Z.card + (frontier t).card := component_frontier hG hg ⟨_,self t⟩ v.val.property np
        (fun h => v.property (memZ.mp h)) (shut t)
  have l := large a b (fun h => Finset.disjoint_left.mp dis h (self b))
  have r := large b a (fun h => Finset.disjoint_left.mp dis (self a) h)
  have subset (t) : frontier t ⊆ F := by
    intro y hy
    obtain ⟨yn,yi⟩ := Finset.mem_sdiff.mp hy
    obtain ⟨x,xp,e⟩ := mem_neighbors.mp yn
    exact external x (mem.mp xp).1 y yi e
  have no : Disjoint (frontier a) (frontier b) := by
    apply Finset.disjoint_left.mpr
    intro y ya yb
    obtain ⟨aa,yi⟩ := Finset.mem_sdiff.mp ya
    obtain ⟨bb,_⟩ := Finset.mem_sdiff.mp yb
    obtain ⟨x,hx,e⟩ := mem_neighbors.mp aa
    obtain ⟨z,hz,e'⟩ := mem_neighbors.mp bb
    have xz := unique x (mem.mp hx).1 z (mem.mp hz).1 y yi e e'
    exact Finset.disjoint_left.mp dis hx (xz ▸ hz)
  have count := Finset.card_le_card (Finset.union_subset (subset a) (subset b))
  rw [Finset.card_union_of_disjoint no] at count
  omega



private theorem path_join {V : Type*} {G : SimpleGraph V} {a b c : V}
    (p : G.Walk a b) (q : G.Walk b c) (hp : p.IsPath) (hq : q.IsPath)
    (only : ∀ z ∈ p.support, z ∈ q.support → z = b) : (p.append q).IsPath := by
  rw [Walk.isPath_def,Walk.support_append,List.nodup_append']
  refine ⟨hp.support_nodup,hq.support_nodup.tail,?_⟩
  intro z hpz hqz
  have hv := only z hpz (List.tail_subset _ hqz)
  subst z
  have nd := hq.support_nodup
  rw [← q.cons_tail_support,List.nodup_cons] at nd
  exact nd.1 hqz

private theorem nodup_mem_drop_iff {V : Type*} [DecidableEq V] {l : List V} (hn : l.Nodup)
    {z : V} (hz : z ∈ l) (i : ℕ) : z ∈ l.drop i ↔ i ≤ l.idxOf z := by
  have dis : (l.take i).Disjoint (l.drop i) :=
    List.disjoint_of_nodup_append (by simpa using hn)
  have mem : z ∈ l.take i ++ l.drop i := by simpa using hz
  rw [List.mem_append] at mem
  have eq := List.mem_take_iff_idxOf_lt (n:=i) hz
  constructor
  · exact fun h => le_of_not_gt (fun hi => dis (eq.mpr hi) h)
  · exact fun hi => mem.resolve_left (fun h => (not_lt_of_ge hi) (eq.mp h))

private theorem detour {V : Type*} [DecidableEq V] {G : SimpleGraph V} {a b x y u v : V}
    (p : G.Walk a b) (simple : p.IsPath) (hu : u ∈ p.support) (hv : v ∈ p.support)
    (hx : x ∈ p.support) (order : p.support.idxOf u < p.support.idxOf v)
    (outside : p.support.idxOf x ≤ p.support.idxOf u ∨ p.support.idxOf v ≤ p.support.idxOf x)
    (r : G.Walk u v) (hs : r.IsPath) (hy : y ∈ r.support)
    (contact : ∀ z ∈ r.support, z ∈ p.support → z = u ∨ z = v) :
    ∃ q : G.Walk a b, q.IsPath ∧ x ∈ q.support ∧ y ∈ q.support := by
  let L := p.takeUntil u hu
  let R := p.dropUntil v hv
  have ll : L.IsPath := Walk.isPath_of_isSubwalk (p.isSubwalk_takeUntil hu) simple
  have rr : R.IsPath := Walk.isPath_of_isSubwalk (p.isSubwalk_dropUntil hv) simple
  have lsub : L.support ⊆ p.support := p.support_takeUntil_subset_support hu
  have rsub : R.support ⊆ p.support := (p.support_dropUntil_suffix_support hv).subset
  have leftMem {z : V} (h : z ∈ p.support) : z ∈ L.support ↔
      p.support.idxOf z ≤ p.support.idxOf u := by
    simp only [L,Walk.takeUntil_eq_take,Walk.support_copy,Walk.support_take,
      List.mem_take_iff_idxOf_lt h,Nat.lt_succ_iff]
  have rightMem {z : V} (h : z ∈ p.support) : z ∈ R.support ↔
      p.support.idxOf v ≤ p.support.idxOf z := by
    have hv' := List.idxOf_lt_length_of_mem hv
    rw [Walk.length_support] at hv'
    simp only [R,Walk.dropUntil_eq_drop,Walk.support_copy,Walk.drop_support_eq_support_drop_min,
      inf_eq_left.mpr (Nat.le_of_lt_succ hv'),nodup_mem_drop_iff simple.support_nodup h]
  have lr : (L.append r).IsPath := path_join L r ll hs (by
    intro z hl hr
    rcases contact z hr (lsub hl) with h | rfl
    · exact h
    · exact (order.not_ge ((leftMem hv).mp hl)).elim)
  have allPath : ((L.append r).append R).IsPath := path_join _ _ lr rr (by
    intro z hl hr
    rw [Walk.mem_support_append_iff] at hl
    rcases hl with h|h
    · have before := (leftMem (rsub hr)).mp h
      have after := (rightMem (lsub h)).mp hr
      omega
    · rcases contact z h (rsub hr) with rfl|hz
      · exact (order.not_ge ((rightMem hu).mp hr)).elim
      · exact hz)
  refine ⟨_,allPath,?_,?_⟩
  · rw [Walk.mem_support_append_iff,Walk.mem_support_append_iff]
    exact outside.elim (fun h => .inl (.inl ((leftMem hx).mpr h))) (fun h => .inr ((rightMem hx).mpr h))
  · rw [Walk.mem_support_append_iff,Walk.mem_support_append_iff]
    exact .inl (.inr hy)

private theorem three_positions (f : Fin 3 → ℕ) (inj : Function.Injective f) (s : ℕ) :
    ∃ i j, f i < f j ∧ (s ≤ f i ∨ f j ≤ s) := by
  have pick (i j : Fin 3) (hne : i ≠ j) (same : (f i ≤ s ↔ f j ≤ s)) :
      ∃ i j, f i < f j ∧ (s ≤ f i ∨ f j ≤ s) := by
    have ni := inj.ne hne
    by_cases ord : f i < f j
    · exact ⟨i,j,ord,by omega⟩
    · exact ⟨j,i,by omega,by omega⟩
  by_cases h : f 0 ≤ s ↔ f 1 ≤ s
  · exact pick 0 1 (by decide) h
  by_cases h' : f 0 ≤ s ↔ f 2 ≤ s
  · exact pick 0 2 (by decide) h'
  exact pick 1 2 (by decide) (by omega)

private theorem first_touch {V : Type*} {G : SimpleGraph V} {a b : V} (w : G.Walk a b)
    (P : V → Prop) (hb : P b) : ∃ z, P z ∧ ∃ q : G.Walk a z, q.IsPath ∧
      (∀ v ∈ q.support, v ∈ w.support) ∧ ∀ v ∈ q.support, P v → v = z := by
  classical
  induction w with
  | nil =>
    exact ⟨_,hb,.nil,Walk.IsPath.nil,fun _ h => h,by simp⟩
  | @cons a t b e w ih =>
    by_cases ha : P a
    · exact ⟨a,ha,.nil,Walk.IsPath.nil,by simp,by simp⟩
    · obtain ⟨z,hz,q,hq,sub,first⟩ := ih hb
      let walk := Walk.cons e q
      let r := walk.toPath
      have sr := Walk.support_toPath_subset_support walk
      refine ⟨z,hz,r.val,r.property,?_,?_⟩
      · intro v hv
        rcases List.mem_cons.mp (sr hv) with eq|h
        · exact List.mem_cons.mpr (.inl eq)
        · exact List.mem_cons_of_mem _ (sub v h)
      · intro v hv vp
        rcases List.mem_cons.mp (sr hv) with eq|h
        · exact (ha (eq ▸ vp)).elim
        · exact first v h vp

private theorem next_mark {V : Type*} [Fintype V] {G : SimpleGraph V}
    (connected : ∀ i, (G.induce {w | w ≠ i}).Preconnected) {a b y z : V}
    (ab : a ≠ b) (p : G.Walk a b) (ps : p.IsPath) (py : y ∈ p.support)
    (e : G.Adj y z) : ∃ q : G.Walk a b, q.IsPath ∧ z ∈ q.support := by
  classical
  by_cases pz : z ∈ p.support
  · exact ⟨p,ps,pz⟩
  have pick : ∃ t ∈ p.support, t ≠ y := by
    by_cases ay : a = y
    · exact ⟨b,p.end_mem_support,ay ▸ ab.symm⟩
    · exact ⟨a,p.start_mem_support,ay⟩
  obtain ⟨t,pt,ty⟩ := pick
  obtain ⟨walk⟩ := connected y ⟨z,e.ne.symm⟩ ⟨t,ty⟩
  let hom : G.induce {w | w ≠ y} →g G := ⟨Subtype.val,fun {_ _} h => h⟩
  let route := walk.map hom
  have avoids (u) (h : u ∈ route.support) : u ≠ y := by
    rw [Walk.support_map] at h
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp h
    exact w.property
  obtain ⟨w,pw,r,rs,sub,first⟩ := first_touch route (fun x => x ∈ p.support) pt
  have yout : y ∉ r.support := fun h => avoids y (sub y h) rfl
  have wy : w ≠ y := avoids w (sub w r.end_mem_support)
  let det := Walk.cons e r
  have simple : det.IsPath := (Walk.cons_isPath_iff e r).mpr ⟨rs,yout⟩
  have hits : z ∈ det.support := List.mem_cons_of_mem _ r.start_mem_support
  have contact : ∀ u ∈ det.support, u ∈ p.support → u = y ∨ u = w := by
    intro u hu up
    rcases List.mem_cons.mp hu with h|h
    · exact .inl h
    · exact .inr (first u h up)
  have distinct : p.support.idxOf y ≠ p.support.idxOf w := by
    intro eq
    exact wy ((List.idxOf_inj py).mp eq).symm
  rcases lt_or_gt_of_ne distinct with lt|gt
  · obtain ⟨q,qq,_,zz⟩ := detour p ps py pw py lt (.inl le_rfl) det simple hits contact
    exact ⟨q,qq,zz⟩
  · have rev : ∀ u ∈ det.reverse.support, u ∈ p.support → u = w ∨ u = y := by
      intro u h h'
      exact (contact u (by simpa using h) h').symm
    obtain ⟨q,qq,_,zz⟩ := detour p ps pw py pw gt (.inl le_rfl) det.reverse simple.reverse
      (by simpa using hits) rev
    exact ⟨q,qq,zz⟩

private theorem through_vertex {V : Type*} [Fintype V] {G : SimpleGraph V}
    (conn : G.Preconnected) (del : ∀ i, (G.induce {w | w ≠ i}).Preconnected)
    {a b : V} (ab : a ≠ b) (x : V) : ∃ q : G.Walk a b, q.IsPath ∧ x ∈ q.support := by
  classical
  obtain ⟨first⟩ := conn a b
  have base : ∃ p : G.Walk a b, p.IsPath ∧ a ∈ p.support :=
    ⟨first.toPath.val,first.toPath.property,first.toPath.val.start_mem_support⟩
  have along {x y : V} (w : G.Walk x y)
      (hy : ∃ p : G.Walk a b, p.IsPath ∧ y ∈ p.support) :
      ∃ p : G.Walk a b, p.IsPath ∧ x ∈ p.support := by
    induction w with
    | nil => exact hy
    | cons e w ih =>
      obtain ⟨p,ps,pt⟩ := ih hy
      exact next_mark del ab p ps pt e.symm
  obtain ⟨w⟩ := conn x a
  exact along w base


private theorem induced_matching_hall {V : Type*} [Fintype V] {G : SimpleGraph V}
    {S : Set V} {X Y : Finset V} (h : HasPerfectMatching (G.induce S))
    (hx : ∀ x ∈ X, x ∈ S) (hm : ∀ x ∈ X, ∀ y ∈ S, G.Adj x y → y ∈ Y) :
    X.card ≤ Y.card := by
  classical
  obtain ⟨P,hp⟩ := h
  let f (v : S) := Classical.choose ((Subgraph.isPerfectMatching_iff.mp hp v).exists)
  have hf (v : S) : P.Adj v (f v) :=
    Classical.choose_spec ((Subgraph.isPerfectMatching_iff.mp hp v).exists)
  let k (v : V) := if hs : v ∈ S then (f ⟨v,hs⟩).val else v
  have ek {v : V} (hs : v ∈ S) : k v = (f ⟨v,hs⟩).val := dif_pos hs
  apply Finset.card_le_card_of_injOn k
  · intro v hv
    rw [ek (hx v hv)]
    exact hm v hv _ (f ⟨v,hx v hv⟩).property (P.adj_sub (hf ⟨v,hx v hv⟩))
  · intro u hu v hv huveq
    rw [ek (hx u hu),ek (hx v hv)] at huveq
    have eq : f ⟨u,hx u hu⟩ = f ⟨v,hx v hv⟩ := Subtype.ext huveq
    exact congrArg Subtype.val (hp.1.eq_of_adj_right (eq ▸ hf ⟨u,hx u hu⟩) (hf ⟨v,hx v hv⟩))

private theorem survivor_balance {n : ℕ} {G : SimpleGraph (Fin n)} {I A B : Finset (Fin n)}
    (hab : G.IsBipartiteWith A B) {S : Finset (Fin n)}
    (matchable : HasPerfectMatching (G.induce {z | z ∉ S}))
    (closed : ∀ x ∈ I, x ∉ S → ∀ y ∉ S, G.Adj x y → y ∈ I) :
    ((A ∩ I) \ S).card = ((B ∩ I) \ S).card := by
  classical
  have le {X Y : Finset (Fin n)} (h : G.IsBipartiteWith X Y) :
      ((X ∩ I) \ S).card ≤ ((Y ∩ I) \ S).card := by
    apply induced_matching_hall matchable (fun x hx => (Finset.mem_sdiff.mp hx).2)
    intro x hx y ys e
    obtain ⟨xx,xs⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨xx,xi⟩ := Finset.mem_inter.mp xx
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨h.mem_of_mem_adj xx e,closed x xi xs y ys e⟩,ys⟩
  exact Nat.le_antisymm (le hab) (le hab.symm)

private theorem rim_across_two_edges {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (I : Finset V) {a b x y : V} (e : G.Adj a x) (h : G.Adj y b) (ab : a ≠ b)
    (p : G.Walk x y) (q : G.Walk b a) (hp : p.IsPath) (hq : q.IsPath)
    (inside : ∀ z ∈ p.support, z ∈ I) (outside : ∀ z ∈ q.support, z ∉ I) :
    ∃ c : G.Walk a a, c.IsCycle ∧ ∀ z, z ∈ c.support ↔ z ∈ p.support ∨ z ∈ q.support := by
  have ao := outside a q.end_mem_support
  have bo := outside b q.start_mem_support
  let s := (Walk.cons e p).concat h
  have ss (z) : z ∈ s.support ↔ (z = a ∨ z ∈ p.support) ∨ z = b := by
    simp only [s,Walk.support_concat,Walk.support_cons,List.mem_append,List.mem_cons,List.not_mem_nil,or_false]
  have ps : s.IsPath := by
    apply (Walk.concat_isPath_iff h).mpr
    refine ⟨(Walk.cons_isPath_iff e p).mpr ⟨hp,fun m => ao (inside a m)⟩,?_⟩
    simpa [Walk.support_cons,ab.symm] using (show b ∉ p.support from fun m => bo (inside b m))
  have dis : s.support.tail.Disjoint q.support.tail := by
    intro z zs zq
    rcases (ss z).mp (List.tail_subset _ zs) with (rfl|zm)|rfl
    · have nd := ps.support_nodup
      rw [←s.cons_tail_support,List.nodup_cons] at nd
      exact nd.1 zs
    · exact outside z (List.tail_subset _ zq) (inside z zm)
    · have nd := hq.support_nodup
      rw [←q.cons_tail_support,List.nodup_cons] at nd
      exact nd.1 zq
  have length_s : 2 ≤ s.length := by simp [s,Walk.length_concat]
  refine ⟨s.append q,ps.isCycle_append hq dis (.inl length_s),?_⟩
  intro z
  rw [Walk.mem_support_append_iff,ss]
  constructor
  · intro hm
    rcases hm with (((rfl|zp)|rfl)|zq)
    · exact .inr q.end_mem_support
    · exact .inl zp
    · exact .inr q.start_mem_support
    · exact .inr zq
  · exact fun hz => hz.elim (fun zp => .inl (.inl (.inr zp))) Or.inr

private theorem isolated_path_mismatch {n : ℕ} {G : SimpleGraph (Fin n)} (hG : IsBrace G)
    {I A B : Finset (Fin n)} (hab : G.IsBipartiteWith A B)

    {a b v : Fin n} (bad : 2 * (((A ∩ I).card : ℤ) - (B ∩ I).card) ≠ (if a ∈ A then (1:ℤ) else 0) - (if a ∈ B then 1 else 0) + ((if b ∈ A then (1:ℤ) else 0) - (if b ∈ B then 1 else 0))) (path : G.Walk a b) (hp : path.IsPath)
    (rim : G.Walk v v) (hr : rim.IsCycle) (inside : I ∩ rim.support.toFinset = path.support.toFinset)
    (cut : ∀ x ∈ I, x ∉ rim.support → ∀ y ∉ rim.support, G.Adj x y → y ∈ I) :
    ¬IsCycleConformal G := by
  classical
  let colorSign {V : Type} [DecidableEq V] (A B : Finset V) (x : V) : ℤ :=
    (if x ∈ A then 1 else 0) - (if x ∈ B then 1 else 0)

  have colorSign_A {V : Type} [DecidableEq V] {G : SimpleGraph V}
      {A B : Finset V} (ab : G.IsBipartiteWith A B) {x : V} (hx : x ∈ A) :
      colorSign A B x = 1 := by
    have notB : x ∉ B := Set.disjoint_left.mp ab.disjoint hx
    simp [colorSign,hx,notB]

  have colorSign_B {V : Type} [DecidableEq V] {G : SimpleGraph V}
      {A B : Finset V} (ab : G.IsBipartiteWith A B) {x : V} (hx : x ∈ B) :
      colorSign A B x = -1 := by
    have notA : x ∉ A := Set.disjoint_left.mp ab.disjoint.symm hx
    simp [colorSign,hx,notA]

  have sign_sum {V : Type} [DecidableEq V] (A B S : Finset V) :
      ∑ x ∈ S, colorSign A B x = ((A ∩ S).card : ℤ) - (B ∩ S).card := by
    simp [colorSign,Finset.sum_sub_distrib,Finset.inter_comm]

  have alternating_path {V : Type} [DecidableEq V] {G : SimpleGraph V}
      {A B : Finset V} (ab : G.IsBipartiteWith A B) {x y : V} (p : G.Walk x y) (hp : p.IsPath) :
      2 * (∑ z ∈ p.support.toFinset, colorSign A B z) = colorSign A B x + colorSign A B y := by
    induction p with
    | nil => simp; ring
    | @cons u v w e p ih =>
      have himp := (Walk.cons_isPath_iff e p).mp hp
      have z := ih himp.1
      have hz : u ∉ p.support.toFinset := by simpa using himp.2
      have opp : colorSign A B u + colorSign A B v = 0 := by
        rcases ab.mem_of_adj e with ⟨h1,h2⟩|⟨h1,h2⟩
        · rw [colorSign_A ab h1,colorSign_B ab h2]; norm_num
        · rw [colorSign_B ab h1,colorSign_A ab h2]; norm_num
      rw [Walk.support_cons,List.toFinset_cons,Finset.sum_insert hz]
      omega

  intro conf
  have hmatch := conf.2 v rim hr ((two_colorable_iff_forall_loop_even.mp hG.2.1) v rim)
  let S := rim.support.toFinset
  have hmatch' : HasPerfectMatching (G.induce {z | z ∉ S}) := by
    have sets : {z : Fin n | z ∉ S} = {z | z ∉ rim.support} := by
      ext z; exact List.mem_toFinset.not
    rw [sets]; exact hmatch
  have eq := survivor_balance hab hmatch' (fun x xi xs y ys e => cut x xi
    (fun h => xs (List.mem_toFinset.mpr h)) y (fun h => ys (List.mem_toFinset.mpr h)) e)
  have ca := Finset.card_sdiff_add_card_inter (A ∩ I) S
  have cb := Finset.card_sdiff_add_card_inter (B ∩ I) S
  change I ∩ S = path.support.toFinset at inside
  rw [Finset.inter_assoc,inside] at ca cb
  have alt := alternating_path hab path hp
  rw [sign_sum] at alt
  change 2 * (((A ∩ I).card : ℤ) - (B ∩ I).card) ≠ colorSign A B a + colorSign A B b at bad
  omega


private theorem in_shore_through {n : ℕ} {G : SimpleGraph (Fin n)} {I : Finset (Fin n)}
    (co : ∀ U : Finset I, U.card < 2 →
      ((G.induce (I : Set (Fin n))).induce {w | w ∉ U}).Connected)
    {a b c : Fin n} (ai : a ∈ I) (bi : b ∈ I) (ci : c ∈ I) (ab : a ≠ b) :
    ∃ p : G.Walk a b, p.IsPath ∧ c ∈ p.support ∧ ∀ z ∈ p.support, z ∈ I := by
  classical
  let H := G.induce (I : Set (Fin n))
  have conn : H.Preconnected := by
    intro u v
    let phi : H.induce {z | z ∉ (∅ : Finset I)} →g H := ⟨Subtype.val,fun {_ _} h => h⟩
    exact ((co ∅ (by simp)).preconnected ⟨u,by simp⟩ ⟨v,by simp⟩).map phi
  have singles : ∀ i : I, (H.induce {w | w ≠ i}).Preconnected := by
    intro i
    have seteq : {w : I | w ≠ i} = {w : I | w ∉ ({i} : Finset I)} := by ext w; simp
    rw [seteq]
    exact (co {i} (by simp)).preconnected
  let a' : I := ⟨a,ai⟩
  let b' : I := ⟨b,bi⟩
  let c' : I := ⟨c,ci⟩
  obtain ⟨p,hp,hc⟩ := through_vertex conn singles
    (show a' ≠ b' from fun h => ab (congrArg Subtype.val h)) c'
  let phi : H →g G := ⟨Subtype.val,fun {_ _} h => h⟩
  refine ⟨p.map phi,hp.map Subtype.val_injective,?_,?_⟩
  · rw [Walk.support_map]; exact List.mem_map.mpr ⟨c',hc,rfl⟩
  · intro z hz
    rw [Walk.support_map] at hz
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hz
    exact w.property

private theorem matching_cut_endpoint_sum {n : ℕ} {G : SimpleGraph (Fin n)}
    (hG : IsBrace G) (conf : IsCycleConformal G) (hg : ∀ z, 4 ≤ (G.neighborSet z).ncard)
    {A B I W : Finset (Fin n)} (bip : G.IsBipartiteWith A B) (hw : W.card = 4)
    (out : ∀ t ∈ W, t ∉ I) (f : Fin n → Fin n) (inj : Set.InjOn f W)
    (edge : ∀ t ∈ W, f t ∈ I ∧ G.Adj t (f t))
    (cross : ∀ z ∈ I, ∀ t ∉ I, G.Adj z t → t ∈ W ∧ z = f t)
    {a b x y : Fin n} (ww : W = {a,b,x,y}) (ab : a ≠ b) :
    2 * (((A ∩ I).card : ℤ) - (B ∩ I).card) =
      (if f a ∈ A then (1:ℤ) else 0) - (if f a ∈ B then 1 else 0) +
      ((if f b ∈ A then 1 else 0) - (if f b ∈ B then 1 else 0)) := by
  classical
  have aw : a ∈ W := by simp [ww]
  have bw : b ∈ W := by simp [ww]
  have xw : x ∈ W := by simp [ww]
  have yw : y ∈ W := by simp [ww]
  have allterm {t} (tw : t ∈ W) : t = a ∨ t = b ∨ t = x ∨ t = y := by simpa [ww] using tw
  have inner : W.image f ⊆ I := by
    intro z hz; obtain ⟨t,tw,rfl⟩ := Finset.mem_image.mp hz; exact (edge t tw).1
  have iorder : 2 ≤ I.card := by
    have h := Finset.card_le_card inner
    rw [Finset.card_image_of_injOn inj,hw] at h
    omega
  have ow {t} (tw : t ∈ W) : t ∈ Iᶜ := Finset.mem_compl.mpr (out _ tw)
  have oorder : 2 ≤ (Iᶜ : Finset (Fin n)).card := by
    have h := Finset.card_le_card (show W ⊆ Iᶜ from fun _ w => ow w)
    omega
  have left := matching_shore_two_connected hG hg I W iorder (by omega)
    (fun z zi t to' e => (cross z zi t to' e).1) (fun z zi z' zi' t to' e e' =>
      (cross z zi t to' e).2.trans (cross z' zi' t to' e').2.symm)
  have right := matching_shore_two_connected hG hg Iᶜ (W.image f) oorder
    (by rw [Finset.card_image_of_injOn inj,hw])
    (fun z zo t to' e => by
      obtain ⟨zw,tf⟩ := cross t (by simpa using to') z (Finset.mem_compl.mp zo) e.symm
      exact Finset.mem_image.mpr ⟨z,zw,tf.symm⟩)
    (fun z zo z' zo' t to' e e' => by
      have ti : t ∈ I := by simpa using to'
      obtain ⟨zw,tf⟩ := cross t ti z (Finset.mem_compl.mp zo) e.symm
      obtain ⟨zw',tf'⟩ := cross t ti z' (Finset.mem_compl.mp zo') e'.symm
      exact inj zw zw' (tf.symm.trans tf'))
  obtain ⟨ai,ae⟩ := edge a aw
  obtain ⟨bi,be⟩ := edge b bw
  obtain ⟨p,hp,px,pi⟩ := in_shore_through left ai bi (edge x xw).1 (fun eq => ab (inj aw bw eq))
  obtain ⟨q,hq,qy,qo⟩ := in_shore_through right (ow bw) (ow aw) (ow yw) ab.symm
  have outside (z) (h : z ∈ q.support) : z ∉ I := Finset.mem_compl.mp (qo z h)
  obtain ⟨rim,hr,supp⟩ := rim_across_two_edges I ae be.symm ab p q hp hq pi outside
  have inside : I ∩ rim.support.toFinset = p.support.toFinset := by
    ext z
    constructor
    · intro h
      obtain ⟨zi,zr⟩ := Finset.mem_inter.mp h
      exact List.mem_toFinset.mpr (((supp z).mp (List.mem_toFinset.mp zr)).resolve_right
        (fun zq => outside z zq zi))
    · intro h
      have zp := List.mem_toFinset.mp h
      exact Finset.mem_inter.mpr ⟨pi z zp,List.mem_toFinset.mpr ((supp z).mpr (.inl zp))⟩
  by_contra mismatch
  apply isolated_path_mismatch hG bip mismatch p hp rim hr inside _ conf
  intro z zi zm t tm e
  by_contra ti
  obtain ⟨tw,zf⟩ := cross z zi t ti e
  rcases allterm tw with rfl|rfl|rfl|rfl
  · exact tm ((supp _).mpr (.inr q.end_mem_support))
  · exact tm ((supp _).mpr (.inr q.start_mem_support))
  · exact zm ((supp _).mpr (.inl (zf ▸ px)))
  · exact tm ((supp _).mpr (.inr qy))

private theorem matching_four_impossible {n : ℕ} {G : SimpleGraph (Fin n)}
    (hG : IsBrace G) (conf : IsCycleConformal G) (hg : ∀ z, 4 ≤ (G.neighborSet z).ncard)
    {I W : Finset (Fin n)} (hw : W.card = 4)
    (out : ∀ t ∈ W, t ∉ I) (f : Fin n → Fin n) (inj : Set.InjOn f W)
    (edge : ∀ t ∈ W, f t ∈ I ∧ G.Adj t (f t))
    (cross : ∀ z ∈ I, ∀ t ∉ I, G.Adj z t → t ∈ W ∧ z = f t) : False := by
  classical
  obtain ⟨A₀,B₀,hab⟩ := hG.2.1.exists_isBipartiteWith
  let A := A₀.toFinset
  let B := B₀.toFinset
  have bip : G.IsBipartiteWith (A : Set (Fin n)) B := by simpa [A,B] using hab
  have pair {P Q : Finset (Fin n)} (bp : G.IsBipartiteWith P Q)
      {a b : Fin n} (aw : a ∈ W) (bw : b ∈ W) (ab : a ≠ b) :
      2 * (((P ∩ I).card : ℤ) - (Q ∩ I).card) =
      (if f a ∈ P then (1:ℤ) else 0) - (if f a ∈ Q then 1 else 0) +
      ((if f b ∈ P then 1 else 0) - (if f b ∈ Q then 1 else 0)) := by
    have bw' : b ∈ W.erase a := Finset.mem_erase.mpr ⟨ab.symm,bw⟩
    have wc : ((W.erase a).erase b).card = 2 := by simp [Finset.card_erase_of_mem,bw',aw,hw]
    obtain ⟨x,y,_,ex⟩ := Finset.card_eq_two.mp wc
    have wx : W = {a,b,x,y} := by
      rw [← ex, Finset.insert_erase bw',Finset.insert_erase aw]
    exact matching_cut_endpoint_sum hG conf hg bp hw out f inj edge cross wx ab
  have colors (i) (iw : i ∈ W) : f i ∈ A ∨ f i ∈ B := by
    rcases bip.mem_of_adj (edge i iw).2 with h|h
    · exact .inr h.2
    · exact .inl h.2
  have eqclass {a b} (aw : a ∈ W) (bw : b ∈ W) (aa : f a ∈ A) (bb : f b ∈ B) : False := by
    have ab : a ≠ b := fun e => Set.disjoint_left.mp bip.disjoint aa (e ▸ bb)
    have card : 2 < W.card := by omega
    have card' := Finset.card_erase_of_mem aw
    obtain ⟨x,hx,xb⟩ := Finset.exists_mem_ne (s:=W.erase a) (by omega) b
    obtain ⟨xa,xw⟩ := Finset.mem_erase.mp hx
    have first := pair bip aw xw xa.symm
    have second := pair bip bw xw xb.symm
    have na : f a ∉ B := fun h => Set.disjoint_left.mp bip.disjoint aa h
    have nb : f b ∉ A := fun h => Set.disjoint_left.mp bip.disjoint h bb
    rw [if_pos aa,if_neg na] at first
    rw [if_neg nb,if_pos bb] at second
    omega
  have extension {u v a b : Fin n} (h : G.Adj u v) (k : G.Adj a b)
      (hua : u ≠ a) (hub : u ≠ b) (hva : v ≠ a) (hvb : v ≠ b) :
      ∃ P : G.Subgraph, P.IsPerfectMatching ∧ P.Adj u v ∧ P.Adj a b := by
    let M := G.subgraphOfAdj h
    let N := G.subgraphOfAdj k
    have hd : Disjoint M.verts N.verts := by
      simp only [M,N,subgraphOfAdj_verts,Set.disjoint_left,Set.mem_insert_iff,Set.mem_singleton_iff]
      grind
    have match' := (Subgraph.IsMatching.subgraphOfAdj h).sup (Subgraph.IsMatching.subgraphOfAdj k)
      (hd.mono M.support_subset_verts N.support_subset_verts)
    have small : (M ⊔ N).edgeSet.ncard ≤ 2 := by
      simpa [M,N,Subgraph.edgeSet_sup] using (Set.ncard_insert_le s(a,b) ({s(u,v)} : Set (Sym2 (Fin n))))
    obtain ⟨P,hP,sub⟩ := hG.2.2.2.2 (M ⊔ N) match' small
    exact ⟨P,hP,sub.2 (.inl (subgraphOfAdj_adj_self h)),sub.2 (.inr (subgraphOfAdj_adj_self k))⟩
  have mono {P Q : Finset (Fin n)} (bp : G.IsBipartiteWith P Q) (all : ∀ a ∈ W, f a ∈ P) : False := by
    obtain ⟨a,aw⟩ := Finset.card_pos.mp (by omega : 0 < W.card)
    obtain ⟨b,bw,ba⟩ := Finset.exists_mem_ne (s:=W) (by omega) a
    have fab : f a ≠ f b := fun e => ba (inj bw aw e.symm)
    have ai := (edge a aw).1
    have bi := (edge b bw).1
    have ab : a ≠ b := ba.symm
    have aq : f a ∉ Q := fun h => Set.disjoint_left.mp bp.disjoint (all a aw) h
    have bq : f b ∉ Q := fun h => Set.disjoint_left.mp bp.disjoint (all b bw) h
    have gap := pair bp aw bw ab
    rw [if_pos (all a aw),if_neg aq,if_pos (all b bw),if_neg bq] at gap
    obtain ⟨M,hm,ma,mb⟩ := extension (edge a aw).2 (edge b bw).2 ab
      (fun h => out a aw (h ▸ bi)) (fun h => out b bw (h ▸ ai)) fab
    let partner z := Classical.choose ((Subgraph.isPerfectMatching_iff.mp hm z).exists)
    have mp z : M.Adj z (partner z) := Classical.choose_spec ((Subgraph.isPerfectMatching_iff.mp hm z).exists)
    have inject : Function.Injective partner := fun u v he => hm.1.eq_of_adj_right (he ▸ mp u) (mp v)
    have maps : Set.MapsTo partner (↑(insert a (insert b (Q ∩ I))) : Set (Fin n)) (↑(P ∩ I)) := by
      intro z hz
      simp only [Finset.coe_insert, Set.mem_insert_iff] at hz
      rcases hz with rfl|rfl|zqi
      · rw [hm.1.eq_of_adj_left (mp _) ma]; exact Finset.mem_inter.mpr ⟨all _ aw,ai⟩
      · rw [hm.1.eq_of_adj_left (mp _) mb]; exact Finset.mem_inter.mpr ⟨all _ bw,bi⟩
      obtain ⟨zq,zi⟩ := Finset.mem_inter.mp zqi
      have ze := M.adj_sub (mp z)
      refine Finset.mem_inter.mpr ⟨bp.symm.mem_of_mem_adj zq ze,?_⟩
      by_contra ho
      obtain ⟨w,eq⟩ := cross z zi (partner z) ho ze
      exact Set.disjoint_left.mp bp.disjoint (eq ▸ all _ w) zq
    have card := Finset.card_le_card_of_injOn partner maps inject.injOn
    have ase : a ∉ Q ∩ I := fun h => out a aw (Finset.mem_inter.mp h).2
    have bse : b ∉ Q ∩ I := fun h => out b bw (Finset.mem_inter.mp h).2
    simp [Finset.card_insert_of_notMem,ab,ase,bse] at card
    omega
  by_cases h : ∃ a ∈ W, f a ∈ A
  · obtain ⟨a,aw,aa⟩ := h
    exact mono bip (fun b bw => (colors b bw).resolve_right (eqclass aw bw aa))
  · apply mono bip.symm
    intro b bw
    exact (colors b bw).resolve_left (fun ba => h ⟨b,bw,ba⟩)

private theorem shore_double {n : ℕ} {G : SimpleGraph (Fin n)} (hG : IsBrace G)
    (conf : IsCycleConformal G) (hg : ∀ z, 5 ≤ (G.neighborSet z).ncard)
    {I W : Finset (Fin n)} (hw : W.card = 4) (hi : I.Nonempty)
    (avoid : Disjoint I W) (proper : ∃ z, z ∉ I ∧ z ∉ W)
    (boundary : ∀ z ∈ I, ∀ t ∉ I, G.Adj z t → t ∈ W) :
    ∃ w ∈ W, ∃ x ∈ I, ∃ y ∈ I, x ≠ y ∧ G.Adj w x ∧ G.Adj w y := by
  classical
  have four z : 4 ≤ (G.neighborSet z).ncard := by have := hg z; omega
  have out (t) (tw : t ∈ W) : t ∉ I := fun ti => Finset.disjoint_left.mp avoid ti tw
  have outside (S : Finset (Fin n)) (s : S ⊆ I) :
      Disjoint S Iᶜ := Finset.disjoint_left.mpr (fun _ e o => Finset.mem_compl.mp o (s e))
  have order : 6 ≤ I.card := by
    obtain ⟨a,ai⟩ := hi
    have inner : ∃ b ∈ I, G.Adj a b := by
      by_contra! no
      have sub : (G.neighborSet a).toFinset ⊆ W := by
        intro z ze
        have e := Set.mem_toFinset.mp ze
        exact boundary a ai z (fun zi => no z zi e) e
      have h := Finset.card_le_card sub
      have l := hg a
      rw [Set.ncard_eq_toFinset_card'] at l
      omega
    obtain ⟨b,bi,e⟩ := inner
    obtain ⟨A,B,bip⟩ := hG.2.1.exists_isBipartiteWith
    have nd : Disjoint (G.neighborSet a).toFinset (G.neighborSet b).toFinset := by
      apply Finset.disjoint_left.mpr
      intro t ta tb
      have ea := Set.mem_toFinset.mp ta
      have eb := Set.mem_toFinset.mp tb
      rcases bip.mem_of_adj e with h|h
      · exact Set.disjoint_left.mp bip.disjoint (bip.symm.mem_of_mem_adj h.2 eb) (bip.mem_of_mem_adj h.1 ea)
      · exact Set.disjoint_left.mp bip.disjoint (bip.symm.mem_of_mem_adj h.1 ea) (bip.mem_of_mem_adj h.2 eb)
    have sub {v} (vi : v ∈ I) : (G.neighborSet v).toFinset ⊆ I ∪ W := by
      intro t e
      by_cases ti : t ∈ I
      · exact Finset.mem_union_left _ ti
      · exact Finset.mem_union_right _ (boundary v vi t ti (Set.mem_toFinset.mp e))
    have h := Finset.card_le_card (Finset.union_subset (sub ai) (sub bi))
    rw [Finset.card_union_of_disjoint nd,Finset.card_union_of_disjoint avoid] at h
    have la := hg a
    have lb := hg b
    rw [Set.ncard_eq_toFinset_card'] at la lb
    omega
  have touch (t) (tw : t ∈ W) : ∃ z ∈ I, G.Adj t z := by
    by_contra! no
    obtain ⟨v,vi,vw⟩ := proper
    let D := (I ∪ W.erase t)ᶜ
    have dv : v ∈ D := Finset.mem_compl.mpr (fun h => (Finset.mem_union.mp h).elim vi (fun e => vw (Finset.erase_subset _ _ e)))
    have di : Disjoint I D := Finset.disjoint_left.mpr (fun _ h d => Finset.mem_compl.mp d (Finset.mem_union_left _ h))
    have cover (x) : x ∈ I ∨ x ∈ D ∨ x ∈ W.erase t := by
      by_cases xi : x ∈ I
      · exact .inl xi
      by_cases xw : x ∈ W.erase t
      · exact .inr (.inr xw)
      exact .inr (.inl (Finset.mem_compl.mpr (fun e => (Finset.mem_union.mp e).elim xi xw)))
    have sep : ∀ a ∈ I, ∀ b ∈ D, ¬ G.Adj a b := by
      intro a ai b bd e
      have n := Finset.mem_compl.mp bd
      have bi := fun h => n (Finset.mem_union_left _ h)
      have bw := boundary a ai b bi e
      by_cases bt : b = t
      · exact no a ai (bt ▸ e.symm)
      · exact n (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨bt,bw⟩))
    have h := general_cut_size hG hi ⟨v,dv⟩ di cover sep four
    rw [Finset.card_erase_of_mem tw,hw] at h
    omega
  by_contra! fail
  have pick (t) : ∃ x : Fin n, t ∈ W → x ∈ I ∧ G.Adj t x := by
    by_cases tw : t ∈ W
    · obtain ⟨x,xi,e⟩ := touch _ tw
      exact ⟨x,fun _ => ⟨xi,e⟩⟩
    · exact ⟨t,fun w => (tw w).elim⟩
  choose f edges using pick
  have crossing : ∀ z ∈ I, ∀ t ∉ I, G.Adj z t → t ∈ W ∧ z = f t := by
    intro z zi t ti e
    have tw := boundary z zi t ti e
    refine ⟨tw,?_⟩
    by_contra ne
    exact fail t tw z zi (f t) (edges t tw).1 ne e.symm (edges t tw).2
  let F := W.image f
  have large : 4 ≤ F.card := by
    by_contra! small
    have hn : (I \ F).Nonempty := Finset.sdiff_nonempty_of_card_lt_card (by omega)
    have hc : ∀ v, v ∈ I \ F ∨ v ∈ Iᶜ ∨ v ∈ F := by
      intro v
      by_cases vf : v ∈ F
      · exact .inr (.inr vf)
      by_cases vi : v ∈ I
      · exact .inl (Finset.mem_sdiff.mpr ⟨vi,vf⟩)
      · exact .inr (.inl (Finset.mem_compl.mpr vi))
    have sep : ∀ a ∈ I \ F, ∀ b ∈ Iᶜ, ¬G.Adj a b := by
      intro a ai b bi e
      obtain ⟨aI,af⟩ := Finset.mem_sdiff.mp ai
      obtain ⟨bw,eq⟩ := crossing a aI b (Finset.mem_compl.mp bi) e
      exact af (Finset.mem_image.mpr ⟨b,bw,eq.symm⟩)
    obtain ⟨v,vi,_⟩ := proper
    exact (not_le.mpr small) (general_cut_size hG hn ⟨v,Finset.mem_compl.mpr vi⟩
      (outside _ Finset.sdiff_subset) hc sep four)
  have le := Finset.card_image_le (s:=W) (f:=f)
  have full : (W.image f).card = W.card := by change 4 ≤ (W.image f).card at large; omega
  exact matching_four_impossible hG conf four hw out f (Finset.card_image_iff.mp full) edges crossing
private theorem step_route {V : Type*} [Fintype V] {G : SimpleGraph V} {a b y z t : V}
    (p : G.Walk a b) (ps : p.IsPath) (py : y ∈ p.support) (e : G.Adj y z)
    (route : G.Walk z t) (pt : t ∈ p.support) (avoids : ∀ u ∈ route.support, u ≠ y) :
    ∃ q : G.Walk a b, q.IsPath ∧ z ∈ q.support := by
  classical
  by_cases pz : z ∈ p.support
  · exact ⟨p,ps,pz⟩
  obtain ⟨w,pw,r,rs,sub,first⟩ := first_touch route (fun x => x ∈ p.support) pt
  have yout : y ∉ r.support := fun h => avoids y (sub y h) rfl
  have wy : w ≠ y := avoids w (sub w r.end_mem_support)
  let det := Walk.cons e r
  have simple : det.IsPath := (Walk.cons_isPath_iff e r).mpr ⟨rs,yout⟩
  have hits : z ∈ det.support := List.mem_cons_of_mem _ r.start_mem_support
  have contact : ∀ u ∈ det.support, u ∈ p.support → u = y ∨ u = w := by
    intro u hu up
    rcases List.mem_cons.mp hu with h|h
    · exact .inl h
    · exact .inr (first u h up)
  have distinct : p.support.idxOf y ≠ p.support.idxOf w := by
    intro eq
    exact wy ((List.idxOf_inj py).mp eq).symm
  rcases lt_or_gt_of_ne distinct with lt|gt
  · obtain ⟨q,qq,_,zz⟩ := detour p ps py pw py lt (.inl le_rfl) det simple hits contact
    exact ⟨q,qq,zz⟩
  · have rev : ∀ u ∈ det.reverse.support, u ∈ p.support → u = w ∨ u = y := by
      intro u h h'
      exact (contact u (by simpa using h) h').symm
    obtain ⟨q,qq,_,zz⟩ := detour p ps pw py pw gt (.inl le_rfl) det.reverse simple.reverse
      (by simpa using hits) rev
    exact ⟨q,qq,zz⟩

private theorem through_two_survivors {V : Type*} [Fintype V] {G : SimpleGraph V}
    {a b x : V} (xa : x ≠ a) (xb : x ≠ b) (ab : a ≠ b)
    (survive : ∀ y (xy : x ≠ y), ∃ t : {z : V // z ≠ y}, (t.val = a ∨ t.val = b) ∧
      (G.induce {z | z ≠ y}).Reachable ⟨x,xy⟩ t) :
    ∃ p : G.Walk a b, p.IsPath ∧ x ∈ p.support := by
  classical
  have lift {y : V} (u v : {z : V // z ≠ y}) (r : (G.induce {z | z ≠ y}).Reachable u v) :
      ∃ w : G.Walk u.val v.val, ∀ z ∈ w.support, z ≠ y := by
    obtain ⟨w⟩ := r
    let hom : G.induce {z | z ≠ y} →g G := ⟨Subtype.val,fun {_ _} h => h⟩
    refine ⟨w.map hom,?_⟩
    intro z hz
    rw [Walk.support_map] at hz
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hz
    exact z.property
  have ax : G.Reachable a x := by
    obtain ⟨t,h,r⟩ := survive b xb
    obtain ⟨w,_⟩ := lift _ _ r
    exact (h.resolve_right t.property) ▸ ⟨w.reverse⟩
  have xb' : G.Reachable x b := by
    obtain ⟨t,h,r⟩ := survive a xa
    obtain ⟨w,_⟩ := lift _ _ r
    exact (h.resolve_left t.property) ▸ ⟨w⟩
  have along {y : V} (tail : G.Walk y x) (st : tail.IsPath)
      (mark : ∃ p : G.Walk a b, p.IsPath ∧ y ∈ p.support) :
      ∃ p : G.Walk a b, p.IsPath ∧ x ∈ p.support := by
    induction tail with
    | nil => exact mark
    | @cons y z t e tail ih =>
      obtain ⟨ts,ny⟩ := (Walk.cons_isPath_iff e tail).mp st
      obtain ⟨p,ps,yp⟩ := mark
      have neq : t ≠ y := fun eq => ny (eq ▸ tail.end_mem_support)
      obtain ⟨endp,which,hpath⟩ := survive y neq
      obtain ⟨going,avoids⟩ := lift _ _ hpath
      let route := tail.append going
      have nroute (v : V) (vhit : v ∈ route.support) : v ≠ y := by
        rcases (Walk.mem_support_append_iff _ _).mp vhit with vt|vg
        · exact fun eq => ny (eq ▸ vt)
        · exact avoids v vg
      have target : endp.val ∈ p.support := which.elim
        (fun h => h ▸ p.start_mem_support) (fun h => h ▸ p.end_mem_support)
      have newMark := step_route p ps yp e route target nroute
      apply ih <;> assumption
  obtain ⟨base⟩ := ax.trans xb'
  obtain ⟨toX⟩ := ax
  exact along toX.toPath.val toX.toPath.property ⟨base.toPath.val,base.toPath.property,base.toPath.val.start_mem_support⟩

private theorem high_shore_path {n : ℕ} {G : SimpleGraph (Fin n)}
    (connected : ∀ Z : Finset (Fin n), Z.card ≤ 3 → (G.induce {v | v ∉ Z}).Connected)
    {I W : Finset (Fin n)} (hw : W.card = 4) (out : ∀ t ∈ W, t ∉ I)
    (boundary : ∀ z ∈ I, ∀ t ∉ I, G.Adj z t → t ∈ W)
    {b u v : Fin n} (bw : b ∈ W) (uw : u ∈ W) (vw : v ∈ W)
    (bu : b ≠ u) (bv : b ≠ v) (uv : u ≠ v)
    (high : ∃ c ∈ I, ∃ d ∈ I, c ≠ d ∧ G.Adj b c ∧ G.Adj b d) :
    ∃ p : G.Walk u v, p.IsPath ∧ b ∈ p.support ∧
      ∀ z ∈ p.support, z ∈ I ∨ z = u ∨ z = v ∨ z = b := by
  classical
  let S : Set (Fin n) := {z | z ∈ I ∨ z = u ∨ z = v ∨ z = b}
  let H := G.induce S
  let U : S := ⟨u,.inr (.inl rfl)⟩
  let V : S := ⟨v,.inr (.inr (.inl rfl))⟩
  let B : S := ⟨b,.inr (.inr (.inr rfl))⟩
  have bU : B ≠ U := fun e => bu (congrArg Subtype.val e)
  have bV : B ≠ V := fun e => bv (congrArg Subtype.val e)
  have UV : U ≠ V := fun e => uv (congrArg Subtype.val e)
  have survive (y : S) (ne : B ≠ y) : ∃ t : {z : S // z ≠ y},
      (t.val = U ∨ t.val = V) ∧ (H.induce {z | z ≠ y}).Reachable ⟨B,ne⟩ t := by
    obtain ⟨c,ci,d,di,cd,bc,bd⟩ := high
    have adj : ∃ i ∈ I, i ≠ y.val ∧ G.Adj b i := by
      by_cases cy : c = y.val
      · exact ⟨d,di,fun dy => cd (cy.trans dy.symm),bd⟩
      · exact ⟨c,ci,cy,bc⟩
    obtain ⟨i,ii,iy,bi⟩ := adj
    let T := W \ {u,v}
    let Z := insert y.val T
    have sub : {u,v} ⊆ W := by intro z h; simp only [Finset.mem_insert,Finset.mem_singleton] at h;rcases h with rfl|rfl <;> assumption
    have size : Z.card ≤ 3 := by
      have c := Finset.card_insert_le y.val T
      have e := Finset.card_sdiff_add_card_eq_card sub
      rw [Finset.card_pair uv,hw] at e
      change (insert y.val T).card ≤ 3
      change T.card + 2 = 4 at e
      omega
    have iz : i ∉ Z := by
      intro h
      rcases Finset.mem_insert.mp h with ie|it
      · exact iy ie
      · exact out i (Finset.mem_sdiff.mp it).1 ii
    have choice : ∃ j : Fin n, (j = u ∨ j = v) ∧ j ≠ y.val := by
      by_cases uy : u = y.val
      · exact ⟨v,.inr rfl,fun ve => uv (uy.trans ve.symm)⟩
      · exact ⟨u,.inl rfl,uy⟩
    obtain ⟨j,jt,jy⟩ := choice
    have jp : j ∈ ({u,v} : Finset _) := by simpa using jt
    have jz : j ∉ Z := fun h => (Finset.mem_insert.mp h).elim jy (fun e => (Finset.mem_sdiff.mp e).2 jp)
    obtain ⟨w⟩ := (connected Z size).preconnected ⟨i,iz⟩ ⟨j,jz⟩
    let hom : G.induce {z | z ∉ Z} →g G := ⟨Subtype.val,fun {_ _} e => e⟩
    let walk := w.map hom
    have avoid (z) (h : z ∈ walk.support) : z ∉ Z := by
      rw [Walk.support_map] at h
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp h
      exact v.property
    obtain ⟨t,to',r,_,ins,first⟩ := first_touch walk (fun x => x ∉ I) (out j (sub jp))
    have tr := avoid t (ins t r.end_mem_support)
    obtain ⟨e,he,ein,eout⟩ := r.exists_boundary_dart (↑I : Set (Fin n)) ii to'
    have endt : e.snd = t := first e.snd (r.dart_snd_mem_support_of_mem_darts he) eout
    have tw : t ∈ W := endt ▸ boundary _ ein _ eout e.adj
    have tp : t ∈ ({u,v} : Finset _) := by
      by_contra h
      exact tr (Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨tw,h⟩))
    have tt : t = u ∨ t = v := by simpa using tp
    have ts : t ∈ S := tt.elim (fun h => .inr (.inl h)) (fun h => .inr (.inr (.inl h)))
    have ty : (⟨t,ts⟩ : S) ≠ y := fun h => tr (Finset.mem_insert.mpr (.inl (congrArg Subtype.val h)))
    let route := Walk.cons bi r
    have region (z) (h : z ∈ route.support) : z ∈ S := by
      rcases List.mem_cons.mp h with rfl|h
      · exact B.property
      by_cases zi : z ∈ I
      · exact .inl zi
      · exact (first z h zi) ▸ ts
    let within := route.induce S region
    have avoids (z : S) (hz : z ∈ within.support) : z ≠ y := by
      have raw : z.val ∈ route.support := by
        rw [Walk.support_induce] at hz
        exact (List.mem_attachWith _ _).mp hz
      rcases List.mem_cons.mp raw with eq|hit
      · exact fun h => ne (Subtype.ext (eq.symm.trans (congrArg Subtype.val h)))
      · exact fun h => avoid _ (ins _ hit) (Finset.mem_insert.mpr (.inl (congrArg Subtype.val h)))
    refine ⟨⟨⟨t,ts⟩,ty⟩,tt.imp (fun e => Subtype.ext e) (fun e => Subtype.ext e),?_⟩
    exact ⟨within.induce {z | z ≠ y} avoids⟩
  obtain ⟨p,ps,bp⟩ := through_two_survivors (G:=H) bU bV UV survive
  let phi : H →g G := ⟨Subtype.val,fun {_ _} e => e⟩
  refine ⟨p.map phi,ps.map Subtype.val_injective,?_,?_⟩
  · rw [Walk.support_map];exact List.mem_map.mpr ⟨B,bp,rfl⟩
  · intro z h;rw [Walk.support_map] at h;obtain ⟨j,_,rfl⟩ := List.mem_map.mp h;exact j.property

private theorem length_three {V : Type*} {a b x : V} (l : List V)
    (ab : a ≠ b) (xa : x ≠ a) (xb : x ≠ b)
    (ha : a ∈ l) (hb : b ∈ l) (hx : x ∈ l) : 3 ≤ l.length := by
  classical
  have sub : ({x,a,b} : Finset V) ⊆ l.toFinset := by
    intro t h
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl|rfl <;> simp [*]
  have three : ({x,a,b} : Finset V).card = 3 := by simp [Finset.card_insert_of_notMem,xa,xb,ab]
  exact three ▸ (Finset.card_le_card sub).trans (List.toFinset_card_le l)

private theorem four_cut_shore_balance {n : ℕ} {G : SimpleGraph (Fin n)} (hG : IsBrace G)
  {C D W A B : Finset (Fin n)} (side : C.Nonempty ∧ D.Nonempty ∧ Disjoint C D ∧ Disjoint C W ∧ Disjoint D W ∧ (∀ z, z ∈ C ∨ z ∈ D ∨ z ∈ W) ∧ (∀ z ∈ C, ∀ t ∈ D, ¬ G.Adj z t)) (hw : W.card = 4)
  (hdeg : ∀ i, 5 ≤ (G.neighborSet i).ncard) (hAB : G.IsBipartiteWith A B) :
  (A ∩ C).card + 2 = (B ∩ C).card + (B ∩ W).card ∧
  (B ∩ C).card + 2 = (A ∩ C).card + (A ∩ W).card := by
  classical
  obtain ⟨hc,hd,hCD,_,_,hcover,hsep⟩ := side
  let neighbors {V : Type} [Fintype V] (G : SimpleGraph V)
      (X : Finset V) : Finset V := by
    classical
    exact Finset.univ.filter fun y => ∃ x ∈ X, G.Adj x y

  have mem_neighbors {V : Type} [Fintype V] {G : SimpleGraph V}
      {X : Finset V} {y : V} : y ∈ neighbors G X ↔ ∃ x ∈ X, G.Adj x y := by
    classical
    simp [neighbors]

  have disjoint_boundary {V : Type} {G : SimpleGraph V} (S : Set V) (v₀ : V)
      (hc : ∀ z : V, (G.induce {w | w ≠ z}).Connected)
      (hin : ∀ z : V, ∃ x ∈ S, x ≠ z) (hout : ∀ z : V, ∃ y ∉ S, y ≠ z) :
      ∃ u ∈ S, ∃ v ∉ S, ∃ a ∈ S, ∃ b ∉ S,
        u ≠ a ∧ v ≠ b ∧ G.Adj u v ∧ G.Adj a b := by
    have cross (z : V) : ∃ u ∈ S, ∃ v ∉ S, G.Adj u v ∧ u ≠ z ∧ v ≠ z := by
      obtain ⟨x,hx,hxz⟩ := hin z
      obtain ⟨y,hy,hyz⟩ := hout z
      obtain ⟨p⟩ := (hc z).preconnected (⟨x,hxz⟩ : {w : V // w ≠ z}) ⟨y,hyz⟩
      obtain ⟨d,_,hf,ht⟩ := p.exists_boundary_dart (Subtype.val ⁻¹' S) hx hy
      exact ⟨d.fst.val,hf,d.snd.val,ht,d.adj,d.fst.property,d.snd.property⟩
    obtain ⟨u,hu,v,hv,huv,_,_⟩ := cross v₀
    obtain ⟨a,ha,b,hb,hab,hau,_⟩ := cross u
    by_cases hvb : v = b
    · subst b
      obtain ⟨r,hr,s,hs,hrs,_,hsv⟩ := cross v
      by_cases hur : u = r
      · subst r
        exact ⟨a,ha,v,hv,u,hu,s,hs,hau,hsv.symm,hab,hrs⟩
      · exact ⟨u,hu,v,hv,r,hr,s,hs,hur,hsv.symm,huv,hrs⟩
    · exact ⟨u,hu,v,hv,a,ha,b,hb,hau.symm,hvb,huv,hab⟩

  have extend_two {n : ℕ} {G : SimpleGraph (Fin n)} (hG : IsBrace G)
      {u v a b : Fin n} (h : G.Adj u v) (k : G.Adj a b)
      (hua : u ≠ a) (hub : u ≠ b) (hva : v ≠ a) (hvb : v ≠ b) :
      ∃ P : G.Subgraph, P.IsPerfectMatching ∧ P.Adj u v ∧ P.Adj a b := by
    classical
    let M := G.subgraphOfAdj h
    let N := G.subgraphOfAdj k
    have hdis : Disjoint M.verts N.verts := by
      simp only [M,N,subgraphOfAdj_verts,Set.disjoint_left,Set.mem_insert_iff,
        Set.mem_singleton_iff]
      grind
    have hm := (Subgraph.IsMatching.subgraphOfAdj h).sup
        (Subgraph.IsMatching.subgraphOfAdj k)
        (hdis.mono M.support_subset_verts N.support_subset_verts)
    have hcard : (M ⊔ N).edgeSet.ncard ≤ 2 := by
      simpa [M,N,Subgraph.edgeSet_sup] using
        (Set.ncard_insert_le s(a,b) ({s(u,v)} : Set (Sym2 (Fin n))))
    obtain ⟨P,hP,hsub⟩ := hG.2.2.2.2 (M ⊔ N) hm hcard
    exact ⟨P,hP,hsub.2 (Or.inl (subgraphOfAdj_adj_self h)),
      hsub.2 (Or.inr (subgraphOfAdj_adj_self k))⟩

  have surplus_of_matching {V : Type} [Fintype V] {G : SimpleGraph V}
      {P : G.Subgraph} (hP : P.IsPerfectMatching) (X : Finset V)
      {a b r s : V} (ha : a ∉ X) (hb : b ∉ X) (hne : a ≠ b)
      (har : P.Adj a r) (hbs : P.Adj b s)
      (hr : r ∈ neighbors G X) (hs : s ∈ neighbors G X) :
      X.card + 2 ≤ (neighbors G X).card := by
    classical
    let f (v : V) := Classical.choose ((Subgraph.isPerfectMatching_iff.mp hP v).exists)
    have hf (v : V) : P.Adj v (f v) :=
      Classical.choose_spec ((Subgraph.isPerfectMatching_iff.mp hP v).exists)
    have finj : Function.Injective f := by
      intro u v huv
      exact hP.1.eq_of_adj_right (huv ▸ hf u) (hf v)
    have hmaps : Set.MapsTo f (↑(insert a (insert b X)) : Set V) (↑(neighbors G X)) := by
      intro z hz
      simp only [Finset.coe_insert, Set.mem_insert_iff] at hz
      rcases hz with rfl | rfl | hX
      · exact hP.1.eq_of_adj_left (hf _) har ▸ hr
      · exact hP.1.eq_of_adj_left (hf _) hbs ▸ hs
      · exact mem_neighbors.mpr ⟨z,hX,P.adj_sub (hf z)⟩
    have hc := Finset.card_le_card_of_injOn f hmaps finj.injOn
    simp [Finset.card_insert_of_notMem,hne,ha,hb] at hc
    omega

  have brace_hall_surplus {n : ℕ} {G : SimpleGraph (Fin n)} (hG : IsBrace G)
      {A B : Finset (Fin n)} (hAB : G.IsBipartiteWith A B)
      {X : Finset (Fin n)} (hX : X.Nonempty) (hXA : X ⊆ A)
      (hsize : X.card + 2 ≤ A.card) : X.card + 2 ≤ (neighbors G X).card := by
    classical
    obtain ⟨x,hx⟩ := hX
    have hn : 4 ≤ n := hG.1
    have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
    obtain ⟨y,hxy⟩ := hG.2.2.1.preconnected.exists_adj_of_nontrivial x
    let T := neighbors G X
    let U := (↑(X ∪ T) : Set (Fin n))
    have hTy {z} (hz : z ∈ T) : z ∈ B := by
      obtain ⟨q,hq,hqz⟩ := mem_neighbors.mp hz
      exact hAB.mem_of_mem_adj (hXA hq) hqz
    have hy : y ∈ T := mem_neighbors.mpr ⟨x,hx,hxy⟩
    have hU {z} : z ∈ U ↔ z ∈ X ∨ z ∈ T := Finset.mem_union
    have hin (z : Fin n) : ∃ v ∈ U, v ≠ z := by
      by_cases hxz : x = z
      · exact ⟨y,hU.mpr (.inr hy),hxz ▸ hxy.ne.symm⟩
      · exact ⟨x,hU.mpr (.inl hx),hxz⟩
    have hout (z : Fin n) : ∃ v ∉ U, v ≠ z := by
      have hc := Finset.card_sdiff_add_card_eq_card hXA
      obtain ⟨v,hv,hvz⟩ := Finset.exists_mem_ne (s:= A \ X) (by omega) z
      obtain ⟨hvA,hvX⟩ := Finset.mem_sdiff.mp hv
      exact ⟨v, fun h => (hU.mp h).elim hvX (fun ht => Set.disjoint_left.mp hAB.disjoint hvA (hTy ht)), hvz⟩
    obtain ⟨u,hu,v,hv,a,ha,b,hb,hua,hvb,huv,hab⟩ :=
      disjoint_boundary U x hG.2.2.2.1 hin hout
    have hit {i j} (hi : i ∈ U) (hj : j ∉ U) (hij : G.Adj i j) : i ∈ T := by
      rcases hU.mp hi with h | h
      · exact (hj (hU.mpr (.inr (mem_neighbors.mpr ⟨i,h,hij⟩)))).elim
      · exact h
    obtain ⟨P,hP,huv',hab'⟩ := extend_two hG huv hab hua (fun he => hb (he ▸ hu))
      (fun he => hv (he ▸ ha)) hvb
    exact surplus_of_matching hP X (fun h => hv (hU.mpr (.inl h)))
      (fun h => hb (hU.mpr (.inl h))) hvb huv'.symm hab'.symm
      (hit hu hv huv) (hit ha hb hab)

  have cut_shore_internal_edge {V : Type} [Fintype V] {G : SimpleGraph V} {C D W : Finset V} (hc : C.Nonempty)
      (hcover : ∀ z, z ∈ C ∨ z ∈ D ∨ z ∈ W)
      (hsep : ∀ u ∈ C, ∀ v ∈ D, ¬ G.Adj u v)
      (hdeg : ∀ u, W.card < (G.neighborSet u).ncard) :
      ∃ u ∈ C, ∃ v ∈ C, G.Adj u v := by
    classical
    obtain ⟨u,hu⟩ := hc
    by_contra! hno
    have sub : (G.neighborSet u).toFinset ⊆ W := by
      intro v hv
      have hadj : G.Adj u v := Set.mem_toFinset.mp hv
      rcases hcover v with hc | hd | hw
      · exact (hno u hu v hc hadj).elim
      · exact (hsep u hu v hd hadj).elim
      · exact hw
    have h := Finset.card_le_card sub
    have hd := hdeg u
    rw [Set.ncard_eq_toFinset_card'] at hd
    omega

  have brace_shore {n : ℕ} {G : SimpleGraph (Fin n)} (hG : IsBrace G)
      {A B : Finset (Fin n)} (hAB : G.IsBipartiteWith A B)
      {C D W : Finset (Fin n)} (_hCD : Disjoint C D)
      (hcover : ∀ z, z ∈ C ∨ z ∈ D ∨ z ∈ W)
      (hsep : ∀ u ∈ C, ∀ v ∈ D, ¬ G.Adj u v)
      (hC : (A ∩ C).Nonempty) (hD : (B ∩ D).Nonempty)
      (hdeg : ∀ u, 2 ≤ (G.neighborSet u).ncard) :
      (A ∩ C).card + 2 ≤ (B ∩ C).card + (B ∩ W).card := by
    classical
    obtain ⟨z,hz⟩ := hD
    obtain ⟨hzB,hzD⟩ := Finset.mem_inter.mp hz
    have hnsub : (G.neighborSet z).toFinset ⊆ A \ (A ∩ C) := by
      intro v hv
      have hadj : G.Adj z v := Set.mem_toFinset.mp hv
      refine Finset.mem_sdiff.mpr ⟨hAB.symm.mem_of_mem_adj hzB hadj, ?_⟩
      intro hv'
      exact hsep _ (Finset.mem_inter.mp hv').2 _ hzD hadj.symm
    have hle := Finset.card_le_card hnsub
    have hdz := hdeg z
    rw [Set.ncard_eq_toFinset_card'] at hdz
    have hsum := Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_left (s₁:=A) (s₂:=C))
    have hall := brace_hall_surplus hG hAB hC Finset.inter_subset_left (by omega)
    have hneighbors : neighbors G (A ∩ C) ⊆ (B ∩ C) ∪ (B ∩ W) := by
      intro v hv
      obtain ⟨u,hu,hadj⟩ := mem_neighbors.mp hv
      obtain ⟨huA,huC⟩ := Finset.mem_inter.mp hu
      have hvB := hAB.mem_of_mem_adj huA hadj
      rcases hcover v with hc | hd | hw
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hvB,hc⟩)
      · exact (hsep u huC v hd hadj).elim
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hvB,hw⟩)
    exact hall.trans ((Finset.card_le_card hneighbors).trans (Finset.card_union_le _ _))

  have hmargin z : W.card < (G.neighborSet z).ncard := by have := hdeg z; omega
  obtain ⟨u,hu,v,hv,huv⟩ := cut_shore_internal_edge hc hcover hsep hmargin
  obtain ⟨r,hr,z,hz,hrz⟩ := cut_shore_internal_edge hd (C:=D) (D:=C) (W:=W)
    (fun i => by rcases hcover i with hc|hd|hw <;> tauto)
    (fun x hx y hy hadj => hsep y hy x hx hadj.symm) hmargin
  have colors {E : Finset (Fin n)} {i j : Fin n} (hi : i ∈ E) (hj : j ∈ E)
      (he : G.Adj i j) : (A ∩ E).Nonempty ∧ (B ∩ E).Nonempty := by
    rcases hAB.mem_of_adj he with ⟨ha,hb⟩|⟨hb,ha⟩
    · exact ⟨⟨_,Finset.mem_inter.mpr ⟨ha,hi⟩⟩,⟨_,Finset.mem_inter.mpr ⟨hb,hj⟩⟩⟩
    · exact ⟨⟨_,Finset.mem_inter.mpr ⟨ha,hj⟩⟩,⟨_,Finset.mem_inter.mpr ⟨hb,hi⟩⟩⟩
  obtain ⟨ca,cb⟩ := colors hu hv huv
  obtain ⟨da,db⟩ := colors hr hz hrz
  have hm i : 2 ≤ (G.neighborSet i).ncard := by have := hdeg i; omega
  have h1 := brace_shore hG hAB hCD hcover hsep ca db hm
  have h2 := brace_shore hG hAB.symm hCD hcover hsep cb da hm
  have dis : Disjoint (A ∩ W) (B ∩ W) := by
    apply Finset.disjoint_left.mpr
    intro i ha hb
    exact Set.disjoint_left.mp hAB.disjoint (Finset.mem_inter.mp ha).1 (Finset.mem_inter.mp hb).1
  have sub : (A ∩ W) ∪ (B ∩ W) ⊆ W :=
    Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
  have hle := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint dis] at hle
  omega
private theorem opposite_high_obstruction {n : ℕ} {G : SimpleGraph (Fin n)} (hG : IsBrace G)
    (hg : ∀ i, 5 ≤ (G.neighborSet i).ncard) {C D W A B : Finset (Fin n)}
    (s : C.Nonempty ∧ D.Nonempty ∧ Disjoint C D ∧ Disjoint C W ∧ Disjoint D W ∧ (∀ z, z ∈ C ∨ z ∈ D ∨ z ∈ W) ∧ (∀ z ∈ C, ∀ t ∈ D, ¬ G.Adj z t)) (hw : W.card = 4) (hab : G.IsBipartiteWith A B)
    (conn : ∀ W : Finset (Fin n), W.card ≤ 3 → (G.induce {v | v ∉ W}).Connected)
    {a b u v : Fin n} (allW : W = {a,b,u,v}) (av : a ≠ v) (au : a ≠ u)
    (bv : b ≠ v) (bu : b ≠ u) (uv : u ≠ v) (aA : a ∈ A) (bB : b ∈ B)
    (highC : ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ G.Adj b x ∧ G.Adj b y) (highD : ∃ x ∈ D, ∃ y ∈ D, x ≠ y ∧ G.Adj a x ∧ G.Adj a y) :
    ¬IsCycleConformal G := by
  classical
  obtain ⟨cn,dn,cd,cw,dw,cov,sep⟩ := s
  have side' : C.Nonempty ∧ D.Nonempty ∧ Disjoint C D ∧ Disjoint C W ∧ Disjoint D W ∧ (∀ z, z ∈ C ∨ z ∈ D ∨ z ∈ W) ∧ (∀ z ∈ C, ∀ t ∈ D, ¬ G.Adj z t) := ⟨cn,dn,cd,cw,dw,cov,sep⟩
  have oc (t) (h : t ∈ W) : t ∉ C := fun ci => Finset.disjoint_left.mp cw ci h
  have od (t) (h : t ∈ W) : t ∉ D := fun di => Finset.disjoint_left.mp dw di h
  have bc : ∀ z ∈ C, ∀ t ∉ C, G.Adj z t → t ∈ W := by
    intro z zc t tc e
    exact ((cov t).resolve_left tc).resolve_left (fun td => sep z zc t td e)
  have bd : ∀ z ∈ D, ∀ t ∉ D, G.Adj z t → t ∈ W := by
    intro z zd t td e
    exact ((cov t).resolve_left (fun tc => sep t tc z zd e.symm)).resolve_left td
  let colorSign {V : Type} [DecidableEq V] (A B : Finset V) (x : V) : ℤ :=
    (if x ∈ A then 1 else 0) - (if x ∈ B then 1 else 0)

  have colorSign_A {V : Type} [DecidableEq V] {G : SimpleGraph V}
      {A B : Finset V} (ab : G.IsBipartiteWith A B) {x : V} (hx : x ∈ A) :
      colorSign A B x = 1 := by
    have notB : x ∉ B := Set.disjoint_left.mp ab.disjoint hx
    simp [colorSign,hx,notB]

  have colorSign_B {V : Type} [DecidableEq V] {G : SimpleGraph V}
      {A B : Finset V} (ab : G.IsBipartiteWith A B) {x : V} (hx : x ∈ B) :
      colorSign A B x = -1 := by
    have notA : x ∉ A := Set.disjoint_left.mp ab.disjoint.symm hx
    simp [colorSign,hx,notA]

  have sign_sum {V : Type} [DecidableEq V] (A B S : Finset V) :
      ∑ x ∈ S, colorSign A B x = ((A ∩ S).card : ℤ) - (B ∩ S).card := by
    simp [colorSign,Finset.sum_sub_distrib,Finset.inter_comm]

  have alternating_path {V : Type} [DecidableEq V] {G : SimpleGraph V}
      {A B : Finset V} (ab : G.IsBipartiteWith A B) {x y : V} (p : G.Walk x y) (hp : p.IsPath) :
      2 * (∑ z ∈ p.support.toFinset, colorSign A B z) = colorSign A B x + colorSign A B y := by
    induction p with
    | nil => simp; ring
    | @cons u v w e p ih =>
      have himp := (Walk.cons_isPath_iff e p).mp hp
      have z := ih himp.1
      have hz : u ∉ p.support.toFinset := by simpa using himp.2
      have opp : colorSign A B u + colorSign A B v = 0 := by
        rcases ab.mem_of_adj e with ⟨h1,h2⟩|⟨h1,h2⟩
        · rw [colorSign_A ab h1,colorSign_B ab h2]; norm_num
        · rw [colorSign_B ab h1,colorSign_A ab h2]; norm_num
      rw [Walk.support_cons,List.toFinset_cons,Finset.sum_insert hz]
      omega

  let S : Finset (Fin n) := {b,u,v}
  have ab : a ≠ b := fun he => Set.disjoint_left.mp hab.disjoint (he ▸ aA) bB
  have aw : a ∈ W := by simp [allW]
  have bw : b ∈ W := by simp [allW]
  have uw : u ∈ W := by simp [allW]
  have vw : v ∈ W := by simp [allW]
  have sub : S ⊆ W := by rw [allW]; exact Finset.subset_insert _ _
  have ca {z} (hz : z ∈ C) : z ∉ W := Finset.disjoint_left.mp cw hz
  have da {z} (hz : z ∈ D) : z ∉ W := Finset.disjoint_left.mp dw hz
  obtain ⟨p,ps,pb,pc⟩ := high_shore_path conn hw oc bc bw uw vw bu bv uv highC
  obtain ⟨r,rs,ra,rd⟩ := high_shore_path conn hw od bd aw vw uw av au uv.symm highD
  let circ := p.append r
  have member {z} : z ∈ circ.support ↔ z ∈ p.support ∨ z ∈ r.support :=
    Walk.mem_support_append_iff _ _
  have endpoints {z} (hpz : z ∈ p.support) (hrz : z ∈ r.support) : z = u ∨ z = v := by
    rcases pc z hpz with hc|hu|hv|hb
    · rcases rd z hrz with hd|rfl|rfl|rfl
      · exact (Finset.disjoint_left.mp cd hc hd).elim
      · exact .inr rfl
      · exact .inl rfl
      · exact (ca hc aw).elim
    · exact .inl hu
    · exact .inr hv
    · subst z
      rcases rd b hrz with hd|h|h|h
      · exact (da hd bw).elim
      · exact .inr h
      · exact .inl h
      · exact (ab h.symm).elim
  have pr : p.support.tail.Disjoint r.support.tail := by
    intro z hz ht
    rcases endpoints (List.tail_subset _ hz) (List.tail_subset _ ht) with rfl|rfl
    · have nod := ps.support_nodup
      rw [← p.cons_tail_support,List.nodup_cons] at nod
      exact nod.1 hz
    · have nod := rs.support_nodup
      rw [← r.cons_tail_support,List.nodup_cons] at nod
      exact nod.1 ht
  have sz := length_three p.support uv bu bv p.start_mem_support p.end_mem_support pb
  rw [Walk.length_support] at sz
  have cyc : circ.IsCycle := ps.isCycle_append rs pr (.inl (by omega))
  have cover : W ⊆ circ.support.toFinset := by
    intro z hz
    rw [allW] at hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    apply List.mem_toFinset.mpr
    apply member.mpr
    rcases hz with rfl|rfl|rfl|rfl
    · exact .inr ra
    · exact .inl pb
    · exact .inl p.start_mem_support
    · exact .inl p.end_mem_support
  let F := C ∩ circ.support.toFinset
  have splitP : p.support.toFinset = F ∪ S := by
    ext z
    simp only [List.mem_toFinset,Finset.mem_union]
    constructor
    · intro hz
      rcases pc z hz with hc|rfl|rfl|rfl
      · exact .inl (Finset.mem_inter.mpr ⟨hc,List.mem_toFinset.mpr (member.mpr (.inl hz))⟩)
      all_goals exact .inr (by simp [S])
    · rintro (hf|hs)
      · obtain ⟨hc,hev⟩ := Finset.mem_inter.mp hf
        rcases member.mp (List.mem_toFinset.mp hev) with h|h
        · exact h
        · rcases rd z h with hd|rfl|rfl|rfl
          · exact (Finset.disjoint_left.mp cd hc hd).elim
          · exact p.end_mem_support
          · exact p.start_mem_support
          · exact (ca hc aw).elim
      · simp only [S,Finset.mem_insert,Finset.mem_singleton] at hs
        rcases hs with rfl|rfl|rfl
        · exact pb
        · exact p.start_mem_support
        · exact p.end_mem_support
  have dis : Disjoint F S := cw.mono Finset.inter_subset_left sub
  let w := colorSign A B
  have palt := alternating_path hab p ps
  rw [splitP,Finset.sum_union dis] at palt
  change 2 * ((∑ i ∈ F, w i) + ∑ i ∈ S, w i) = w u + w v at palt
  have sumS : ∑ i ∈ S, w i = w b + w u + w v := by
    simp [S,bu,bv,uv,add_assoc]
  have aout : a ∉ S := by simp [S,ab,au,av]
  have sumW : ∑ i ∈ W, w i = w a + ∑ i ∈ S, w i := by
    change (∑ i ∈ W, w i) = _
    rw [show W = insert a S from allW,Finset.sum_insert aout]
  have wa : w a = 1 := colorSign_A hab aA
  have wb : w b = -1 := colorSign_B hab bB
  intro conf
  have sb := four_cut_shore_balance hG side' hw hg hab
  let T := circ.support.toFinset
  have mat := conf.2 _ circ cyc ((two_colorable_iff_forall_loop_even.mp hG.2.1) _ circ)
  have ren : {z : Fin n | z ∉ T} = {z | z ∉ circ.support} := by ext z;exact List.mem_toFinset.not
  have mf : HasPerfectMatching (G.induce {z | z ∉ T}) := ren ▸ mat
  have closed : ∀ z ∈ C, z ∉ T → ∀ t ∉ T, G.Adj z t → t ∈ C := by
    intro z zi _ t tm e
    by_contra outside
    exact tm (cover (bc z zi t outside e))
  have eq := survivor_balance hab mf closed
  have c1 := Finset.card_sdiff_add_card_inter (A ∩ C) T
  have c2 := Finset.card_sdiff_add_card_inter (B ∩ C) T
  have cb : ((A ∩ C) ∩ T).card + 2 = ((B ∩ C) ∩ T).card + (B ∩ W).card := by omega
  obtain ⟨sb₁,sb₂⟩ := sb
  have sumF := sign_sum A B F
  have sumW' := sign_sum A B W
  change (∑ i ∈ F, w i) = _ at sumF
  change (∑ i ∈ W, w i) = _ at sumW'
  change ((A ∩ C) ∩ circ.support.toFinset).card + 2 =
    ((B ∩ C) ∩ circ.support.toFinset).card + (B ∩ W).card at cb
  rw [Finset.inter_assoc,Finset.inter_assoc] at cb
  change (A ∩ F).card + 2 = (B ∩ F).card + (B ∩ W).card at cb
  zify at cb sb₁ sb₂
  linarith


private theorem all_mixed_excluded {n : ℕ} {G : SimpleGraph (Fin n)} (hG : IsBrace G)
    (conf : IsCycleConformal G) (hg : ∀ v, 5 ≤ (G.neighborSet v).ncard)
    (conn : ∀ W : Finset (Fin n), W.card ≤ 3 → (G.induce {v | v ∉ W}).Connected)
    {C D W A B : Finset (Fin n)} (side : C.Nonempty ∧ D.Nonempty ∧ Disjoint C D ∧ Disjoint C W ∧ Disjoint D W ∧ (∀ z, z ∈ C ∨ z ∈ D ∨ z ∈ W) ∧ (∀ z ∈ C, ∀ t ∈ D, ¬ G.Adj z t)) (size : W.card = 4)
    (bip : G.IsBipartiteWith A B) : W ⊆ A ∨ W ⊆ B := by
  classical
  obtain ⟨cn,dn,cd,cw,dw,cov,sep⟩ := side
  have s : C.Nonempty ∧ D.Nonempty ∧ Disjoint C D ∧ Disjoint C W ∧ Disjoint D W ∧ (∀ z, z ∈ C ∨ z ∈ D ∨ z ∈ W) ∧ (∀ z ∈ C, ∀ t ∈ D, ¬ G.Adj z t) := ⟨cn,dn,cd,cw,dw,cov,sep⟩
  have cv (t) : t ∈ D ∨ t ∈ C ∨ t ∈ W := by rcases cov t with h|h|h <;> tauto
  have s' : D.Nonempty ∧ C.Nonempty ∧ Disjoint D C ∧ Disjoint D W ∧ Disjoint C W ∧ (∀ z, z ∈ D ∨ z ∈ C ∨ z ∈ W) ∧ (∀ z ∈ D, ∀ t ∈ C, ¬ G.Adj z t) := ⟨dn,cn,cd.symm,dw,cw,cv,fun _ hd _ hc e => sep _ hc _ hd e.symm⟩
  let High (I : Finset (Fin n)) (t : Fin n) := ∃ x ∈ I, ∃ y ∈ I, x ≠ y ∧ G.Adj t x ∧ G.Adj t y
  have co (i) (w : i ∈ W) : i ∉ C := fun z => Finset.disjoint_left.mp cw z w
  have dout (i) (w : i ∈ W) : i ∉ D := fun z => Finset.disjoint_left.mp dw z w
  have bc : ∀ z ∈ C, ∀ t ∉ C, G.Adj z t → t ∈ W := by
    intro z zc t tc e;exact ((cov t).resolve_left tc).resolve_left (fun td => sep z zc t td e)
  have bd : ∀ z ∈ D, ∀ t ∉ D, G.Adj z t → t ∈ W := by
    intro z zd t td e;exact ((cv t).resolve_left td).resolve_left (fun tc => sep t tc z zd e.symm)
  obtain ⟨c,cm⟩ := cn
  obtain ⟨d,dm⟩ := dn
  obtain ⟨b,bw,bhi⟩ := shore_double hG conf hg size ⟨c,cm⟩ cw
    ⟨d,fun h => Finset.disjoint_left.mp cd h dm,fun h => Finset.disjoint_left.mp dw dm h⟩ bc
  obtain ⟨e,ew,ehi⟩ := shore_double hG conf hg size ⟨d,dm⟩ dw
    ⟨c,fun h => Finset.disjoint_left.mp cd cm h,fun h => Finset.disjoint_left.mp cw cm h⟩ bd
  have complete {i j : Fin n} (iw : i ∈ W) (jw : j ∈ W) (ij : i ≠ j) :
      ∃ u v, W = {i,j,u,v} ∧ i ≠ u ∧ i ≠ v ∧ j ≠ u ∧ j ≠ v ∧ u ≠ v := by
    have je : j ∈ W.erase i := Finset.mem_erase.mpr ⟨ij.symm,jw⟩
    have rem : ((W.erase i).erase j).card = 2 := by simp [Finset.card_erase_of_mem,iw,je,size]
    obtain ⟨u,v,uv,h⟩ := Finset.card_eq_two.mp rem
    have outside {z} (zv : z ∈ ({u,v} : Finset _)) : i ≠ z ∧ j ≠ z := by
      rw [← h] at zv
      exact ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp zv).2).1.symm,(Finset.mem_erase.mp zv).1.symm⟩
    obtain ⟨iu,ju⟩ := outside (z:=u) (by simp)
    obtain ⟨iv,jv⟩ := outside (z:=v) (by simp)
    exact ⟨u,v,by rw [← h,Finset.insert_erase je,Finset.insert_erase iw],iu,iv,ju,jv,uv⟩
  have noOpp {X Y : Finset (Fin n)} (xy : G.IsBipartiteWith X Y) {a t : Fin n}
      (aw : a ∈ W) (tw : t ∈ W) (ax : a ∈ X) (ty : t ∈ Y)
      (lc : High C t) (rd : High D a) : False := by
    have at' : a ≠ t := fun eq => Set.disjoint_left.mp xy.disjoint (eq ▸ ax) ty
    obtain ⟨u,v,all,au,av,tu,tv,uv⟩ := complete aw tw at'
    exact opposite_high_obstruction hG hg s size xy conn all av au tv tu uv ax ty lc rd conf
  have color (z) : z ∈ A ∨ z ∈ B := by
    have nonzero := hg z
    rw [Set.ncard_eq_toFinset_card'] at nonzero
    obtain ⟨v,vm⟩ := Finset.card_pos.mp (show 0 < (G.neighborSet z).toFinset.card by omega)
    have e : G.Adj z v := Set.mem_toFinset.mp vm
    exact (bip.mem_of_adj e).elim (fun h => .inl h.1) (fun h => .inr h.1)
  have force {X Y : Finset (Fin n)} (xy : G.IsBipartiteWith X Y)
      (colors : ∀ z, z ∈ X ∨ z ∈ Y) (by' : b ∈ Y) : W ⊆ Y := by
    have ey : e ∈ Y := (colors e).resolve_left (fun ex => noOpp xy ew bw ex by' bhi ehi)
    intro a aw
    by_contra ay
    have ax : a ∈ X := (colors a).resolve_right ay
    have lc : ¬ High C a := fun h => noOpp xy.symm ew aw ey ax h ehi
    have ld : ¬ High D a := fun h => noOpp xy aw bw ax by' bhi h
    have low (I : Finset (Fin n)) (l : ¬ High I a) : (I.filter (G.Adj a)).card ≤ 1 := by
      by_contra! big
      obtain ⟨u,um,v,vm,ne⟩ := Finset.one_lt_card.mp big
      have hu := Finset.mem_filter.mp um
      have hv := Finset.mem_filter.mp vm
      exact l ⟨u,hu.1,v,hv.1,ne,hu.2,hv.2⟩
    have subset : (G.neighborSet a).toFinset ⊆
        (C.filter (G.Adj a)) ∪ ((D.filter (G.Adj a)) ∪ (W.filter (G.Adj a))) := by
      intro t ht
      have edge := Set.mem_toFinset.mp ht
      rcases cov t with z|z|z
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨z,edge⟩)
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨z,edge⟩))
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨z,edge⟩))
    have le := Finset.card_le_card subset
    have le₁ := Finset.card_union_le (C.filter (G.Adj a)) ((D.filter (G.Adj a)) ∪ (W.filter (G.Adj a)))
    have le₂ := Finset.card_union_le (D.filter (G.Adj a)) (W.filter (G.Adj a))
    have las := hg a
    rw [Set.ncard_eq_toFinset_card'] at las
    have sub : W.filter (G.Adj a) ⊆ W.erase a := by
      intro t h;obtain ⟨w,adj⟩ := Finset.mem_filter.mp h;exact Finset.mem_erase.mpr ⟨adj.ne.symm,w⟩
    have sz := Finset.card_erase_of_mem aw
    have h1 := low C lc
    have h2 := low D ld
    have eq := Finset.eq_of_subset_of_card_le sub (by omega)
    have adj (t) (tw : t ∈ W) (ta : t ≠ a) : G.Adj a t :=
      (Finset.mem_filter.mp (show t ∈ W.filter (G.Adj a) from eq ▸ Finset.mem_erase.mpr ⟨ta,tw⟩)).2
    have ab : a ≠ b := fun h => Set.disjoint_left.mp xy.disjoint (h ▸ ax) by'
    obtain ⟨u,v,all,au,av,bu,bv,uv⟩ := complete aw bw ab
    have uw : u ∈ W := by simp [all]
    have vw : v ∈ W := by simp [all]
    obtain ⟨p,ps,pb,pc⟩ := high_shore_path conn size co bc bw uw vw bu bv uv bhi
    let back : G.Walk v u := Walk.cons (adj v vw av.symm).symm (Walk.cons (adj u uw au.symm) .nil)
    have bs : back.IsPath := by simp [back,Walk.cons_isPath_iff,av,au,uv,uv.symm,av.symm]
    have apa : a ∉ p.support := by
      intro h
      rcases pc a h with ac|h|h|h
      · exact co a aw ac
      · exact au h
      · exact av h
      · exact ab h
    have tails : p.support.tail.Disjoint back.support.tail := by
      intro z zp zb
      have form : z = a ∨ z = u := by simpa [back] using zb
      rcases form with rfl|rfl
      · exact apa (List.tail_subset _ zp)
      · have h := ps.support_nodup
        rw [← p.cons_tail_support,List.nodup_cons] at h
        exact h.1 zp
    let circ := p.append back
    have cyc : circ.IsCycle := ps.isCycle_append bs tails (.inr (by simp [back]))
    have cover : W ⊆ circ.support.toFinset := by
      intro z ze
      rw [all] at ze
      simp only [Finset.mem_insert,Finset.mem_singleton] at ze
      apply List.mem_toFinset.mpr
      apply (Walk.mem_support_append_iff _ _).mpr
      rcases ze with rfl|rfl|rfl|rfl
      · exact .inr (by simp [back])
      · exact .inl pb
      · exact .inl p.start_mem_support
      · exact .inl p.end_mem_support
    let F := circ.support.toFinset
    have untouched (z) (zd : z ∈ D) : z ∉ F := by
      intro hit
      rcases (Walk.mem_support_append_iff _ _).mp (List.mem_toFinset.mp hit) with zp|zr
      · rcases pc z zp with zc|rfl|rfl|rfl
        · exact Finset.disjoint_left.mp cd zc zd
        · exact dout _ uw zd
        · exact dout _ vw zd
        · exact dout _ bw zd
      · have member : z = v ∨ z = a ∨ z = u := by simpa [back] using zr
        rcases member with rfl|rfl|rfl
        · exact dout _ vw zd
        · exact dout _ aw zd
        · exact dout _ uw zd
    have mat := conf.2 _ circ cyc ((two_colorable_iff_forall_loop_even.mp hG.2.1) _ circ)
    have ren : {z : Fin n | z ∉ F} = {z | z ∉ circ.support} := by ext z;exact List.mem_toFinset.not
    have mf : HasPerfectMatching (G.induce {z | z ∉ F}) := ren ▸ mat
    have closed : ∀ z ∈ D, z ∉ F → ∀ t ∉ F, G.Adj z t → t ∈ D := by
      intro z zd _ t tm edge;by_contra td;exact tm (cover (bd z zd t td edge))
    have eqd := survivor_balance xy mf closed
    have un (J : Finset (Fin n)) : (J ∩ D) \ F = J ∩ D :=
      Finset.sdiff_eq_self_of_disjoint (Finset.disjoint_left.mpr (fun z h => untouched z (Finset.mem_inter.mp h).2))
    rw [un,un] at eqd
    have sh := (four_cut_shore_balance hG s' size hg xy).2
    have one : X ∩ W = {a} := by
      ext z
      rw [Finset.mem_inter,Finset.mem_singleton]
      constructor
      · intro ⟨zx,zw⟩;by_contra za
        exact Set.disjoint_left.mp xy.disjoint zx (xy.mem_of_mem_adj ax (adj z zw za))
      · rintro rfl;exact ⟨ax,aw⟩
    rw [one,Finset.card_singleton] at sh
    omega
  rcases color b with h|h
  · exact .inl (force bip.symm (fun z => (color z).symm) h)
  · exact .inr (force bip color h)

private theorem cut_of_disconnected {n : ℕ} {G : SimpleGraph (Fin n)} {W : Finset (Fin n)}
    (hsize : W.card < n) (h : ¬(G.induce {w | w ∉ W}).Connected) :
    ∃ C D : Finset (Fin n), C.Nonempty ∧ D.Nonempty ∧ Disjoint C D ∧ Disjoint C W ∧ Disjoint D W ∧ (∀ z, z ∈ C ∨ z ∈ D ∨ z ∈ W) ∧ (∀ z ∈ C, ∀ t ∈ D, ¬ G.Adj z t) := by
  classical
  let H := G.induce {w | w ∉ W}
  have lt : W.card < (Finset.univ : Finset (Fin n)).card := by simpa using hsize
  obtain ⟨u,hu⟩ := Finset.sdiff_nonempty_of_card_lt_card lt
  let a : {w : Fin n // w ∉ W} := ⟨u,(Finset.mem_sdiff.mp hu).2⟩
  have hp : ¬∀ b, H.Reachable a b := fun hp => h
    (H.connected_iff_exists_forall_reachable.mpr ⟨a,hp⟩)
  obtain ⟨b,hb⟩ := not_forall.mp hp
  let C := Finset.univ.filter (fun y => ∃ hy : y ∉ W, H.Reachable a ⟨y,hy⟩)
  let D := Finset.univ.filter (fun y => y ∉ W ∧ y ∉ C)
  have memC {y} : y ∈ C ↔ ∃ hy : y ∉ W, H.Reachable a ⟨y,hy⟩ := by simp [C]
  have memD {y} : y ∈ D ↔ y ∉ W ∧ y ∉ C := by simp [D]
  refine ⟨C,D,⟨a,memC.mpr ⟨a.property,.refl _⟩⟩,
    ⟨b,memD.mpr ⟨b.property,fun h => (memC.mp h).elim (fun _ hr => hb hr)⟩⟩,
    Finset.disjoint_left.mpr (fun _ hc hd => (memD.mp hd).2 hc),
    Finset.disjoint_left.mpr (fun _ hc hw => (memC.mp hc).elim (fun h _ => h hw)),
    Finset.disjoint_left.mpr (fun _ hd hw => (memD.mp hd).1 hw),?_,?_⟩
  · intro y
    by_cases hc : y ∈ C
    · exact .inl hc
    by_cases hw : y ∈ W
    · exact .inr (.inr hw)
    exact .inr (.inl (memD.mpr ⟨hw,hc⟩))
  · intro i hi j hj e
    obtain ⟨hy,hr⟩ := memC.mp hi
    obtain ⟨hjw,hjc⟩ := memD.mp hj
    have ed : H.Adj ⟨i,hy⟩ ⟨j,hjw⟩ := e
    exact hjc (memC.mpr ⟨hjw,hr.trans ed.reachable⟩)


private theorem mono_cut {n : ℕ} {G : SimpleGraph (Fin n)} (hG : IsBrace G)
  (conf : IsCycleConformal G) (hg : ∀ v, 5 ≤ (G.neighborSet v).ncard)
  (A B : Set (Fin n)) (ab : G.IsBipartiteWith A B)
  (W : Finset (Fin n)) (hw : W.card = 4) (disc : ¬(G.induce {v | v ∉ W}).Connected) :
  (↑W : Set (Fin n)) ⊆ A ∨ (↑W : Set (Fin n)) ⊆ B := by
  classical
  let v : Fin n := ⟨0,by have := hG.1; omega⟩
  have degree := hg v
  have bound := Set.ncard_le_ncard (Set.subset_univ (G.neighborSet v))
  have univ : (Set.univ : Set (Fin n)).ncard = n := by simp
  rw [univ] at bound
  obtain ⟨C,D,side⟩ := cut_of_disconnected (by omega : W.card < n) disc
  have bip : G.IsBipartiteWith A.toFinset B.toFinset := by simpa using ab
  have conn := canonical_four_connected hG (fun t => by have := hg t; omega)
  rcases all_mixed_excluded hG conf hg conn side hw bip with h|h
  · exact .inl (fun v hv => Set.mem_toFinset.mp (h hv))
  · exact .inr (fun v hv => Set.mem_toFinset.mp (h hv))

private theorem local_end_irregular {n : ℕ} {G : SimpleGraph (Fin n)} (hG : IsBrace G)
    (conf : IsCycleConformal G) {d : ℕ} (hd : 5 ≤ d) (reg : ∀ v, (G.neighborSet v).ncard = d)
    {C D W : Finset (Fin n)} (s : C.Nonempty ∧ D.Nonempty ∧ Disjoint C D ∧ Disjoint C W ∧ Disjoint D W ∧ (∀ z, z ∈ C ∨ z ∈ D ∨ z ∈ W) ∧ (∀ z ∈ C, ∀ t ∈ D, ¬ G.Adj z t)) (sz : W.card = 4)
    {a : Fin n} (aw : a ∈ W)
    (low : ∀ t ∈ W, t ≠ a → {z | z ∈ C ∧ G.Adj t z}.ncard ≤ 2)
    (opp : 2 ≤ {z | z ∈ D ∧ G.Adj a z}.ncard) : False := by
  classical
  let contacts (I : Finset (Fin n)) (t : Fin n) := I.filter (G.Adj t)
  have mem_contacts {I : Finset (Fin n)} {t z : Fin n} :
      z ∈ contacts I t ↔ z ∈ I ∧ G.Adj t z := Finset.mem_filter
  have ct (I : Finset (Fin n)) (t : Fin n) : {z | z ∈ I ∧ G.Adj t z}.ncard = (contacts I t).card := by
    have seteq : {z | z ∈ I ∧ G.Adj t z} = (↑(contacts I t) : Set (Fin n)) := by ext z;exact mem_contacts.symm
    rw [seteq,Set.ncard_coe_finset]
  let incidence {V : Type} (G : SimpleGraph V) (S T : Finset V) : ℕ := by
    classical
    exact ∑ v ∈ S, (T.filter (G.Adj v)).card

  have incidence_symm {V : Type} (G : SimpleGraph V) (S T : Finset V) :
      incidence G S T = incidence G T S := by
    classical
    have h := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s:=S) (t:=T) G.Adj
    simpa only [incidence,Finset.bipartiteAbove,Finset.bipartiteBelow,G.adj_comm] using h

  have degree_sum_shore {n : ℕ} {G : SimpleGraph (Fin n)}
      {C D W A B : Finset (Fin n)} (s : C.Nonempty ∧ D.Nonempty ∧ Disjoint C D ∧ Disjoint C W ∧ Disjoint D W ∧ (∀ z, z ∈ C ∨ z ∈ D ∨ z ∈ W) ∧ (∀ z ∈ C, ∀ t ∈ D, ¬ G.Adj z t))
      (hab : G.IsBipartiteWith A B) {d : ℕ} (hd : ∀ v, (G.neighborSet v).ncard = d) :
      (A ∩ C).card * d = incidence G (A ∩ C) (B ∩ C) + incidence G (A ∩ C) (B ∩ W) := by
    classical
    have h (v : Fin n) (hv : v ∈ A ∩ C) :
        d = ((B ∩ C).filter (G.Adj v)).card + ((B ∩ W).filter (G.Adj v)).card := by
      have eq : (G.neighborSet v).toFinset =
          (B ∩ C).filter (G.Adj v) ∪ (B ∩ W).filter (G.Adj v) := by
        ext t
        simp only [Set.mem_toFinset,Finset.mem_union,Finset.mem_filter,Finset.mem_inter,
          mem_neighborSet]
        constructor
        · intro he
          have ht := hab.mem_of_mem_adj (Finset.mem_inter.mp hv).1 he
          rcases s.2.2.2.2.2.1 t with hc|hd|hw
          · exact .inl ⟨⟨ht,hc⟩,he⟩
          · exact (s.2.2.2.2.2.2 _ (Finset.mem_inter.mp hv).2 _ hd he).elim
          · exact .inr ⟨⟨ht,hw⟩,he⟩
        · tauto
      have dis : Disjoint ((B ∩ C).filter (G.Adj v)) ((B ∩ W).filter (G.Adj v)) := s.2.2.2.1.mono
        ((Finset.filter_subset _ _).trans (Finset.inter_subset_right (s₁:=B) (s₂:=C)))
        ((Finset.filter_subset _ _).trans (Finset.inter_subset_right (s₁:=B) (s₂:=W)))
      rw [← hd v,Set.ncard_eq_toFinset_card',eq,Finset.card_union_of_disjoint]
      exact dis
    calc
      _ = ∑ _v ∈ A ∩ C, d := by simp
      _ = ∑ v ∈ A ∩ C, (((B ∩ C).filter (G.Adj v)).card +
        ((B ∩ W).filter (G.Adj v)).card) := Finset.sum_congr rfl h
      _ = _ := by simp [Finset.sum_add_distrib,incidence]

  have regular_cut_flux {n : ℕ} {G : SimpleGraph (Fin n)} (hG : IsBrace G)
      {C D W A B : Finset (Fin n)} (s : C.Nonempty ∧ D.Nonempty ∧ Disjoint C D ∧ Disjoint C W ∧ Disjoint D W ∧ (∀ z, z ∈ C ∨ z ∈ D ∨ z ∈ W) ∧ (∀ z ∈ C, ∀ t ∈ D, ¬ G.Adj z t)) (hc : W.card = 4)
      (hab : G.IsBipartiteWith A B) {d : ℕ} (hd : 5 ≤ d) (hr : ∀ u, (G.neighborSet u).ncard = d) :
      (incidence G (A ∩ C) (B ∩ W) : ℤ) - incidence G (B ∩ C) (A ∩ W) =
        d * ((↑(B ∩ W).card : ℤ) - 2) := by
    have hg u : 5 ≤ (G.neighborSet u).ncard := hr u ▸ hd
    have hs := (four_cut_shore_balance hG s hc hg hab).1
    have first := degree_sum_shore s hab hr
    have second := degree_sum_shore s hab.symm hr
    rw [incidence_symm G (B ∩ C) (A ∩ C)] at second
    zify at hs first second
    linear_combination -first + second + d * hs

  have contact_sum_of_mono (hG : IsBrace G)
      {C D W A B : Finset (Fin n)} (s : C.Nonempty ∧ D.Nonempty ∧ Disjoint C D ∧ Disjoint C W ∧ Disjoint D W ∧ (∀ z, z ∈ C ∨ z ∈ D ∨ z ∈ W) ∧ (∀ z ∈ C, ∀ t ∈ D, ¬ G.Adj z t)) (hw : W.card = 4)
      (hab : G.IsBipartiteWith A B) (mono : W ⊆ B) {d : ℕ} (hd : 5 ≤ d)
      (reg : ∀ i, (G.neighborSet i).ncard = d) :
      ∑ w ∈ W, (contacts C w).card = 2 * d := by
    classical
    have flux := regular_cut_flux hG s hw hab hd reg
    have emp : A ∩ W = ∅ := Finset.disjoint_iff_inter_eq_empty.mp
      (Finset.disjoint_left.mpr (fun _ ha hw => Set.disjoint_left.mp hab.disjoint ha (mono hw)))
    rw [Finset.inter_eq_right.mpr mono,hw,emp] at flux
    have zero : incidence G (B ∩ C) ∅ = 0 := by simp [incidence]
    rw [zero,incidence_symm G (A ∩ C) W] at flux
    have same : incidence G W (A ∩ C) = ∑ w ∈ W, (contacts C w).card := by
      unfold incidence
      apply Finset.sum_congr rfl
      intro w hw
      apply congrArg Finset.card
      ext z
      simp only [Finset.mem_filter,Finset.mem_inter,mem_contacts]
      constructor
      · tauto
      · exact fun ⟨hz,e⟩ => ⟨⟨hab.symm.mem_of_mem_adj (mono hw) e,hz⟩,e⟩
    rw [same] at flux
    have scalar : (↑(∑ w ∈ W, (contacts C w).card) : ℤ) = 2 * d := by
      norm_num at flux ⊢
      linarith
    exact_mod_cast scalar

  obtain ⟨A,B,col⟩ := hG.2.1.exists_isBipartiteWith
  have co : G.IsBipartiteWith A.toFinset B.toFinset := by simpa using col
  have mind z : 5 ≤ (G.neighborSet z).ncard := reg z ▸ hd
  have conn := canonical_four_connected hG (fun t => by have := mind t;omega)
  have mono := all_mixed_excluded hG conf mind conn s sz co
  have total : (∑ w ∈ W, (contacts C w).card) = 2 * d := by
    rcases mono with ma|mb
    · exact contact_sum_of_mono hG s sz co.symm ma hd reg
    · exact contact_sum_of_mono hG s sz co mb hd reg
  have split : Disjoint (contacts C a) (contacts D a) :=
    s.2.2.1.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have incl : contacts C a ∪ contacts D a ⊆ (G.neighborSet a).toFinset := by
    intro z h
    rcases Finset.mem_union.mp h with h|h <;> exact Set.mem_toFinset.mpr (mem_contacts.mp h).2
  have bound := Finset.card_le_card incl
  rw [Finset.card_union_of_disjoint split,← Set.ncard_eq_toFinset_card',reg] at bound
  rw [ct] at opp
  have rest : (∑ t ∈ W.erase a, (contacts C t).card) ≤ 6 := by
    calc
      _ ≤ ∑ _t ∈ W.erase a, 2 := Finset.sum_le_sum (fun t ht => by
        obtain ⟨ne,tw⟩ := Finset.mem_erase.mp ht
        simpa only [ct] using low t tw ne)
      _ = 6 := by simp [Finset.card_erase_of_mem aw,sz]
  have sums := Finset.sum_erase_add W (fun t => (contacts C t).card) aw
  omega

private theorem wheel_free_regular {n d : ℕ} {G : SimpleGraph (Fin n)}
    (hG : IsBrace G) (conf : IsCycleConformal G) (reg : ∀ v, (G.neighborSet v).ncard = d)
    (v : Fin n) (p : G.Walk v v) (hp : p.IsCycle) (z : Fin n) (hz : z ∉ p.support) :
    {u | G.Adj z u ∧ u ∈ p.support}.ncard < d := by
  classical
  obtain ⟨M,perfect⟩ := conf.2 v p hp ((two_colorable_iff_forall_loop_even.mp hG.2.1) v p)
  obtain ⟨u,edge⟩ := (Subgraph.isPerfectMatching_iff.mp perfect ⟨z,hz⟩).exists
  have adj : G.Adj z u.val := M.adj_sub edge
  have strict : {t | G.Adj z t ∧ t ∈ p.support} ⊂ G.neighborSet z := by
    refine ⟨fun _ h => h.1,?_⟩
    intro h
    exact u.property (h adj).2
  simpa [reg] using Set.ncard_lt_ncard strict

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_arxiv_2602_07331.main := by
  classical
  intro separators wheels regularResidual irregularResidual
  have regular (n : ℕ) (G : SimpleGraph (Fin n)) (hG : IsBrace G) (conf : IsCycleConformal G)
      (d : ℕ) (hd : 2 ≤ d) (reg : ∀ v, (G.neighborSet v).ncard = d) :
      IsCompleteBipartite G d d := by
    by_cases four : 4 ≤ d
    · have order : d < n := by
        let v : Fin n := ⟨0,by have := hG.1; omega⟩
        have strict : G.neighborSet v ⊂ Set.univ := by
          apply Set.ssubset_univ_iff_nonempty_compl.mpr
          exact ⟨v,G.irrefl⟩
        simpa [reg] using Set.ncard_lt_ncard strict
      by_cases connected : ∀ W : Finset (Fin n), W.card < d → (G.induce {v | v ∉ W}).Connected
      · exact wheels n d four order G connected (wheel_free_regular hG conf reg)
      · push Not at connected
        obtain ⟨W,wd,bad⟩ := connected
        have minimum v : 4 ≤ (G.neighborSet v).ncard := reg v ▸ four
        have lower : 4 ≤ W.card := by
          by_contra! small
          exact bad (canonical_four_connected hG minimum W (by omega))
        have five : 5 ≤ d := by omega
        have sharp : 5 ≤ W.card := by
          by_contra! small
          obtain ⟨A,B,ab⟩ := hG.2.1.exists_isBipartiteWith
          obtain ⟨C,D,K,side,size,a,aw,low,opp⟩ := separators n G hG conf (fun v => reg v ▸ five)
            ⟨W,by omega,bad⟩
          exact local_end_irregular hG conf five reg side size aw low opp
        exact regularResidual n G hG conf d hd reg (.inr (.inr ⟨by omega,W,sharp,wd,bad⟩))
    · exact regularResidual n G hG conf d hd reg (by omega)
  refine ⟨regular,?_⟩
  intro n G hG conf
  by_cases hreg : ∃ d : ℕ, 2 ≤ d ∧ ∀ v, (G.neighborSet v).ncard = d
  · obtain ⟨d,hd,reg⟩ := hreg
    exact ⟨d,d,regular n G hG conf d hd reg⟩
  · exact irregularResidual n G hG conf hreg (canonical_four_connected hG)
      (fun minimum A B ab W size bad => mono_cut hG conf minimum A B ab W size bad)

end

end OMA.R_arxiv_2602_07331_R1
