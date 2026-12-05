import OMAReductions.R_opg_decomposing_a_connected_graph_into_paths_R2_H1_R1
import Mathlib

open SimpleGraph OMA.S_opg_decomposing_a_connected_graph_into_paths
open scoped Sym2

/-!
# Joining two path covers at their shared leaf

Each arm contributes a single path through its pendant edge. Orient both paths
from the leaf, reverse the first copy and append the second there. The images
meet only at the hub, so the result is a simple path.
-/

-- Credit: @csjune

namespace RootedGallaiSewing

private theorem leaf_edge {V : Type} {F : SimpleGraph V} {l r z : V}
    (neighbor : ∀ v, F.Adj l v → v = r) (p : F.Walk l z) (hz : z ≠ l) :
    s(l,r) ∈ p.edges := by
  cases p with
  | nil => exact (hz rfl).elim
  | cons step tail =>
    have eq := neighbor _ step
    simp [Walk.edges_cons,eq]

/-- Orient the unique path containing a pendant edge from the leaf. Cutting an
interior visit in two would force both pieces to use that very edge. -/
private theorem orient_leaf {V : Type} {F : SimpleGraph V} {l r x y : V}
    (neighbor : ∀ v, F.Adj l v → v = r) (p : F.Walk x y) (hp : p.IsPath)
    (edge : s(l,r) ∈ p.edges) :
    ∃ (z : V) (w : F.Walk l z), w.IsPath ∧ ∀ e, e ∈ w.edges ↔ e ∈ p.edges := by
  classical
  have hit := p.fst_mem_support_of_mem_edges edge
  by_cases hx : x = l
  · subst x
    exact ⟨y,p,hp,fun _ => Iff.rfl⟩
  by_cases hy : y = l
  · subst y
    exact ⟨x,p.reverse,hp.reverse,by simp⟩
  have left := leaf_edge neighbor (p.takeUntil l hit).reverse hx
  have right := leaf_edge neighbor (p.dropUntil l hit) hy
  exact ((hp.isTrail.disjoint_edges_takeUntil_dropUntil hit) (by simpa using left) right).elim

private theorem append_paths {V : Type} {F : SimpleGraph V} {x l y : V}
    (p : F.Walk x l) (q : F.Walk l y) (hp : p.IsPath) (hq : q.IsPath)
    (meet : ∀ v, v ∈ p.support → v ∈ q.support → v = l) : (p.append q).IsPath := by
  rw [Walk.isPath_def,Walk.support_append,List.nodup_append']
  have qr := hq.support_nodup
  rw [←q.cons_tail_support,List.nodup_cons] at qr
  refine ⟨hp.support_nodup,qr.2,?_⟩
  intro v hv hqv
  have mem : v ∈ q.support := by rw [←q.cons_tail_support]; exact List.mem_cons_of_mem _ hqv
  exact qr.1 (meet v hv mem ▸ hqv)

/-- Replace two members of a path decomposition by one simple path covering
exactly their combined edges. Other paths, including trivial paths, keep their indices. -/
private theorem fuse {V A : Type} [Fintype A] {F : SimpleGraph V}
    (P : A → Σ u v : V, F.Walk u v) (hp : ∀ a, (P a).2.2.IsPath)
    (cover : ∀ e ∈ F.edgeSet, ∃! a, e ∈ (P a).2.2.edges)
    (i j : A) (distinct : i ≠ j) (w : Σ u v : V, F.Walk u v) (hw : w.2.2.IsPath)
    (joined : ∀ e, e ∈ w.2.2.edges ↔ e ∈ (P i).2.2.edges ∨ e ∈ (P j).2.2.edges) :
    ∃ b, b+1 = Fintype.card A ∧ HasPathDecomposition F b := by
  classical
  let B := {x : A // x ≠ j}
  let Q (b : B) := if b.val = i then w else P b.val
  have kept (b : B) (h : b.val ≠ i) : Q b = P b.val := if_neg h
  have replaced (b : B) (h : b.val = i) : Q b = w := if_pos h
  have permits (b : B) (e : Sym2 V) : e ∈ (Q b).2.2.edges ↔
      e ∈ (P b.val).2.2.edges ∨ b.val = i ∧ e ∈ (P j).2.2.edges := by
    by_cases eq : b.val = i
    · rw [replaced b eq,eq]
      simpa only [true_and] using joined e
    · rw [kept b eq]
      simp only [eq,false_and,or_false]
  have path (b : B) : (Q b).2.2.IsPath := by
    by_cases eq : b.val = i
    · rwa [replaced b eq]
    · rw [kept b eq]; exact hp _
  have own (e : Sym2 V) (he : e ∈ F.edgeSet) : ∃! b, e ∈ (Q b).2.2.edges := by
    obtain ⟨a,ha,un⟩ := cover e he
    by_cases hj : a = j
    · subst a
      refine ⟨⟨i,distinct⟩,(permits _ e).mpr (Or.inr ⟨rfl,ha⟩),?_⟩
      intro c hc
      rcases (permits c e).mp hc with h | ⟨h,_⟩
      · exact (c.property (un _ h)).elim
      · exact Subtype.ext h
    · refine ⟨⟨a,hj⟩,(permits _ e).mpr (Or.inl ha),?_⟩
      intro c hc
      rcases (permits c e).mp hc with h | ⟨_,h⟩
      · exact Subtype.ext (un _ h)
      · exact (hj (un _ h).symm).elim
  have card : Fintype.card B+1 = Fintype.card A := by
    have pos := Fintype.card_pos_iff.mpr (show Nonempty A from ⟨j⟩)
    change Fintype.card {x : A // ¬x=j}+1 = _
    rw [Fintype.card_subtype_compl]
    simp only [Fintype.card_unique]
    omega
  let E := (Fintype.equivFin B).symm
  refine ⟨_,card,fun z => Q (E z),fun z => path _,?_⟩
  intro e he
  obtain ⟨u,hu,unique⟩ := own e he
  refine ⟨E.symm u,?_,?_⟩
  · change e ∈ (Q (E (E.symm u))).2.2.edges
    rwa [E.apply_symm_apply]
  · intro z hz
    apply E.injective
    rw [E.apply_symm_apply]
    exact unique _ hz

open private OMA.R_opg_decomposing_a_connected_graph_into_paths_R2.star from
  OMAReductions.R_opg_decomposing_a_connected_graph_into_paths_R2

private abbrev Hub {V I : Type} (G : SimpleGraph V) (r : V) :=
  OMA.R_opg_decomposing_a_connected_graph_into_paths_R2.star (I := I) G r

private def sendSide {V : Type} (i : Fin 2) : Option (Fin 1 × V) → Option (Fin 2 × V) :=
  Option.map fun x => (i,x.2)

private def forgetSide {V : Type} : Option (Fin 2 × V) → Option (Fin 1 × V) :=
  Option.map fun x => (0,x.2)

private theorem forget_send {V : Type} (i : Fin 2) (x : Option (Fin 1 × V)) :
    forgetSide (sendSide i x) = x := by
  rcases x with _ | ⟨j,v⟩
  · rfl
  · have : j = 0 := Subsingleton.elim _ _
    subst j
    rfl

private def side {V : Type} (G : SimpleGraph V) (r : V) (i : Fin 2) :
    Hub (I := Fin 1) G r ↪g Hub (I := Fin 2) G r where
  toFun := sendSide i
  inj' := Function.LeftInverse.injective (forget_send i)
  map_rel_iff' := by
    rintro (_ | ⟨j,u⟩) (_ | ⟨l,v⟩)
    · exact Iff.rfl
    · exact Iff.rfl
    · exact Iff.rfl
    · change (i = i ∧ G.Adj u v) ↔ (j = l ∧ G.Adj u v)
      simp [Subsingleton.elim j l]

private theorem side_origin {V : Type} {G : SimpleGraph V} {r : V}
    (e : Sym2 (Option (Fin 2 × V))) (he : e ∈ (Hub G r).edgeSet) :
    ∃ i : Fin 2, ∃ s ∈ (Hub (I := Fin 1) G r).edgeSet, Sym2.map (side G r i) s = e := by
  revert he
  refine Sym2.inductionOn e (fun x y h => ?_)
  rcases x with _ | ⟨i,u⟩ <;> rcases y with _ | ⟨j,v⟩
  · exact False.elim h
  · exact ⟨j,s(none,some (0,v)),h,rfl⟩
  · exact ⟨i,s(some (0,u),none),h,rfl⟩
  · change i = j ∧ G.Adj u v at h
    obtain ⟨rfl,h⟩ := h
    exact ⟨i,s(some (0,u),some (0,v)),⟨rfl,h⟩,rfl⟩

private theorem same_side {V : Type} {G : SimpleGraph V} {r : V} {i j : Fin 2}
    {s t : Sym2 (Option (Fin 1 × V))} (hs : s ∈ (Hub G r).edgeSet)
    (eq : Sym2.map (side G r i) s = Sym2.map (side G r j) t) : i = j ∧ s = t := by
  have vertex : ∃ v, some (0,v) ∈ s := by
    revert hs
    refine Sym2.inductionOn s (fun x y h => ?_)
    rcases x with _ | ⟨k,u⟩
    · rcases y with _ | ⟨k,v⟩
      · exact False.elim h
      · obtain rfl : k = 0 := Subsingleton.elim _ _
        exact ⟨v,Sym2.mem_mk_right ..⟩
    · obtain rfl : k = 0 := Subsingleton.elim _ _
      exact ⟨u,Sym2.mem_mk_left ..⟩
  obtain ⟨v,hv⟩ := vertex
  have image : some (i,v) ∈ Sym2.map (side G r j) t := by
    rw [←eq]
    exact Sym2.mem_map.mpr ⟨some (0,v),hv,rfl⟩
  obtain ⟨x,_,hx⟩ := Sym2.mem_map.mp image
  rcases x with _ | ⟨k,w⟩
  · cases hx
  · have tagged : j = i := congrArg Prod.fst (Option.some.inj hx)
    subst j
    exact ⟨rfl,Sym2.map.injective (side G r i).injective eq⟩

private theorem overlap {V : Type} {x y : Option (Fin 1 × V)}
    (h : sendSide 0 x = sendSide 1 y) : sendSide 0 x = none := by
  rcases x with _ | ⟨j,u⟩ <;> rcases y with _ | ⟨k,v⟩ <;> simp_all [sendSide]

/-- A single-arm edge and its tagged image have the same unique owner. -/
private theorem two_cover {V : Type} (G : SimpleGraph V) (r : V) {m : ℕ}
    (P : Fin m → Σ u v, (Hub (I := Fin 1) G r).Walk u v)
    (own : ∀ e ∈ (Hub (I := Fin 1) G r).edgeSet, ∃! a, e ∈ (P a).2.2.edges)
    (e : Sym2 (Option (Fin 2 × V))) (he : e ∈ (Hub G r).edgeSet) :
    ∃! z : Fin 2 × Fin m, e ∈ ((P z.2).2.2.map (side G r z.1).toHom).edges := by
  obtain ⟨i,s,hs,es⟩ := side_origin e he
  obtain ⟨a,ha,unique⟩ := own s hs
  refine ⟨(i,a),?_,?_⟩
  · change e ∈ ((P a).2.2.map (side G r i).toHom).edges
    rw [Walk.edges_map]
    exact List.mem_map.mpr ⟨s,ha,es⟩
  · rintro ⟨j,b⟩ hb
    change e ∈ ((P b).2.2.map (side G r j).toHom).edges at hb
    rw [Walk.edges_map] at hb
    obtain ⟨t,ht,et⟩ := List.mem_map.mp hb
    obtain ⟨hi,hs'⟩ := same_side hs (es.trans et.symm)
    subst j
    subst t
    exact Prod.ext rfl (unique b ht)

theorem sew {V : Type} (G : SimpleGraph V) (r : V) {m : ℕ}
    (dec : HasPathDecomposition (Hub (I := Fin 1) G r) m) :
    ∃ b, b+1 = 2*m ∧ HasPathDecomposition (Hub (I := Fin 2) G r) b := by
  classical
  obtain ⟨P,paths,own⟩ := dec
  let root : Option (Fin 1 × V) := some (0,r)
  have leaf : s(none,root) ∈ (Hub G r).edgeSet := rfl
  have only (v : Option (Fin 1 × V)) (h : (Hub G r).Adj none v) : v = root := by
    rcases v with _ | ⟨i,v⟩
    · exact False.elim h
    · change v = r at h
      subst v
      obtain rfl : i = 0 := Subsingleton.elim _ _
      rfl
  obtain ⟨j,hj,_⟩ := own s(none,root) leaf
  obtain ⟨z,w,hw,same⟩ := orient_leaf only (P j).2.2 (paths j) hj
  let L : (Hub (I := Fin 2) G r).Walk none (sendSide 0 z) := w.map (side G r 0).toHom
  let R : (Hub (I := Fin 2) G r).Walk none (sendSide 1 z) := w.map (side G r 1).toHom
  let C := L.reverse.append R
  have simple : C.IsPath := by
    apply append_paths L.reverse R (Walk.IsPath.map (side G r 0).injective hw).reverse
      (Walk.IsPath.map (side G r 1).injective hw)
    intro v hl hr
    change v ∈ (w.map (side G r 0).toHom).reverse.support at hl
    change v ∈ (w.map (side G r 1).toHom).support at hr
    rw [Walk.support_reverse,List.mem_reverse,Walk.support_map,List.mem_map] at hl
    rw [Walk.support_map,List.mem_map] at hr
    obtain ⟨x,_,hx⟩ := hl
    obtain ⟨y,_,hy⟩ := hr
    exact hx.symm.trans (overlap (hx.trans hy.symm))
  let Q (b : Fin 2 × Fin m) : Σ u v, (Hub (I := Fin 2) G r).Walk u v :=
    ⟨side G r b.1 (P b.2).1,side G r b.1 (P b.2).2.1,(P b.2).2.2.map (side G r b.1).toHom⟩
  have merged (e : Sym2 (Option (Fin 2 × V))) : e ∈ C.edges ↔
      e ∈ (Q (0,j)).2.2.edges ∨ e ∈ (Q (1,j)).2.2.edges := by
    change e ∈ (L.reverse.append R).edges ↔ _
    rw [Walk.edges_append L.reverse R,List.mem_append,Walk.edges_reverse L,List.mem_reverse]
    change (e ∈ (w.map (side G r 0).toHom).edges ∨ e ∈ (w.map (side G r 1).toHom).edges) ↔ _
    simp only [Q,Walk.edges_map,List.mem_map,same]
  have neq : ((0 : Fin 2),j) ≠ (1,j) := fun h => (by decide : (0 : Fin 2) ≠ 1) (congrArg Prod.fst h)
  obtain ⟨b,count,cover⟩ := fuse Q (fun k => Walk.IsPath.map (side G r k.1).injective (paths _))
    (two_cover G r P own) (0,j) (1,j) neq ⟨_,_,C⟩ simple merged
  exact ⟨b,by simpa using count,cover⟩

end RootedGallaiSewing

theorem OMA.solution : OMA.R_opg_decomposing_a_connected_graph_into_paths_R2_H1_R1.H2 := by
  intro V G r m dec
  exact RootedGallaiSewing.sew G r dec
