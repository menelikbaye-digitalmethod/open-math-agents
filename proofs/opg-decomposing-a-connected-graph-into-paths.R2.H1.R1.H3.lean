import OMAReductions.R_opg_decomposing_a_connected_graph_into_paths_R2_H1_R1
import Mathlib

open SimpleGraph OMA.S_opg_decomposing_a_connected_graph_into_paths
open scoped Sym2

-- Credit: @csjune

namespace RootedGallai

/-- A family of embedded copies can share vertices. A partition of the edges among
the copies suffices to transfer their path decompositions to the ambient graph. -/
theorem assemble {V W A : Type} [Fintype A] {F : SimpleGraph V} {T : SimpleGraph W}
    (f : A → F ↪g T)
    (partition : ∀ e ∈ T.edgeSet, ∃! a, ∃ s ∈ F.edgeSet, Sym2.map (f a) s = e)
    {m : ℕ} (dec : HasPathDecomposition F m) :
    HasPathDecomposition T (Fintype.card A * m) := by
  classical
  obtain ⟨P,hpath,cover⟩ := dec
  let Q (z : A × Fin m) : Σ u v : W, T.Walk u v :=
    ⟨f z.1 (P z.2).1, f z.1 (P z.2).2.1, (P z.2).2.2.map (f z.1).toHom⟩
  have memQ (z : A × Fin m) (e : Sym2 W) : e ∈ (Q z).2.2.edges ↔
      ∃ s ∈ (P z.2).2.2.edges, Sym2.map (f z.1) s = e := by
    change e ∈ ((P z.2).2.2.map (f z.1).toHom).edges ↔ _
    rw [Walk.edges_map]
    exact List.mem_map
  have covers (e : Sym2 W) (he : e ∈ T.edgeSet) : ∃! z, e ∈ (Q z).2.2.edges := by
    obtain ⟨a,⟨s,hs,es⟩,owner⟩ := partition e he
    obtain ⟨j,hj,unique⟩ := cover s hs
    refine ⟨(a,j),(memQ _ _).mpr ⟨s,hj,es⟩,?_⟩
    rintro ⟨b,l⟩ hl
    obtain ⟨w,hw,ew⟩ := (memQ _ _).mp hl
    have hb : b = a := owner b ⟨w,(P l).2.2.edges_subset_edgeSet hw,ew⟩
    subst b
    have hw' : w = s := (Sym2.map.injective (f a).injective) (ew.trans es.symm)
    subst w
    exact Prod.ext rfl (unique l hw)
  let E : Fin (Fintype.card A*m) ≃ A × Fin m := (Fintype.equivFinOfCardEq (by simp)).symm
  refine ⟨fun j => Q (E j),fun j => Walk.IsPath.map (f (E j).1).injective (hpath _),?_⟩
  intro e he
  obtain ⟨z,hz,hu⟩ := covers e he
  refine ⟨E.symm z,?_,?_⟩
  · change e ∈ (Q (E (E.symm z))).2.2.edges
    rw [E.apply_symm_apply]
    exact hz
  · intro j hj
    apply E.injective
    rw [E.apply_symm_apply]
    exact hu _ hj

open private OMA.R_opg_decomposing_a_connected_graph_into_paths_R2.star from OMAReductions.R_opg_decomposing_a_connected_graph_into_paths_R2

private abbrev Hub {V I : Type} (G : SimpleGraph V) (r : V) :=
  OMA.R_opg_decomposing_a_connected_graph_into_paths_R2.star (I := I) G r

private def slot {A J I V : Type} (σ : A × J ≃ I) (a : A) :
    Option (J × V) → Option (I × V) :=
  Option.map fun z => (σ (a,z.1),z.2)

private def tile {A J I V : Type} (σ : A × J ≃ I) (a : A) (G : SimpleGraph V) (r : V) :
    Hub (I := J) G r ↪g Hub (I := I) G r where
  toFun := slot σ a
  inj' := by
    apply Option.map_injective
    rintro ⟨j,u⟩ ⟨j',u'⟩ he
    exact Prod.ext (congrArg Prod.snd (σ.injective (congrArg Prod.fst he))) (congrArg (fun z : I × V => z.2) he)
  map_rel_iff' := by
    rintro (_ | ⟨j,u⟩) (_ | ⟨l,v⟩)
    · exact Iff.rfl
    · exact Iff.rfl
    · exact Iff.rfl
    · change (σ (a,j) = σ (a,l) ∧ G.Adj u v) ↔ (j = l ∧ G.Adj u v)
      simp

private theorem tile_covers {A J I V : Type} (σ : A × J ≃ I) (G : SimpleGraph V) (r : V)
    (e : Sym2 (Option (I × V))) (he : e ∈ (Hub G r).edgeSet) :
    ∃ a, ∃ s ∈ (Hub (I := J) G r).edgeSet, Sym2.map (tile σ a G r) s = e := by
  revert he
  refine Sym2.inductionOn e (fun x y h => ?_)
  rcases x with _ | ⟨i,u⟩ <;> rcases y with _ | ⟨j,v⟩
  · exact False.elim h
  · let z := σ.symm j
    refine ⟨z.1,s(none,some (z.2,v)),h,?_⟩
    change s(none,some (σ (z.1,z.2),v)) = s(none,some (j,v))
    simp [z]
  · let z := σ.symm i
    refine ⟨z.1,s(some (z.2,u),none),h,?_⟩
    change s(some (σ (z.1,z.2),u),none) = s(some (i,u),none)
    simp [z]
  · change i = j ∧ G.Adj u v at h
    obtain ⟨rfl,huv⟩ := h
    let z := σ.symm i
    refine ⟨z.1,s(some (z.2,u),some (z.2,v)),⟨rfl,huv⟩,?_⟩
    change s(some (σ (z.1,z.2),u),some (σ (z.1,z.2),v)) = s(some (i,u),some (i,v))
    simp [z]

/-- Every edge includes a vertex carrying a copy index. -/
private theorem tagged_vertex {I V : Type} {G : SimpleGraph V} {r : V}
    (e : Sym2 (Option (I × V))) (he : e ∈ (Hub G r).edgeSet) :
    ∃ i v, some (i,v) ∈ e := by
  revert he
  refine Sym2.inductionOn e (fun x y h => ?_)
  rcases x with _ | ⟨i,u⟩
  · rcases y with _ | ⟨j,v⟩
    · exact False.elim h
    · exact ⟨j,v,Sym2.mem_mk_right ..⟩
  · exact ⟨i,u,Sym2.mem_mk_left ..⟩

private theorem tile_owner {A J I V : Type} {σ : A × J ≃ I} {a : A} {G : SimpleGraph V}
    {r v : V} {i : I} {s : Sym2 (Option (J × V))}
    (h : some (i,v) ∈ Sym2.map (tile σ a G r) s) : (σ.symm i).1 = a := by
  obtain ⟨u,_,eq⟩ := Sym2.mem_map.mp h
  rcases u with _ | ⟨j,w⟩
  · cases eq
  · have hi : σ (a,j) = i := congrArg Prod.fst (Option.some.inj eq)
    rw [←hi,σ.symm_apply_apply]

/-- Group slots into any number of equal-sized blocks. Their images meet at the hub,
but an edge belongs to just one block, so the path counts add. -/
theorem multiply_copies {A J I V : Type} [Fintype A] (σ : A × J ≃ I) (G : SimpleGraph V)
    (r : V) {m : ℕ} (dec : HasPathDecomposition (Hub (I := J) G r) m) :
    HasPathDecomposition (Hub (I := I) G r) (Fintype.card A*m) := by
  refine assemble (fun a => tile σ a G r) ?_ dec
  intro e he
  obtain ⟨a,s,hs,es⟩ := tile_covers σ G r e he
  refine ⟨a,⟨s,hs,es⟩,?_⟩
  rintro a' ⟨s',_,es'⟩
  obtain ⟨i,v,hv⟩ := tagged_vertex e he
  exact (tile_owner (by rwa [es'] : some (i,v) ∈ Sym2.map (tile σ a' G r) s')).symm.trans
    (tile_owner (by rwa [es] : some (i,v) ∈ Sym2.map (tile σ a G r) s))

end RootedGallai

theorem OMA.solution : OMA.R_opg_decomposing_a_connected_graph_into_paths_R2_H1_R1.H3 := by
  intro V G r m dec
  simpa using RootedGallai.multiply_copies (A := Fin 3) (J := Fin 2) finProdFinEquiv G r dec
