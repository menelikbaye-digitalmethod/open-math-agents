import OMAStatements.S_mo_235797

open OMA.S_mo_235797
open SimpleGraph

theorem separating_edge {V : Type} {G F : SimpleGraph V} {s u v : V}
    (p : G.Walk u v) (hu : F.Reachable s u) (hv : ¬ F.Reachable s v) :
    ∃ a b : V, G.Adj a b ∧ F.Reachable s a ∧ ¬ F.Reachable s b ∧ s(a, b) ∈ p.edges := by
  induction p with
  | nil => exact False.elim (hv hu)
  | @cons a b c hab p ih =>
    by_cases hb : F.Reachable s b
    · obtain ⟨x, y, hxy, hx, hy, he⟩ := ih hb hv
      exact ⟨x, y, hxy, hx, hy, by simp [he]⟩
    · exact ⟨a, b, hab, hu, hb, by simp⟩

theorem forestTree {V : Type} {G : SimpleGraph V} {s t a b : V}
    (F : separatingForests G s t)
    (hab : G.Adj a b) (ha : F.val.Reachable s a) (hb : ¬ F.val.Reachable s b) :
    F.val ⊔ SimpleGraph.edge a b ≤ G ∧ (F.val ⊔ SimpleGraph.edge a b).IsTree := by
  have hEdge : SimpleGraph.edge a b ≤ G := (edge_le_iff G).mpr (Or.inr hab)
  have hnot : ¬ F.val.Reachable a b := fun h => hb (ha.trans h)
  refine ⟨sup_le F.property.1 hEdge, ?_⟩
  rw [isTree_iff]
  refine ⟨(connected_iff_exists_forall_reachable _).mpr ⟨s, ?_⟩,
    F.property.2.1.sup_edge_of_not_reachable hnot⟩
  intro v
  have hst : (F.val ⊔ SimpleGraph.edge a b).Reachable s t := by
    have hbt : F.val.Reachable b t := ((F.property.2.2.2 b).resolve_left hb).symm
    have hab' : (F.val ⊔ SimpleGraph.edge a b).Adj a b := by
      apply (le_sup_right : SimpleGraph.edge a b ≤ F.val ⊔ SimpleGraph.edge a b)
      exact (adj_edge (s := a) (t := b)).mpr ⟨rfl, hab.ne⟩
    exact (ha.mono le_sup_left).trans (hab'.reachable.trans (hbt.mono le_sup_left))
  rcases F.property.2.2.2 v with h | h
  · exact h.mono le_sup_left
  · exact hst.trans (h.mono le_sup_left)

theorem recover_forest {V : Type} {F : SimpleGraph V} {a b : V}
    (hn : ¬ F.Adj a b) :
    (F ⊔ SimpleGraph.edge a b).deleteEdges {s(a, b)} = F := by
  apply edgeSet_injective
  rw [edgeSet_deleteEdges, edgeSet_sup]
  have he : (SimpleGraph.edge a b).edgeSet ⊆ {s(a, b)} := edgeSet_edge_subset
  ext e
  simp only [Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h | h, hx⟩
    · exact h
    · exact False.elim (hx (he h))
  · intro h
    refine ⟨Or.inl h, ?_⟩
    rintro rfl
    exact hn (by simpa using h)

theorem OMA.solution : type_of% @OMA.S_mo_235797.main := by
  classical
  intro V _ G s t hG _
  obtain ⟨p, hp⟩ := (hG.preconnected s t).exists_walk_length_eq_dist
  let E := {e : Sym2 V // e ∈ p.edges.toFinset}
  let _ : Fintype E := inferInstanceAs (Fintype (p.edges.toFinset : Type))
  let _ : Finite (spanningTrees G) := by
    unfold spanningTrees
    infer_instance
  have hc (F : separatingForests G s t) :=
    separating_edge (F := F.val) p (SimpleGraph.Reachable.refl s) F.property.2.2.1
  choose a b hab ha hb he using hc
  let e (F : separatingForests G s t) : E := ⟨s(a F, b F), by simpa using he F⟩
  let T (F : separatingForests G s t) : spanningTrees G :=
    ⟨F.val ⊔ SimpleGraph.edge (a F) (b F), forestTree F (hab F) (ha F) (hb F)⟩
  have hrec (F : separatingForests G s t) :
      (T F).val.deleteEdges {(e F).val} = F.val :=
    recover_forest fun h => hb F ((ha F).trans h.reachable)
  let f (F : separatingForests G s t) := (e F, T F)
  have hf : Function.Injective f := by
    intro F₁ F₂ h
    apply Subtype.ext
    rw [← hrec F₁, ← hrec F₂]
    change (f F₁).2.val.deleteEdges {(f F₁).1.val} =
      (f F₂).2.val.deleteEdges {(f F₂).1.val}
    rw [h]
  calc
    Nat.card (separatingForests G s t) ≤ Nat.card (E × spanningTrees G) :=
      Nat.card_le_card_of_injective f hf
    _ = p.edges.toFinset.card * Nat.card (spanningTrees G) := by
      rw [Nat.card_prod, Nat.card_eq_fintype_card (α := E), Fintype.card_coe]
    _ ≤ G.dist s t * Nat.card (spanningTrees G) := by
      rw [← hp, ← SimpleGraph.Walk.length_edges]
      exact Nat.mul_le_mul_right _ p.edges.toFinset_card_le
