import OMAStatements.S_mo_21482

open OMA.S_mo_21482 Set Filter
open scoped BigOperators Topology

section

variable {R : Type*} [Ring R] [TopologicalSpace R] [IsTopologicalRing R]
  [LocallyCompactSpace R]

private theorem compact_representatives (H : Subring R)
    [CompactSpace (R ⧸ H.toAddSubgroup)] :
    ∃ K : Set R, IsCompact K ∧ ∀ a : R, ∃ h : H, a + (h : R) ∈ K := by
  classical
  let Q := R ⧸ H.toAddSubgroup
  let q : R →+ Q := QuotientAddGroup.mk' H.toAddSubgroup
  have hsurj : Function.Surjective q := QuotientAddGroup.mk_surjective
  choose a ha using hsurj
  choose L hL hN using fun z : Q => exists_compact_mem_nhds (a z)
  let W (z : Q) := q '' interior (L z)
  have hopen (z : Q) : IsOpen (W z) :=
    QuotientAddGroup.isOpenMap_coe _ isOpen_interior
  have hcover : (univ : Set Q) ⊆ ⋃ z, W z := by
    intro z _
    exact mem_iUnion.mpr ⟨z, a z, mem_interior_iff_mem_nhds.mpr (hN z), ha z⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover W hopen hcover
  refine ⟨⋃ z ∈ t, L z, t.isCompact_biUnion (fun z _ => hL z), ?_⟩
  intro x
  have hxt := ht (mem_univ (q x))
  rcases mem_iUnion.mp hxt with ⟨z, hz⟩
  rcases mem_iUnion.mp hz with ⟨hzt, y, hy, heq⟩
  have hd : y - x ∈ H.toAddSubgroup := by
    apply (QuotientAddGroup.eq_zero_iff (N := H.toAddSubgroup) (y - x)).mp
    change q (y - x) = 0
    rw [map_sub, heq, sub_self]
  refine ⟨⟨y - x, hd⟩, mem_iUnion.mpr ⟨z, mem_iUnion.mpr ⟨hzt, ?_⟩⟩⟩
  change x + (y - x) ∈ L z
  convert interior_subset hy using 1
  abel

end

section

variable {R : Type*} [Ring R] {n : ℕ}

set_option maxHeartbeats 600000 in
private theorem normalize_entries (H : Subring R) (K : Set R)
    (hK : ∀ a : R, ∃ h : H, a + (h : R) ∈ K) (x : UpperEntry n → R) :
    ∃ h : UpperEntry n → H, ∀ e, upperMul x (fun j => (h j : R)) e ∈ K := by
  classical
  let rel (e e' : UpperEntry n) : Prop := entryWidth e < entryWidth e'
  have wf : WellFounded rel := (measure entryWidth).wf
  let f (e : UpperEntry n) (rec : ∀ e', rel e' e → H) : H :=
    Classical.choose (hK (x e + upperCarry x e (fun j hj => (rec j hj : R))))
  let y := wf.fix f
  refine ⟨y, fun e => ?_⟩
  have he : y e = f e (fun j _ => y j) := wf.fix_eq f e
  have hc := Classical.choose_spec (hK (x e + upperCarry x e (fun j _ => (y j : R))))
  change x e + (y e : R) + upperCarry x e (fun j _ => (y j : R)) ∈ K
  rw [add_right_comm, he]
  exact hc

end

theorem OMA.solution : type_of% @OMA.S_mo_21482.main := by
  intro R _ _ _ _ H _
  classical
  obtain ⟨K, hK, hrep⟩ := compact_representatives H
  refine ⟨K, hK, hrep, fun n => ⟨normalize_entries H K hrep, ?_, inferInstance⟩⟩
  let F : (UpperEntry n → R) → Quot (rightRelated H n) := Quot.mk _
  have hcont : Continuous F := continuous_quot_mk
  let P : Set (UpperEntry n → R) := Set.pi univ (fun _ => K)
  have hP : IsCompact P := isCompact_univ_pi (fun _ => hK)
  have hall : F '' P = univ := by
    apply Set.eq_univ_of_forall
    intro q
    induction q using Quot.inductionOn with
    | _ x =>
      obtain ⟨h,hh⟩ := normalize_entries H K hrep x
      refine ⟨upperMul x (fun j => (h j : R)), fun e _ => hh e, ?_⟩
      exact (Quot.sound ⟨h,rfl⟩).symm
  exact ⟨hall ▸ hP.image hcont⟩
