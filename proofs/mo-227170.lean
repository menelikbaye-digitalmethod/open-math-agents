import OMAStatements.S_mo_227170
import Mathlib

universe u

namespace OMA.P_mo_227170

open Filter Topology OMA.S_mo_227170

lemma top_fine (X : Type u) [t : TopologicalSpace X]
    (h : ∃ v : UniformSpace X, v.toTopologicalSpace = t) :
    (fineUniformity X).toTopologicalSpace = t := by
  obtain ⟨v, hv⟩ := h
  have : Nonempty {v : UniformSpace X // v.toTopologicalSpace = t} := ⟨⟨v, hv⟩⟩
  have key : ∀ w : {v : UniformSpace X // v.toTopologicalSpace = t},
      (UniformSpace.comap id w.1).toTopologicalSpace = t := fun w => by
    rw [UniformSpace.toTopologicalSpace_comap, @induced_id _ w.1.toTopologicalSpace]
    exact w.2
  rw [fineUniformity, UniformSpace.toTopologicalSpace_iInf]
  simp only [key]
  exact iInf_const

lemma forward (X : Type u) (w : UniformSpace X) (s : SetRel X X)
    (hs : s ∈ @uniformity X w) :
    ∃ D ∈ @willardBase X w.toTopologicalSpace, D ⊆ s := by
  obtain ⟨V, ⟨hV, hVo⟩, hVs⟩ := (@uniformity_hasBasis_open X w).mem_iff.mp hs
  let f : ℕ → {W : SetRel X X // W ∈ @uniformity X w ∧ IsOpen W} := fun n =>
    Nat.rec ⟨V, hV, hVo⟩ (fun _ W =>
      ⟨Classical.choose (comp_open_symm_mem_uniformity_sets W.2.1),
        (Classical.choose_spec (comp_open_symm_mem_uniformity_sets W.2.1)).1,
        (Classical.choose_spec (comp_open_symm_mem_uniformity_sets W.2.1)).2.1⟩) n
  have hrefl : ∀ n, SetRel.id ⊆ (f n).1 := fun n => by
    rintro ⟨a, b⟩ hab
    rw [SetRel.mem_id] at hab
    subst hab
    exact refl_mem_uniformity (f n).2.1
  refine ⟨V, ⟨hVo, hrefl 0, fun n => (f n).1, rfl, fun n => ⟨(f n).2.2, hrefl n⟩, fun n => ?_⟩,
    hVs⟩
  exact (Classical.choose_spec (comp_open_symm_mem_uniformity_sets (f n).2.1)).2.2.2

lemma backward (X : Type u) [t : TopologicalSpace X] (u0 : UniformSpace X)
    (hu0 : u0.toTopologicalSpace = t) (D : SetRel X X) (hD : D ∈ willardBase X) :
    D ∈ (fineUniformity X).uniformity := by
  obtain ⟨-, -, Ds, h0, hopen, hcomp⟩ := hD
  have hid : ∀ n (a : X), (a, a) ∈ Ds n := fun n a => (hopen n).2 (SetRel.mem_id.mpr rfl)
  have hmono : ∀ n, Ds (n + 1) ⊆ Ds n := by
    rintro n ⟨a, b⟩ hab
    exact hcomp n ⟨b, hab, hid (n + 1) b⟩
  let E : ℕ → SetRel X X := fun n => Ds n ∩ Prod.swap ⁻¹' Ds n
  have hEanti : Antitone E := antitone_nat_of_succ_le fun n p hp =>
    ⟨hmono n hp.1, hmono n hp.2⟩
  let B : FilterBasis (X × X) :=
    { sets := Set.range E
      nonempty := ⟨E 0, 0, rfl⟩
      inter_sets := by
        rintro _ _ ⟨m, rfl⟩ ⟨n, rfl⟩
        exact ⟨E (max m n), ⟨_, rfl⟩,
          Set.subset_inter (hEanti (le_max_left _ _)) (hEanti (le_max_right _ _))⟩ }
  let core : UniformSpace.Core X := UniformSpace.Core.mkOfBasis B
    (by
      rintro _ ⟨n, rfl⟩ x
      exact ⟨hid n x, hid n x⟩)
    (by
      rintro _ ⟨n, rfl⟩
      exact ⟨E n, ⟨n, rfl⟩, fun p hp => ⟨hp.2, hp.1⟩⟩)
    (by
      rintro _ ⟨n, rfl⟩
      refine ⟨E (n + 1), ⟨n + 1, rfl⟩, ?_⟩
      rintro ⟨a, c⟩ ⟨b, hab, hbc⟩
      exact ⟨hcomp n ⟨b, hab.1, hbc.1⟩, hcomp n ⟨b, hbc.2, hab.2⟩⟩)
  let V : UniformSpace X := UniformSpace.ofCore core
  have hVD : D ∈ @uniformity X V := by
    have : E 0 ∈ B.filter := B.mem_filter_of_mem ⟨0, rfl⟩
    exact mem_of_superset this (h0 ▸ Set.inter_subset_left)
  have htop : t ≤ V.toTopologicalSpace := by
    apply le_of_nhds_le_nhds
    intro x
    rw [@nhds_eq_comap_uniformity X V x]
    have hb : (Filter.comap (Prod.mk x) B.filter).HasBasis (fun _ : ℕ => True)
        (fun n => Prod.mk x ⁻¹' E n) := by
      have := (B.hasBasis.comap (Prod.mk x))
      refine ⟨fun s => ?_⟩
      rw [this.mem_iff]
      constructor
      · rintro ⟨_, ⟨n, rfl⟩, hn⟩
        exact ⟨n, trivial, hn⟩
      · rintro ⟨n, -, hn⟩
        exact ⟨E n, ⟨n, rfl⟩, hn⟩
    show _ ≤ Filter.comap (Prod.mk x) B.filter
    rw [hb.ge_iff]
    intro n _
    apply IsOpen.mem_nhds
    · exact (((hopen n).1.inter ((hopen n).1.preimage continuous_swap)).preimage
        (continuous_const.prodMk continuous_id))
    · exact ⟨hid n x, hid n x⟩
  let W : UniformSpace X := V ⊓ u0
  have hW : W.toTopologicalSpace = t := by
    show V.toTopologicalSpace ⊓ u0.toTopologicalSpace = t
    rw [hu0]
    exact inf_eq_right.mpr htop
  have hle : fineUniformity X ≤ V := by
    refine (iInf_le _ ⟨W, hW⟩).trans ?_
    show UniformSpace.comap id W ≤ V
    rw [uniformSpace_comap_id]
    exact inf_le_left
  exact hle hVD

end OMA.P_mo_227170

open Filter OMA.S_mo_227170 OMA.P_mo_227170

theorem OMA.solution : type_of% @OMA.S_mo_227170.main := by
  intro X t h s
  constructor
  · intro hs
    have := forward X (fineUniformity X) s hs
    rwa [top_fine X h] at this
  · rintro ⟨D, hD, hDs⟩
    obtain ⟨u0, hu0⟩ := h
    exact mem_of_superset (backward X u0 hu0 D hD) hDs
