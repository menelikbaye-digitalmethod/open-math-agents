import OMAStatements.S_mo_266368
import Mathlib

open OMA.S_mo_266368

theorem OMA.solution : type_of% @OMA.S_mo_266368.main := by
  intro G _ _ hn
  classical
  constructor
  · refine ⟨maxCyclic G, ?_, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · intro H hH
      refine ⟨?_, hH.1⟩
      intro ht
      obtain ⟨x,hx⟩ := H.isCyclic_iff_exists_zpowers_eq_top.mp hH.1
      exact hn (isCyclic_iff_exists_zpowers_eq_top.mpr ⟨x,hx.trans ht⟩)
    · intro x
      let s : Set (Subgroup G) := {H | IsCyclic H}
      have hx : Subgroup.zpowers x ∈ s := Subgroup.isCyclic_zpowers x
      obtain ⟨K,hK,hm⟩ := s.toFinite.exists_le_maximal hx
      exact ⟨K, hm, Subgroup.zpowers_le.mp hK⟩
    · intro H hH K hK
      obtain ⟨g,rfl⟩ := hK
      let e := MulAut.conj g
      change Maximal (fun L : Subgroup G => IsCyclic L) (H.map e.toMonoidHom)
      refine ⟨(e.subgroupMap H).isCyclic.mp hH.1, ?_⟩
      intro L hL hle
      have hc0 : IsCyclic (L.comap e.toMonoidHom) := by
        have he : L.map e.symm.toMonoidHom = L.comap e.toMonoidHom := by
          simpa only [MulEquiv.symm_symm, MulEquiv.toMonoidHom_eq_coe] using Subgroup.map_equiv_eq_comap_symm e.symm L
        rw [← he]
        exact (e.symm.subgroupMap L).isCyclic.mp hL
      have ht := hH.2 hc0 (Subgroup.map_le_iff_le_comap.mp hle)
      intro y hy
      exact ⟨e.symm y, ht (by change e (e.symm y) ∈ L; simpa), e.apply_symm_apply y⟩
  · rintro n ⟨C,hC,rfl⟩
    refine Set.ncard_le_ncard ?_ (Set.toFinite _)
    apply Set.image_mono
    intro H hH
    obtain ⟨x,hx⟩ := H.isCyclic_iff_exists_zpowers_eq_top.mp hH.1
    obtain ⟨K,hK,hxK⟩ := hC.2.1 x
    have hle : H ≤ K := hx ▸ Subgroup.zpowers_le.mpr hxK
    have heq : H = K := le_antisymm hle (hH.2 (hC.1 K hK).2 hle)
    exact heq ▸ hK
