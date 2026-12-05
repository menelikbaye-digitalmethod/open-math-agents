import OMAStatements.S_mo_344912

open Set Function Topology

theorem OMA.solution : type_of% @OMA.S_mo_344912.main := by
  intro X E Y _ _ _ _ _ _ _ _ _ _ _ _ _ _ u f a hu hf hfSurj haSurj hfactor hconnected
  have ha : IsLocalHomeomorph a := by
    have hcomp : IsLocalHomeomorph (a ∘ f) := hfactor ▸ hu.isLocalHomeomorph
    have hOn := hcomp.isLocalHomeomorphOn.of_comp_right (s := Set.univ)
      hf.isLocalHomeomorphOn
    apply isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mpr
    simpa only [Set.image_univ, hfSurj.range_eq] using hOn
  have hfiber (x : X) : (a ⁻¹' {x}).Subsingleton := by
    apply (hconnected x).isPreconnected.isDiscrete_iff_subsingleton.mp
    apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
    intro y hy
    obtain ⟨U, hU, hyU, hinj⟩ := ha.isLocallyInjective y
    refine ⟨U, hU, ?_⟩
    ext z
    constructor
    · rintro ⟨hzU, hz⟩
      have hz_eq : a z = x := Set.mem_singleton_iff.mp hz
      have hy_eq : a y = x := Set.mem_singleton_iff.mp hy
      exact Set.mem_singleton_iff.mpr (hinj hzU hyU (hz_eq.trans hy_eq.symm))
    · rintro (rfl : z = y)
      exact ⟨hyU, hy⟩
  have haInj : Injective a := by
    intro y z hyz
    exact hfiber (a y) (by simp) (by simpa using hyz.symm)
  let e := ha.toHomeomorphOfBijective ⟨haInj, haSurj⟩
  let groupY : Group Y := e.toEquiv.group
  have : ContinuousMul Y := ⟨e.symm.continuous.comp
    ((e.continuous.comp continuous_fst).mul (e.continuous.comp continuous_snd))⟩
  have : ContinuousInv Y := ⟨e.symm.continuous.comp e.continuous.inv⟩
  refine ⟨groupY, {}, fun y z => ?_⟩
  change e (e.symm (e y * e z)) = e y * e z
  exact e.apply_symm_apply _
