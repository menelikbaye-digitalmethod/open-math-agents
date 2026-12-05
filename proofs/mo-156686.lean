import OMAStatements.S_mo_156686
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_156686.main := by
  intro k A _ _ _ _ _ m _
  let R := Localization.AtPrime m
  let f := (IsLocalRing.residue R).comp (algebraMap A R)
  have hf : Function.Surjective f := Ideal.algebraMap_residueField_surjective m
  let g := f.comp (algebraMap k A)
  have hft : g.FiniteType := (RingHom.FiniteType.of_surjective f hf).comp
    (RingHom.finiteType_algebraMap.mpr inferInstance)
  have hg : g.IsIntegral := (RingHom.finite_iff_finiteType_of_isJacobsonRing.mpr hft).to_isIntegral
  let e := RingEquiv.ofBijective g (IsAlgClosed.ringHom_bijective_of_isIntegral g hg)
  exact ⟨e.symm, RingHom.ext fun x => e.symm_apply_apply x⟩
