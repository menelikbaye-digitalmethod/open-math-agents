import OMAStatements.S_mo_337675
import Mathlib
open IsLocalRing

theorem OMA.solution : type_of% @OMA.S_mo_337675.main := by
  intro A B _ _ _ _ _ _ g _ e h
  let C := AdicCompletion (maximalIdeal A) A
  let D := AdicCompletion (maximalIdeal B) B
  have comm : e.toRingHom.comp (algebraMap A C) = (algebraMap B D).comp g := RingHom.ext h
  constructor
  · intro x y hxy
    apply AdicCompletion.of_injective (maximalIdeal A) A
    apply e.injective
    change e (algebraMap A _ x) = e (algebraMap A _ y)
    rw [h, h, hxy]
  · haveI : Module.Flat B D := AdicCompletion.flat_of_isNoetherian _
    haveI : Module.FaithfullyFlat B D := Module.FaithfullyFlat.of_flat_of_isLocalHom
    have heq : Ideal.map (algebraMap B D) (Ideal.map g (maximalIdeal A)) = Ideal.map (algebraMap B D) (maximalIdeal B) := by
      rw [Ideal.map_map, ← comm, ← Ideal.map_map, ← AdicCompletion.maximalIdeal_eq_map_of_fg (Ideal.fg_of_isNoetherianRing _), ← AdicCompletion.maximalIdeal_eq_map_of_fg (Ideal.fg_of_isNoetherianRing _)]
      exact map_maximalIdeal_of_surjective _ e.surjective
    simpa only [Ideal.comap_map_eq_self_of_faithfullyFlat] using congrArg (Ideal.comap (algebraMap B D)) heq
