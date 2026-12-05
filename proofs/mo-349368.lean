import OMAStatements.S_mo_349368
import Mathlib

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_349368.main := by
  intro H E Q B p q hq
  let e := RingEquiv.ofBijective (H.map q.op).hom hq
  let f := e.symm.toRingHom.comp (H.map p.op).hom
  letI M := Module.compHom (H.obj (.op Q)) f
  refine ⟨M, ?_⟩
  intro a x
  change e (e.symm (H.map p.op a) * x) = _
  rw [map_mul, e.apply_symm_apply]
  rfl
