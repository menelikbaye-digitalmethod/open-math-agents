import OMAStatements.S_mo_299330
import Mathlib

namespace OMA.S_mo_299330
private theorem mirror_sq {I} (d : Disk I) : mirror (mirror d) = d := by
  cases d
  simp [mirror]

private theorem continuous_mirror {I} : Continuous (@mirror I) := by
  apply continuous_induced_rng.mpr
  have h : Continuous (fun d : Disk I => (d.c,d.r)) := continuous_induced_dom
  exact h.fst.neg.prodMk h.snd

private def opposite {X} [TopologicalSpace X] (A : Algebra X) : Algebra X where
  op d v := A.op (mirror d) v
  cont I _ := (A.cont I).comp ((continuous_mirror.comp continuous_fst).prodMk continuous_snd)
  unitLaw d v hc hr := A.unitLaw _ v (by simp [mirror,hc]) hr
  relabel e d z v hc hr := A.relabel e (mirror d) (mirror z) v (fun i => congrArg Neg.neg (hc i)) hr
  substLaw d f z v hc hr := A.substLaw (mirror d) (fun i => mirror (f i)) (mirror z) v (by intro i j; simp [mirror,hc]; ring) hr
end OMA.S_mo_299330

open OMA.S_mo_299330 in
theorem OMA.solution : type_of% @OMA.S_mo_299330.main := by
  intro X inst A
  refine ⟨opposite A.toAlgebra, fun _ _ => rfl, ?_⟩
  let h : X ≃ₜ X := { toFun := A.gen, invFun := A.gen, left_inv := A.square, right_inv := A.square, continuous_toFun := A.continuous_gen, continuous_invFun := A.continuous_gen }
  refine ⟨{ toHomeomorph := h, preserves := ?_, reflects := ?_ }, fun _ => rfl, fun _ => rfl⟩
  · intro I _ d v
    exact (A.eval_equivariant d v).symm
  · intro I _ d v
    change A.gen (A.op (mirror d) v) = A.op d (A.gen ∘ v)
    simpa only [mirror_sq] using (A.eval_equivariant (mirror d) v).symm
