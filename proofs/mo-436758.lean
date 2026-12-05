import OMAStatements.S_mo_436758
import Mathlib
noncomputable section
private abbrev A := MonoidAlgebra (ZMod 2) (ZMod 3)ˣ
private def t : A := MonoidAlgebra.single 1 1 + MonoidAlgebra.single (-1) 1
private theorem tt : t * t = 0 := by
  unfold t
  simp only [add_mul, mul_add, MonoidAlgebra.single_mul_single, one_mul, mul_one, neg_mul_neg]
  rw [add_comm (MonoidAlgebra.single (-1 : (ZMod 3)ˣ) (1 : ZMod 2)) (MonoidAlgebra.single 1 1), add_add_add_comm, ← MonoidAlgebra.single_add, ← MonoidAlgebra.single_add]
  simp [CharTwo.add_self_eq_zero]
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_436758.main) := by
  intro h
  let I : Ideal A := LinearMap.range (LinearMap.mulRight A t)
  let f := (LinearMap.mulRight A t).rangeRestrict
  haveI : Module.Projective A I := h 3 (ZMod 2) I
  have fs : Function.Surjective f := by
    intro y
    rcases y with ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := hy
    exact ⟨x, rfl⟩
  obtain ⟨s, hs⟩ := Module.projective_lifting_property f (LinearMap.id : I →ₗ[A] I) fs
  let u : I := f 1
  have hu : (u : A) = t := by simp [u,f]
  have hz : t • u = 0 := by
    apply Subtype.ext
    change t * (u : A) = 0
    rw [hu,tt]
  have hz' := congrArg s hz
  simp only [map_smul, map_zero] at hz'
  have he := LinearMap.congr_fun hs u
  have eq : s u * t = t := by simpa [f,hu] using congrArg Subtype.val he
  have ht : t = 0 := by
    rw [← eq, mul_comm]
    exact hz'
  have bad := congrArg (fun a : A => a.coeff (1 : (ZMod 3)ˣ)) ht
  have hn : (-1 : (ZMod 3)ˣ) ≠ 1 := by decide
  norm_num [t, MonoidAlgebra.single_apply,Finsupp.single_apply,hn] at bad
end
