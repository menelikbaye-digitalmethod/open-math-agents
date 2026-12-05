import Mathlib
/-! # Nonzero second extension for the additive plane
https://mathoverflow.net/questions/132133
-/
namespace OMA.S_mo_132133
abbrev Plane := ℚ × ℚ
structure Rep where
  V : Type
  [grp : AddCommGroup V]
  [modl : Module ℚ V]
  [fd : FiniteDimensional ℚ V]
  act : Plane → V →ₗ[ℚ] V
  zero_act : act 0 = LinearMap.id
  add_act : ∀ p q, act (p+q) = (act p).comp (act q)
  regular : ∀ v (l : V →ₗ[ℚ] ℚ), ∃ f : MvPolynomial (Fin 2) ℚ, ∀ p : Plane,
    l (act p v) = MvPolynomial.eval ![p.1,p.2] f
instance (A : Rep) : AddCommGroup A.V := A.grp
instance (A : Rep) : Module ℚ A.V := A.modl
instance (A : Rep) : FiniteDimensional ℚ A.V := A.fd
structure Hom (A B : Rep) extends A.V →ₗ[ℚ] B.V where
  eqv : ∀ p v, toLinearMap (A.act p v) = B.act p (toLinearMap v)
structure ExtSeq (A B : Rep) where
  L : Rep
  R : Rep
  i : Hom B L
  d : Hom L R
  e : Hom R A
  inj : Function.Injective i.toLinearMap
  exL : LinearMap.range i.toLinearMap = LinearMap.ker d.toLinearMap
  exR : LinearMap.range d.toLinearMap = LinearMap.ker e.toLinearMap
  surj : Function.Surjective e.toLinearMap
def Arrow {A B : Rep} (S T : ExtSeq A B) : Prop :=
  ∃ (f : Hom S.L T.L) (g : Hom S.R T.R),
    (∀ v, f.toLinearMap (S.i.toLinearMap v) = T.i.toLinearMap v) ∧
    (∀ v, g.toLinearMap (S.d.toLinearMap v) = T.d.toLinearMap (f.toLinearMap v)) ∧
    (∀ v, T.e.toLinearMap (g.toLinearMap v) = S.e.toLinearMap v)
theorem main : ∃ (A B : Rep) (S T : ExtSeq A B), ¬ Relation.EqvGen Arrow S T := by sorry
end OMA.S_mo_132133
