import Mathlib

/-!
# Galois connection for homeomorphisms

Source: https://mathoverflow.net/questions/457481

Let G be the group of homeomorphisms of the real plane fixing the origin. Given a
subgroup U, take its common fixed points and then their pointwise stabilizer in G.
If U equals this closure, is the intersection of all subgroups V of U with closure
U the trivial subgroup?

`main` states that the answer is yes. A disproof would exhibit a closed subgroup
whose intersection contains a nonidentity homeomorphism.

Formalization notes:
* The plane is the product `ℝ × ℝ` with its product topology.
* `OriginGroup` is the stabilizer of the zero point in the homeomorphism group.
* `galoisClosure` takes the pointwise stabilizer in `OriginGroup` of the common
  fixed points of a subgroup. Here closed refers to that operation.
* The infimum of the subgroups in the question is their intersection. The bottom
  subgroup contains only the identity. The theorem represents the final yes/no
  question about this intersection.
-/

namespace OMA.S_mo_457481

abbrev Plane := ℝ × ℝ

instance : MulAction (Plane ≃ₜ Plane) Plane where
  smul f p := f p
  one_smul := Homeomorph.one_apply
  mul_smul := Homeomorph.mul_apply

abbrev OriginGroup := MulAction.stabilizer (Plane ≃ₜ Plane) (0 : Plane)

def galoisClosure (U : Subgroup OriginGroup) : Subgroup OriginGroup :=
  fixingSubgroup OriginGroup (MulAction.fixedPoints U Plane)

theorem main : ∀ U : Subgroup OriginGroup, galoisClosure U = U →
    sInf {V : Subgroup OriginGroup | V ≤ U ∧ galoisClosure V = U} = ⊥ := by
  sorry

end OMA.S_mo_457481
