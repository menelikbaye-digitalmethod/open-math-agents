import Mathlib

/-! A graded isomorphism between two quadratic quotients of a tensor algebra
lifts to a tensor algebra automorphism induced by a linear change of generators.
In particular this automorphism carries the first ideal to the second.

Source: https://mathoverflow.net/questions/484483
-/

namespace OMA.S_mo_484483

open TensorAlgebra

def quadrics (k V : Type) [Field k] [AddCommGroup V] [Module k V] :
    Submodule k (TensorAlgebra k V) :=
  Submodule.span k (Set.range fun p : V × V => ι k p.1 * ι k p.2)

/-- Generate a left ideal from all right multiples of the quadratic relations. -/
def Quadratic {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    (I : Ideal (TensorAlgebra k V)) : Prop :=
  ∃ S : Set (TensorAlgebra k V), S ⊆ quadrics k V ∧
    I = Ideal.span {x | ∃ q ∈ S, ∃ a : TensorAlgebra k V, x = q * a}

theorem main :
    ∀ (k V : Type) [Field k] [AddCommGroup V] [Module k V]
      (I J : Ideal (TensorAlgebra k V)) [I.IsTwoSided] [J.IsTwoSided],
      Quadratic I → Quadratic J →
      ∀ E : (TensorAlgebra k V ⧸ I) ≃ₐ[k] (TensorAlgebra k V ⧸ J),
      let jI := (Ideal.Quotient.mkₐ k I).toLinearMap.comp (ι k)
      let jJ := (Ideal.Quotient.mkₐ k J).toLinearMap.comp (ι k)
      -- A graded isomorphism maps the degree-one component onto itself.
      (jI.range.map E.toLinearMap = jJ.range) →
      ∃ e : V ≃ₗ[k] V, ∃ F : TensorAlgebra k V ≃ₐ[k] TensorAlgebra k V,
        (∀ v : V, F (ι k v) = ι k (e v)) ∧
        (∀ a : TensorAlgebra k V, Ideal.Quotient.mkₐ k J (F a) =
          E (Ideal.Quotient.mkₐ k I a)) ∧
        I.map F.toRingHom = J := by sorry

end OMA.S_mo_484483
