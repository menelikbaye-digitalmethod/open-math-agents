import Mathlib

namespace OMA.S_mo_68101

/-!
MathOverflow 68101, "p-groups realisable as 1+J, where J is a nilpotent finite F-algebra"
(https://mathoverflow.net/questions/68101).

"There is a functor F: {finite nilpotent Algebra over a finite field F} -> {finite p-groups}
sending J to 1+J. ... I want to know which classes of p-groups are realisable as 1+J ... if someone
has an interesting example of a p-group not realisable as 1+J, I would be glad if you post it."

The answer gives such an example: "the cyclic group of order 8 is not of the form 1 + J".

Formalization: a finite nilpotent algebra over the finite field `F` is realised inside a unital
finite `F`-algebra `A` (for instance its unitization `F·1 ⊕ J`) as a non-unital subalgebra `J` all
of whose elements are nilpotent (for finite-dimensional algebras this is the same as `J` being
nilpotent). `onePlus J` is the set of units `u` with `u - 1 ∈ J`, i.e. the group `1 + J`.
`main` states that `1 + J` is never isomorphic to the cyclic group of order 8.
-/

/-- The units of the form `1 + j`, `j ∈ J`. -/
def onePlus {F A : Type} [Field F] [Ring A] [Algebra F A] (J : NonUnitalSubalgebra F A) :
    Submonoid Aˣ where
  carrier := {u | (u : A) - 1 ∈ J}
  mul_mem' {u v} hu hv := by
    have h : ((u * v : Aˣ) : A) - 1 = ((u : A) - 1) * ((v : A) - 1) + ((u : A) - 1) + ((v : A) - 1) := by
      simp only [Units.val_mul]; noncomm_ring
    rw [Set.mem_ofPred_eq, h]
    exact J.add_mem (J.add_mem (J.mul_mem hu hv) hu) hv
  one_mem' := by simp

theorem main : ∀ (F : Type) [Field F] [Fintype F] (A : Type) [Ring A] [Algebra F A] [Finite A]
    (J : NonUnitalSubalgebra F A), (∀ x ∈ J, IsNilpotent x) →
    IsEmpty (onePlus J ≃* Multiplicative (ZMod 8)) := by
  sorry

end OMA.S_mo_68101
