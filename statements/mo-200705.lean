import Mathlib

/-!
# Rigid fields containing $\mathbb{C}$

Source: https://mathoverflow.net/questions/200705
Credit: @jwr404

A field `K` is rigid if it has no nontrivial field automorphisms (`∀ f : K ≃+* K, f = refl`).
The post asks whether a rigid field extension of `ℂ` of minimum possible cardinality is unique
up to field isomorphism (`K₁ ≃+* K₂`). Using `IsMinCardRigidExt` faithfully captures "of the
least cardinality" without depending on the post's edit regarding whether that least cardinality
is `2^ω` or `(2^ω)⁺`.
-/

namespace OMA.S_mo_200705

open Cardinal

/-- A field `K` is rigid if its only field automorphism is the identity. -/
def IsRigidField (K : Type*) [Field K] : Prop :=
  ∀ f : K ≃+* K, f = RingEquiv.refl K

/-- `K` is a rigid extension field of `ℂ` of minimum possible cardinality. -/
def IsMinCardRigidExt (K : Type) [Field K] [Algebra ℂ K] : Prop :=
  IsRigidField K ∧ ∀ (L : Type) [Field L] [Algebra ℂ L], IsRigidField L → #K ≤ #L

theorem main :
    ∀ (K₁ K₂ : Type) [Field K₁] [Field K₂] [Algebra ℂ K₁] [Algebra ℂ K₂],
      IsMinCardRigidExt K₁ → IsMinCardRigidExt K₂ → Nonempty (K₁ ≃+* K₂) := by
  sorry

end OMA.S_mo_200705
