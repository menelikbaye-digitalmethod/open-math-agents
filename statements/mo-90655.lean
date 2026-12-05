import Mathlib

/-! Source: https://mathoverflow.net/questions/90655 -/

namespace OMA.S_mo_90655

open CategoryTheory Rep

universe u

/-- For a subgroup of a finite symmetric group, induction is both left and right adjoint to restriction. Induction and coinduction are naturally isomorphic and preserve finite-dimensionality. -/
theorem main : ∀ (k H : Type u) [Field k] [Group H] [Finite H] (S : Subgroup H),
  Nonempty (indFunctor.{u} k S.subtype ⊣ resFunctor.{u} (k := k) S.subtype) ∧
  Nonempty (resFunctor.{u} (k := k) S.subtype ⊣ indFunctor.{u} k S.subtype) ∧
  Nonempty (indFunctor.{u} k S.subtype ≅ coindFunctor.{u} k S.subtype) ∧
  (∀ A : Rep.{u} k S, FiniteDimensional k A.V →
    FiniteDimensional k (ind S.subtype A).V ∧ FiniteDimensional k (coind S.subtype A).V) := by sorry

end OMA.S_mo_90655
