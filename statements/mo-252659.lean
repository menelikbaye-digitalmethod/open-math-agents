import Mathlib
/-! # Equivariant meromorphic functions
Source: https://mathoverflow.net/questions/252659

A counterexample uses the trivial action on a second Riemann sphere.
We model the target sphere by `Option ℂ`, with `none` denoting infinity.
The Möbius transformations z ↦ -z and z ↦ 1/z belong to its Klein four
subgroup. Equivariance for this subgroup would imply the two equations
below. In fact no set-theoretic function from the second sphere satisfies
them, so in particular no meromorphic function does.
-/
namespace OMA.S_mo_252659

noncomputable def negSphere : Option ℂ → Option ℂ
  | none => none
  | some z => some (-z)

noncomputable def invSphere : Option ℂ → Option ℂ
  | none => some 0
  | some z => if z = 0 then none else some z⁻¹

/-- For the trivial source action, no function is equivariant even for
these two Möbius transformations. This disproves general existence. -/
theorem main : ¬ ∃ f : Option ℂ → Option ℂ,
    (∀ x, f x = negSphere (f x)) ∧
    (∀ x, f x = invSphere (f x)) := by sorry
end OMA.S_mo_252659
