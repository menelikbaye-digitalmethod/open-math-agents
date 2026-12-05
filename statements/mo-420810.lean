import Mathlib
/-! # What's the slope of a zero sheaf?
Source: https://mathoverflow.net/questions/420810

There are two parts to the answer. Under the literal convention assigning
`+∞` to every torsion sheaf (torsion detected by zero generic fiber), the
zero sheaf has slope `+∞`. But values on nonzero sheaves alone do not force
a value on the zero sheaf: changing that value to any chosen extended real
number leaves all nonzero slopes unchanged. In particular `-∞` is possible
only after exempting zero from the torsion convention. We state this for
any zero-preserving generic-fiber functor and any categorical zero sheaf.
-/
namespace OMA.S_mo_420810
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
 theorem main :
    ∀ (X : Scheme) (K : Type) [Field K]
      (genericFiber : X.Modules ⥤ ModuleCat K)
      [genericFiber.PreservesZeroMorphisms]
      (μ : X.Modules → EReal),
      (∀ E, IsZero (genericFiber.obj E) → μ E = ⊤) →
      (∀ Z : X.Modules, IsZero Z → μ Z = ⊤ ∧ μ Z ≠ ⊥) ∧
      (∀ a : EReal, ∃ ν : X.Modules → EReal,
        (∀ Z, IsZero Z → ν Z = a) ∧
        (∀ E, ¬ IsZero E → ν E = μ E) ∧
        (∀ E, ¬ IsZero E → IsZero (genericFiber.obj E) → ν E = ⊤)) := by sorry
end OMA.S_mo_420810
