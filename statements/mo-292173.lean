import Mathlib

/-!
# Geometric interpretation of a formula for the induced character (fix point localization?)

Source: https://mathoverflow.net/questions/292173

An equivariant sheaf on a finite discrete space has section space the
product of its stalks. A group element permutes the stalks, so only the
blocks at fixed stalks contribute to the trace. For the sheaf associated
to a representation of H, the section representation on G/H is induction.
The argument uses no finiteness condition on the acting group itself.
-/

namespace OMA.S_mo_292173

open scoped BigOperators

theorem main : ∀ {F G X : Type*} [Field F] [Group G] [Fintype X] [DecidableEq X]
    [MulAction G X] {V : X → Type*}
    [∀ x, AddCommGroup (V x)] [∀ x, Module F (V x)] [∀ x, FiniteDimensional F (V x)]
    (g : G) (stalk : ∀ x : X, V (g⁻¹ • x) →ₗ[F] V x)
    (T : Module.End F (∀ x, V x))
    (sectionAction : ∀ s x, T s x = stalk x (s (g⁻¹ • x))),
    LinearMap.trace F (∀ x, V x) T =
      ∑ x : X, if hx : g⁻¹ • x = x then
        LinearMap.trace F (V x)
          ((stalk x).comp (cast (congrArg (fun y => V x →ₗ[F] V y) hx.symm)
            (LinearMap.id : V x →ₗ[F] V x)))
      else 0 := by
  sorry

end OMA.S_mo_292173
