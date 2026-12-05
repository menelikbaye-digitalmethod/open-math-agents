import Mathlib

/-!
# Schemes locally of finite type

Source: https://mathoverflow.net/questions/244497 (Antoine Ducros, 17 July 2016)
Credit: @sobrien032

Question. Let $k$ be a field. Does it exist an irreducible and separated $k$-scheme locally of finite type which is not of finite type?

`main` states the affirmative answer for every field `k`.

A `k`-scheme is a scheme `X` with a structure morphism `f : X ⟶ Spec (.of k)`.
Irreducibility is `IrreducibleSpace X` for the underlying topological space, including nonemptiness.
Separatedness and local finite type are Mathlib's `IsSeparated` and `LocallyOfFiniteType`
for the structure morphism. Finite type means local finite type together with Mathlib's
`QuasiCompact` for that morphism. The field and the scheme are in the same arbitrary universe.
The entire mathematical question is stated.
-/

namespace OMA.S_mo_244497

open AlgebraicGeometry CategoryTheory

universe u

theorem main : ∀ (k : Type u) [Field k],
    ∃ (X : Scheme.{u}) (f : X ⟶ Spec (.of k)),
      IrreducibleSpace X ∧ IsSeparated f ∧ LocallyOfFiniteType f ∧
        ¬ (LocallyOfFiniteType f ∧ QuasiCompact f) := by
  sorry

end OMA.S_mo_244497
