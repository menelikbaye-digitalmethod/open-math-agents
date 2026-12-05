import Mathlib.AlgebraicGeometry.Group.Abelian
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.Topology.KrullDimension

/-!
# Does bounded-degree base extension yield Zariski-dense Mordell-Weil group?

Source: https://mathoverflow.net/questions/216359

For positive integers `d` and `n`, does there exist a constant `B = B(d, n)` such that for every
`n`-dimensional abelian variety `A` over a degree-`d` number field `K`, there exists a finite
extension `L / K` with `[L : K] ≤ B` such that `A(L)` is Zariski-dense in `A`?

An abelian variety over a field `K` is formalized as a proper, geometrically integral group scheme
over `Spec K` (following `Mathlib.AlgebraicGeometry.Group.Abelian`), with dimension given by
`topologicalKrullDim A.left`.
-/

namespace OMA.S_mo_216359

open AlgebraicGeometry CategoryTheory

/-- The image of the `L`-rational points `A(L)` in the underlying topological space of `A`,
for a scheme `A` over `Spec K` and a field extension `L / K`. -/
def rationalPoints {K : Type} [Field K] (A : Over (Spec (.of K)))
    (L : Type) [Field L] [Algebra K L] : Set A.left :=
  { x : A.left | ∃ (p : Spec (.of L) ⟶ A.left),
      p ≫ A.hom = Spec.map (CommRingCat.ofHom (algebraMap K L)) ∧
      x ∈ Set.range p }

theorem main :
    ∀ (d n : ℕ), 0 < d → 0 < n →
      ∃ B : ℕ,
        ∀ (K : Type) [Field K] [NumberField K],
          Module.finrank ℚ K = d →
          ∀ (A : Over (Spec (.of K))) [IsProper A.hom] [GeometricallyIntegral A.hom] [GrpObj A],
            topologicalKrullDim A.left = (n : WithBot ℕ∞) →
            ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (_ : FiniteDimensional K L),
              Module.finrank K L ≤ B ∧ Dense (rationalPoints A L) := by
  sorry

end OMA.S_mo_216359
