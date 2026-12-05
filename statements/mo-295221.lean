import Mathlib

/-!
# Holomorphic vector fields and derivations

Source: https://mathoverflow.net/questions/295221 (Evangelion045, 2018-03-14; CC BY-SA).
Credit: @Toolbloxindex

For a complex manifold $M$ and a domain $U$ in $M$, the question is: Is every derivation of the complex algebra of holomorphic functions $\mathcal{O}(U)$ induced by a holomorphic vector field defined on $U$?

Conventions: The manifold is Hausdorff and second countable, with analytic charts over the complex vector space `Fin n → ℂ` for a finite dimension `n : ℕ`. A domain is a nonempty connected open subset, possibly all of the ambient manifold, with the inherited charts. Holomorphic functions and holomorphic sections of the tangent bundle use Mathlib's manifold analyticity regularity `ω`. The derivations are Mathlib's algebraic `ℂ`-linear derivations of the pointwise function algebra into itself. A vector field induces a derivation when the value on each function at each point is the manifold derivative of that function applied to the field at the point.

Not stated here: The author's suggestion concerning Stein manifolds and Cartan's theorem B.
-/

namespace OMA.S_mo_295221

open scoped Manifold ContDiff

universe u

/-- The pointwise complex algebra of holomorphic functions on an open subset. -/
abbrev HolomorphicFunctions (n : ℕ) {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Fin n → ℂ) M] (U : TopologicalSpace.Opens M) :=
  ContMDiffMap 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, ℂ) U ℂ ω

/-- A tangent vector field is holomorphic when its section of the tangent bundle is analytic. -/
def IsHolomorphicVectorField (n : ℕ) {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Fin n → ℂ) M] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω M]
    (U : TopologicalSpace.Opens M)
    (X : (x : U) → TangentSpace 𝓘(ℂ, Fin n → ℂ) x) : Prop :=
  ContMDiff 𝓘(ℂ, Fin n → ℂ) (𝓘(ℂ, Fin n → ℂ)).tangent ω
    (fun x => Bundle.TotalSpace.mk x (X x) : U → TangentBundle 𝓘(ℂ, Fin n → ℂ) U)

theorem main :
    ∀ (n : ℕ) (M : Type u) [TopologicalSpace M] [T2Space M]
      [SecondCountableTopology M] [ChartedSpace (Fin n → ℂ) M]
      [IsManifold 𝓘(ℂ, Fin n → ℂ) ω M] (U : TopologicalSpace.Opens M),
      (IsConnected (U : Set M) →
        ∀ D : Derivation ℂ (HolomorphicFunctions n U) (HolomorphicFunctions n U),
          ∃ X : (x : U) → TangentSpace 𝓘(ℂ, Fin n → ℂ) x,
            IsHolomorphicVectorField n U X ∧
              ∀ (f : HolomorphicFunctions n U) (x : U),
                (D f) x = mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, ℂ) f x (X x)) := by
  sorry

end OMA.S_mo_295221
