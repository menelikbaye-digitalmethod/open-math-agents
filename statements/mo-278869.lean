import Mathlib

/-!
# Closed sets in Wilson's proof of Galois automorphism extension

Source: https://mathoverflow.net/questions/278869

In Wilson's proof, `B_N` consists of families in the product of the finite Galois groups
whose `N`-coordinate agrees with a given F-isomorphism `γ` on `N ∩ M₁`, and whose coordinates
for `L ≤ N` agree with the restriction of the `N`-coordinate. The question asks why every
`B_N` is closed, why finite intersections are nonempty, and why the total intersection lies
in the inverse limit. `main` states these three claims. A disproof would exhibit a failure of
at least one of them.

Formalization notes:
* `FiniteGaloisIntermediateField F K` indexes precisely the finite Galois intermediate
  extensions of `K/F`. The product has the topology induced by the discrete topologies of
  its factors.
* The restriction equalities compare values in the ambient field `K`. In particular, no
  normality or stability assumption is imposed on `N ∩ M₁`.
* `CompatibleBelow σ N` expresses the restriction equalities for all `L ≤ N`. Requiring it
  for every `N` describes the inverse limit as a subset of the product.
-/

namespace OMA.S_mo_278869

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

abbrev Family (F K : Type*) [Field F] [Field K] [Algebra F K] :=
  (L : FiniteGaloisIntermediateField F K) → (L ≃ₐ[F] L)

def CompatibleBelow (σ : Family F K) (N : FiniteGaloisIntermediateField F K) : Prop :=
  ∀ (L : FiniteGaloisIntermediateField F K) (h : L ≤ N) (x : L),
    (σ L x : K) = (σ N (IntermediateField.inclusion
      (show L.toIntermediateField ≤ N.toIntermediateField from h) x) : K)

def Cylinder {M₁ M₂ : IntermediateField F K} (γ : M₁ ≃ₐ[F] M₂)
    (N : FiniteGaloisIntermediateField F K) : Set (Family F K) :=
  {σ | (∀ (x : N) (hx : (x : K) ∈ M₁), (σ N x : K) = (γ ⟨(x : K), hx⟩ : K)) ∧
    CompatibleBelow σ N}

theorem main : ∀ [IsGalois F K] (M₁ M₂ : IntermediateField F K) (γ : M₁ ≃ₐ[F] M₂),
    letI : ∀ L : FiniteGaloisIntermediateField F K, TopologicalSpace (L ≃ₐ[F] L) := fun _ => ⊥
    (∀ N, IsClosed (Cylinder γ N)) ∧
    (∀ s : Finset (FiniteGaloisIntermediateField F K), (⋂ N ∈ s, Cylinder γ N).Nonempty) ∧
    (⋂ N, Cylinder γ N) ⊆ {σ | ∀ N, CompatibleBelow σ N} := by
  sorry

end OMA.S_mo_278869
