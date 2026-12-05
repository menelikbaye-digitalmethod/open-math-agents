import Mathlib

/-!
# Can the injective envelope ever be injective for $*$-homomorphisms?

Source: https://mathoverflow.net/questions/409884
Credit: @myonlinecode1988

The question (Chris Ramsey, 2021): Suppose $\mathcal A$ is a unital C$^*$-algebra such that
every unital $*$-homomorphism $\phi : \mathcal A \to \mathcal B$ extends to a unital
$*$-homomorphism $\Phi : I(\mathcal A) \to I(\mathcal B)$. Does this imply
$\mathcal A = I(\mathcal A)$, or can one find a non-trivial exception?

This is an open yes/no question; the source does not say which answer it expects.
`main` states the affirmative answer. A proof of `main` or of its negation (a non-trivial
exception) settles the question.

Conventions.
* $I(\mathcal A)$ is Hamana's injective envelope. Mathlib does not have it, so we use Hamana's
  characterization: a unital C$^*$-algebra `IA` with an injective unital $*$-homomorphism
  `ι : A → IA` is an injective envelope of `A` if `IA` is injective and the extension is rigid,
  that is, the only completely positive map `IA → IA` fixing `ι(A)` is the identity
  (Hamana 1979; Paulsen, *Completely bounded maps and operator algebras*, Ch. 15).
  The injective envelope carries a unique C$^*$-algebra structure in which `A` is a
  C$^*$-subalgebra, so it is unique up to a $*$-isomorphism over `A`.
* A unital C$^*$-algebra `C` is injective if for every operator system `S` (a self-adjoint
  subspace containing the unit) of a unital C$^*$-algebra `D`, every completely positive map
  `S → C` extends to a completely positive map `D → C`. The matrix order on `S` is the one
  inherited from `D`. Completely positive maps on C$^*$-algebras are Mathlib's
  `CompletelyPositiveMap`.
* Since envelopes are unique up to $*$-isomorphism, the hypothesis quantifies over every
  envelope `ιB : B → IB` of every unital C$^*$-algebra `B`. That $\Phi$ extends $\phi$ means
  `Φ ∘ ιA = ιB ∘ φ`. That $\mathcal A = I(\mathcal A)$ means that `ιA` is surjective.
* All C$^*$-algebras live in one universe `u`.
-/

namespace OMA.S_mo_409884

open scoped CStarAlgebra

universe u

/-- A unital C⋆-algebra `C` is injective: for every operator system `S` of a unital
C⋆-algebra `D` (a self-adjoint subspace containing `1`), every completely positive linear map
`S → C` extends to a completely positive linear map `D → C`. -/
def IsInjectiveCStarAlgebra (C : Type u) [CStarAlgebra C] [PartialOrder C]
    [StarOrderedRing C] : Prop :=
  ∀ (D : Type u) [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D]
    (S : Submodule ℂ D), (1 : D) ∈ S → (∀ x ∈ S, star x ∈ S) →
    ∀ φ : S →ₗ[ℂ] C,
      (∀ (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) S),
        0 ≤ M.map (fun x => (x : D)) → 0 ≤ M.map φ) →
      ∃ ψ : D →CP C, ∀ x : S, ψ (x : D) = φ x

/-- `ι : A → IA` is an injective envelope of `A` (Hamana): `ι` is an injective unital
⋆-homomorphism, `IA` is injective, and the extension is rigid: every completely positive map
`IA → IA` that fixes `ι(A)` pointwise is the identity. -/
def IsInjectiveEnvelope {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {IA : Type u} [CStarAlgebra IA] [PartialOrder IA] [StarOrderedRing IA]
    (ι : A →⋆ₐ[ℂ] IA) : Prop :=
  Function.Injective ι ∧ IsInjectiveCStarAlgebra IA ∧
    ∀ ψ : IA →CP IA, (∀ a, ψ (ι a) = ι a) → ∀ x, ψ x = x

/-- If every unital ⋆-homomorphism `φ : A → B` extends to a unital ⋆-homomorphism
`Φ : I(A) → I(B)`, then `A = I(A)`. -/
theorem main :
    ∀ (A : Type u) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
      (IA : Type u) [CStarAlgebra IA] [PartialOrder IA] [StarOrderedRing IA]
      (ιA : A →⋆ₐ[ℂ] IA), IsInjectiveEnvelope ιA →
      (∀ (B : Type u) [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
        (IB : Type u) [CStarAlgebra IB] [PartialOrder IB] [StarOrderedRing IB]
        (ιB : B →⋆ₐ[ℂ] IB), IsInjectiveEnvelope ιB →
        ∀ φ : A →⋆ₐ[ℂ] B, ∃ Φ : IA →⋆ₐ[ℂ] IB, ∀ a, Φ (ιA a) = ιB (φ a)) →
      Function.Surjective ιA := by
  sorry

end OMA.S_mo_409884
