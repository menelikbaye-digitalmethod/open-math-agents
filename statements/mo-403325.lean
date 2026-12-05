import Mathlib

/-!
# Hereditarily prime Banach spaces (MathOverflow 403325, Question I)

Claim (Question I, asked by S Argyros): is every hereditarily prime Banach space
isomorphic to a Hilbert space?

A Banach space `X` is *prime* if every infinite-dimensional complemented (closed) subspace is
isomorphic to `X`. It is *hereditarily prime* if every infinite-dimensional closed subspace is
prime. The statement below formalizes the claim for arbitrary Banach spaces over `ℝ` or `ℂ`,
with no separability assumption. "Isomorphic" means linear homeomorphism.

Source: https://mathoverflow.net/questions/403325

-- Credit: @max-otc
-/
namespace OMA.S_mo_403325

/-- `E` is prime: every infinite-dimensional complemented subspace of `E` is isomorphic to `E`. -/
def IsPrimeSpace (𝕜 : Type) [RCLike 𝕜] (E : Type) [NormedAddCommGroup E] [NormedSpace 𝕜 E] :
    Prop :=
  ∀ Y : Submodule 𝕜 E, Y.ClosedComplemented → ¬ FiniteDimensional 𝕜 Y →
    Nonempty (Y ≃L[𝕜] E)

/-- `E` is hereditarily prime: every infinite-dimensional closed subspace of `E` is prime. -/
def IsHereditarilyPrime (𝕜 : Type) [RCLike 𝕜] (E : Type) [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] : Prop :=
  ∀ Z : Submodule 𝕜 E, IsClosed (Z : Set E) → ¬ FiniteDimensional 𝕜 Z →
    IsPrimeSpace 𝕜 Z

theorem main :
    ∀ (𝕜 : Type) [RCLike 𝕜] (X : Type) [NormedAddCommGroup X] [NormedSpace 𝕜 X]
      [CompleteSpace X], IsHereditarilyPrime 𝕜 X →
      ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace 𝕜 H)
        (_ : CompleteSpace H), Nonempty (X ≃L[𝕜] H) := by
  sorry

end OMA.S_mo_403325
