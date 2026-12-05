import Mathlib

/-!
# MathOverflow 331271

Source: https://mathoverflow.net/questions/331271

If `R` is a PID that is not a DVR and `X` is an integral scheme locally of
finite type over `Spec R`, can the Krull dimension of the ring of global
sections `Γ(X, 𝒪_X)` exceed the Krull dimension of `X`? The poster notes
that this can happen if the hypotheses on `X` are dropped. A closely related
question without the finite-type-over-a-PID hypotheses (MathOverflow 330731)
already has a positive answer, so only this restricted existence question is
formalized. There are no answers or comments on the post.
-/

open AlgebraicGeometry

namespace OMA.S_mo_331271

universe u

/-- Does there exist a PID `R` that is not a DVR, and an integral scheme `X`
locally of finite type over `Spec R`, such that the Krull dimension of
`Γ(X, 𝒪_X)` is strictly larger than the Krull dimension of `X`? -/
theorem main :
    ∃ (R : Type u) (_ : CommRing R) (_ : IsDomain R) (_ : IsPrincipalIdealRing R),
      ¬ IsDiscreteValuationRing R ∧
        ∃ (X : Scheme.{u}),
          IsIntegral X ∧
            ∃ (f : X ⟶ Spec (.of R)),
              LocallyOfFiniteType f ∧
                ringKrullDim Γ(X, ⊤) > topologicalKrullDim X := by
  sorry

end OMA.S_mo_331271
