import Mathlib

/-!
# MathOverflow 327550

Source: https://mathoverflow.net/questions/327550

If `Y` is an affine scheme of Krull dimension 1 and `X → Y` is a
monomorphism of schemes with `X` connected, must `X` be affine?
A comment gives a counterexample when `X` is a disjoint union of
closed points of `𝔸¹`, but that example is disconnected, so it
does not settle the connected case asked here. The post also asks
what happens if `Y` is Noetherian; only the main connected question
is formalized.
-/

open CategoryTheory AlgebraicGeometry

namespace OMA.S_mo_327550

universe u

/-- If `X` is connected and admits a monomorphism into an affine
scheme of Krull dimension 1, must `X` be affine? -/
theorem main :
    ∀ {X Y : Scheme.{u}} (f : X ⟶ Y),
      IsAffine Y →
        ringKrullDim Γ(Y, ⊤) = 1 →
          Mono f →
            ConnectedSpace X →
              IsAffine X := by
  sorry

end OMA.S_mo_327550
