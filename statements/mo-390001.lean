import Mathlib

/-!
# Is the restriction of an injective sheaf on a closed subscheme still injective?

Source: https://mathoverflow.net/questions/390001
Credit: @futurum-dev

Question (MathOverflow 390001). Let `X` be a Noetherian scheme, `i : Z ⟶ X` the inclusion of
a closed subscheme `Z`, and `I` an injective sheaf of `𝒪_X`-modules on `X`. Is `i* I` still
an injective sheaf of `𝒪_Z`-modules on `Z`?

`main` states the negative answer: there exist a Noetherian scheme `X`, a closed immersion
`i : Z ⟶ X`, and an injective `𝒪_X`-module `I` whose pullback `(Scheme.Modules.pullback i).obj I`
is not injective in `Z.Modules`.
-/

namespace OMA.S_mo_390001

open AlgebraicGeometry CategoryTheory

theorem main :
    ¬ ∀ (X Z : Scheme.{0}) [IsNoetherian X] (i : Z ⟶ X) [IsClosedImmersion i]
        (I : X.Modules) [Injective I],
      Injective ((Scheme.Modules.pullback i).obj I) := by
  sorry

end OMA.S_mo_390001
