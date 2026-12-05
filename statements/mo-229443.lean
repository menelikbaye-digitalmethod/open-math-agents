import Mathlib

/-!
# Dimensions of dual vector spaces

Source: https://mathoverflow.net/questions/229443
Credit: @lightsmite

Question (Pace Nielsen, MathOverflow 229443, 2016-01-27): "Let `V_F` be an infinite dimensional
right `F`-vector space (over a field `F`, or even over a division ring). The dual space
`V* = Hom(V, F)` is naturally a left `F`-vector space ... It is well-known that
`dim(_F V*) > dim(V_F)`. ... Now, suppose that `V` is in fact an `F`-`F`-bimodule. Then `V*` is
also an `F`-`F`-bimodule, with the right `F`-module structure induced from the left structure on
`V`. Can the dimension [of] `V` and `V*` be the same, on the respective sides?" The author then
gives an example where the dimensions on the left agree and adds: "I don't know how to make the
dimensions on the right the same, given the set-up above." (A bimodule isomorphism `V ≅ V*` would
answer Faith's conjecture on quasi-Frobenius rings in the negative.)

Formalization notes:
* `main` states the affirmative alternative: there are a division ring `F` and an `F`-`F`-bimodule
  `V`, infinite-dimensional as a right `F`-space, with `dim(_F V) = dim(_F V*)` and
  `dim(V_F) = dim(V*_F)` (same side compared with same side, both at once). No `answer(...)` is
  used. The source allows a division ring; fields are a special case.
* The right `F`-structure of `V` is a `Module Fᵐᵒᵖ V` (`v b` is written `op b • v`); the bimodule
  law `(a v) b = a (v b)` is `SMulCommClass Fᵐᵒᵖ F V`. Right dimensions are `Module.rank Fᵐᵒᵖ`.
* `V* = Hom(V_F, F_F)` is `V →ₗ[Fᵐᵒᵖ] F`, with `F` a right module over itself by right
  multiplication (Mathlib's `Module Fᵐᵒᵖ F`), so `φ (v b) = φ v * b`.
* The left structure of `V*` is Mathlib's `(a • φ) v = a * φ v` ("coming from the left
  `F`-module structure on the second coordinate"). The right structure of `V*` "induced from the
  left structure on `V`", `(φ b) v = φ (b v)`, is Mathlib's domain action of `Fᵈᵐᵃ` (a type copy
  of `Fᵐᵒᵖ`): `(DomMulAct.mk b • φ) v = φ (b • v)`. So `dim(V*_F) = Module.rank Fᵈᵐᵃ V*`.
  These three conventions were checked by `rfl`/`map_smul` in a scratch file.
-/

namespace OMA.S_mo_229443

theorem main : ∃ (F : Type) (_ : DivisionRing F) (V : Type) (_ : AddCommGroup V)
    (_ : Module F V) (_ : Module Fᵐᵒᵖ V) (_ : SMulCommClass Fᵐᵒᵖ F V),
    ¬ Module.Finite Fᵐᵒᵖ V ∧
      Module.rank F V = Module.rank F (V →ₗ[Fᵐᵒᵖ] F) ∧
      Module.rank Fᵐᵒᵖ V = Module.rank Fᵈᵐᵃ (V →ₗ[Fᵐᵒᵖ] F) := by
  sorry

end OMA.S_mo_229443
