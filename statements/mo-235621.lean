import Mathlib

/-!
# When is the torsion submodule a direct factor?

Source: https://mathoverflow.net/questions/235621
Credit: @thomasfredrickson

For a field F (of characteristic 0 if needed), an F-vector space V and T in End_F(V), let V_T be
the F[X]-module with p(X) . v = p(T) v. The asker asks for sufficient conditions for the torsion
submodule of V_T to be a direct factor, adds that they do not know any example where it fails,
and (Edit 1) asks: is it true that if V_T / V_T^tors is free, then V_T^tors is a direct factor?

`main` states the two definite claims:
1. the torsion submodule is not always a direct factor: there are a field F of characteristic 0,
   an F-vector space V and T in End_F(V) such that the torsion submodule of V_T has no
   complementary F[X]-submodule;
2. (Edit 1) for every field F, F-vector space V and T, if V_T / V_T^tors is a free F[X]-module,
   then V_T^tors is a direct factor of V_T.

Formalization notes:
- V_T is Mathlib's `Module.AEval' T`, on which `p • v = aeval T p v`.
- The torsion submodule is `Submodule.torsion F[X] (Module.AEval' T)`, and "direct factor" means
  it has a complementary F[X]-submodule (`IsCompl`), i.e. V_T = V_T^tors ⊕ C internally.
-/

namespace OMA.S_mo_235621

open Polynomial

/-- The torsion submodule of `V_T` is a direct factor: it has a complementary
`F[X]`-submodule. -/
def TorsionIsDirectFactor {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    (T : V →ₗ[F] V) : Prop :=
  ∃ C : Submodule F[X] (Module.AEval' T),
    IsCompl (Submodule.torsion F[X] (Module.AEval' T)) C

theorem main :
    (∃ (F V : Type) (_ : Field F) (_ : CharZero F) (_ : AddCommGroup V) (_ : Module F V)
      (T : V →ₗ[F] V), ¬ TorsionIsDirectFactor T) ∧
    (∀ (F V : Type) [Field F] [AddCommGroup V] [Module F V] (T : V →ₗ[F] V),
      Module.Free F[X] (Module.AEval' T ⧸ Submodule.torsion F[X] (Module.AEval' T)) →
      TorsionIsDirectFactor T) := by
  sorry

end OMA.S_mo_235621
