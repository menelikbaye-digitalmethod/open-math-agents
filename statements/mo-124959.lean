import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.Data.ZMod.Basic

/-!
# Smallest class of rings closed under familiar operations

Source: https://mathoverflow.net/questions/124959
Credit: @yhay81

The question considers the smallest class `𝒞` of commutative rings containing `ℤ` and closed
under localization, quotients, adjoining a variable, completion, tensor products and finite
limits and colimits, and asks what can be said about it, for example whether all its members
are Noetherian. A comment says: the pullback of the evident maps
`ℤ[x] → (ℤ/2)[x] ← ℤ/2` is in the class `𝒞` and is not Noetherian.

The second half of that claim is stated here. The pullback is the subring of
`ℤ[x] × ℤ/2` of the pairs `(f, c)` with `f mod 2 = c` (as a constant polynomial), i.e. the
equalizer of the two ring maps `(f, c) ↦ f mod 2` and `(f, c) ↦ c` to `(ℤ/2)[x]`. The claim
is that this ring is not Noetherian.

Not stated here: that the pullback belongs to `𝒞` (closure under finite limits), the remark
about `ℤ_p ⊗ ℤ_p`, and the questions themselves.
-/

namespace OMA.S_mo_124959

/-- The pullback of `ℤ[x] → (ℤ/2)[x] ← ℤ/2`. -/
noncomputable def pullback : Subring (Polynomial ℤ × ZMod 2) :=
  RingHom.eqLocus ((Polynomial.mapRingHom (Int.castRingHom (ZMod 2))).comp (RingHom.fst _ _))
    (Polynomial.C.comp (RingHom.snd _ _))

/-- The pullback ring is not Noetherian. -/
theorem main : ¬ IsNoetherianRing pullback := by
  sorry

end OMA.S_mo_124959
