import Mathlib

/-!
# Is there a relation between the tangent bundle of a scheme and the tangent bundle of the associated reduced scheme ?

Source: https://mathoverflow.net/questions/21577
Credit: @xor2k

The question (MathOverflow 21577) contains, as its second bullet point:
  A related question (but in which I am less interested) is the comparison of the Zariski
  tangent space at one point (as defined in Hartshorne p. 80) of X and X_red. In general, if
  pi : X_red -> X denotes the canonical morphism, and if x in X_red, the linear map
  T_x pi : T_x X_red -> T_pi(x) X
  is injective, since pi is a closed immersion. Is it an isomorphism ?

What is stated: only this yes-or-no question of the second bullet point. The other bullet
points (the relation between the tangent bundles T_{X_red/S} and T_{X/S}, between the sheaves
of differentials, and how to transport sections) are open-ended requests and are not stated.

Reading choices:
* The Zariski tangent space of Hartshorne p. 80 at a point x is the dual of m_x / m_x^2 over
  the residue field, where m_x is the maximal ideal of the local ring O_{X,x}. Its dimension
  is the dimension of the cotangent space m_x / m_x^2 (`IsLocalRing.CotangentSpace`).
* The question is local: the local ring of X_red at x is O_{X,x} modulo its nilradical, and
  pi induces the quotient map O_{X,x} -> O_{X,x} / nilradical on local rings. A local ring R'
  together with a surjective ring map R -> R' whose kernel is the nilradical of R is such a
  quotient.
* The question itself says that T_x pi is injective. An injective linear map between finite
  dimensional spaces is an isomorphism exactly when the two dimensions agree, so the question
  is stated as the equality of the dimensions of the two (co)tangent spaces.
* The local rings are assumed noetherian (local rings of locally noetherian schemes, for
  example of schemes of finite type over a field); then the cotangent spaces are finite
  dimensional. This hypothesis only weakens the claim.
-/

namespace OMA.S_mo_21577

open IsLocalRing Module

/-- The answer YES to the question: for every noetherian local ring `R` (the local ring of
`X` at `x`) and every local ring `R'` that is the quotient of `R` by its nilradical (the local
ring of `X_red` at `x`), the Zariski (co)tangent spaces of `R` and `R'` have the same
dimension, that is, the injective map `T_x pi` is an isomorphism. -/
theorem main : ∀ (R : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (R' : Type) [CommRing R'] [IsLocalRing R'] (π : R →+* R'),
    Function.Surjective π → RingHom.ker π = nilradical R →
    finrank (ResidueField R') (CotangentSpace R') = finrank (ResidueField R) (CotangentSpace R) := by
  sorry

end OMA.S_mo_21577
