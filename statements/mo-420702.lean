import Mathlib

/-!
# MathOverflow 420702

Source: https://mathoverflow.net/questions/420702

Eisenbud, Exercise 10.6, records the following statement: if `P` is a
prime ideal in a regular local ring `R` and `R → S` is a map of
Noetherian local rings, then `codim(PS) ≤ codim P`. (Serre proved the
stronger fact that the superheight of a prime in a regular ring equals
its codimension.) Codimension is formalized as `Ideal.height`, and the
inequality is stated when `PS` is a proper ideal, as in the definition
of superheight.
-/

open IsLocalRing

namespace OMA.S_mo_420702

theorem main :
    ∀ (R S : Type) [CommRing R] [IsRegularLocalRing R]
      [CommRing S] [IsLocalRing S] [IsNoetherianRing S]
      (f : R →+* S) [IsLocalHom f] (P : Ideal R) [P.IsPrime],
      P.map f ≠ ⊤ → (P.map f).height ≤ P.height := by
  sorry

end OMA.S_mo_420702
