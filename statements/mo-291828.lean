import Mathlib

/-!
# If A is normal and Ω^1_{B/A} = 0 then B is normal

Source: https://mathoverflow.net/questions/291828
Credit: @xor2k

The post: 'Let A ⊆ B be two noetherian domains with fraction fields k and L, respectively.
Assume that A is normal and B is finite as A-module. I'm asking myself if B is also normal if
Ω^1_{B/A} = 0?'

`main` is the positive claim as asked. It is true; the proof file is a solution.

Reading choices.
* 'A ⊆ B' is an algebra structure of `A` on `B` with injective structure map.
* 'noetherian domain' is `IsDomain` together with `IsNoetherianRing`, for both rings.
* 'normal' for a domain is integrally closed in its fraction field, Mathlib's
  `IsIntegrallyClosed` (for `A` as hypothesis and for `B` as conclusion).
* 'B is finite as A-module' is `Module.Finite A B`.
* 'Ω^1_{B/A} = 0' is `Subsingleton (KaehlerDifferential A B)`, the module of Kaehler
  differentials of `B` over `A` being trivial.
* The fraction fields k and L of the post are only named there, they do not occur in the claim.
* `A` and `B` live in arbitrary universes.

The rest of the post (after 'EDIT') is the asker's own incomplete attempt at a proof, which the
asker does not finish ('I don't know if it is true'); it does not settle the claim.

Disclosure: the offline dump used as source (it ends in April 2024) records no answer to this
question; there was no accepted answer, and later answers were not available. The claim is a
special case of a standard fact (an unramified morphism to a normal scheme that is injective on
local rings is etale, SGA 1, Exp. I, Thm. 9.5), which the post does not quote.
-/

namespace OMA.S_mo_291828

theorem main : ∀ (A B : Type*) [CommRing A] [CommRing B] [IsDomain A] [IsDomain B]
    [IsNoetherianRing A] [IsNoetherianRing B] [Algebra A B],
    Function.Injective (algebraMap A B) →
    ∀ [IsIntegrallyClosed A] [Module.Finite A B]
    [Subsingleton (KaehlerDifferential A B)],
    IsIntegrallyClosed B := by
  sorry

end OMA.S_mo_291828
