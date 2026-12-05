import Mathlib

/-!
# Have you seen this sort of an anti-involution on a lattice?

Source: https://mathoverflow.net/questions/40994
Credit: @zarnab222-dev

The source states: let P be a finite poset and a : P -> P an order-reversing bijection; then the lattice J(P)
of order ideals of P gets an order-reversing bijection by I -> P - I^a, where I^a is the image of I under a.
This states that claim: the map I -> P - a(I) sends order ideals to order ideals, and as a map of the
lattice of order ideals it is bijective and order-reversing.
Conventions: order ideals are Mathlib lower sets, ordered by inclusion; order-reversing means antitone
(x <= y implies a y <= a x); no inverse condition on a is assumed.
-/

namespace OMA.S_mo_40994

theorem main : ∀ (P : Type) [PartialOrder P] [Finite P] (a : P → P),
    Function.Bijective a → Antitone a →
    ∃ f : LowerSet P → LowerSet P, (∀ I, (f I : Set P) = (a '' (I : Set P))ᶜ) ∧
      Function.Bijective f ∧ Antitone f := by
  sorry

end OMA.S_mo_40994
