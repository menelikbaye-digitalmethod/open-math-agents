import Mathlib

namespace OMA.S_mo_321788

/-- Hopf monoid from comonoidal structures.
Source: https://mathoverflow.net/questions/321788

Counterexample in cartesian Set, written in the algebraic description of
one-object categories: the arrows form the additive monoid of naturals.
Functoriality of comultiplication and counit is expressed by additive monoid
homomorphisms. The three displayed equations are strict coassociativity and
the two strict counit laws (using the canonical cartesian associators and
unitors). Thus this is in particular a pseudo-comonoid one-object category.
The last condition says that the resulting bimonoid has no antipode: for a
diagonal comultiplication the two antipode equations are precisely the two
inverse equations below. -/
theorem main :
    ∃ (d : ℕ →+ ℕ × ℕ) (e : ℕ →+ Unit),
      (∀ n, d n = (n, n)) ∧
      (∀ n, ((d (d n).1).1, (d (d n).1).2, (d n).2) =
        ((d n).1, (d (d n).2).1, (d (d n).2).2)) ∧
      (∀ n, (e (d n).1, (d n).2) = ((), n)) ∧
      (∀ n, ((d n).1, e (d n).2) = (n, ())) ∧
      ¬ ∃ S : ℕ → ℕ, ∀ n,
        (d n).1 + S (d n).2 = 0 ∧ S (d n).1 + (d n).2 = 0 := by
  sorry

end OMA.S_mo_321788
