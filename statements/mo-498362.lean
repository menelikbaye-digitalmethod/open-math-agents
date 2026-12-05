import Mathlib

/-!
# Subgroups of $S_\omega$, without (CH)

Source: https://mathoverflow.net/questions/498362
Credit: @pankajarm

What is stated: write (S) for the assertion that every group of cardinality strictly less than
the continuum is isomorphic to a subgroup of the group S_omega of all bijections of the natural
numbers (left side of the equivalence below: there is an injective group homomorphism from G to
`Equiv.Perm ℕ`). The question recalls that (S) holds under the continuum hypothesis and asks
whether (S) still holds without it. The answer recorded here is no: (S) holds exactly when the
continuum hypothesis `ℵ₁ = 𝔠` holds, so (S) fails in every model where CH fails.
Reading choices: `isomorphic to a subgroup of S_omega` is stated as the existence of an injective
monoid homomorphism into `Equiv.Perm ℕ`, which is the same thing. Groups are taken with carrier in
`Type` (universe 0); this loses nothing, since a group of cardinality below the continuum is
isomorphic to one whose carrier lies in `Type`. The continuum hypothesis is written
`Cardinal.aleph 1 = Cardinal.continuum` (cardinals of universe 0).
Asks left out: none.
How it is settled: proved in the proof file. Under CH a group of size below the continuum is
countable and embeds by Cayley. If CH fails, the direct sum of aleph_1 copies of the symmetric
group on 3 letters has cardinality aleph_1 below the continuum and does not embed in S_omega
(pigeonhole on the values of two non-commuting generators at a point).
-/

namespace OMA.S_mo_498362

theorem main :
    (∀ (G : Type) [Group G], Cardinal.mk G < Cardinal.continuum →
        ∃ f : G →* Equiv.Perm ℕ, Function.Injective f) ↔
      (Cardinal.aleph 1 : Cardinal.{0}) = Cardinal.continuum := by sorry

end OMA.S_mo_498362
