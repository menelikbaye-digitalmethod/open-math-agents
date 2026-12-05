import Mathlib

namespace OMA.S_mo_280262

/-!
MathOverflow 280262, "Does the 'diagonal map' of the universal algebra of a Lie algebra depend
on its associative algebra structure?" (https://mathoverflow.net/questions/280262).

The asker's second question: for Lie algebras over a field `k` of characteristic `0`,
"is every associative algebra the universal algebra of some Lie algebra?" (In his edit he notes
this is false, following a comment of Gro-Tsen.)

`main` states the second question literally: every associative `k`-algebra `A` is isomorphic
(as a `k`-algebra) to the universal enveloping algebra of some Lie algebra over `k`. The first,
open-ended question (uniqueness of the diagonal map) is not formalised.
-/

theorem main :
    ∀ (k : Type) [Field k] [CharZero k] (A : Type) [Ring A] [Algebra k A],
      ∃ (L : Type) (_ : LieRing L) (_ : LieAlgebra k L),
        Nonempty (UniversalEnvelopingAlgebra k L ≃ₐ[k] A) := by
  sorry

end OMA.S_mo_280262
