import Mathlib

/-!
# Constructing valuation rings

Source: https://mathoverflow.net/questions/488218
Credit: @yhay81

The question recalls a result of commutative algebra (Stacks Project, Tag 00IA): for a local ring
`A` with fraction field `K` there is a valuation ring `V` with fraction field `K` that dominates
`A`, that is, `A ⊆ V` and the maximal ideal of `V` meets `A` in the maximal ideal of `A`. The usual
proofs use Zorn's lemma, and the question asks whether the existence can be obtained from the
small object argument and generalities about factorization systems.

Stated here: the commutative algebra result, for a local subring `A` of a field `K` (this
includes the case where `K` is the fraction field of `A`). A valuation ring of `K` is a
`ValuationSubring K` (its fraction field is `K`), and domination means that the inclusion
`A → V` is a local ring homomorphism.

Not stated here: the question about proofs via the small object argument, and the comments on
which choice principles are needed.
-/

namespace OMA.S_mo_488218

/-- Every local subring of a field is dominated by a valuation subring of that field. -/
theorem main :
    ∀ (K : Type) [Field K] (A : Subring K) [IsLocalRing A],
      ∃ (V : ValuationSubring K) (h : A ≤ V.toSubring), IsLocalHom (Subring.inclusion h) := by
  sorry

end OMA.S_mo_488218
