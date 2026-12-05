import Mathlib

/-!
# Dimension of dominant morphism of schemes

Source: https://mathoverflow.net/questions/394776
Credit: @faddat

The question: `Let A → B be an injective homomorphism of rings of finite type. Suppose that A
and B are Noetherian domains. Is it true that dim A ≤ dim B ?`  Asked in a comment what
`rings of finite type` means, the asker clarified: `I mean that B is of finite type over A, so
there is a surjection A[x_1,...,x_r] → B.`

Formalisation.  `A` and `B` are commutative rings that are Noetherian integral domains, the
homomorphism `A → B` is given as an algebra structure `Algebra A B` whose structure map
`algebraMap A B` is assumed injective, `Algebra.FiniteType A B` says that `B` is a finitely
generated `A`-algebra, and `dim` is the Krull dimension `ringKrullDim` (with values in
`WithBot ℕ∞`).

The claim is false (as the asker suspected it might be when the map on spectra is not closed):
a discrete valuation ring and its fraction field give a counterexample, e.g. the power series
ring `ℚ[[X]]` (dimension 1) inside the Laurent series field `ℚ((X))` (dimension 0), which is
generated over `ℚ[[X]]` by the single element `1/X`.  The statement below is the claim as asked.
-/

namespace OMA.S_mo_394776

/-- a finite type injective map of Noetherian domains does not decrease Krull dimension -/
theorem main : ∀ (A B : Type) [CommRing A] [CommRing B] [IsDomain A] [IsDomain B]
    [IsNoetherianRing A] [IsNoetherianRing B] [Algebra A B] [Algebra.FiniteType A B],
    Function.Injective (algebraMap A B) → ringKrullDim A ≤ ringKrullDim B := by
  sorry

end OMA.S_mo_394776
