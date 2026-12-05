import Mathlib

/-!
# On rings for which given an ideal , over it every minimal prime ideal is finitely generated

Source: https://mathoverflow.net/questions/295052
Credit: @faddat

The question: Let `R` be a commutative ring with unity. Say that `R` has property `MP(I)`
if for the ideal `I ≠ R` of `R`, all the minimal prime ideals over `I` are finitely generated.
My question is: If `R` has `MP(I)`, then does `R[X]` have `MP(I[X])`?

Formalisation choices.  `I.minimalPrimes` is Mathlib's set of minimal prime ideals over `I`
(the minimal elements of the set of prime ideals containing `I`), and `Ideal.FG` means finitely
generated.  `I[X]` is the extension of `I` to the polynomial ring `R[X]`, that is
`I.map Polynomial.C` (the polynomials all of whose coefficients lie in `I`).  The hypothesis
`I ≠ ⊤` is kept as in the question.  The statement says that `MP(I)` for `R` implies `MP(I[X])`
for `R[X]`, for every commutative ring `R` and every proper ideal `I`.
-/

namespace OMA.S_mo_295052

/-- If all minimal primes over a proper ideal `I` of `R` are finitely generated, then so are all
minimal primes over `I[X]` in `R[X]`. -/
theorem main : ∀ (R : Type*) [CommRing R] (I : Ideal R), I ≠ ⊤ →
    (∀ P ∈ I.minimalPrimes, P.FG) →
    ∀ Q ∈ (I.map (Polynomial.C : R →+* Polynomial R)).minimalPrimes, Q.FG := by
  sorry

end OMA.S_mo_295052
