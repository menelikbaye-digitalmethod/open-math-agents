import Mathlib

/-!
# Does a square matrix over a power series ring with no polynomial kernel vector have trivial kernel?

Source: https://mathoverflow.net/questions/350532
Credit: @xor2k

Title of the post: 'Conditions on a ring which make the kernel of certain matrices over the power
series ring trivial'

The post, quoted (formulas transcribed to plain text):

'Let R be a (unital) commutative ring and let phi be an n x n matrix over R[[x]]. Are there any
conditions on R which guarantee that ker(phi) cap R[x]^n = 0 implies ker(phi) = 0? Certainly some
conditions are necessary. [...] I am not sure whether the implication holds even in the case that R
is a field. I am particularly interested in the case R = k[[x_1,...,x_m]] for a field, k, but there
will be no hope on that front if it does not work when R is a field. [...] I am still curious to
know what happens when the entries of phi are not polynomials, but this is sufficient for what I am
currently working on.'

The April 2024 data dump contains no answer to this question; later answers were not available.
An Edit in the post settles only the case that R is Noetherian and the entries of phi are
polynomials (there the implication holds, by flatness); the case of power series entries, which is
the one stated here, is left open by the post.

`main` is the implication of the post in the case the post singles out as the test case: R a
field, phi any n x n matrix with entries in R[[x]].

Reading choices.
* The open request 'are there any conditions on R' is not a precise claim; the precise claim taken
  is the one the post names explicitly: 'whether the implication holds [...] in the case that R is
  a field', for all fields R, all n and all matrices phi over R[[x]].
* `phi` acts on column vectors of `R[[x]]^n` by `Matrix.mulVec`; `ker(phi)` is the set of `w` with
  `phi.mulVec w = 0`.
* `R[x]^n` is embedded in `R[[x]]^n` by the coefficientwise coercion of polynomials to power
  series; `ker(phi) cap R[x]^n = 0` says that the only vector of polynomials killed by `phi` is 0.
* The entries of `phi` are arbitrary power series (not assumed to be polynomials), as in the
  first question and the last sentence of the post.
-/

namespace OMA.S_mo_350532

open Polynomial PowerSeries

/-- For every field `R` and every `n x n` matrix `φ` over `R[[x]]`: if no nonzero vector of
polynomials lies in the kernel of `φ`, then the kernel of `φ` on `R[[x]]^n` is zero. -/
theorem main :
    ∀ (R : Type) [Field R] (n : ℕ) (φ : Matrix (Fin n) (Fin n) R⟦X⟧),
      (∀ v : Fin n → R[X], φ.mulVec (fun i => (v i : R⟦X⟧)) = 0 → v = 0) →
      ∀ w : Fin n → R⟦X⟧, φ.mulVec w = 0 → w = 0 := by
  sorry

end OMA.S_mo_350532
