import Mathlib

/-!
# Zariski density of Q-bar points

Source: https://mathoverflow.net/questions/156254
Credit: @xor2k

The question (MathOverflow 156254) reads:
  Let $X \subset \mathbb{C}^n$ be an affine variety which is defined over $\mathbb{Q}$ (i.e. the
  zero set of some finite collection of polynomials with coefficients in $\mathbb{Q}$). Define
  $X'$ to be the subset of points of $X$ whose coordinates lie in the algebraic closure
  $\overline{\mathbb{Q}}$. Question : why is $X'$ Zariski dense in $X$? In there words, if
  $f(x_1,\ldots,x_n)$ is a polynomial with $\mathbb{C}$-coefficients which vanishes on $X'$, why
  does $f$ have to vanish on all of $X$?
(The words 'In there words' are a slip of the asker for 'In other words'.) The asker adds that the
fact is used in an article of Rapinchuk on strong approximation and that the proofs found
elsewhere were too abstract to follow; so the post asks for a proof of the claim, and the claim
itself is what is stated here, in the asker's own reformulation with the polynomial `f`.

What is stated: for every `n`, every finite set `S` of polynomials in `n` variables with rational
coefficients and every polynomial `f` in `n` variables with complex coefficients: if `f` vanishes
at every point of `X'`, then `f` vanishes at every point of `X`.

Conventions:
* `X` is the set of all `x : Fin n → ℂ` with `MvPolynomial.aeval x p = 0` for all `p ∈ S`
  (`aeval x p` is the value of the rational polynomial `p` at the complex point `x`). This is the
  definition given in the question (the zero set of a finite collection of polynomials with
  rational coefficients). No irreducibility is assumed, `S` may be empty (then `X` is all of
  `ℂ^n`), `X` may be empty and `n = 0` is allowed; the statement covers all these cases.
* `X'` is the set of the points `x` of `X` with `IsAlgebraic ℚ (x i)` for every coordinate `i`:
  a complex number lies in the algebraic closure of `ℚ` (inside `ℂ`) exactly when it is algebraic
  over `ℚ`.
* Zariski density of `X'` in `X` is stated as the question itself rephrases it: every polynomial
  with complex coefficients that vanishes on `X'` vanishes on `X` (`MvPolynomial.eval x f` is the
  value of `f` at `x`).

Where it is settled: the copy of the page in the public data dump of April 2024 carries no answer
(later answers and edits were not seen). The proof is the standard one: expand the coefficients of
`f` in a basis of `ℂ` over the field of algebraic numbers, which reduces the claim to polynomials
with algebraic coefficients, and apply the Nullstellensatz over the field of algebraic numbers.
-/

namespace OMA.S_mo_156254

/-- If `X ⊆ ℂ^n` is the common zero set of a finite set `S` of polynomials with rational
coefficients and a polynomial `f` with complex coefficients vanishes at all points of `X` whose
coordinates are algebraic over `ℚ`, then `f` vanishes on all of `X`. -/
theorem main :
    ∀ (n : ℕ) (S : Finset (MvPolynomial (Fin n) ℚ)) (f : MvPolynomial (Fin n) ℂ),
      (∀ x : Fin n → ℂ, (∀ i : Fin n, IsAlgebraic ℚ (x i)) →
          (∀ p ∈ S, MvPolynomial.aeval x p = 0) → MvPolynomial.eval x f = 0) →
        ∀ x : Fin n → ℂ, (∀ p ∈ S, MvPolynomial.aeval x p = 0) → MvPolynomial.eval x f = 0 := by
  sorry

end OMA.S_mo_156254
