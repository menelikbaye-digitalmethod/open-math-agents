import Mathlib

/-!
# Higher degree of Hilbert's irreducibility theorem

Source: https://mathoverflow.net/questions/304388
Credit: ＠StanislavHronek94
Problem by Adam Przeździecki (MathOverflow; CC BY-SA 4.0).

The question: *... can we drop the "linear" assumption above and have polynomials p(t) of
arbitrarily high degree? More precisely, is the following true: Let f(t,x) ∈ ℚ[t,x] ∖ ℚ[t] be an
irreducible polynomial. Let n be a positive integer. There exists a polynomial p(t) ∈ ℚ[t] such
that deg p(t) > n and (p(t), f(t,x)) is a maximal ideal of ℚ[t,x].* This file states that
displayed claim.

Conventions: `ℚ[t,x]` is `Polynomial (Polynomial ℚ)`, polynomials in `x` with coefficients in
`ℚ[t]`; the subring `ℚ[t]` is the image of `Polynomial.C`, so `f ∉ ℚ[t]` is `0 < f.natDegree`
(positive degree in `x`). `p(t)` is `p : Polynomial ℚ`, viewed in `ℚ[t,x]` as `Polynomial.C p`,
and `deg p > n` is `n < p.natDegree`. The ideal `(p(t), f(t,x))` is `Ideal.span {C p, f}`. The
statement is for every `n : ℕ`; the extra case `n = 0` follows from `n = 1`.
-/

namespace OMA.S_mo_304388

theorem main : ∀ f : Polynomial (Polynomial ℚ), Irreducible f → 0 < f.natDegree →
    ∀ n : ℕ, ∃ p : Polynomial ℚ, n < p.natDegree ∧
      (Ideal.span {Polynomial.C p, f}).IsMaximal := by
  sorry

end OMA.S_mo_304388
