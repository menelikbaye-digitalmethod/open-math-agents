import Mathlib

/-!
# Tight error terms for partial sums $\sum_{n\leq x} 1/n^s$

Source: https://mathoverflow.net/questions/330067
Credit: @lucataco

Part (a) of the question reads: let `s > 1`, `x > 0` be real. Then it is not hard to see that

  `∑_{n ≤ x} 1/n^s ≤ ζ(s) - 1/((s-1) x^(s-1)) + 1/(2 x^s)`,

basically because `x ↦ 1/x^s` is convex. The question asks for a reference for this bound, and
then: also, what happens for real `0 < s < 1`? (Is the term `1/(2 x^s)` still correct? It seems
so to me.) In that parenthesis, and once before it, the question's text writes the term as
`1/2x^2`; the displayed formula has `1/(2 x^s)`, and that is the term meant.

Status on the page: the single answer (answer 330121) deals with part (b) only. Part (a) for
`0 < s < 1` is not treated in any answer. A comment under the question says that the usual
formula for `ζ(s)` minus a partial sum, together with convexity, gives (a), and for `0 < s < 1`
as well, thanks to analytic continuation; no proof is written out on the page.

What `main` states: the displayed inequality for every real `s > 0` with `s ≠ 1` and every real
`x > 0`. So it covers the range `s > 1` in which the question asserts the bound, and the range
`0 < s < 1` about which it asks; the answer to the question of part (a) is yes.

Conventions.
* The sum runs over the positive integers `n ≤ x`, that is over `Finset.Icc 1 ⌊x⌋₊`
  (`⌊x⌋₊` is the natural-number floor); it is empty when `x < 1`.
* `ζ(s)` is Mathlib's `riemannZeta` at the real point `s`. For `0 < s < 1` this is the value of
  the analytic continuation, as the question intends. That value is a real number
  (`riemannZeta_conj`), and `main` uses its real part.
* All powers are real powers (`Real.rpow`) with a positive base, and `s ≠ 1`, so no division
  by zero occurs.

Not stated here: the request for a reference, the remark that `1/2` cannot be replaced by a
smaller constant, and part (b) of the question (complex `s` and the optimal constant `c`).
-/

namespace OMA.S_mo_330067

theorem main :
    ∀ s x : ℝ, 0 < s → s ≠ 1 → 0 < x →
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, 1 / (n : ℝ) ^ s
        ≤ (riemannZeta (s : ℂ)).re - 1 / ((s - 1) * x ^ (s - 1)) + 1 / (2 * x ^ s) := by
  sorry

end OMA.S_mo_330067
