import Mathlib

/-!
# Lacunary fully reducible polynomial over a finite field

Source: https://mathoverflow.net/questions/302181
Credit: @lightsmite

Problem (Luca Ghidelli, MathOverflow 302181, June 2018): "Does there exist a constant `C` such that
for all odd primes `p` there is a polynomial `f(x) = x^{2p} + g(x) x^p + h(x) ∈ 𝔽_p[x]` satisfying
* `deg(g) < p/3 + C`;
* `deg(h) < 2p/3 + C`;
* `f(x)` is fully reducible (it factors completely, as a product of linear factors, over `𝔽_p`);
* `f(x)` is not of the form `f(x) = (x^p - x)^2` or `f(x) = (x - t)^p (x - s)^p` or
  `f(x) = (x^p - x)(x - t)^p`?"
The post shows the analogous example `(x^{(p+1)/2} - x)^2 (x^{p-1} - 1)` with both degrees
`< p/2 + C`. `main` states the affirmative answer.

Formalization notes:
* `𝔽_p` is `ZMod p`; "fully reducible" is Mathlib's `Polynomial.Splits` (a product of a constant
  and monic linear factors; `f` is monic here, so this is a product of linear factors over `𝔽_p`).
* The constant `C` is taken in `ℕ`: the condition is monotone in `C`, so a real constant exists iff
  a natural one does. With `C : ℕ`, `deg(g) < p/3 + C` is `3 · deg(g) < p + 3C` and
  `deg(h) < 2p/3 + C` is `3 · deg(h) < 2p + 3C`. `natDegree` is used; for `g = 0` (or `h = 0`)
  it is `0`, and both the source's condition (`deg 0 = -∞`) and ours then hold, so nothing changes.
* The excluded forms are excluded for every `t, s ∈ 𝔽_p`.
-/

namespace OMA.S_mo_302181

open Polynomial

theorem main : ∃ C : ℕ, ∀ p : ℕ, p.Prime → p ≠ 2 →
    ∃ g h : (ZMod p)[X],
      3 * g.natDegree < p + 3 * C ∧
      3 * h.natDegree < 2 * p + 3 * C ∧
      (X ^ (2 * p) + g * X ^ p + h).Splits ∧
      X ^ (2 * p) + g * X ^ p + h ≠ (X ^ p - X) ^ 2 ∧
      (∀ t s : ZMod p, X ^ (2 * p) + g * X ^ p + h ≠ (X - Polynomial.C t) ^ p * (X - Polynomial.C s) ^ p) ∧
      (∀ t : ZMod p, X ^ (2 * p) + g * X ^ p + h ≠ (X ^ p - X) * (X - Polynomial.C t) ^ p) := by
  sorry

end OMA.S_mo_302181
