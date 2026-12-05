import Mathlib

/-!
# Largest eigenvalue of a Laplacian matrix to lower bound the prime counting function? (Recursive formula for prime pi?)

Source: https://mathoverflow.net/questions/433512 (Orges Leka, 30 October 2022)
Credit: @sobrien032

Question (MathOverflow 433512). For the vector `v_i = 1/i^{s/2}` with an unspecified `s > 2`, the post defines

> where we have put $e_s(i) := \sum_{q|i,q \text{ prime}}(1-q^{s/2})^2$

and its edit of 11 May 2024 asks:

> Question: Is
> $$\pi(n) = \lim_{s \rightarrow \infty} \frac{1}{2\zeta(s)-1}\sum_{i=2}^n \frac{1}{i^s} \left( \pi(n/i)+e_s(i) \right)$$
> ?

That is, `π(n) = lim_{s → ∞} 1/(2ζ(s) - 1) ∑_{i=2}^{n} (1/i^s) (π(n/i) + e_s(i))`.

`main` states the affirmative answer: for every positive integer `n`, the displayed expression tends to `π(n)` as
the real parameter `s` tends to `+∞`.

Conventions and readings:
* `π(x)` is the number of primes `p ≤ x`; the asker confirms in a comment that `π(n)` is the number of primes
  between `1` and `n`. For `π(n)` this is Mathlib's `Nat.primeCounting n`. When `n/i` is not an integer, the primes
  `p ≤ n/i` are exactly the primes `p ≤ ⌊n/i⌋`. So `π(n/i)` is `Nat.primeCounting (n / i)` with natural-number
  (floor) division. This is also how the post uses it: `π(n/v)` counts the neighbours `p v ≤ n` of the vertex `v`
  of `G_n`. These readings reproduce the asker's table (for example `n = 2`, `s = 12` gives `0.968517462376730…`).
* `e s i` is `e_s(i)`. It sums over the distinct prime divisors `q` of `i` (`Nat.primeFactors i`), the standard
  meaning of `∑_{q ∣ i, q prime}`, and is computed in `ℝ` with the real power `q ^ (s / 2)`. Counting prime
  divisors with multiplicity would not reproduce the asker's table (for example at `n = 4`, `s = 12`).
* `1/i^s` is `1 / (i : ℝ) ^ s`, the real power of the positive real number `i`.
* `ζ(s)` is the Riemann zeta function, Mathlib's `riemannZeta`, at the real point `s`. For real `s > 1` it is the
  real number `∑_{m ≥ 1} m^{-s}` (Mathlib's `riemannZeta_im_eq_zero_of_one_lt` shows its imaginary part is `0`).
  So it is written `(riemannZeta s).re`, and the whole expression is a real number.
* `s` is a real parameter, as in the post (`v_i = 1/i^{s/2}` for an unspecified `s > 2`), and `s → ∞` is
  `Filter.atTop` on `ℝ`. Only large `s` matter in a limit, so the post's restriction `s > 2` needs no separate
  hypothesis. The limit over real `s` implies the limit along integer values of `s` (the asker's experiments use
  `s = 12` and `s = 120`).
* `n` ranges over the positive integers, the indices of the graphs `G_n` on the vertex set `{1, …, n}`. For `n = 1`
  the sum is empty and both sides are `0`.
* `Filter.Tendsto … (nhds (π n))` asserts both that the limit exists and that it equals `π(n)`.

What is not stated, and why: the rest of the post is motivation the asker uses, not questions. That covers the
Laplacian spectrum of `G_n`, the bounds `λ_1(G_n) - 1 ≥ π(n) ≥ λ_1(G_n)/2`, and the inequality
`π(n) ≥ 1/(2ζ(s) - 1) ∑_{i=2}^{n} (1/i^s) (π(n/i) + e_s(i))` that the asker derives for each `s > 2`. The earlier
informal question, whether one can "find a vector" to lower-bound `λ_1(G_n)` and hence `π(n)`, asks for a method rather
than a precise claim. The post answers it with its own choices `v_i ∝ 1/i` and `v_i ∝ i^{-s/2}`, which lead to the
final question stated here. The title's parenthetical, "Recursive formula for prime pi?", matches this final question.
-/

namespace OMA.S_mo_433512

/-- `e s i = e_s(i) = ∑_{q ∣ i, q prime} (1 - q^{s/2})^2`, a sum over the distinct prime divisors `q` of `i`. -/
noncomputable def e (s : ℝ) (i : ℕ) : ℝ :=
  ∑ q ∈ i.primeFactors, (1 - (q : ℝ) ^ (s / 2)) ^ 2

/-- For every positive integer `n`,
`π(n) = lim_{s → ∞} 1/(2ζ(s) - 1) ∑_{i=2}^{n} (1/i^s) (π(n/i) + e_s(i))`. -/
theorem main : ∀ n : ℕ, 1 ≤ n →
    Filter.Tendsto
      (fun s : ℝ => 1 / (2 * (riemannZeta (s : ℂ)).re - 1) *
        ∑ i ∈ Finset.Icc 2 n, 1 / (i : ℝ) ^ s * ((Nat.primeCounting (n / i) : ℝ) + e s i))
      Filter.atTop (nhds (Nat.primeCounting n : ℝ)) := by
  sorry

end OMA.S_mo_433512
