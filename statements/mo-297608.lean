import Mathlib

/-!
# Proving that a series converges to zero (involves combinatorial and an alternating sum)

Source: https://mathoverflow.net/questions/297608
Credit: @Aryan-Poonacha

The question (MathOverflow 297608), quoted:

  I'm working on this series:
  `lim_{i → ∞} ∑_{l=0}^{i-1} | ∑_{k=0}^{l} (-1)^{k+1} binom(p+q+i+2, k) binom(p+q+l-k+1, p+q)
     (p+1+l-k)^i / (p+q+i+1)! |`
  where `(p,q)` are fixed non-negative integers. Computationally, it does decrease [...]
  But I don't know what technique might be useful to prove it.

The ask, given by the title, is to prove that this limit is zero. `main` states exactly that: for
all natural numbers `p` and `q` the displayed sum of absolute values tends to `0` as `i → ∞`.

Asks left out: none. The closing context paragraph of the question (the estimate of a sum of
differences `A_{p,q}(l,i-l) - A_{p-1,q+1}(l+1,i-l-1)` from a cited article) only says where the
series comes from and is not stated here.

The question had no accepted answer (and no answer at all) when read on 2026-11-29 (UTC). The
answer and the proof here are this submission's own, not taken from the source.

Conventions:
* The outer sum over `l = 0, ..., i-1` is `Finset.range i` and the inner sum over `k = 0, ..., l`
  is `Finset.range (l + 1)`. Since `k ≤ l` there, the natural-number subtraction `l - k` is exact.
* The sums are computed in the real numbers, and the absolute value encloses the whole inner sum,
  as in the source.
-/

namespace OMA.S_mo_297608

theorem main : ∀ p q : ℕ,
    Filter.Tendsto
      (fun i : ℕ => ∑ l ∈ Finset.range i,
        |∑ k ∈ Finset.range (l + 1),
          (-1 : ℝ) ^ (k + 1) *
            ((p + q + i + 2).choose k : ℝ) *
            ((p + q + (l - k) + 1).choose (p + q) : ℝ) *
            ((p + 1 + (l - k) : ℕ) : ℝ) ^ i /
            ((p + q + i + 1).factorial : ℝ)|)
      Filter.atTop (nhds 0) := by
  sorry

end OMA.S_mo_297608
