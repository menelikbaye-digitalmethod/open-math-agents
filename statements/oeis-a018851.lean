import Mathlib

/-!
# A018851: a(n)^2 is smallest square beginning with n.

Source: https://oeis.org/A018851 (comment section; see also https://oeis.org/A272677 and
https://oeis.org/A272678)
Credit: Brandon Bodily (@brandonbodily · https://www.linkedin.com/in/brandon-bodily)

The source says:

> For each n there is a value d = d(n) such that n*10^d <= a(n)^2 < (n+1)*10^d, and so on this
> curve, a(n) ~ sqrt(n)*10^(d/2). The values of d(n) are given in A272677. For a given n, d can
> range from 0 (if n is a square) to dmax, where it appears that dmax approx. equals
> 3 + floor( log10(n/25) ). The successive points where dmax increases are given in A272678, and
> that entry contains more precise conjectures about the values.

How every notion is read:

* `a n` is A018851(n): the least natural number `s` whose square begins with `n`. As in the
  source's own inequality, "`s^2` begins with `n`" means `n * 10^j ≤ s^2 < (n + 1) * 10^j` for
  some `j : ℕ` (for `n ≥ 1` this says that the decimal digits of `n` are a prefix of those of
  `s^2`). The minimum is `sInf` on `ℕ`.
* `d n` is the source's `d(n)` (A272677): the `d` with `n * 10^d ≤ a(n)^2 < (n + 1) * 10^d`.
  For `n ≥ 1` such a `d` exists and is unique (the intervals `[n * 10^j, (n + 1) * 10^j)` are
  pairwise disjoint), so taking the `sInf` of the set of such `d` is just a way of naming it.
* `dmax` is the largest value `d` can take: the statement is the upper bound
  `d(n) ≤ 3 + floor(log10(n / 25))` for every `n ≥ 1`. Here `log10` is the real logarithm
  `Real.logb 10`, `floor` is `Int.floor`, and the inequality is stated in `ℤ` because
  `floor(log10(n / 25))` is negative for `n < 25` (e.g. `n = 1` gives `3 + (-2) = 1`, and indeed
  `d(1) = 0`; `n = 2` gives `1 = d(2)` since A018851(2) = 5, 5^2 = 25).
  `n = 0` is excluded because `log10 0` is not defined.

"approx." in the source reflects that the bound is not attained by every `n` (`d(n) = 0` when
`n` is a square); the precise claim made about `dmax` is the inequality below. It is equivalent
to the inequality `A272678(k) ≥ 25 * 10^(k - 3)` recorded in A272678, since
`3 + floor(log10(n / 25)) = floor(log10(40 * n))`.
-/

namespace OMA.S_oeis_a018851

/-- A018851(n): the least `s` such that the square `s^2` begins with `n`, i.e.
`n * 10^j ≤ s^2 < (n + 1) * 10^j` for some `j`. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {s : ℕ | ∃ j : ℕ, n * 10 ^ j ≤ s ^ 2 ∧ s ^ 2 < (n + 1) * 10 ^ j}

/-- A272677(n): the value `d = d(n)` such that `n * 10^d ≤ a(n)^2 < (n + 1) * 10^d`. -/
noncomputable def d (n : ℕ) : ℕ :=
  sInf {j : ℕ | n * 10 ^ j ≤ a n ^ 2 ∧ a n ^ 2 < (n + 1) * 10 ^ j}

theorem main : ∀ n : ℕ, 1 ≤ n → (d n : ℤ) ≤ 3 + ⌊Real.logb 10 ((n : ℝ) / 25)⌋ := by
  sorry

end OMA.S_oeis_a018851
