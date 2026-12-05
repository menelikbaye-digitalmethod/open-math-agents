import Mathlib

/-!
# Best two round game organization

Source: https://mathoverflow.net/questions/350958
Credit: @Artsem Zhuk

Question (MathOverflow 350958, 2020). A player wins each game independently with probability
`p`. For odd `n`, the probability of winning more than half of `n` games is
`f_n(p) = ∑_{k=(n+1)/2}^{n} C(n,k) p^k (1-p)^(n-k)`, and for another odd `m`, `f_m(f_n(p))` is the
probability of winning a match of `m` rounds of `n` games each. How do `f_n(f_m(p))` and
`f_m(f_n(p))` compare, in particular for `p = 1/2 + ε` close to `1/2`? How do they compare with
`f_{mn}(p)`?

`main` states the answer:
* for odd `3 ≤ m < n`, just above `1/2` the scheme with more rounds of fewer games wins:
  there is `δ > 0` with `f_m(f_n(p)) < f_n(f_m(p))` for all `1/2 < p < 1/2 + δ`;
* for odd `m, n ≥ 3` and `1/2 < p < 1`, a single round of `mn` games is better than both
  two-round schemes: `f_m(f_n(p)) < f_{mn}(p)` (and hence, swapping `m` and `n`,
  `f_n(f_m(p)) < f_{nm}(p)`).

The case `m = n` is trivial, and `m > n` is the first item with the roles exchanged. The range
`p < 1/2` follows from the symmetry `f_n(1 - p) = 1 - f_n(p)`.
-/

namespace OMA.S_mo_350958

/-- Probability of winning a strict majority of `n` independent games, each won with
probability `p`. -/
noncomputable def f (n : ℕ) (p : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc ((n + 1) / 2) n, (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)

/-- Near `p = 1/2`, more rounds of fewer games polarize better; a single round of `mn` games
beats both two-round schemes on `(1/2, 1)`. -/
theorem main :
    (∀ m n : ℕ, Odd m → Odd n → 3 ≤ m → m < n →
      ∃ δ > 0, ∀ p : ℝ, 1 / 2 < p → p < 1 / 2 + δ → f m (f n p) < f n (f m p)) ∧
    (∀ m n : ℕ, Odd m → Odd n → 3 ≤ m → 3 ≤ n →
      ∀ p : ℝ, 1 / 2 < p → p < 1 → f m (f n p) < f (m * n) p) := by
  sorry

end OMA.S_mo_350958
