import Mathlib

/-!
# MathOverflow 272771: Convex lower bound for probability that a random subset of [n] has cardinality at most k

Source: https://mathoverflow.net/questions/272771
Credit: @YevhenDiachenko0

For a natural number `n`, the probability that a uniformly random subset of `{1, ..., n}` has at
most `k` elements is `f_k(n) = 2^(-n) * (C(n,0) + ... + C(n,k))`. The question asks for a lower
bound `g_k ≤ f_k` such that `g_k(x) = Ω(2^(-x) x^k)` and `g_k` is convex on `[0, ∞)`.

We state that such a function exists for every `k`: a real function `g`, convex on `[0, ∞)`, with
`g n ≤ f_k(n)` at every natural number `n` (the points where the question defines `f_k`), and with
`g = Ω(2^(-x) x^k)` in the sense of a positive lower bound: there is `c > 0` such that
`c * 2^(-x) * x^k ≤ g x` for all large real `x` (`k` is fixed).
Here `2 ^ (-x)` is the real power, `x ^ k` a natural power, and the sum runs over `i = 0, ..., k`.
-/

namespace OMA.S_mo_272771

theorem main : ∀ k : ℕ, ∃ g : ℝ → ℝ,
    ConvexOn ℝ (Set.Ici (0 : ℝ)) g ∧
    (∀ n : ℕ, g (n : ℝ) ≤
      (2 : ℝ) ^ (-(n : ℝ)) * ∑ i ∈ Finset.range (k + 1), (n.choose i : ℝ)) ∧
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ x in Filter.atTop, c * ((2 : ℝ) ^ (-x) * x ^ k) ≤ g x := by
  sorry

end OMA.S_mo_272771
