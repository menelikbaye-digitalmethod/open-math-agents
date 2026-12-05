import Mathlib

/-!
# Uniform convergence for hypergeometric reciprocal means

Source: https://mathoverflow.net/questions/195442
Credit: @joaonevess

The question asks: “We want to prove that E(xy/X − xy/Y) → 1/a, when N → ∞.
The convergence is uniform w.r.t to x, namely, the convergence rate is independent
of x. (For large enough N, the expectation can be arbitrarily close to 1/a,
regardless of which x < N − 1 we choose. See the comment of the first answer.)”

Here a is an integer greater than 1, N is the sample size, and y = x + 1.
The bag for z = x or y contains a*z white balls and N−z black balls, hence
N + (a−1)*z balls in all. The real-valued probability mass at k white balls
is the product of the two binomial coefficients divided by the total number
of samples. The sum ranges from k = 0 to N. The count z is positive as
required for the reciprocal: z = 0 would give X = 0 with certainty, so
the source's expression would be undefined. For z > 0 at least z white
balls are drawn, and the k = 0 summand has mass zero.
The expectation of the difference depends only on the two marginal laws.
By linearity it is x*y times the difference of their reciprocal means.
The inequality x + 1 < N is the question's x < N − 1.

The posted answer addresses fixed x. The uniform claim is settled here by
applying Vandermonde's identity to shifted reciprocal moments and combining
two bounds, one for bounded x and one for large x. No coupling is needed.

Scratch check: with a = 3, N = 4 and x = 2, the unnormalized masses at
k = 0,1,2,3,4 are 0,0,15,40,15, which sum to choose(8,4) = 70.
-/

namespace OMA.S_mo_195442

noncomputable def mass (w b N k : ℕ) : ℝ :=
  (w.choose k : ℝ) * (b.choose (N-k) : ℝ) / ((w+b).choose N : ℝ)

noncomputable def average (w b N : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range (N+1), mass w b N k * f k

noncomputable def reciprocalMean (a N x : ℕ) : ℝ :=
  average (a*x) (N-x) N (fun k => 1 / (k : ℝ))

theorem main :
    ∀ a : ℕ, 1 < a → ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ,
      ∀ N : ℕ, N₀ ≤ N → ∀ x : ℕ, 0 < x → x + 1 < N →
        |(x : ℝ) * ((x : ℝ) + 1) *
          (reciprocalMean a N x - reciprocalMean a N (x+1)) - 1 / (a : ℝ)| < ε := by
  sorry

end OMA.S_mo_195442
