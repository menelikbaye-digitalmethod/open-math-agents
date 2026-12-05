import Mathlib

/-!
# A double `q`-binomial sum from the random lozenge waterfall

Source: https://arxiv.org/abs/2507.22011, Lemma `lemma:a_binomial_identity` (Alisa Knizel and
Leonid Petrov, "Random Lozenge Waterfall: Dimensional Collapse of Gibbs Measures"): for all
`n ∈ ½ℤ_{≥0}`,
`∑_{i=-n}^{n} ∑_{j=-n}^{n} (-1)^{2n+i+j} q^{(i-j)²/2+(i+j)/2} / ((q;q)_{n-i}(q;q)_{n+i}(q;q)_{n-j}(q;q)_{n+j})
  = 1 / (q^n (q;q)_{2n})`,
the sums running over `i, j` of the same half-parity as `n`.

Conventions: `0 < q < 1` as in the paper, and `(q;q)_k = ∏_{r=1}^{k} (1 - q^r)` is `qPoch q k`.
The half-integer indices are replaced by `N = 2n`, `a = n + i`, `b = n + j` (so `a, b` run over
`0, …, N`, and `n - i = N - a`, `n + i = a`), and both sides are multiplied by `q^n`; the
exponent becomes `((a - b)² + a + b)/2` (an integer) and the sign `(-1)^{2n+i+j} = (-1)^{a+b}`.
This is the same identity, for every `N ∈ ℕ`.

Not stated: the paper's results on the random lozenge waterfall and the conjecture in its
abstract.

Credit: @yhay81
-/

namespace OMA.S_arxiv_2507_22011

/-- The `q`-Pochhammer symbol `(q;q)_k = ∏_{r=1}^{k} (1 - q^r)`. -/
noncomputable def qPoch (q : ℝ) (k : ℕ) : ℝ := ∏ r ∈ Finset.range k, (1 - q ^ (r + 1))

/-- The identity with `N = 2n`, `a = n + i`, `b = n + j`, multiplied by `q^n`. -/
theorem main : ∀ (N : ℕ) (q : ℝ), 0 < q → q < 1 →
    ∑ a ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N + 1),
      (-1) ^ (a + b) * q ^ ((((a : ℤ) - b) ^ 2 + a + b) / 2) /
        (qPoch q (N - a) * qPoch q a * qPoch q (N - b) * qPoch q b) = 1 / qPoch q N := by
  sorry

end OMA.S_arxiv_2507_22011
