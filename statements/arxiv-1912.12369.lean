import Mathlib

/-!
# An alternating sum of the coefficients ξ₀ˡ(0, u) vanishes

Source: https://arxiv.org/abs/1912.12369 (Otto Romero, A note on Mellin transform, Eisenstein
Series and distribution dε_{it} on PSL(2,ℤ[i]) \ PSL(2,ℂ), Appendix, Lemma label SumaEs0)

> Let $l \in \Z$, $l \geq 1$, we have
> \[ \sum_{u=0}^l \frac{(-1)^u \; \xi_{0}^l (0,u) }{1+l-u} \, = \, 0. \]

where the paper defines (Section 2)

> \xi_k^l (v,u) := \frac{u! (2l-u)!}{(l+k)!(l-k)!}
> \binom{l- \frac{1}{2}( \abs{v+k}+\abs{v-k})}{u}
> \binom{l- \frac{1}{2}( \abs{v+k}-\abs{v-k})}{u}.

What is stated: the lemma exactly. Only the coefficients with `k = v = 0` and integral `l` occur
in it; for them `|v + k| = |v − k| = 0`, so both binomial coefficients are `binom(l, u)` and
`ξ₀ˡ(0, u) = u! (2l − u)! / (l! l!) · binom(l, u)²`, which is the definition `xi0` below (the paper
allows half-integral `l, k, v` in general; that generality is not needed for this lemma).

Conventions: `l u : ℕ` with `0 ≤ u ≤ l` (the summation range `Finset.range (l + 1)`), so the
natural-number subtraction `2 * l - u` is the true difference; factorials are `Nat.factorial`,
binomial coefficients `Nat.choose`; the sum is computed in `ℝ`, where `1 + l − u ≥ 1`.
-/

namespace OMA.S_arxiv_1912_12369

/-- The coefficient `ξ₀ˡ(0, u) = u! (2l − u)! / (l! l!) · binom(l, u) · binom(l, u)` of the paper
(its `ξ_k^l(v, u)` at `k = v = 0`). -/
noncomputable def xi0 (l u : ℕ) : ℝ :=
  ((u.factorial * (2 * l - u).factorial : ℕ) : ℝ) / ((l.factorial * l.factorial : ℕ) : ℝ) *
    (l.choose u : ℝ) * (l.choose u : ℝ)

theorem main :
    ∀ l : ℕ, 1 ≤ l →
      ∑ u ∈ Finset.range (l + 1), (-1 : ℝ) ^ u * xi0 l u / (1 + (l : ℝ) - (u : ℝ)) = 0 := by
  sorry

end OMA.S_arxiv_1912_12369
