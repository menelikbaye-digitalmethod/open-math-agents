import Mathlib

/-!
# Dirichlet series that gives power of `π` at positive even integer

Source: https://mathoverflow.net/questions/504373
Credit: @ssepic

The conjecture stated in the question: let `f(s)` be a Dirichlet series with algebraic
coefficients such that
1. it admits a meromorphic continuation to `ℂ`;
2. there exists `d ∈ ℕ` such that `f(2n) ∈ \bar{ℚ} π^{2nd}` for all `n ∈ ℕ`.
If moreover all poles of `f(s)` lie on the real axis, then `f(-2n) = 0` for all `n ∈ ℕ`.

Conventions:
* The Dirichlet series is `f(s) = ∑_{n ≥ 1} a n / n^s` (Mathlib's `LSeries a`, which ignores
  `a 0`), each `a n` algebraic over `ℚ`. "Admits a meromorphic continuation to `ℂ`" means:
  there is `F : ℂ → ℂ`, meromorphic on all of `ℂ`, and a real `σ` such that on the half-plane
  `Re s > σ` the series converges (absolutely) and equals `F`. (A Dirichlet series that
  converges somewhere converges absolutely on some right half-plane, so this is no
  restriction.)
* `ℕ` here is `{1, 2, 3, ...}`: with `n = 0` the conclusion would require `ζ(0) = 0`, false
  for the Riemann zeta function, the source's model example; we take `d ≥ 1` likewise.
* Values of the continuation are read off as limits on punctured neighbourhoods, so they do
  not depend on the (junk) value Lean assigns at an isolated point: "`f(2n) = α π^{2nd}`" is
  `F z → α π^{2nd}` as `z → 2n`, `z ≠ 2n` (in particular `2n` is not a pole), and the
  conclusion "`f(-2n) = 0`" is `F z → 0` as `z → -2n`, `z ≠ -2n`.
* `α ∈ \bar{ℚ}` is a complex number algebraic over `ℚ`.
* "All poles lie on the real axis" is: at every `z` with `Im z ≠ 0`, `F` has a finite limit
  on the punctured neighbourhood of `z` (for a meromorphic function this says `z` is not a
  pole).
-/

namespace OMA.S_mo_504373

open Filter Topology

/-- The conjecture of the question. -/
theorem main :
    ∀ (a : ℕ → ℂ) (F : ℂ → ℂ),
      (∀ n, IsAlgebraic ℚ (a n)) →
      MeromorphicOn F Set.univ →
      (∃ σ : ℝ, ∀ s : ℂ, σ < s.re → LSeriesSummable a s ∧ F s = LSeries a s) →
      (∃ d : ℕ, 1 ≤ d ∧ ∀ n : ℕ, 1 ≤ n →
        ∃ α : ℂ, IsAlgebraic ℚ α ∧
          Tendsto F (𝓝[≠] (2 * (n : ℂ))) (𝓝 (α * (Real.pi : ℂ) ^ (2 * n * d)))) →
      (∀ z : ℂ, z.im ≠ 0 → ∃ w : ℂ, Tendsto F (𝓝[≠] z) (𝓝 w)) →
      ∀ n : ℕ, 1 ≤ n → Tendsto F (𝓝[≠] (-(2 * (n : ℂ)))) (𝓝 0) := by
  sorry

end OMA.S_mo_504373
