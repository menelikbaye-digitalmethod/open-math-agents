import Mathlib

/-!
# Moments of the Hurwitz zeta function on the critical line

Source: https://arxiv.org/abs/2103.13542

Conjecture 1.1 of Anurag Sahay, *Moments of the Hurwitz zeta function on the critical line*
(Math. Proc. Cambridge Philos. Soc.; arXiv v3). For `0 < α ≤ 1` the paper defines
`M_k(T; α) = ∫_T^{2T} |ζ(1/2 + it, α)|^{2k} dt` (its equation (1)), so `M_k(T; 1) = M_k(T)`.
The conjecture: if `0 < α ≤ 1` is a fixed rational and `k > 0` a fixed real number, then for
some constant `c_k(α)`, `M_k(T; α) ~ c_k(α) T (log T)^{k²}` as `T → ∞`.

`main` states this for every rational `α ∈ (0, 1]` and every real `k > 0`: there is a real
`c > 0` such that `hurwitzMoment k α T ~ c · (T · (log T)^{k²})` along `T → ∞` in `ℝ`.

## The Hurwitz zeta function in Mathlib

* The paper: for `0 < α ≤ 1` and `Re s > 1`, `ζ(s, α) = ∑_{n ≥ 0} (n + α)^{-s}`, continued
  meromorphically to `ℂ` with a single simple pole at `s = 1`.
* Mathlib (`Mathlib/NumberTheory/LSeries/HurwitzZeta.lean`):
  `HurwitzZeta.hurwitzZeta : UnitAddCircle → ℂ → ℂ`, defined as
  `hurwitzZetaEven a s + hurwitzZetaOdd a s`, so it is `1`-periodic in the real parameter.
  - `hasSum_hurwitzZeta_of_one_lt_re`: for real `a ∈ [0, 1]` and `1 < Re s`, the series
    `∑_{n : ℕ} 1 / (n + a)^s` has sum `hurwitzZeta a s` (principal complex power, which for
    the positive real base `n + α` is the usual `(n + α)^{-s}`).
  - `differentiableAt_hurwitzZeta`: `hurwitzZeta a` is complex differentiable at every
    `s ≠ 1`.
  By the identity theorem on the connected open set `ℂ \ {1}`, `hurwitzZeta (α : ℝ)` equals the
  paper's `ζ(s, α)` at every `s ≠ 1` for each `α ∈ (0, 1]`. Its value at `s = 1` is a junk
  value, but it is never used: every point `1/2 + it` has real part `1/2`.
* `α = 1` is the class of `0` in `UnitAddCircle`, and `HurwitzZeta.hurwitzZeta_zero` gives
  `hurwitzZeta 0 = riemannZeta`, matching the paper's `ζ(s, 1) = ζ(s)`.

## The moment

`hurwitzMoment k α T = ∫ t in T..2T, ‖hurwitzZeta α (1/2 + t i)‖ ^ (2k)`, with the real power
`Real.rpow` (the base is a norm, hence nonnegative, and `2k > 0`).
* The integrand is continuous in `t`: `hurwitzZeta α` is differentiable off `s = 1`, the
  line `t ↦ 1/2 + t i` never meets `1`, and `x ↦ x ^ (2k)` is continuous on `[0, ∞)` when
  `2k > 0`. So the integrand is interval integrable on every compact interval, and the
  Bochner integral is the genuine integral, not Mathlib's `0` junk value.
* Along `T → ∞` we have `T ≤ 2T`, so the oriented interval integral is the integral over
  `(T, 2T]`, which is the paper's `∫_T^{2T}`.

## The asymptotic

* `~` is `Asymptotics.IsEquivalent Filter.atTop`: the difference is `o` of the right side.
  `(log T)^{k²}` is the real power, and `log T > 0` for `T > 1`, so the right side is
  eventually positive. Then `IsEquivalent` is equivalent to
  `M_k(T; α) / (c T (log T)^{k²}) → 1`, the usual meaning of `~`.
* The paper writes only "for some constant `c_k(α)`". `main` asks for `c > 0`, which the
  conjecture forces. The paper calls the analogous `c_k` for `ζ(s)` a fixed positive constant.
  Any `c` that works must be positive:
  - `c < 0` is impossible because `M_k(T; α) ≥ 0`;
  - `c = 0` would force `M_k(T; α) = 0` for all large `T` (`isEquivalent_zero_iff_eventually_zero`),
    which is false because the analytic function `hurwitzZeta α` is not identically zero on
    any segment of the critical line.
  So the condition `0 < c` neither weakens nor strengthens the conjecture.
* The quantifiers follow "fixed `α`, fixed `k`": `c` may depend on both `α` and `k`.

## Scope

* Only rational `α` are covered, as in the conjecture. The paper reports, after
  Conjecture 1.1, Heap's remark that the conjecture may fail for irrational `α` when `k ≠ 1`.
* Known cases, which `main` includes:
  - `k = 1`: Rane's theorem, with `c_1(α) = 1`.
  - `k = 2`: Theorem 1.2, with `c_2(a/q) = (2π² q)⁻¹ ∏_{p ∣ q} (1 - 1/(p+1))` for `α = a/q`
    in lowest terms (`(a, q) = 1`, `1 ≤ a ≤ q`).
  Every other `k > 0` is open.
* The explicit constant, equation (7), is not part of `main`. Equation (7) reads, for `α = a/q`
  in lowest terms (`(a, q) = 1`, `1 ≤ a ≤ q`),
  `c_k(a/q) = c_k q^k φ(q)^{1-2k} ∏_{p ∣ q} (∑_{m ≥ 0} binom(m+k-1, k-1)² p^{-m})⁻¹`, with
  `c_k = c_k(1)`. Although the paper informally refers to (7) as "our conjecture for `c_k(α)`",
  it is left out of `main` because:
  - It is never stated as a standalone conjecture, appearing only in the conditional Theorem 1.8
    (if the Splitting Conjecture 1.4 and the random-matrix Conjecture 1.6 hold for every tuple
    `ℓ` with `|ℓ| = k`, then Conjecture 1.1 holds for that integer `k` and `α = a/q`, with
    `c_k(α)` given by (7)).
  - Section 6.2 proves Theorem 1.8 by combining Proposition 6.1 (valid under `GRH(q)` or
    `Sp(q, k)`) with the conclusion of Theorem 1.7 (valid under `Sp(q, k)`).
  - It is stated only for integer `k`.
  - It expresses `c_k(α)` through `c_k(1)` (which Section 6.2 and the `q = 1` case of
    Theorem 1.7 relate to the Keating–Snaith constant under the same conditional hypotheses).
  The labelled conjecture, and the claim this catalogue entry quotes, is Conjecture 1.1.
  `main` is exactly that, neither weakened nor strengthened.
-/

namespace OMA.S_arxiv_2103_13542

open Filter

noncomputable def hurwitzMoment (k α T : ℝ) : ℝ :=
  ∫ t in T..(2 * T),
    ‖HurwitzZeta.hurwitzZeta (α : UnitAddCircle) (1 / 2 + t * Complex.I)‖ ^ (2 * k)

theorem main :
    ∀ α : ℚ, 0 < α → α ≤ 1 → ∀ k : ℝ, 0 < k →
      ∃ c : ℝ, 0 < c ∧
        Asymptotics.IsEquivalent atTop
          (fun T : ℝ => hurwitzMoment k (α : ℝ) T)
          (fun T : ℝ => c * (T * Real.log T ^ (k ^ 2))) := by
  sorry

end OMA.S_arxiv_2103_13542
