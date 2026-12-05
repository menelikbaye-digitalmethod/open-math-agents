import Mathlib

/-!
# OEIS A233592: k such that the Blazys expansion of sqrt(k) is periodic

Source: https://oeis.org/A233592
Credit: Sudharsan Rajendiran

A233592 lists the positive integers `k` such that the Blazys generalized continued fraction
expansion `sqrt(k) = c(1) + c(1)/(c(2) + c(2)/(c(3) + c(3)/...))` is periodic. For the Blazys
expansion of a real `x > 1` (see A233582): start with `r = x`; set `c(n) = floor(r)`; replace
`r` by `c(n)/(r - c(n))`; repeat. Stanislav Sykora remarks (Jan 2014) that all listed cases become
periodic after just two leading terms, and conjectures that this behavior is general.

Formalization conventions.
* We index the expansion from `0`: `b i = c(i+1)`. So `r 0 = sqrt k`, `b i = floor (r i)`,
  `r (i+1) = b i / (r i - b i)`.
* Only non-square `k` are considered (for a square, `sqrt k` is an integer and the expansion
  stops; no square is a term). Periodic means eventually periodic: there are `N` and `p > 0` with
  `b (i+p) = b i` for all `i >= N`.
* Becoming periodic after just two leading terms is read as: the periodic part starts no later
  than the third term `c(3) = b 2`, i.e. there is `p > 0` with `b (i+p) = b i` for all `i >= 2`.
  (In all cases we computed, e.g. `sqrt 2 = {1, 2, 4, 4, 4, ...}`, the preperiod is exactly two
  terms; we state the at most two form of the remark.) We checked with exact arithmetic in
  `Q(sqrt k)` that, for non-square `k <= 145`, the expansions periodic within 30 terms are exactly
  the listed terms, all periodic from the third term on.
-/

namespace OMA.S_oeis_a233592

/-- The complete quotients of the Blazys expansion of `sqrt k`. -/
noncomputable def r (k : ℕ) : ℕ → ℝ
  | 0 => Real.sqrt k
  | i + 1 => (⌊r k i⌋ : ℝ) / (r k i - ⌊r k i⌋)

/-- The Blazys coefficients `b i = c(i+1)` of `sqrt k`. -/
noncomputable def b (k i : ℕ) : ℤ := ⌊r k i⌋

theorem main :
    ∀ k : ℕ, 1 ≤ k → ¬ IsSquare k →
      (∃ N p : ℕ, 0 < p ∧ ∀ i, N ≤ i → b k (i + p) = b k i) →
      ∃ p : ℕ, 0 < p ∧ ∀ i, 2 ≤ i → b k (i + p) = b k i := by
  sorry

end OMA.S_oeis_a233592
