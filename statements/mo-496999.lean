import Mathlib

/-!
# On $q=z+2z^5+15z^9+150z^{13}+\cdots$

Source: https://mathoverflow.net/questions/496999 (CC BY-SA 4.0).
Credit: @AgentsAlex

**The problem.** Let `q = exp(-π K(k')/K(k))` be the elliptic nome and
`z = (1/2) (1 - √k') / (1 + √k')`. Weierstrass's expansion is
`q = z + 2 z^5 + 15 z^9 + 150 z^13 + ⋯` (OEIS A002103). Writing `q = ∑ aₙ zⁿ`, the asker
(who checked the first 50 terms) asks: is `|aₙ| ≤ 2ⁿ` for all `n ≥ 1`?

**What is stated.** We state the affirmative answer: `|aₙ| ≤ 2ⁿ` for every `n ≥ 1`.

**Formalization notes.**
* To avoid elliptic integrals, the coefficients are characterized algebraically. Since
  `√k' = θ₄(q)/θ₃(q)`, with `θ₃ = 1 + 2∑_{n≥1} q^{n²}` and `θ₄ = 1 + 2∑_{n≥1} (-1)ⁿ q^{n²}`,
  one gets `z = (1/2)(θ₃ - θ₄)/(θ₃ + θ₄) = N(q)/D(q)` with
  `N(q) = ∑_{n odd} q^{n²} = q + q⁹ + q²⁵ + ⋯` and `D(q) = 1 + 2∑_{m≥1} q^{4m²} = 1 + 2q⁴ + 2q¹⁶ + ⋯`.
  So `q(z) = ∑ aₙ zⁿ` is the compositional inverse of `N/D`, i.e. the unique power series
  `Q` with zero constant term such that `N(Q) = X · D(Q)`.
* `main` quantifies over every `a : ℕ → ℤ` with `a 0 = 0` and `N(Q) = X · D(Q)` for
  `Q = ∑ aₙ Xⁿ`. Such an `a` exists and is unique (series reversion, leading coefficient `1`),
  so the hypothesis is not vacuous and singles out A002103. `a 0 = 0` makes the substitution
  `PowerSeries.subst` a genuine composition (`HasSubst.of_constantCoeff_zero'`).
* `N` has coefficient `1` at the odd squares, i.e. at `k` with `(√k)² = k` and `√k` odd
  (`Nat.sqrt`). `D` has coefficient `1` at `0` and `2` at `4m²` for `m ≥ 1`, i.e. at `k ≠ 0`
  with `4 ∣ k` and `k/4` a perfect square. The coefficients are integers.
* `n ≥ 1` as in the question; `a 0 = 0`, so `n = 0` would also hold.

**Numerical check.** Computing `aₙ` exactly by Lagrange inversion of `N/D`
(`aₙ = (1/n) [w^{n-1}] (w/(N/D)(w))ⁿ`) reproduces `1, 2, 15, 150, 1707, 20910, 268616, …`
(A002103, nonzero only for `n ≡ 1 mod 4`). The bound `|aₙ| ≤ 2ⁿ` holds for all `n ≤ 420`, with
`|aₙ|/2ⁿ` decreasing roughly like `1/n` (about `0.00027` at `n = 401`), so the conjecture looks
true with room to spare.

**Remark (not part of the statement).** If the series has radius of convergence at least
`1/2` and its sum is a genuine nome there (`|q| < 1`), then Cauchy's estimate on `|z| = r < 1/2`
gives `|aₙ| ≤ r⁻ⁿ`, hence `|aₙ| ≤ 2ⁿ`. This may be a route to a proof.
-/

namespace OMA.S_mo_496999

theorem main :
    ∀ a : ℕ → ℤ, a 0 = 0 →
      PowerSeries.subst (PowerSeries.mk a)
          (PowerSeries.mk fun k : ℕ =>
            if Nat.sqrt k ^ 2 = k ∧ Odd (Nat.sqrt k) then (1 : ℤ) else 0) =
        PowerSeries.X *
          PowerSeries.subst (PowerSeries.mk a)
            (PowerSeries.mk fun k : ℕ =>
              if k = 0 then (1 : ℤ)
              else if 4 ∣ k ∧ Nat.sqrt (k / 4) ^ 2 = k / 4 then 2 else 0) →
      ∀ n : ℕ, 1 ≤ n → |a n| ≤ 2 ^ n := by
  sorry

end OMA.S_mo_496999
