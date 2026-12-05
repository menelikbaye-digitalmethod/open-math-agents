import Mathlib

/-!
# OEIS A336404: floor(n * frac(prime(n)/pi(n)))

Source: https://oeis.org/A336404
Credit: Sudharsan Rajendiran

A336404(n) = `floor(n * frac(prime(n)/pi(n)))` for `n ≥ 2`, where `frac` is the fractional part and
`pi` is the prime counting function. Andres Cicuttin (Jul 2020) conjectured that for any `m ≥ 0` there
is a `k` with `a(k) = m`, and that for any reals `x` and `ε` with `0 < x < 1` and `ε > 0` there is a
`k` with `|x - frac(prime(k)/pi(k))| < ε`. We state both conjectures as a conjunction, with `k ≥ 2`
(the offset of the sequence).

Conventions: `prime(n)` is `Nat.nth Nat.Prime (n - 1)` and `pi(n)` is `Nat.primeCounting n`; the
fractional part is `Int.fract`, computed over `ℚ`, and the floor of the nonnegative rational is `⌊·⌋₊`.
-/

namespace OMA.S_oeis_a336404

/-- `frac(prime(n)/pi(n))` as a rational number. -/
noncomputable def fr (n : ℕ) : ℚ :=
  Int.fract ((Nat.nth Nat.Prime (n - 1) : ℚ) / (Nat.primeCounting n : ℚ))

/-- A336404(n) for `n ≥ 2`. -/
noncomputable def a (n : ℕ) : ℕ := ⌊(n : ℚ) * fr n⌋₊

theorem main :
    (∀ m : ℕ, ∃ k : ℕ, 2 ≤ k ∧ a k = m) ∧
      (∀ x ε : ℝ, 0 < x → x < 1 → 0 < ε → ∃ k : ℕ, 2 ≤ k ∧ |x - (fr k : ℝ)| < ε) := by
  sorry

end OMA.S_oeis_a336404
