import Mathlib

/-!
# OEIS A239669: `Ω(p - 1) + Ω(p + 1)` for the `n`-th prime `p`

Source: https://oeis.org/A239669
Credit: Sudharsan Rajendiran

A239669(n) is the total number of prime factors, counted with multiplicity, of `prime(n) - 1` and
`prime(n) + 1`, i.e. `Ω(prime(n)^2 - 1)`. The entry records the conjecture (from A106639) that `6`
is the least term appearing infinitely often, and the strong conjecture, suggested by numerical
evidence, that every integer `> 6` also appears infinitely often. We state, as one conjunction:
every value `v < 6` is taken only finitely often, and every value `v ≥ 6` is taken infinitely often.
(We do not state the further remark about A155800.)

Conventions: offset 1, `prime(n) = Nat.nth Nat.Prime (n - 1)`; `Ω` is `ArithmeticFunction.cardFactors`.
-/

namespace OMA.S_oeis_a239669

/-- A239669(n) = `Ω(prime(n) - 1) + Ω(prime(n) + 1)` for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ :=
  ArithmeticFunction.cardFactors (Nat.nth Nat.Prime (n - 1) - 1) +
    ArithmeticFunction.cardFactors (Nat.nth Nat.Prime (n - 1) + 1)

theorem main :
    (∀ v : ℕ, v < 6 → Set.Finite {n : ℕ | 1 ≤ n ∧ a n = v}) ∧
    (∀ v : ℕ, 6 ≤ v → Set.Infinite {n : ℕ | 1 ≤ n ∧ a n = v}) := by
  sorry

end OMA.S_oeis_a239669
