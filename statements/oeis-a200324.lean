import Mathlib

/-!
# A200324: a(n) = floor(10*(sqrt(prime(n+1)) - sqrt(prime(n)))).

Source: https://oeis.org/A200324
Credit: @stoyanov-x

The source says that a(n) is at most 1 when n gets very large.
-/

namespace OMA.S_oeis_a200324

noncomputable def prime (n : ℕ) : ℕ := Nat.nth Nat.Prime n

noncomputable def a (n : ℕ) : ℤ :=
  ⌊(10 : ℝ) *
    (Real.sqrt (prime (n + 1) : ℝ) - Real.sqrt (prime n : ℝ))⌋

theorem main : ∀ᶠ n : ℕ in Filter.atTop, a n ≤ 1 := by
  sorry

end OMA.S_oeis_a200324
