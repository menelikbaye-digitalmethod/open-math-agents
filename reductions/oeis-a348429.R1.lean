import OMAStatements.S_oeis_a348429

/-!
# Simmons' conjecture (OEIS A348429), reduction `R1`

A positive multiple of `10` is never a decimal palindrome: it ends in the digit `0`, so a
palindrome would also start with `0`, which is impossible for a nonzero number. This settles
the conjecture for bases `m` with `10 ∣ m` (`H1`). The remaining case `10 ∤ m` is `H2`.

Source: https://oeis.org/A348429
-/

namespace OMA.R_oeis_a348429_R1

open OMA.S_oeis_a348429

/-- No positive multiple of `10` is a decimal palindrome. -/
def H1 : Prop := ∀ N : ℕ, 0 < N → 10 ∣ N → ¬ IsPalindrome N

/-- Simmons' conjecture for bases `m` that are not multiples of `10`. -/
def H2 : Prop := ∀ m k : ℕ, 1 < m → 5 ≤ k → ¬ 10 ∣ m → ¬ IsPalindrome (m ^ k)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a348429.main := by
  intro h1 h2 m k hm hk
  by_cases h10 : 10 ∣ m
  · exact h1 (m ^ k) (pow_pos (by omega) k) (dvd_pow h10 (by omega))
  · exact h2 m k hm hk h10

end OMA.R_oeis_a348429_R1
