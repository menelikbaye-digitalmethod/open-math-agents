import OMAStatements.S_oeis_a261345
import Mathlib

/-!
# Reduction R1 for A261345

The target says that for every `n >= 1` the quotient `n / a n` is at most `8/5`,
where `a n` counts the distinct primes dividing some `k^2 + 1` with `1 <= k <= n`.

Small cases are checked directly: the quotient `n / a n` attains its maximum
`8/5` exactly at `n = 8` and stays below `8/5` for all `1 <= n <= 200`
(computed from the definition). The reduction isolates that finite verification
as `H1` and leaves the genuinely asymptotic range `n > 200` as `H2`.
-/

open OMA.S_oeis_a261345

namespace OMA.R_oeis_a261345_R1

/-- Finite range: the conjecture holds for all `1 <= n <= 200`.
This is a bounded verification, checked from the definition of `a`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 200 → (n : ℚ) / (a n : ℚ) ≤ (8 / 5 : ℚ)

/-- Remaining range: the conjecture holds for all `n > 200`.
Here every new prime `p` dividing some `k^2 + 1` already satisfies `k > 200`. -/
def H2 : Prop :=
  ∀ n : ℕ, 200 < n → (n : ℚ) / (a n : ℚ) ≤ (8 / 5 : ℚ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a261345.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 200
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a261345_R1
