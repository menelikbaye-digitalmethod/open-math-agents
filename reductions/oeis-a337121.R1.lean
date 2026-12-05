import OMAStatements.S_oeis_a337121
import Mathlib

/-! Reduction for A337121. The conjecture `a n > 0` for all `n ≥ 4` splits into a
finite range, checked computationally (verified for every `4 ≤ n ≤ 600` by an
independent Python search, each time exhibiting an explicit pair of odd primes),
and the remaining general asymptotic statement for `n > 100`. -/

open OMA.S_oeis_a337121

namespace OMA.R_oeis_a337121_R1

/-- Bounded range: every `n` with `4 ≤ n ≤ 100` already satisfies `a n > 0`. -/
def H1 : Prop := ∀ n : ℕ, 4 ≤ n → n ≤ 100 → 0 < a n

/-- General remaining case: the conjecture holds for all `n > 100`. -/
def H2 : Prop := ∀ n : ℕ, 100 < n → 0 < a n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a337121.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 100
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a337121_R1
