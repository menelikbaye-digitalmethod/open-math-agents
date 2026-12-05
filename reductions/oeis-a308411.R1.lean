import OMAStatements.S_oeis_a308411

-- Reduction oeis-a308411.R1 of A308411: Number of ways to write n as 2^i*3^j + A008347(k).
-- Credit: @corentingenton
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-! `H1` is the finite range `1 < n ≤ 225` (an explicit `(i, j, k)` with `k ≤ 57` exists for every
such `n`); `H2` is the open tail `n > 225`. -/

namespace OMA.R_oeis_a308411_R1

open OMA.S_oeis_a308411

def H1 : Prop := ∀ n : ℕ, 1 < n → n ≤ 225 → ∃ i j k : ℕ, 0 < k ∧ (n : ℤ) = 2 ^ i * 3 ^ j + s k

def H2 : Prop := ∀ n : ℕ, 225 < n → ∃ i j k : ℕ, 0 < k ∧ (n : ℤ) = 2 ^ i * 3 ^ j + s k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a308411.main := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 225 n with h | h
  · exact h2 n h
  · exact h1 n hn h

end OMA.R_oeis_a308411_R1
