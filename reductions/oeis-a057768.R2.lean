import OMAStatements.S_oeis_a057768
import Mathlib.Tactic

/-!
Reduction oeis-a057768.R2 of A057768.

The base range `2 < n` and `n ≤ 150` is **proved in this file**: for each of the 148 values,
`a n` is evaluated by the kernel (`decide +kernel`), which runs the two sieves and the filter
of the definition of `a` outright. Only the tail `150 < n` remains, split by the parity of `n`.
-/

-- Credit: @hafidh561

namespace OMA.R_oeis_a057768_R2

open OMA.S_oeis_a057768

set_option maxHeartbeats 200000000 in
private lemma a_pos_base : ∀ n : ℕ, 2 < n → n ≤ 150 → 0 < a n := by
  intro n h2 h150
  interval_cases n <;> decide +kernel

/-- Even `n` beyond the computed base range. -/
def H1 : Prop := ∀ n : ℕ, 150 < n → Even n → 0 < a n

/-- Odd `n` beyond the computed base range. -/
def H2 : Prop := ∀ n : ℕ, 150 < n → Odd n → 0 < a n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a057768.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 150
  · exact a_pos_base n hn h
  · push_neg at h
    rcases Nat.even_or_odd n with he | ho
    · exact h1 n h he
    · exact h2 n h ho

end OMA.R_oeis_a057768_R2
