import OMAStatements.S_oeis_a168253
import Mathlib

namespace OMA.R_oeis_a168253_R1

open OMA.S_oeis_a168253

/-- The case n = 1: the prime 5 (gaps 2 and 2) gives denominator 1. -/
def H1 : Prop := good 1 5

/-- Every denominator n ≥ 2 is attained by some prime gap ratio. -/
def H2 : Prop := ∀ n : ℕ, 2 ≤ n → ∃ q, good n q

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a168253.main := by
  intro h1 h2 n hn
  have hex : ∃ q, good n q := by
    rcases Nat.lt_or_ge n 2 with h | h
    · have : n = 1 := by omega
      subst this; exact ⟨5, h1⟩
    · exact h2 n h
  have hmem : good n (a n) := Nat.sInf_mem hex
  exact hmem.1.pos

end OMA.R_oeis_a168253_R1
