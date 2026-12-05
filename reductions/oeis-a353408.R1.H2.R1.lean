import OMAReductions.R_oeis_a353408_R1

/-!
# Reduction oeis-a353408.R1.H2.R1: p = 11 vs primes p ≡ 11 (mod 12) with p ≥ 23

The parent asks that every prime `p ≡ 11 (mod 12)` occurs in the sequence.
That family splits into the seed term `p = 11` (H1) and the remaining primes
`p ≥ 23` (H2).
-/

-- Credit: @josephabickel

namespace OMA.R_oeis_a353408_R1_H2_R1

open OMA.S_oeis_a353408

/-- The prime `11` occurs in the sequence. -/
def H1 : Prop := ∃ n : ℕ, 1 ≤ n ∧ a n = 11

/-- Every prime `p ≡ 11 (mod 12)` with `p ≥ 23` occurs in the sequence. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p % 12 = 11 → 23 ≤ p → ∃ n : ℕ, 1 ≤ n ∧ a n = p

theorem main : H1 → H2 → OMA.R_oeis_a353408_R1.H2 := by
  intro h11 hrest p hp hp12
  have hp11 : 11 ≤ p := by
    have : 2 ≤ p := hp.two_le
    omega
  rcases eq_or_lt_of_le hp11 with rfl | hlt
  · exact h11
  · have : 23 ≤ p := by
      have : p % 12 = 11 := hp12
      omega
    exact hrest p hp hp12 this

end OMA.R_oeis_a353408_R1_H2_R1
