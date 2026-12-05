import OMAReductions.R_oeis_a084030_R1_H1_R1
import Mathlib

/-! # Reduction oeis-a084030.R1.H1.R1.H1.R1 - table sub-ranges

The [3,130] witness table is checked range by range; each step
carries only its slice of the table so that no `decide` job exceeds
a few minutes. -/

namespace OMA.R_oeis_a084030_R1_H1_R1_H1_R1

/-- Rows 3-60 of the witness table. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n → n ≤ 60 → ∃ s : Finset ℕ, n ≤ s.card ∧ ∀ N ∈ s, n ∣ N ∧ (Nat.digits 10 N).length = n ∧ (Nat.digits 10 N).sum = n
/-- Rows 61-95 of the witness table. -/
def H2 : Prop :=
  ∀ n : ℕ, 61 ≤ n → n ≤ 95 → ∃ s : Finset ℕ, n ≤ s.card ∧ ∀ N ∈ s, n ∣ N ∧ (Nat.digits 10 N).length = n ∧ (Nat.digits 10 N).sum = n
/-- Rows 96-115 of the witness table. -/
def H3 : Prop :=
  ∀ n : ℕ, 96 ≤ n → n ≤ 115 → ∃ s : Finset ℕ, n ≤ s.card ∧ ∀ N ∈ s, n ∣ N ∧ (Nat.digits 10 N).length = n ∧ (Nat.digits 10 N).sum = n
/-- Rows 116-130 of the witness table. -/
def H4 : Prop :=
  ∀ n : ℕ, 116 ≤ n → n ≤ 130 → ∃ s : Finset ℕ, n ≤ s.card ∧ ∀ N ∈ s, n ∣ N ∧ (Nat.digits 10 N).length = n ∧ (Nat.digits 10 N).sum = n

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_oeis_a084030_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4 n hn h130
  rcases Nat.lt_or_ge n 61 with h | h
  · exact h1 n hn (by omega)
  · rcases Nat.lt_or_ge n 96 with h2a | h2a
    · exact h2 n h (by omega)
    · rcases Nat.lt_or_ge n 116 with h3a | h3a
      · exact h3 n h2a (by omega)
      · exact h4 n h3a h130

end OMA.R_oeis_a084030_R1_H1_R1_H1_R1
