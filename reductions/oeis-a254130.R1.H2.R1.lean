import OMAReductions.R_oeis_a254130_R1
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.NormNum

/-! Finite verification, and exclusion of every index containing zero. -/
namespace OMA.R_oeis_a254130_R1_H2_R1
open OMA.S_oeis_a254130

set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
private theorem checked_range : ∀ n < 129, 16 < n → ¬ ExclusionaryFactorial n := by
  unfold ExclusionaryFactorial
  have checked : ∀ n < 129, 16 < n →
      ∃ d < 10, d ∈ Nat.digits 10 n ∧ d ∈ Nat.digits 10 n.factorial := by
    decide +kernel
  intro n hn hlo h
  obtain ⟨d,_,hd,hf⟩ := checked n hn hlo
  exact h d hd hf

private theorem zero_in_factorial (n : ℕ) (hn : 10 ≤ n) :
    0 ∈ Nat.digits 10 n.factorial := by
  have hd : 10 ∣ n.factorial := Nat.dvd_factorial (by decide) hn
  have hm := Nat.mod_eq_zero_of_dvd hd
  rw [Nat.digits_def' (by decide) (Nat.factorial_pos n), hm]
  exact List.mem_cons_self

/-- For large even indices all digits of the index are nonzero. -/
def H1 : Prop := ∀ n : ℕ, 129 ≤ n → Even n → 0 ∉ Nat.digits 10 n →
    ¬ ExclusionaryFactorial n

/-- For large odd indices all digits of the index are nonzero. -/
def H2 : Prop := ∀ n : ℕ, 129 ≤ n → Odd n → 0 ∉ Nat.digits 10 n →
    ¬ ExclusionaryFactorial n

theorem main : H1 → H2 → OMA.R_oeis_a254130_R1.H2 := by
  intro he ho n hn
  change ExclusionaryFactorial n at hn
  by_contra hgt
  have hgt : 16 < n := by omega
  by_cases hs : n < 129
  · exact checked_range n hs hgt hn
  have hz : 0 ∉ Nat.digits 10 n := by
    intro h0
    exact hn 0 h0 (zero_in_factorial n (by omega))
  rcases Nat.even_or_odd n with h | h
  · exact he n (by omega) h hz hn
  · exact ho n (by omega) h hz hn

end OMA.R_oeis_a254130_R1_H2_R1
