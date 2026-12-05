import OMAReductions.R_oeis_a394957_R1
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases

-- Credit: @Haruzame0

namespace OMA.R_oeis_a394957_R1_H1_R1

open OMA.S_oeis_a394957

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem firstRows (i : Fin 21) :
    i.val = 6 ∨ i.val = 7 ∨ i.val = 19 ∨ i.val = 12 ∨ i.val = 13 ∨ i.val = 14 ∨
      (i.val / 2 + 2).choose 2 ≤ (sumset i.val).card := by
  fin_cases i <;> decide +kernel

/-- First remaining interval of Pascal rows. -/
def H1 : Prop :=
  ∀ n : ℕ, 20 < n → n ≤ 280 → (sumset n).card < (n / 2 + 2).choose 2 →
    n = 6 ∨ n = 7 ∨ n = 19 ∨ n = 52 ∨
      ∃ d : ℕ, 4 ≤ d ∧ (n + 4 = d^2 ∨ n + 3 = d^2 ∨ n + 2 = d^2)

/-- Middle interval, shortened to balance the number of pair sums. -/
def H2 : Prop :=
  ∀ n : ℕ, 280 < n → n ≤ 350 → (sumset n).card < (n / 2 + 2).choose 2 →
    n = 6 ∨ n = 7 ∨ n = 19 ∨ n = 52 ∨
      ∃ d : ℕ, 4 ≤ d ∧ (n + 4 = d^2 ∨ n + 3 = d^2 ∨ n + 2 = d^2)

/-- Last and most expensive rows of the bounded target. -/
def H3 : Prop :=
  ∀ n : ℕ, 350 < n → n ≤ 400 → (sumset n).card < (n / 2 + 2).choose 2 →
    n = 6 ∨ n = 7 ∨ n = 19 ∨ n = 52 ∨
      ∃ d : ℕ, 4 ≤ d ∧ (n + 4 = d^2 ∨ n + 3 = d^2 ∨ n + 2 = d^2)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a394957_R1.H1 := by
  intro low middle high n hn hsmall
  by_cases h20 : n ≤ 20
  · have h := firstRows ⟨n, by omega⟩
    rcases h with h | h | h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · change n = 12 at h
      subst n
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨4, by decide, Or.inl (by decide)⟩)))
    · change n = 13 at h
      subst n
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨4, by decide, Or.inr (Or.inl (by decide))⟩)))
    · change n = 14 at h
      subst n
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨4, by decide, Or.inr (Or.inr (by decide))⟩)))
    · exact (not_lt_of_ge h hsmall).elim
  by_cases h280 : n ≤ 280
  · exact low n (by omega) h280 hsmall
  by_cases h350 : n ≤ 350
  · exact middle n (by omega) h350 hsmall
  exact high n (by omega) hn hsmall

end OMA.R_oeis_a394957_R1_H1_R1
