import OMAReductions.R_oeis_a398768_R1
import Mathlib
/-!
# A398768, step `oeis-a398768.R1.H1`: parity of the digit sum and the last digit
All digits are odd, so the digit sum has the parity of the number of digits; an even digit sum
cannot divide the odd `k`. A digit `5` puts `5` in the digit product, so `5 ∣ k` and `k` ends in `5`.
* `H1`: an even number of digits;
* `H2`: an odd number of digits and last digit not `5`;
* `H3`: an odd number of digits ending in `5` (the open core).
-/
-- Credit: @dogaozden
namespace OMA.R_oeis_a398768_R1_H1_R1

/-- Even number of digits. -/
def H1 : Prop := ∀ k : ℕ, k % 2 = 1 →
    (∀ d ∈ Nat.digits 10 k, d = 3 ∨ d = 5 ∨ d = 7 ∨ d = 9) → 5 ∈ Nat.digits 10 k →
    Even (Nat.digits 10 k).length → ¬ ((Nat.digits 10 k).prod * (Nat.digits 10 k).sum) ∣ k

/-- Odd number of digits, last digit not `5`. -/
def H2 : Prop := ∀ k : ℕ, k % 2 = 1 →
    (∀ d ∈ Nat.digits 10 k, d = 3 ∨ d = 5 ∨ d = 7 ∨ d = 9) → 5 ∈ Nat.digits 10 k →
    Odd (Nat.digits 10 k).length → k % 10 ≠ 5 → ¬ ((Nat.digits 10 k).prod * (Nat.digits 10 k).sum) ∣ k

/-- Odd number of digits, last digit `5`. -/
def H3 : Prop := ∀ k : ℕ, k % 2 = 1 →
    (∀ d ∈ Nat.digits 10 k, d = 3 ∨ d = 5 ∨ d = 7 ∨ d = 9) → 5 ∈ Nat.digits 10 k →
    Odd (Nat.digits 10 k).length → k % 10 = 5 → ¬ ((Nat.digits 10 k).prod * (Nat.digits 10 k).sum) ∣ k

theorem main : H1 → H2 → H3 → OMA.R_oeis_a398768_R1.H1 := by
  intro h1 h2 h3 k hk hd h5
  rcases Nat.even_or_odd (Nat.digits 10 k).length with he | ho
  · exact h1 k hk hd h5 he
  · by_cases c : k % 10 = 5
    · exact h3 k hk hd h5 ho c
    · exact h2 k hk hd h5 ho c

end OMA.R_oeis_a398768_R1_H1_R1
