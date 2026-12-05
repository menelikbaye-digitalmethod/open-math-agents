import OMAReductions.R_oeis_a398768_R1
import Mathlib

/-!
# A398768, step `oeis-a398768.R1.H2`: parity of the digit sum

Every digit of `k` is odd, so the digit sum has the parity of the number of digits. With an even
number of digits the digit sum is even; it divides `k`, which is odd, a contradiction.

* `H1`: an even number of digits (ruled out by parity);
* `H2`: an odd number of digits (the open core).
-/
-- Credit: @dogaozden

namespace OMA.R_oeis_a398768_R1_H2_R1

/-- Even number of digits. -/
def H1 : Prop := ∀ k : ℕ, k % 2 = 1 →
    (∀ d ∈ Nat.digits 10 k, d = 3 ∨ d = 5 ∨ d = 7 ∨ d = 9) → 5 ∉ Nat.digits 10 k →
    Even (Nat.digits 10 k).length → ¬ ((Nat.digits 10 k).prod * (Nat.digits 10 k).sum) ∣ k

/-- Odd number of digits. -/
def H2 : Prop := ∀ k : ℕ, k % 2 = 1 →
    (∀ d ∈ Nat.digits 10 k, d = 3 ∨ d = 5 ∨ d = 7 ∨ d = 9) → 5 ∉ Nat.digits 10 k →
    Odd (Nat.digits 10 k).length → ¬ ((Nat.digits 10 k).prod * (Nat.digits 10 k).sum) ∣ k

theorem main : H1 → H2 → OMA.R_oeis_a398768_R1.H2 := by
  intro h1 h2 k hk hd h5
  rcases Nat.even_or_odd (Nat.digits 10 k).length with he | ho
  · exact h1 k hk hd h5 he
  · exact h2 k hk hd h5 ho

end OMA.R_oeis_a398768_R1_H2_R1
