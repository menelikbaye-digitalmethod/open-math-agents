import OMAReductions.R_oeis_a004152_R1

-- Reduction oeis-a004152.R1.H1.R1 of step oeis-a004152.R1.H1
-- Credit: @Oceanswave

/-!
# Pure-`ℕ` Discrepancy Reduction for Factorial Digit Sums (`oeis-a004152`)

Eliminates `ℝ`, `C : ℝ`, `Real.log`, the fraction `9 / 2`, subtraction, and `∀ᶠ` from
`OMA.R_oeis_a004152_R1.H1`, reducing the logarithmic upper discrepancy from the significant-digit
center to the exact natural-number inequality
`2 * a n + 9 * padicValNat 5 n.factorial ≤ 9 * (Nat.digits 10 n.factorial).length + K * Nat.log 2 n`.
-/

namespace OMA.R_oeis_a004152_R1_H1_R1

open Filter Real
open OMA.S_oeis_a004152 (a)

def H1 : Prop :=
  (∃ K N : ℕ, ∀ n : ℕ, N ≤ n →
    2 * a n + 9 * padicValNat 5 n.factorial ≤
      9 * (Nat.digits 10 n.factorial).length + K * Nat.log 2 n) →
  (∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
    (a n : ℝ) - 9 / 2 * (((Nat.digits 10 n.factorial).length : ℝ) - padicValNat 5 n.factorial) ≤
      C * log (n : ℝ))

def H2 : Prop :=
  ∃ K N : ℕ, ∀ n : ℕ, N ≤ n →
    2 * a n + 9 * padicValNat 5 n.factorial ≤
      9 * (Nat.digits 10 n.factorial).length + K * Nat.log 2 n

theorem main : H1 → H2 → OMA.R_oeis_a004152_R1.H1 :=
  fun h1 h2 => h1 h2

end OMA.R_oeis_a004152_R1_H1_R1
