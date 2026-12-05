import OMAReductions.R_oeis_a246914_R1_H2_R1_H1_R2

/-!
# Reduction oeis-a246914.R1.H2.R1.H1.R2.H2.R1: multiplier split

The parent excludes `sigma(2p+1) = p k + 3` when `3` does not divide `2p+1`, `3`
divides `k`, `k ≥ 5` and `k ≡ 1 (mod 4)`. Those conditions already force `k ≡ 9
(mod 12)` and `k ≥ 9`, which leaves two families: the special multiplier `k = 9`
(H1) and the multipliers `k ≥ 21` (H2).
-/

-- Credit: @josephabickel

namespace OMA.R_oeis_a246914_R1_H2_R1_H1_R2_H2_R1

open ArithmeticFunction

/-- The special multiplier `k = 9`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → ¬ 3 ∣ 2 * p + 1 →
    28 ≤ (2 * p + 1).primeFactors.card → sigma 1 (2 * p + 1) ≠ p * 9 + 3

/-- Multipliers `k ≥ 21` with `k ≡ 1 (mod 4)` and `3 ∣ k`. -/
def H2 : Prop :=
  ∀ p k : ℕ, p.Prime → 21 ≤ k → k % 4 = 1 → ¬ 3 ∣ 2 * p + 1 → 3 ∣ k →
    28 ≤ (2 * p + 1).primeFactors.card → sigma 1 (2 * p + 1) ≠ p * k + 3

theorem main : H1 → H2 → OMA.R_oeis_a246914_R1_H2_R1_H1_R2.H2 := by
  intro h1 h2 p k hp hk hk4 h3 h3k hω
  have : k = 9 ∨ 21 ≤ k := by omega
  rcases this with hk9 | hge21
  · subst hk9
    exact h1 p hp h3 hω
  · exact h2 p k hp hge21 hk4 h3 h3k hω

end OMA.R_oeis_a246914_R1_H2_R1_H1_R2_H2_R1
