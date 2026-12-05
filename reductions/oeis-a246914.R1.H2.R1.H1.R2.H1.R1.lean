import OMAReductions.R_oeis_a246914_R1_H2_R1_H1_R2

/-!
# Reduction oeis-a246914.R1.H2.R1.H1.R2.H1.R1: multiplier split

The parent excludes `sigma(2p+1) = p k + 3` when `3` divides `2p+1`, `k ≥ 5` and
`k ≡ 1 (mod 4)`. The congruence on the multiplier leaves two families: the
special multiplier `k = 5` (H1) and the multipliers `k ≥ 9` (H2).
-/

-- Credit: @josephabickel

namespace OMA.R_oeis_a246914_R1_H2_R1_H1_R2_H1_R1

open ArithmeticFunction

/-- The special multiplier `k = 5`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 3 ∣ 2 * p + 1 →
    5 ≤ (2 * p + 1).primeFactors.card → sigma 1 (2 * p + 1) ≠ p * 5 + 3

/-- Multipliers `k ≥ 9` with `k ≡ 1 (mod 4)`. -/
def H2 : Prop :=
  ∀ p k : ℕ, p.Prime → 9 ≤ k → k % 4 = 1 → 3 ∣ 2 * p + 1 →
    5 ≤ (2 * p + 1).primeFactors.card → sigma 1 (2 * p + 1) ≠ p * k + 3

theorem main : H1 → H2 → OMA.R_oeis_a246914_R1_H2_R1_H1_R2.H1 := by
  intro h1 h2 p k hp hk hk4 h3 hω
  have : k = 5 ∨ 9 ≤ k := by omega
  rcases this with hk5 | hge9
  · subst hk5
    exact h1 p hp h3 hω
  · exact h2 p k hp hge9 hk4 h3 hω

end OMA.R_oeis_a246914_R1_H2_R1_H1_R2_H1_R1
