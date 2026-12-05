import OMAReductions.R_JugglerConjecture_juggler_conjecture_R2

-- Reduction JugglerConjecture.juggler_conjecture.R2.H2.R1 of step JugglerConjecture.juggler_conjecture.R2.H2
-- Credit: @givanse
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.
--
-- Split on the period k of a putative Juggler cycle through an odd n > 1:
-- * H1: k ≤ 2, i.e. no odd fixed point and no 2-cycle (an odd step maps n ≥ 3 into (n, n²), and from
--   there an even step lands below n while an odd step goes further up).
-- * H2: k ≥ 3, the open part.

namespace OMA.R_JugglerConjecture_juggler_conjecture_R2_H2_R1

open JugglerConjecture

/-- No odd integer greater than one returns to itself after one or two Juggler steps. -/
def H1 : Prop :=
  ∀ n k : ℕ, 1 < n → Odd n → 0 < k → k ≤ 2 → jugglerStep^[k] n ≠ n

/-- No odd integer greater than one returns to itself after three or more Juggler steps. -/
def H2 : Prop :=
  ∀ n k : ℕ, 1 < n → Odd n → 3 ≤ k → jugglerStep^[k] n ≠ n

theorem main : H1 → H2 → OMA.R_JugglerConjecture_juggler_conjecture_R2.H2 := by
  intro h1 h2 n k hn ho hk
  by_cases hk2 : k ≤ 2
  · exact h1 n k hn ho hk hk2
  · exact h2 n k hn ho (by omega)

end OMA.R_JugglerConjecture_juggler_conjecture_R2_H2_R1
