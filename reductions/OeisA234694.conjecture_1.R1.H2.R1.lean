import OMAReductions.R_OeisA234694_conjecture_1_R1

-- Reduction OeisA234694.conjecture_1.R1.H2.R1 of step OeisA234694.conjecture_1.R1.H2
-- Credit: @journeyseeker29-dotcom
--
-- Step: a(n) > 0 for all n > 60. Split by the parity of n. Both halves were checked numerically for
-- 60 < n < 3000 (minimum count 2 in each parity class).

namespace OMA.R_OeisA234694_conjecture_1_R1_H2_R1

/-- Even case. -/
def H1 : Prop := ∀ n : ℕ, 60 < n → n % 2 = 0 → 0 < OeisA234694.a n

/-- Odd case. -/
def H2 : Prop := ∀ n : ℕ, 60 < n → n % 2 = 1 → 0 < OeisA234694.a n

theorem main : H1 → H2 → OMA.R_OeisA234694_conjecture_1_R1.H2 := by
  intro h1 h2 n hn
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · exact h1 n hn h
  · exact h2 n hn h

end OMA.R_OeisA234694_conjecture_1_R1_H2_R1
