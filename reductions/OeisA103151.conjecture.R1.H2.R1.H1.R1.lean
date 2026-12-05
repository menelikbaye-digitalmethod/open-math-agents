import OMAReductions.R_OeisA103151_conjecture_R1_H2_R1
import Mathlib.Tactic

-- Reduction OeisA103151.conjecture.R1.H2.R1.H1.R1 of step OeisA103151.conjecture.R1.H2.R1.H1
-- Credit: @ArtSabintsev
--
-- H1 of the parent is Lemoine's decomposition for even n ≡ 2 (mod 3) whose predecessor is
-- composite: an unbounded search. Split off the range n ≤ 120, which is a finite witness
-- check, and leave n > 120 as the tail.

open OeisA103151

namespace OMA.R_OeisA103151_conjecture_R1_H2_R1_H1_R1

/-- Even `n ≡ 2 (mod 3)` up to 120, with composite predecessor, still has a Lemoine witness. -/
def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → n ≤ 120 → n % 3 = 2 → ¬ (n - 1).Prime → n % 2 = 0 → a n ≥ 1

/-- The same claim for `n > 120`. -/
def H2 : Prop :=
  ∀ n : ℕ, 120 < n → n % 3 = 2 → ¬ (n - 1).Prime → n % 2 = 0 → a n ≥ 1

theorem main : H1 → H2 → OMA.R_OeisA103151_conjecture_R1_H2_R1.H1 := by
  intro h1 h2 n hn hmod hp he
  by_cases h : n ≤ 120
  · exact h1 n hn h hmod hp he
  · exact h2 n (by omega) hmod hp he

end OMA.R_OeisA103151_conjecture_R1_H2_R1_H1_R1
