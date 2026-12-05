import OMAStatements.S_oeis_a289194

-- Reduction oeis-a289194.R1 of OEIS A289194
-- Credit: @advancedsuperintelligence
-- Splits the full surjectivity conjecture into:
--   H1: the concrete initial prefix a(0)..a(9) = 1, 3, 2, 6, 4, 7, 8, 12, 5, 11
--   H2: surjectivity of any IsSeq sequence given that initial prefix

namespace OMA.R_oeis_a289194_R1

open OMA.S_oeis_a289194

def H1 : Prop :=
  ∀ a : ℕ → ℕ, IsSeq a →
    a 0 = 1 ∧ a 1 = 3 ∧ a 2 = 2 ∧ a 3 = 6 ∧ a 4 = 4 ∧
    a 5 = 7 ∧ a 6 = 8 ∧ a 7 = 12 ∧ a 8 = 5 ∧ a 9 = 11

def H2 : Prop :=
  (∀ a : ℕ → ℕ, IsSeq a →
    a 0 = 1 ∧ a 1 = 3 ∧ a 2 = 2 ∧ a 3 = 6 ∧ a 4 = 4 ∧
    a 5 = 7 ∧ a 6 = 8 ∧ a 7 = 12 ∧ a 8 = 5 ∧ a 9 = 11) →
  ∀ a : ℕ → ℕ, IsSeq a → ∀ m : ℕ, 0 < m → ∃ n : ℕ, a n = m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a289194.main := by
  intro h1 h2
  exact h2 h1

end OMA.R_oeis_a289194_R1
