import OMAStatements.S_oeis_a292084

-- Reduction oeis-a292084.R2 of A292084.
-- Credit: @eilamc14
-- The lower bound on every admissible prime is separated from existence below the quadratic bound.

namespace OMA.R_oeis_a292084_R2

open OMA.S_oeis_a292084

def H1 : Prop := ∀ n : ℕ, 1 < n → ∀ p : ℕ, Good n p → 7 ≤ p

def H2 : Prop := ∀ n : ℕ, 1 < n → ∃ p : ℕ, Good n p ∧ p ≤ 4 * n ^ 2 - 5 * n + 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a292084.main := by
  intro h1 h2 n hn
  exact ⟨h2 n hn, h1 n hn⟩

end OMA.R_oeis_a292084_R2
