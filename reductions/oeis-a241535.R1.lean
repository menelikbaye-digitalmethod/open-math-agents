import OMAStatements.S_oeis_a241535

/-!
Reduction oeis-a241535.R1: even semiprimes above 22 are sums of two semiprimes, split at 600.
-/

-- Credit: @gblacher2

namespace OMA.R_oeis_a241535_R1

open OMA.S_oeis_a241535

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 600 → IsSemiprime n → Even n → 22 < n → ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ n = a + b

def H2 : Prop :=
  ∀ n : ℕ, 600 < n → IsSemiprime n → Even n → 22 < n → ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ n = a + b

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a241535.main := by
  intro h1 h2 n hs he h22
  rcases Nat.lt_or_ge 600 n with h | h
  · exact h2 n h hs he h22
  · exact h1 n h hs he h22

end OMA.R_oeis_a241535_R1
