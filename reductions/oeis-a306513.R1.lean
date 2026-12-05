import OMAStatements.S_oeis_a306513

-- Reduction oeis-a306513.R1: finite range up to 300 plus open tail.
-- Credit: @gblacher2

namespace OMA.R_oeis_a306513_R1

/-- Finite range (n ≤ 300). -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 300 → ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * n

/-- Open tail (beyond 300). -/
def H2 : Prop :=
  ∀ n : ℕ, 300 < n → 1 ≤ n → ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a306513.main := by
  intro h1 h2 n hp0
  rcases Nat.lt_or_ge 300 n with h | h
  · exact h2 n h hp0
  · exact h1 n hp0 h

end OMA.R_oeis_a306513_R1
