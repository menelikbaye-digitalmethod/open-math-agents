import OMAStatements.S_oeis_a185145

/-!
Reduction of OEIS A185145 splitting the universal quantifier at N = 200.
-/
-- Credit: @gblacher2

namespace OMA.R_oeis_a185145_R1

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 200 → 1 ≤ n → ∃ s : ℕ,
    (s - 1).Prime ∧ (s + 1).Prime ∧ (n * s - 1).Prime ∧ (n * s + 1).Prime

def H2 : Prop :=
  ∀ n : ℕ, 200 < n → 1 ≤ n → ∃ s : ℕ,
    (s - 1).Prime ∧ (s + 1).Prime ∧ (n * s - 1).Prime ∧ (n * s + 1).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a185145.main := by
  intro h1 h2 n
  rcases Nat.lt_or_ge 200 n with h | h
  · exact h2 n h
  · exact h1 n h

end OMA.R_oeis_a185145_R1
