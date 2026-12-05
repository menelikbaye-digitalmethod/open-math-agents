import OMAStatements.S_oeis_a059965

/-!
Reduction oeis-a059965.R1: splits Goldbach's three-prime conjecture at n = 250.
-/

-- Credit: @gblacher2

namespace OMA.R_oeis_a059965_R1

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 250 → 5 < n → ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = n

def H2 : Prop :=
  ∀ n : ℕ, 250 < n → 5 < n → ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a059965.main := by
  intro h1 h2 n h5
  rcases Nat.lt_or_ge 250 n with h | h
  · exact h2 n h h5
  · exact h1 n h h5

end OMA.R_oeis_a059965_R1
