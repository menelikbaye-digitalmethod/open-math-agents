import OMAStatements.S_oeis_a282349

/-!
# Reduction oeis-a282349.R1 of A282349: Pollock octahedral numbers conjecture.
Splits the conjecture at n = 250 into a finite range H1 and the open tail H2.
-/
-- Credit: @gblacher2

namespace OMA.R_oeis_a282349_R1

open OMA.S_oeis_a282349

def H1 : Prop := ∀ n : ℕ, n ≤ 250 → ∃ k : Fin 7 → ℕ, n = ∑ i, octahedral (k i)

def H2 : Prop := ∀ n : ℕ, 250 < n → ∃ k : Fin 7 → ℕ, n = ∑ i, octahedral (k i)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a282349.main := by
  intro h1 h2 n
  rcases Nat.lt_or_ge 250 n with h | h
  · exact h2 n h
  · exact h1 n h

end OMA.R_oeis_a282349_R1
