import OMAStatements.S_oeis_a212488

/-!
# oeis-a212488: split off the finite range

H1 is the statement for `n ≤ 6`, a finite computation checked case by case.
H2 is the open part `n > 6`.
-/

-- Credit: @dogaozden

namespace OMA.R_oeis_a212488_R1

open OMA.S_oeis_a212488

/-- The finite range `n ≤ 6`. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 6 →
    (1 < n →
    ∃ k : ℕ, 0 < k ∧ Nat.Prime ((5 ^ n - k) * 5 ^ n - 1) ∧
    Nat.Prime ((5 ^ n - k) * 5 ^ n + 1))

/-- The open part `n > 6`. -/
def H2 : Prop :=
  ∀ n : ℕ, 6 < n →
    (1 < n →
    ∃ k : ℕ, 0 < k ∧ Nat.Prime ((5 ^ n - k) * 5 ^ n - 1) ∧
    Nat.Prime ((5 ^ n - k) * 5 ^ n + 1))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a212488.main := by
  intro h1 h2 n
  rcases Nat.lt_or_ge 6 n with hN | hN
  · exact h2 n hN
  · exact h1 n hN

end OMA.R_oeis_a212488_R1
