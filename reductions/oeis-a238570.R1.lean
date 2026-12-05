import OMAStatements.S_oeis_a238570

/-!
# oeis-a238570: split off the finite range

H1 is the statement for `n ≤ 60`, a finite computation checked case by case.
H2 is the open part `n > 60`.
-/

-- Credit: @dogaozden

namespace OMA.R_oeis_a238570_R1

open OMA.S_oeis_a238570

/-- The finite range `n ≤ 60`. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 60 →
    (1 < n → ∃ k : ℕ, 0 < k ∧ k < n ∧
    (Nat.primeCounting ((k + 1) ^ 2) - Nat.primeCounting (k ^ 2)).Prime ∧
    (Nat.primeCounting (n ^ 2) - Nat.primeCounting (k ^ 2)).Prime)

/-- The open part `n > 60`. -/
def H2 : Prop :=
  ∀ n : ℕ, 60 < n →
    (1 < n → ∃ k : ℕ, 0 < k ∧ k < n ∧
    (Nat.primeCounting ((k + 1) ^ 2) - Nat.primeCounting (k ^ 2)).Prime ∧
    (Nat.primeCounting (n ^ 2) - Nat.primeCounting (k ^ 2)).Prime)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a238570.main := by
  intro h1 h2 n
  rcases Nat.lt_or_ge 60 n with hN | hN
  · exact h2 n hN
  · exact h1 n hN

end OMA.R_oeis_a238570_R1
