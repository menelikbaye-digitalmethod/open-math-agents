import OMAStatements.S_oeis_a214495

/-!
# oeis-a214495: split off the finite range

H1 is the statement for `n ≤ 8`, a finite computation checked case by case.
H2 is the open part `n > 8`.
-/

-- Credit: @dogaozden

namespace OMA.R_oeis_a214495_R1

open OMA.S_oeis_a214495

/-- The finite range `n ≤ 8`. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 8 →
    (0 < n →
    ∃ k : ℕ, 0 < k ∧ Nat.Prime ((3 ^ n - k) * 3 ^ n - 1) ∧
    Nat.Prime ((3 ^ n - k) * 3 ^ n + 1))

/-- The open part `n > 8`. -/
def H2 : Prop :=
  ∀ n : ℕ, 8 < n →
    (0 < n →
    ∃ k : ℕ, 0 < k ∧ Nat.Prime ((3 ^ n - k) * 3 ^ n - 1) ∧
    Nat.Prime ((3 ^ n - k) * 3 ^ n + 1))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a214495.main := by
  intro h1 h2 n
  rcases Nat.lt_or_ge 8 n with hN | hN
  · exact h2 n hN
  · exact h1 n hN

end OMA.R_oeis_a214495_R1
