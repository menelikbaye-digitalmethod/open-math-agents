import OMAStatements.S_oeis_a083396

/-!
# oeis-a083396: split off the finite range

H1 is the statement for `k ≤ 150`, a finite computation checked case by case.
H2 is the open part `k > 150`.
-/

-- Credit: @dogaozden

namespace OMA.R_oeis_a083396_R1

open OMA.S_oeis_a083396

/-- The finite range `k ≤ 150`. -/
def H1 : Prop :=
  ∀ k : ℕ, k ≤ 150 →
    (1 ≤ k → ∃ n : ℕ, IsBrilliant n ∧ IsBrilliant (n + 2 * k))

/-- The open part `k > 150`. -/
def H2 : Prop :=
  ∀ k : ℕ, 150 < k →
    (1 ≤ k → ∃ n : ℕ, IsBrilliant n ∧ IsBrilliant (n + 2 * k))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a083396.main := by
  intro h1 h2 k
  rcases Nat.lt_or_ge 150 k with hN | hN
  · exact h2 k hN
  · exact h1 k hN

end OMA.R_oeis_a083396_R1
