import OMAStatements.S_oeis_a077510

/-!
# oeis-a077510: split off the finite range

H1 is the statement for `k ≤ 300`, a finite computation checked case by case.
H2 is the open part `k > 300`.
-/

-- Credit: @dogaozden

namespace OMA.R_oeis_a077510_R1

open OMA.S_oeis_a077510

/-- The finite range `k ≤ 300`. -/
def H1 : Prop :=
  ∀ k : ℕ, k ≤ 300 →
    (5 < k → ∃ q : ℕ, q.Prime ∧ k < q ∧ q ≤ k + Nat.primeCounting k)

/-- The open part `k > 300`. -/
def H2 : Prop :=
  ∀ k : ℕ, 300 < k →
    (5 < k → ∃ q : ℕ, q.Prime ∧ k < q ∧ q ≤ k + Nat.primeCounting k)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a077510.main := by
  intro h1 h2 k
  rcases Nat.lt_or_ge 300 k with hN | hN
  · exact h2 k hN
  · exact h1 k hN

end OMA.R_oeis_a077510_R1
