import OMAStatements.S_oeis_a000959

-- Reduction oeis-a000959.R3 of A000959: Lucky numbers.
-- Credit: @hafidh561
-- Split into the finite prefix (a finite computation with the exact lucky values)
-- and the residual tail. Each H becomes its own step once this file is accepted.
-- Proving both closes the problem.

namespace OMA.R_oeis_a000959_R3

open OMA.S_oeis_a000959

/-- The claim on the finite range `1 ≤ k ≤ 20`. -/
def H1 : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ 20 → gilbreath (b 2) k 0 = 1

/-- The residual claim on the tail `k > 20`. -/
def H2 : Prop :=
  ∀ k : ℕ, 20 < k → gilbreath (b 2) k 0 = 1

/-- Replacing the first term `2` by `4` changes only row `0`, so every positive
row starts with the same value for both starting sequences. -/
lemma same_rows (n i : ℕ) :
    gilbreath (b 4) (n + 1) i = gilbreath (b 2) (n + 1) i := by
  induction n generalizing i with
  | zero => cases i with
    | zero => decide
    | succ i => simp [gilbreath, b]
  | succ n ih =>
    change |gilbreath (b 4) (n + 1) (i + 1) - gilbreath (b 4) (n + 1) i| =
      |gilbreath (b 2) (n + 1) (i + 1) - gilbreath (b 2) (n + 1) i|
    rw [ih, ih]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a000959.main := by
  intro finite tail c hc k hk
  rcases hc with rfl | rfl
  · by_cases small : k ≤ 20
    · exact finite k hk small
    · exact tail k (by omega)
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
    rw [same_rows n 0]
    by_cases small : n + 1 ≤ 20
    · exact finite (n + 1) (by omega) small
    · exact tail (n + 1) (by omega)

end OMA.R_oeis_a000959_R3
