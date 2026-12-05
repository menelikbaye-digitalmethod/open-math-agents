import OMAStatements.S_oeis_a154404

/-!
Reduction `oeis-a154404.R1`: split the Hou-Zeng conjecture into `n ≤ 200` and `200 < n`.
-- Credit: @gblacher2
-/

namespace OMA.R_oeis_a154404_R1

open OMA.S_oeis_a154404

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 200 → 4 < n → 0 < a n

def H2 : Prop :=
  ∀ n : ℕ, 200 < n → 4 < n → 0 < a n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a154404.main := by
  intro h1 h2 n hgt
  rcases Nat.lt_or_ge 200 n with h | h
  · exact h2 n h hgt
  · exact h1 n h hgt

end OMA.R_oeis_a154404_R1
