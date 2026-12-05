import OMAStatements.S_oeis_a398140

/-!
Reduction `oeis-a398140.R1`: split Clements's conjecture into `m ≤ 200` and `200 < m`.
-- Credit: @gblacher2
-/

namespace OMA.R_oeis_a398140_R1

open OMA.S_oeis_a398140

def H1 : Prop :=
  ∀ m : ℕ, m ≤ 200 → 0 < m → PC (m * (m + 1) * (m + 2) * (m + 3)) → m ≤ 63

def H2 : Prop :=
  ∀ m : ℕ, 200 < m → 0 < m → PC (m * (m + 1) * (m + 2) * (m + 3)) → m ≤ 63

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a398140.main := by
  intro h1 h2 m hpos hpc
  rcases Nat.lt_or_ge 200 m with h | h
  · exact h2 m h hpos hpc
  · exact h1 m h hpos hpc

end OMA.R_oeis_a398140_R1
