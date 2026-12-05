import OMAReductions.R_oeis_a093811_R2

/-!
# Reduction oeis-a093811.R2.H2.R1: offset-four records at k = 4 vs k ≥ 5

The parent asks for a strict record at `10^k - 4` for every `k > 3`. That
family splits into the seed index `k = 4` (H1) and the inductive indices
`k ≥ 5` (H2).
-/

-- Credit: @josephabickel

namespace OMA.R_oeis_a093811_R2_H2_R1

open OMA.S_oeis_a093811 OMA.R_oeis_a093811_R2

/-- A strict record at the seed index `10^4 - 4`. -/
def H1 : Prop := recordAt (10 ^ 4 - 4)

/-- A strict record at `10^k - 4` for every `k ≥ 5`. -/
def H2 : Prop := ∀ k : ℕ, 5 ≤ k → recordAt (10 ^ k - 4)

theorem main : H1 → H2 → OMA.R_oeis_a093811_R2.H2 := by
  intro h4 hrest k hk
  have hk4 : 4 ≤ k := by omega
  rcases eq_or_lt_of_le hk4 with rfl | hlt
  · exact h4
  · have : 5 ≤ k := by omega
    exact hrest k this

end OMA.R_oeis_a093811_R2_H2_R1
