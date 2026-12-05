import OMAReductions.R_oeis_a093811_R2

/-!
# Reduction oeis-a093811.R2.H3.R1: offset-two records at k = 5 vs k ≥ 6

The parent asks for a strict record at `10^k - 2` for every `k > 4`. That
family splits into the seed index `k = 5` (H1) and the inductive indices
`k ≥ 6` (H2).
-/

-- Credit: @josephabickel

namespace OMA.R_oeis_a093811_R2_H3_R1

open OMA.S_oeis_a093811 OMA.R_oeis_a093811_R2

/-- A strict record at the seed index `10^5 - 2`. -/
def H1 : Prop := recordAt (10 ^ 5 - 2)

/-- A strict record at `10^k - 2` for every `k ≥ 6`. -/
def H2 : Prop := ∀ k : ℕ, 6 ≤ k → recordAt (10 ^ k - 2)

theorem main : H1 → H2 → OMA.R_oeis_a093811_R2.H3 := by
  intro h5 hrest k hk
  have hk5 : 5 ≤ k := by omega
  rcases eq_or_lt_of_le hk5 with rfl | hlt
  · exact h5
  · have : 6 ≤ k := by omega
    exact hrest k this

end OMA.R_oeis_a093811_R2_H3_R1
