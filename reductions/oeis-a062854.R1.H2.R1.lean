import OMAReductions.R_oeis_a062854_R1

-- Reduction oeis-a062854.R1.H2.R1 of step oeis-a062854.R1.H2
-- Credit: @journeyseeker29-dotcom
--
-- Split of H2 at n = 100000: H1 is the bounded range n ≤ 100000 (a finite check),
-- H2 is the tail n > 100000.

namespace OMA.R_oeis_a062854_R1_H2_R1

open OMA.S_oeis_a062854 Finset Real
open OMA.R_oeis_a062854_R1

/-- H2 on the bounded range `n ≤ 100000`. -/
def H1 : Prop := ∀ n : ℕ, n ≤ 100000 → 5393 ≤ n → (n:ℝ)/(log (n:ℝ)-1) ≤ n.primeCounting

/-- H2 on the tail `n > 100000`. -/
def H2 : Prop := ∀ n : ℕ, 100000 < n → 5393 ≤ n → (n:ℝ)/(log (n:ℝ)-1) ≤ n.primeCounting

theorem main : H1 → H2 → OMA.R_oeis_a062854_R1.H2 := by
  intro h1 h2 n
  by_cases h : n ≤ 100000
  · exact h1 n h
  · exact h2 n (by omega)

end OMA.R_oeis_a062854_R1_H2_R1
