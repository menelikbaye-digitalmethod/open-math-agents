import OMAReductions.R_arxiv_2611_17855_R1

-- Reduction arxiv-2611.17855.R1.H2.R1 of step arxiv-2611.17855.R1.H2
-- Credit: @givanse
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.
--
-- Split Conjecture 2.15 (4 |A| ≤ n² + 8 for index-one arrays of permutations of Fin n) by n:
-- * H1: n = 3. Two permutations of Fin 3 agreeing in exactly one position differ by a
--   transposition, so the sign is injective on A and |A| ≤ 2.
-- * H2: n ≥ 4, the open part.

namespace OMA.R_arxiv_2611_17855_R1_H2_R1

open OMA.S_arxiv_2611_17855

/-- The bound for permutations of `Fin 3`. -/
def H1 : Prop := ∀ A : Finset (Equiv.Perm (Fin 3)),
    IsIndexOneArray A → 4 * A.card ≤ 3 ^ 2 + 8

/-- The bound for `n ≥ 4`. -/
def H2 : Prop := ∀ n : ℕ, 4 ≤ n → ∀ A : Finset (Equiv.Perm (Fin n)),
    IsIndexOneArray A → 4 * A.card ≤ n ^ 2 + 8

theorem main : H1 → H2 → OMA.R_arxiv_2611_17855_R1.H2 := by
  intro h1 h2 n hn A hA
  obtain rfl | h4 : n = 3 ∨ 4 ≤ n := by omega
  · exact h1 A hA
  · exact h2 n h4 A hA

end OMA.R_arxiv_2611_17855_R1_H2_R1
