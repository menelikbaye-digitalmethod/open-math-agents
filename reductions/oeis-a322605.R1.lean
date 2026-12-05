import OMAStatements.S_oeis_a322605

-- Reduction oeis-a322605.R1 of A322605: Numbers k such that all k - u are Ulam numbers (A002858) where u is an Ulam number in the range k/2 <= u < k.
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-! Separate the finite computation (which k ≤ 44 have the property) from the open tail (no
k > 44 has it). H1 only needs the first Ulam numbers; H2 is the open part of the conjecture. -/

namespace OMA.R_oeis_a322605_R1

open OMA.S_oeis_a322605

/-- Up to 44, the property holds exactly for the 18 listed numbers. -/
def H1 : Prop :=
  ∀ k : ℕ, k ≤ 44 →
    (P k ↔ k ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 17, 19, 24, 29, 34, 39, 44} : Finset ℕ))

/-- No number above 44 has the property. -/
def H2 : Prop := ∀ k : ℕ, 44 < k → ¬ P k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a322605.main := by
  intro h1 h2
  ext k
  simp only [Set.mem_setOf_eq]
  by_cases hk : k ≤ 44
  · rw [h1 k hk]
    simp
  · constructor
    · intro hP
      exact absurd hP (h2 k (by omega))
    · intro hS
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hS
      omega

end OMA.R_oeis_a322605_R1
