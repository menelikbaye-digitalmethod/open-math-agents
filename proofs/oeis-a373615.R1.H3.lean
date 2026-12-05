import OMAReductions.R_oeis_a373615_R1

open OMA.S_oeis_a373615 Finset

/-- For each k < 154 the least m such that the divisors of 105712 - polygonal k that are at most m
sum to less than m. -/
def OMA.gapWitness : List ℕ := [32, 2, 2, 4, 13, 2, 2, 281, 8, 2, 2, 4, 4, 2, 2, 32, 196, 2, 2, 13, 4, 2, 2, 8, 8, 2, 2, 4, 13, 2, 2, 61, 64, 2, 2, 4, 4, 2, 2, 8, 29, 2, 2, 40, 4, 2, 2, 128, 16, 2, 2, 4, 40, 2, 2, 29, 8, 2, 2, 4, 4, 2, 2, 16, 125, 2, 2, 13, 4, 2, 2, 8, 8, 2, 2, 4, 13, 2, 2, 404, 16, 2, 2, 4, 4, 2, 2, 8, 281, 2, 2, 13, 4, 2, 2, 16, 128, 2, 2, 4, 13, 2, 2, 29, 8, 2, 2, 4, 4, 2, 2, 64, 61, 2, 2, 121, 4, 2, 2, 8, 8, 2, 2, 4, 40, 2, 2, 61, 32, 2, 2, 4, 4, 2, 2, 8, 29, 2, 2, 13, 4, 2, 2, 32, 16, 2, 2, 4, 13, 2, 2, 92, 8, 2]

theorem OMA.gapWitness_spec : ∀ k : ℕ, k < 154 →
    OMA.gapWitness.getD k 0 ≤ 105712 - polygonal k ∧
    (∑ d ∈ (range (OMA.gapWitness.getD k 0 + 1)).filter (· ∣ 105712 - polygonal k), d) <
      OMA.gapWitness.getD k 0 := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a373615_R1.H3 := by
  intro k hk
  exact ⟨OMA.gapWitness.getD k 0, OMA.gapWitness_spec k hk⟩
