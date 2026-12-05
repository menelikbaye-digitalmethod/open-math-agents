import OMAStatements.S_oeis_a326406

-- Problem: oeis-a326406
-- Credit: @Abomination81
-- Witold Tatkiewicz posed the universal upper bound and the infinitude question separately.

namespace OMA.R_oeis_a326406_R1

/-- The upper-bound conjecture for the sequence. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → OMA.S_oeis_a326406.a n < 5

/-- There are arbitrarily large clues of at least four. -/
def H2 : Prop := ∀ N : ℕ, ∃ n > N, 4 ≤ OMA.S_oeis_a326406.a n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a326406.main := by
  intro upper often
  refine ⟨upper, ?_⟩
  apply Set.infinite_of_not_bddAbove
  rintro ⟨N, hN⟩
  obtain ⟨n, hn, lower⟩ := often N
  have positive : 1 ≤ n := by omega
  have bound := upper n positive
  have member : n ∈ {m : ℕ | 1 ≤ m ∧ OMA.S_oeis_a326406.a m = 4} := ⟨positive, by omega⟩
  exact (not_le_of_gt hn) (hN member)

end OMA.R_oeis_a326406_R1
