import OMAReductions.R_Erdos727_erdos_727_R1

-- Reduction Erdos727.erdos_727.R1.H4.R3 of step Erdos727.erdos_727.R1.H4
-- Credit: @Wrosoly
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Erdős 727, high-width tail: split the first widths

This is an independent complement to the two pending arithmetic reductions. Width four is
isolated because the desk notes contain an explicit quadratic candidate family there; widths
five and six are the next concrete cases, leaving only the higher tail uniform.
-/

namespace OMA.R_Erdos727_erdos_727_R1_H4_R3

/-- Width `k = 4`. -/
def H1 : Prop :=
  Set.Infinite {n : ℕ | (Nat.factorial (n + 4)) ^ 2 ∣ Nat.factorial (2 * n)}

/-- Width `k = 5`. -/
def H2 : Prop :=
  Set.Infinite {n : ℕ | (Nat.factorial (n + 5)) ^ 2 ∣ Nat.factorial (2 * n)}

/-- Width `k = 6`. -/
def H3 : Prop :=
  Set.Infinite {n : ℕ | (Nat.factorial (n + 6)) ^ 2 ∣ Nat.factorial (2 * n)}

/-- Widths `k ≥ 7`. -/
def H4 : Prop :=
  ∀ k ≥ 7, Set.Infinite {n : ℕ | (Nat.factorial (n + k)) ^ 2 ∣ Nat.factorial (2 * n)}

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos727_erdos_727_R1.H4 := by
  intro h4 h5 h6 htail k hk
  rcases (show k = 4 ∨ k = 5 ∨ k = 6 ∨ 7 ≤ k by omega) with rfl | rfl | rfl | hk7
  · exact h4
  · exact h5
  · exact h6
  · exact htail k hk7

end OMA.R_Erdos727_erdos_727_R1_H4_R3
