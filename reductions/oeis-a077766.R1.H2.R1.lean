import OMAReductions.R_oeis_a077766_R1

-- Reduction oeis-a077766.R1.H2.R1 of step oeis-a077766.R1.H2
-- Credit: @Alewawa

namespace OMA.R_oeis_a077766_R1_H2_R1

open scoped BigOperators

/-- Lower bound for the total von Mangoldt weight between consecutive squares. -/
def H1 : Prop :=
  ∀ n : ℕ, 500 < n →
    2 * (Real.log ((n : ℝ) + 1)) ^ 2 ≤
      ∑ m ∈ Finset.Ioo (n ^ 2) ((n + 1) ^ 2), ArithmeticFunction.vonMangoldt m

/-- Upper bound for the contribution from proper prime powers in that interval. -/
def H2 : Prop :=
  ∀ n : ℕ, 500 < n →
    (∑ m ∈ (Finset.Ioo (n ^ 2) ((n + 1) ^ 2)).filter (fun m => ¬ m.Prime),
      ArithmeticFunction.vonMangoldt m) <
        2 * (Real.log ((n : ℝ) + 1)) ^ 2

theorem main : H1 → H2 → OMA.R_oeis_a077766_R1.H2 := by
  intro hLower hUpper
  unfold OMA.R_oeis_a077766_R1.H2
  intro n hn
  by_contra h
  have hFilter :
      (Finset.Ioo (n ^ 2) ((n + 1) ^ 2)).filter (fun m => ¬ m.Prime) =
        Finset.Ioo (n ^ 2) ((n + 1) ^ 2) := by
    apply Finset.filter_eq_self.mpr
    intro m hm hp
    obtain ⟨hLeft, hRight⟩ := Finset.mem_Ioo.mp hm
    exact h ⟨m, hp, hLeft, hRight⟩
  have hStrict := hUpper n hn
  rw [hFilter] at hStrict
  exact (not_lt_of_ge (hLower n hn)) hStrict

end OMA.R_oeis_a077766_R1_H2_R1
