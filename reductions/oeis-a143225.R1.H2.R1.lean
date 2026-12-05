import OMAReductions.R_oeis_a143225_R1

-- Reduction oeis-a143225.R1.H2.R1 of step oeis-a143225.R1.H2
-- Credit: @Alewawa

namespace OMA.R_oeis_a143225_R1_H2_R1

open scoped ArithmeticFunction.vonMangoldt

/-- A lower bound for the second moment of von Mangoldt between consecutive squares. -/
def H1 : Prop :=
  ∀ n : ℕ, 500 < n →
    (Real.log ((n ^ 2 : ℕ) : ℝ)) ^ 2 <
      ∑ m ∈ Finset.Ioo (n ^ 2) ((n + 1) ^ 2), (Λ m) ^ 2

/-- An upper bound for the squared logarithms of the bases of proper prime powers. -/
def H2 : Prop :=
  ∀ n : ℕ, 500 < n →
    (∑ m ∈ (Finset.Ioo (n ^ 2) ((n + 1) ^ 2)).filter
        (fun m => IsPrimePow m ∧ ¬m.Prime), (Real.log (m.minFac : ℝ)) ^ 2) ≤
      (Real.log ((n ^ 2 : ℕ) : ℝ)) ^ 2

theorem main : H1 → H2 → OMA.R_oeis_a143225_R1.H2 := by
  intro hMoment hPowers n hn
  by_contra h
  let interval := Finset.Ioo (n ^ 2) ((n + 1) ^ 2)
  let powers := interval.filter (fun m => IsPrimePow m ∧ ¬m.Prime)
  have hNoPrime (m : ℕ) (hm : m ∈ interval) : ¬m.Prime := by
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ioo.mp hm
    exact fun hp => h ⟨m, hp, hlo, hhi⟩
  have hSum :
      (∑ m ∈ powers, (Real.log (m.minFac : ℝ)) ^ 2) =
        ∑ m ∈ interval, (Λ m) ^ 2 := by
    change (∑ m ∈ interval.filter (fun m => IsPrimePow m ∧ ¬m.Prime),
      (Real.log (m.minFac : ℝ)) ^ 2) = _
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl ?_
    intro m hm
    by_cases hPower : IsPrimePow m
    · simp [hPower, hNoPrime m hm, ArithmeticFunction.vonMangoldt_apply]
    · simp [hPower, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hPower]
  have hBound := hPowers n hn
  change (∑ m ∈ powers, (Real.log (m.minFac : ℝ)) ^ 2) ≤ _ at hBound
  rw [hSum] at hBound
  exact (not_lt_of_ge hBound) (hMoment n hn)

end OMA.R_oeis_a143225_R1_H2_R1
