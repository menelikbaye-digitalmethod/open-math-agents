import OMAReductions.R_oeis_a089763_R1

-- Reduction oeis-a089763.R1.H2.R1 of step oeis-a089763.R1.H2
-- Credit: @Alewawa

namespace OMA.R_oeis_a089763_R1_H2_R1

open scoped BigOperators ArithmeticFunction.vonMangoldt

private noncomputable def patternedNumbers (n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (10 ^ n)).filter fun p =>
    (Nat.digits 10 p).length = n ∧
    (Nat.digits 10 p).getD (n - 1) 0 = 1 ∧
    ∀ k, 2 ≤ k → k ≤ n → (((Nat.digits 10 p).getD (n - k) 0).Prime ↔ k.Prime)

private noncomputable def primePowerBound (n : ℕ) : ℝ :=
  8 * (n : ℝ) ^ 2 * Real.sqrt ((10 : ℝ) ^ n)

/-- A lower bound for the von Mangoldt mass of the decimal digit pattern. -/
def H1 : Prop :=
  ∀ n : ℕ, 100 < n →
    primePowerBound n ≤ ∑ p ∈ patternedNumbers n, Λ p

/-- An upper bound for the mass of proper prime powers below the decimal cutoff. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n →
    (∑ p ∈ (Finset.range (10 ^ n)).filter (fun p => ¬p.Prime), Λ p) <
      primePowerBound n

theorem main : H1 → H2 → OMA.R_oeis_a089763_R1.H2 := by
  classical
  intro hlower hupper n hn
  by_contra hnone
  have hsubset :
      patternedNumbers n ⊆ (Finset.range (10 ^ n)).filter (fun p => ¬p.Prime) := by
    intro p hp
    have hdigits := Finset.mem_filter.mp (by simpa only [patternedNumbers] using hp)
    refine Finset.mem_filter.mpr ⟨hdigits.1, ?_⟩
    intro hprime
    exact hnone ⟨p, hprime, hdigits.2⟩
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsubset
    (fun p _ _ => ArithmeticFunction.vonMangoldt_nonneg (n := p))
  exact (not_lt_of_ge ((hlower n hn).trans hle)) (hupper n (by omega))

end OMA.R_oeis_a089763_R1_H2_R1
