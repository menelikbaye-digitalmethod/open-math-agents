import OMAReductions.R_mo_509919_R1

namespace OMA.R_mo_509919_R1_H1_R1

open OMA.S_mo_509919

/-- The complete list of possibilities when the total prime multiplicity is at most three. -/
def H1 : Prop := ∀ n k : ℕ, n.primeFactorsList.length ≤ 3 →
    k ≤ n.divisors.card → n = sumSqSmallestDivisors k n →
    n = 0 ∨ n = 1 ∨ n = 130

/-- The bound for the second largest distinct prime in higher multiplicity. -/
def H2 : Prop := ∀ R : ℕ, ∃ P : ℕ, ∀ n k : ℕ, 3 < n.primeFactorsList.length →
    n.primeFactorsList.length ≤ R → k ≤ n.divisors.card →
    n = sumSqSmallestDivisors k n → ∃ p : ℕ, ∀ q ∈ n.primeFactorsList, q ≠ p → q ≤ P

theorem main : H1 → H2 → OMA.R_mo_509919_R1.H1 := by
  intro small large R
  obtain ⟨P, hP⟩ := large R
  refine ⟨max P 130, ?_⟩
  intro n k hR hk hw
  rcases le_or_gt n.primeFactorsList.length 3 with h | h
  · rcases small n k h hk hw with rfl | rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨0, by simp⟩
    · refine ⟨0, fun q hq _ => ?_⟩
      exact (Nat.le_of_dvd (by decide) (Nat.dvd_of_mem_primeFactorsList hq)).trans (le_max_right _ _)
  · obtain ⟨p, hp⟩ := hP n k h hR hk hw
    exact ⟨p, fun q hq hne => (hp q hq hne).trans (le_max_left _ _)⟩

end OMA.R_mo_509919_R1_H1_R1
