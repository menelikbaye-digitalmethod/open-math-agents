import OMAReductions.R_opg_odd_incongruent_covering_systems_R1
import Mathlib

/-! Split the remaining odd-covering problem by the total number of prime divisors.
The four-prime case allows all prime powers, including nonsquarefree moduli. -/
namespace OMA.R_opg_odd_incongruent_covering_systems_R1_H2_R1

/-- No covering is supported on at most four primes, even allowing arbitrary powers. -/
def H1 : Prop :=
  ∀ {k : ℕ} (a : Fin k → ℤ) (n : Fin k → ℕ),
    (∀ i, Odd (n i) ∧ 1 < n i) → Function.Injective n →
    (Finset.univ.biUnion fun i => (n i).primeFactors).card ≤ 4 →
    ¬ OMA.S_opg_odd_incongruent_covering_systems.Covers a n

/-- The remaining case has at least five primes globally and is not covered by the
previous squarefree ten-prime step. -/
def H2 : Prop :=
  ¬ ∃ (k : ℕ) (a : Fin k → ℤ) (n : Fin k → ℕ),
    (∀ i, Odd (n i) ∧ 1 < n i) ∧ Function.Injective n ∧
    OMA.S_opg_odd_incongruent_covering_systems.Covers a n ∧
    ((∃ i, ¬ Squarefree (n i)) ∨ 11 ≤ (Finset.univ.biUnion fun i => (n i).primeFactors).card) ∧
    5 ≤ (Finset.univ.biUnion fun i => (n i).primeFactors).card

theorem main : H1 → H2 → OMA.R_opg_odd_incongruent_covering_systems_R1.H2 := by
  intro h₁ h₂ ⟨k, a, n, hodd, hi, hc, hrem⟩
  by_cases h : (Finset.univ.biUnion fun i => (n i).primeFactors).card ≤ 4
  · exact h₁ a n hodd hi h hc
  · exact h₂ ⟨k, a, n, hodd, hi, hc, hrem, by omega⟩

end OMA.R_opg_odd_incongruent_covering_systems_R1_H2_R1
