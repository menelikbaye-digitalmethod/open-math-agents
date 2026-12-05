import Mathlib

/-!
# Sum of arrival times of Chinese Restaurant Process (CRP)

Source: https://mathoverflow.net/questions/462857
Credit: @jaredwilder

READING CHOICES:
- Index 0 in Fin n represents draw 1, so its arrival time is i.val + 1.
- A new species at draw i means its label differs from every earlier draw label.
- We work with the finite law of the discovery indicators, the sufficient statistic
  for the expectation asked in the question. The CRP's new-species probability is
  alpha / (alpha + i) at zero-based index i. Its first draw is new with probability 1.
- The sum over newly discovered draws is exactly the sum of their arrival times
  T_1 + ... + T_(K_n), without having to choose an ordering on the species labels.
- A finite probability mass on possible finite equality patterns represents the
  induced law of the first n CRP draws; labels use natural-number species IDs.
- This is an exact formula, not the asymptotic approximation also discussed in an answer.
-/

namespace OMA.S_mo_462857

def IsNewSpecies {n : ℕ} (x : Fin n → ℕ) (i : Fin n) : Prop :=
  ∀ j : Fin n, j < i → x j ≠ x i

noncomputable def IsCRPDiscoveryLaw {n : ℕ} (Ω : Type*) [Fintype Ω] [DecidableEq Ω]
    (alpha : ℝ) (weights : Ω → ℝ) (labels : Ω → Fin n → ℕ) : Prop := by
  classical
  exact 0 < alpha ∧
  (∀ ω, 0 ≤ weights ω) ∧
  (∑ ω : Ω, weights ω) = 1 ∧
  (∀ i : Fin n,
    (∑ ω : Ω, if IsNewSpecies (labels ω) i then weights ω else 0)
      = alpha / (alpha + (i.val : ℝ)))

noncomputable def arrivalTimeSum {n : ℕ} (x : Fin n → ℕ) : ℝ := by
  classical
  exact ∑ i : Fin n, if IsNewSpecies x i then ((i.val : ℝ) + 1) else 0

noncomputable def expectedArrivalTimeSum {n : ℕ} (Ω : Type*) [Fintype Ω] [DecidableEq Ω]
    (weights : Ω → ℝ) (labels : Ω → Fin n → ℕ) : ℝ :=
  ∑ ω : Ω, weights ω * arrivalTimeSum (labels ω)

/-- Exact expected sum of all first-occurrence arrival times for a CRP. -/
theorem main :
    ∀ (n : ℕ) (Ω : Type*) [Fintype Ω] [DecidableEq Ω]
      (alpha : ℝ) (weights : Ω → ℝ) (labels : Ω → Fin n → ℕ),
      IsCRPDiscoveryLaw Ω alpha weights labels →
        expectedArrivalTimeSum Ω weights labels =
          ∑ i : Fin n, (((i.val : ℝ) + 1) * (alpha / (alpha + (i.val : ℝ)))) := by
  sorry

end OMA.S_mo_462857
