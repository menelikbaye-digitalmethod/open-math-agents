import Mathlib

namespace OMA.S_mo_510833

open Filter

private def isPerfectPower (m : ℕ) : Prop :=
  ∃ x a : ℕ, 0 < x ∧ 2 ≤ a ∧ x ^ a = m

/-- The set counts pairs of values, even when a value has more than
one representation as a perfect power. -/
private def representations (k : ℕ) : Set (ℕ × ℕ) :=
  {p | isPerfectPower p.1 ∧ isPerfectPower p.2 ∧ p.2 + k = p.1}

private noncomputable def frequency (i N : ℕ) : ℝ := by
  classical
  exact (((Finset.Icc 1 N).filter (fun k => (representations k).ncard = i)).card : ℝ) / N

/-- MathOverflow 510833 (https://mathoverflow.net/questions/510833/).
Assuming Pillai's conjecture, the positive differences of perfect
power values with exactly `i` representations have positive natural
density for every `i`, including zero. -/
theorem main :
    (∀ k : ℕ, 0 < k → (representations k).Finite) →
      ∀ i : ℕ, ∃ d : ℝ, 0 < d ∧ Tendsto (frequency i) atTop (nhds d) := by
  sorry

end OMA.S_mo_510833
