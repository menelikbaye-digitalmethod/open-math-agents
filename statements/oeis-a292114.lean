import Mathlib

open Filter Function
open scoped BigOperators Topology

namespace OMA.S_oeis_a292114

/-- The iteration map x ↦ σ(x) − 1. -/
def step (n : ℕ) : ℕ :=
  (∑ d ∈ n.divisors, d) - 1

/-- The first iteration index at which a prime is reached, or −1 if there is none. -/
noncomputable def hittingTime (n : ℕ) : ℤ := by
  classical
  exact if h : ∃ k : ℕ, ((step^[k]) n).Prime then (Nat.find h : ℤ) else -1

def IsRecord (n : ℕ) : Prop :=
  2 ≤ n ∧ 0 ≤ hittingTime n ∧ ∀ k : ℕ, 2 ≤ k → k < n → hittingTime k < hittingTime n

/-- The fraction of record indices up to x which are even. -/
noncomputable def evenFraction (x : ℕ) : ℝ := by
  classical
  let records := (Finset.Icc 2 x).filter IsRecord
  exact ((records.filter Even).card : ℝ) / records.card

/-- Hasler's conjecture that asymptotically almost every record index is even. -/
theorem main : Tendsto evenFraction atTop (𝓝 1) := by
  sorry

end OMA.S_oeis_a292114
