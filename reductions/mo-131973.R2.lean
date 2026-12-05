import OMAStatements.S_mo_131973
import Mathlib

namespace OMA.R_mo_131973_R2

/-- The middle range: no prime p with 1000 < p ≤ 10^6 divides the self-power sum. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 1000 < p → p ≤ 1000000 →
    ¬ (p ∣ ∑ k ∈ Finset.Ico 1 p, k ^ k)

/-- The asymptotic tail: no prime p > 10^6 divides the self-power sum. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 1000000 < p →
    ¬ (p ∣ ∑ k ∈ Finset.Ico 1 p, k ^ k)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem main : H1 → H2 → type_of% @OMA.S_mo_131973.main := by
  intro h1 h2 p hp
  constructor
  · intro hd
    by_cases hN : p ≤ 1000
    · interval_cases p
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · exact absurd hd (by decide)
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · decide
      · norm_num at hp
      · decide
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact absurd hd (by decide)
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
    · by_cases hm : p ≤ 1000000
      · exact absurd hd (h1 p hp (by omega) (by omega))
      · exact absurd hd (h2 p hp (by omega))
  · intro h
    rcases h with rfl | rfl <;> decide

end OMA.R_mo_131973_R2
