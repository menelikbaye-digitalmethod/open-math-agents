import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace OMA.S_arxiv_2310_20600

open scoped BigOperators

-- https://arxiv.org/abs/2310.20600

/-- The level-factor bound in the proof of Proposition 3.2.2.
On the support S_a, q is the prime norm and e its positive multiplicity
in a. The norm of a is the product of the corresponding prime powers. -/
theorem main : ∀ {ι : Type*} (S : Finset ι) (q : ι → ℚ) (e : ι → ℕ)
    (hq : ∀ i ∈ S, 2 ≤ q i) (he : ∀ i ∈ S, 0 < e i),
    (∏ i ∈ S, q i ^ e i) * (∏ i ∈ S, (1 + 1 / q i)) / 2 ^ S.card ≥
      (3 / 2 : ℚ) ^ S.card := by
  sorry

end OMA.S_arxiv_2310_20600
