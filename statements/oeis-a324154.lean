import Mathlib

namespace OMA.S_oeis_a324154

/-- A324154 starts at base 2. Only positive integers are counted on
either side, including the upper endpoint. -/
def atLeastAsManyPrimes (b N : ℕ) : Prop :=
  ((Finset.Icc 1 N).filter Nat.Prime).card ≥
    ((Finset.Icc 1 N).filter fun k => 0 ∉ Nat.digits b k).card

noncomputable def a (b : ℕ) : ℕ :=
  sInf {N | 0 < N ∧ atLeastAsManyPrimes b N}

/-- The proposed decomposition of the least qualifying number in each base. -/
theorem main : ∀ b : ℕ, 2 ≤ b → ∃ k m j : ℕ,
    0 < k ∧ k < b ∧ 1 < m ∧
    j < (b ^ (m + 1) - 1) / (b - 1) - b ^ m ∧
    a b = k * b ^ m + j := by
  sorry

end OMA.S_oeis_a324154
