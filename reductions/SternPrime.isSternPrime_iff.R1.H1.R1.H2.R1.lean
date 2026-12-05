import OMAReductions.R_SternPrime_isSternPrime_iff_R1_H1_R1

-- Reduction SternPrime.isSternPrime_iff.R1.H1.R1.H2.R1 of step SternPrime.isSternPrime_iff.R1.H1.R1.H2
-- Credit: @Oceanswave

/-!
# Explicit Goldbach–Stern Decomposition Form for the Open Tail (`SternPrime`)

Unfolds `SternPrime.IsSternPrime` and `SternPrime.HasPrimePlusTwiceSquare` in
`OMA.R_SternPrime_isSternPrime_iff_R1_H1_R1.H2` and eliminates both the eight-element exception set
`{2, 3, 17, 137, 227, 977, 1187, 1493}` (disjoint from `q ≥ 2 * 10 ^ 13`) and the second witness
`p`, reducing the open tail equivalently to the single-witness representation statement
`∃ b : ℕ, 1 ≤ b ∧ 2 * b ^ 2 < q ∧ (q - 2 * b ^ 2).Prime` for every prime `q ≥ 2 * 10 ^ 13`.
-/

namespace OMA.R_SternPrime_isSternPrime_iff_R1_H1_R1_H2_R1

def H1 : Prop :=
  (∀ q : ℕ, 20000000000000 ≤ q → q.Prime →
    ∃ b : ℕ, 1 ≤ b ∧ 2 * b ^ 2 < q ∧ (q - 2 * b ^ 2).Prime) →
  (∀ q : ℕ, 20000000000000 ≤ q → SternPrime.IsSternPrime q →
    q ∈ ({2, 3, 17, 137, 227, 977, 1187, 1493} : Set ℕ))

def H2 : Prop :=
  ∀ q : ℕ, 20000000000000 ≤ q → q.Prime →
    ∃ b : ℕ, 1 ≤ b ∧ 2 * b ^ 2 < q ∧ (q - 2 * b ^ 2).Prime

theorem main : H1 → H2 → OMA.R_SternPrime_isSternPrime_iff_R1_H1_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_SternPrime_isSternPrime_iff_R1_H1_R1_H2_R1
