import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_logarithmic_two_point_R2
import Mathlib

-- Reduction of ChowlaLiouvilleConjecture.chowla_liouville_conjecture.variants.logarithmic_two_point.R2.H2
-- Credit: @vantawhiteout
-- Splits the error tolerance epsilon at 1/1000.

namespace OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_logarithmic_two_point_R2_H2_R1

open ArithmeticFunction

def H1 : Prop :=
  ∀ a q : ℕ, 0 < q → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 1000 →
    ∃ K : ℕ, 0 < K ∧
    ∀ᶠ N : ℕ in Filter.atTop, (∑ i ∈ Finset.range N,
      |(∑ j ∈ Finset.range K, (liouville (i + 1 + (a + j * q)) : ℝ)) / K|) ≤ ε * N

def H2 : Prop :=
  ∀ a q : ℕ, 0 < q → ∀ ε : ℝ, 1 / 1000 < ε →
    ∃ K : ℕ, 0 < K ∧
    ∀ᶠ N : ℕ in Filter.atTop, (∑ i ∈ Finset.range N,
      |(∑ j ∈ Finset.range K, (liouville (i + 1 + (a + j * q)) : ℝ)) / K|) ≤ ε * N

theorem main : H1 → H2 →
    OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_logarithmic_two_point_R2.H2 := by
  intro h1 h2 a q hq ε hε
  by_cases h : ε ≤ 1 / 1000
  · exact h1 a q hq ε hε h
  · exact h2 a q hq ε (by linarith)

end OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_logarithmic_two_point_R2_H2_R1
