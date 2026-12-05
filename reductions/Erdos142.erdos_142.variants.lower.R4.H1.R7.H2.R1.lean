import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R7
import Mathlib

/-!
# Absorb an implicit constant into the logarithmic saving

H1 absorbs any fixed real multiplicative constant by replacing the positive
extra logarithmic exponent epsilon with epsilon / 2. H2 asks only for a
bound with an implicit positive constant at arbitrarily large progression
lengths. Applying H1 to that bound gives the normalized parent statement.
-/

-- Credit: @weed1231
namespace OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R1

open Erdos142 Filter Real

def H1 : Prop :=
  ∀ C ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
    C * (N : ℝ) / log (N : ℝ) ^ (1 + ε) ≤
      (N : ℝ) / log (N : ℝ) ^ (1 + ε / 2)

def H2 : Prop :=
  ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧ ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧
    ∀ᶠ N : ℕ in atTop,
      (r k N : ℝ) ≤ C * (N : ℝ) / log (N : ℝ) ^ (1 + ε)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7.H2 := by
  intro absorb bound K
  obtain ⟨k, hk, C, ε, hC, hε, hbound⟩ := bound K
  refine ⟨k, hk, ε / 2, by positivity, ?_⟩
  filter_upwards [hbound, absorb C ε hε] with N hN hAbsorb
  exact hN.trans hAbsorb

end OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R1
