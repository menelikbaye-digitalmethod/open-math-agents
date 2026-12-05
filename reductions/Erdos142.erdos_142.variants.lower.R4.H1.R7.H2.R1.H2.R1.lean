import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R1
import Mathlib

/-!
H1 says that the extremal cardinality r k N is attained by a progression-free
subset of the finite interval. H2 states the remaining logarithmic density
bound directly for all such subsets, at arbitrarily large progression lengths.
Applying H2 to the maximizer supplied by H1 proves the parent bound. This
changes the interface of the open density estimate and does not prove it.
-/
-- Credit: @weed1231

namespace OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R1_H2_R1

open Erdos142 Filter Real

def H1 : Prop :=
  ∀ k N : ℕ, ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧
    (S : Set ℕ).IsAPOfLengthFree k ∧ S.card = r k N

def H2 : Prop :=
  ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧ ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧
    ∀ᶠ N : ℕ in atTop, ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N →
      (S : Set ℕ).IsAPOfLengthFree k →
      (S.card : ℝ) ≤ C * (N : ℝ) / log (N : ℝ) ^ (1 + ε)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R1.H2 := by
  intro attain bound K
  obtain ⟨k, hk, C, ε, hC, hε, hb⟩ := bound K
  refine ⟨k, hk, C, ε, hC, hε, ?_⟩
  filter_upwards [hb] with N hN
  obtain ⟨S, hS, hfree, hcard⟩ := attain k N
  simpa only [hcard] using hN S hS hfree

end OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R1_H2_R1
