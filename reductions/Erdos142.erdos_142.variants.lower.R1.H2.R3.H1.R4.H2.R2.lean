import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4
import Mathlib

/-!
# The density increment for all lengths at least five from arbitrarily long lengths

The step asks, for every length `k ≥ 5`, for a density increment on a long progression
for every `k`-AP-free set. A set of naturals with no non-trivial `k`-term progression has
no non-trivial `k'`-term progression for any `k' ≥ k` (`H1`, proved in a companion pull
request: a `k'`-term progression contains its first `k` terms, which form a `k`-term
progression). So every `k`-AP-free set is `k'`-AP-free, and a density increment statement
for `k'`-AP-free sets applies verbatim to `k`-AP-free sets, with the same constants and the
same conclusion. `H2` is the remaining core: the density increment holds for arbitrarily
large lengths, which is equivalent to the step given `H1`.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R2

open Erdos142 Real

/-- Freeness of `k`-term progressions implies freeness of longer progressions, for `2 ≤ k`. -/
def H1 : Prop :=
  ∀ (k k' : ℕ) (S : Set ℕ), 2 ≤ k → k ≤ k' → S.IsAPOfLengthFree k → S.IsAPOfLengthFree k'

/-- The density increment holds for arbitrarily large lengths. -/
def H2 : Prop :=
  ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧ 5 ≤ k ∧
    ∃ A B c0 : ℝ, 1 ≤ A ∧ 1 ≤ B ∧ 0 < c0 ∧
      ∀ (N : ℕ) (S : Finset ℕ), 2 ≤ N → S ⊆ Finset.Icc 1 N →
        (S : Set ℕ).IsAPOfLengthFree k → 0 < S.card →
        Real.exp (A * Real.log (4 * (N : ℝ) / (S.card : ℝ)) ^ B) ≤ (N : ℝ) →
        ∃ a d M : ℕ, 0 < d ∧ 1 ≤ M ∧
          (∀ j ∈ Finset.Icc 1 M, a + d * j ∈ Finset.Icc 1 N) ∧
          (N : ℝ) / Real.exp (A * Real.log (4 * (N : ℝ) / (S.card : ℝ)) ^ B) ≤ (M : ℝ) ∧
          (1 + c0) * ((S.card : ℝ) / (N : ℝ)) * (M : ℝ) ≤
            (((Finset.Icc 1 M).filter (fun j => a + d * j ∈ S)).card : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4.H2 := by
  intro hmono hcof k hk
  obtain ⟨k', hkk', _, A, B, c0, hA, hB, hc0, hstep⟩ := hcof k
  refine ⟨A, B, c0, hA, hB, hc0, ?_⟩
  intro N S hN hS hfree hpos hexp
  exact hstep N S hN hS (hmono k k' (S : Set ℕ) (by omega) hkk' hfree) hpos hexp

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R2
