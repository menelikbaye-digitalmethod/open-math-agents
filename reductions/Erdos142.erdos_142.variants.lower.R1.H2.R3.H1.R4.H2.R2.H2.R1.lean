import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R2
import Mathlib

/-!
H1 identifies the number of selected progression indices with the cardinality
of the intersection of S and the physical affine progression. Its positive
common difference makes the affine map injective. H2 retains the open
density-increment statement using this intersection count. Main applies H1
to convert that count to the index count in the parent statement.
-/
-- Credit: @weed1231

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R2_H2_R1

open Erdos142 Real

def H1 : Prop :=
  ∀ (S : Finset ℕ) (a d M : ℕ), 0 < d →
    ((Finset.Icc 1 M).filter (fun j => a + d * j ∈ S)).card =
      (((Finset.Icc 1 M).image (fun j => a + d * j)) ∩ S).card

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
            ((((Finset.Icc 1 M).image (fun j => a + d * j)) ∩ S).card : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R2.H2 := by
  intro count core K
  obtain ⟨k, hk, hk5, A, B, c0, hA, hB, hc0, hstep⟩ := core K
  refine ⟨k, hk, hk5, A, B, c0, hA, hB, hc0, ?_⟩
  intro N S hN hS hfree hpos hthreshold
  obtain ⟨a, d, M, hd, hM, hinside, hlength, hcount⟩ :=
    hstep N S hN hS hfree hpos hthreshold
  refine ⟨a, d, M, hd, hM, hinside, hlength, ?_⟩
  rw [count S a d M hd]
  exact hcount

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R2_H2_R1
