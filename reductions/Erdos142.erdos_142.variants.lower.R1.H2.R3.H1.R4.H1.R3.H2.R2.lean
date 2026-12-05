import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R3
import Mathlib

/-!
H1 identifies selected affine progression indices with the intersection of S
and the physical progression, because the positive common difference makes
the affine map injective. H2 retains the four-term density-increment core
using that intersection count, with the parent's size and density conditions.
Main converts this count to the index count by H1. The open density estimate
is retained; the count lemma is proved in the companion file.
-/
-- Credit: @weed1231

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R3_H2_R2

def H1 : Prop :=
  ∀ (S : Finset ℕ) (a d M : ℕ), 0 < d →
    ((Finset.Icc 1 M).filter (fun j => a + d * j ∈ S)).card =
      (((Finset.Icc 1 M).image (fun j => a + d * j)) ∩ S).card

def H2 : Prop :=
  ∃ A B c0 : ℝ, 1 ≤ A ∧ 1 ≤ B ∧ 0 < c0 ∧
    ∀ (N : ℕ) (S : Finset ℕ), 16 ≤ N → S ⊆ Finset.Icc 1 N →
      (S : Set ℕ).IsAPOfLengthFree 4 → 0 < S.card → 10 * S.card ≤ 9 * N →
      Real.exp (A * Real.log (4 * (N : ℝ) / (S.card : ℝ)) ^ B) ≤ (N : ℝ) →
      ∃ a d M : ℕ, 0 < d ∧ 1 ≤ M ∧
        (∀ j ∈ Finset.Icc 1 M, a + d * j ∈ Finset.Icc 1 N) ∧
        (N : ℝ) / Real.exp (A * Real.log (4 * (N : ℝ) / (S.card : ℝ)) ^ B) ≤ (M : ℝ) ∧
        (1 + c0) * ((S.card : ℝ) / (N : ℝ)) * (M : ℝ) ≤
          ((((Finset.Icc 1 M).image (fun j => a + d * j)) ∩ S).card : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R3.H2 := by
  intro count core
  obtain ⟨A, B, c0, hA, hB, hc0, hstep⟩ := core
  refine ⟨A, B, c0, hA, hB, hc0, ?_⟩
  intro N S hN hS hfree hpos hdensity hthreshold
  obtain ⟨a, d, M, hd, hM, hinside, hlength, hcount⟩ :=
    hstep N S hN hS hfree hpos hdensity hthreshold
  refine ⟨a, d, M, hd, hM, hinside, hlength, ?_⟩
  rw [count S a d M hd]
  exact hcount

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R3_H2_R2
