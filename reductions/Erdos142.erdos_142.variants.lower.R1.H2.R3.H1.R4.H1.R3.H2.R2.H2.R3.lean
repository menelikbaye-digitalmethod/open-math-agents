import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R3_H2_R2
import Mathlib

/-!
H1 is the exact natural-ceiling criterion for a real number bounded above
by a natural number. H2 retains the original four-term density-increment
core with the ceiling of its output gain as the integer lower threshold
for the physical progression intersection. Main applies H1. All size,
density, degree, containment and length conditions in this parent remain
unchanged. The density-increment core remains open. Original ceiling proof
of weed1231 from PR 104909 reused on this distinct parent with credit.
-/
-- Credit: @weed1231

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R3_H2_R2_H2_R3

def H1 : Prop :=
  ∀ (n : ℕ) (x : ℝ), x ≤ (n : ℝ) ↔ ⌈x⌉₊ ≤ n

def H2 : Prop :=
  ∃ A B c0 : ℝ, 1 ≤ A ∧ 1 ≤ B ∧ 0 < c0 ∧
    ∀ (N : ℕ) (S : Finset ℕ), 16 ≤ N → S ⊆ Finset.Icc 1 N →
      (S : Set ℕ).IsAPOfLengthFree 4 → 0 < S.card → 10 * S.card ≤ 9 * N →
      Real.exp (A * Real.log (4 * (N : ℝ) / (S.card : ℝ)) ^ B) ≤ (N : ℝ) →
      ∃ a d M : ℕ, 0 < d ∧ 1 ≤ M ∧
        (∀ j ∈ Finset.Icc 1 M, a + d * j ∈ Finset.Icc 1 N) ∧
        (N : ℝ) / Real.exp (A * Real.log (4 * (N : ℝ) / (S.card : ℝ)) ^ B) ≤ (M : ℝ) ∧
        ⌈(1 + c0) * ((S.card : ℝ) / (N : ℝ)) * (M : ℝ)⌉₊ ≤
          (((Finset.Icc 1 M).image (fun j => a + d * j)) ∩ S).card

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R3_H2_R2.H2 := by
  intro rounding core
  obtain ⟨A, B, c0, hA, hB, hc0, hstep⟩ := core
  refine ⟨A, B, c0, hA, hB, hc0, ?_⟩
  intro N S hN hS hfree hpos hdensity hthreshold
  obtain ⟨a, d, M, hd, hM, hinside, hlength, hcount⟩ :=
    hstep N S hN hS hfree hpos hdensity hthreshold
  refine ⟨a, d, M, hd, hM, hinside, hlength, ?_⟩
  exact (rounding ((((Finset.Icc 1 M).image (fun j => a + d * j)) ∩ S).card) _).mpr hcount

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R3_H2_R2_H2_R3
