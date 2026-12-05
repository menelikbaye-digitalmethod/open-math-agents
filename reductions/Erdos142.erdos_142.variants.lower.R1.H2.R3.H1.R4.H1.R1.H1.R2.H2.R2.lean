import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1_H1_R2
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

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1_H1_R2_H2_R2

def H1 : Prop :=
  ∀ (n : ℕ) (x : ℝ), x ≤ (n : ℝ) ↔ ⌈x⌉₊ ≤ n

def H2 : Prop :=
  ∃ A B : ℝ, 1 ≤ A ∧ 1 ≤ B ∧
    ∀ (N : ℕ) (T : Finset ℕ), 2 ≤ N → T ⊆ Finset.Icc 1 N →
      (T : Set ℕ).IsAPOfLengthFree 4 → 0 < T.card →
      (∀ x ∈ T, N * ((Finset.Icc 1 N).filter
        (fun d => x + d ∈ T ∧ x + 2*d ∈ T)).card ≤ 16 * T.card^2) →
      let F := Real.exp (A * Real.log (2 * (N : ℝ) / T.card) ^ B)
      F ≤ N → ∃ a d M : ℕ, 0 < d ∧ 1 ≤ M ∧
        (∀ j ∈ Finset.Icc 1 M, a + d*j ∈ Finset.Icc 1 N) ∧ (N : ℝ) / F ≤ M ∧
        ⌈2 * ((T.card : ℝ) / N) * M⌉₊ ≤
          (((Finset.Icc 1 M).image (fun j => a + d*j)) ∩ T).card

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1_H1_R2.H2 := by
  intro rounding core
  obtain ⟨A, B, hA, hB, hstep⟩ := core
  refine ⟨A, B, hA, hB, ?_⟩
  intro N T hN hT hfree hpos hdegree F hthreshold
  obtain ⟨a, d, M, hd, hM, hinside, hlength, hcount⟩ :=
    hstep N T hN hT hfree hpos hdegree hthreshold
  refine ⟨a, d, M, hd, hM, hinside, hlength, ?_⟩
  exact (rounding ((((Finset.Icc 1 M).image (fun j => a + d*j)) ∩ T).card) _).mpr hcount

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1_H1_R2_H2_R2
