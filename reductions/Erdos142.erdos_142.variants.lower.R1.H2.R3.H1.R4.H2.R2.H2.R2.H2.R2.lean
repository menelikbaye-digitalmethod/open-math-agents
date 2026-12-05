import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R2_H2_R2
import Mathlib

/-!
H1 is the exact natural-ceiling criterion for a real number bounded above
by a natural number. H2 retains the cofinal density-increment statement
using the ceiling of the output gain as the lower integer cardinality
threshold. Main uses H1 to recover the real gain. All original constants,
cofinal choices, interval and density assumptions, progression containment
and length bounds are preserved. The density-increment core remains open.
Original ceiling proof of weed1231 reused on this distinct parent with credit.
-/
-- Credit: @weed1231

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R2_H2_R2_H2_R2

def H1 : Prop :=
  ∀ (n : ℕ) (x : ℝ), x ≤ (n : ℝ) ↔ ⌈x⌉₊ ≤ n

def H2 : Prop :=
  ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧ 5 ≤ k ∧
    ∃ A B c0 : ℝ, 1 ≤ A ∧ 1 ≤ B ∧ 0 < c0 ∧
      ∀ (N : ℕ) (S : Finset ℕ), 2 * k ^ 2 ≤ N → S ⊆ Finset.Icc 1 N →
        (S : Set ℕ).IsAPOfLengthFree k → 0 < S.card →
        2 * k * S.card ≤ (2 * k - 1) * N →
        Real.exp (A * Real.log (4 * (N : ℝ) / (S.card : ℝ)) ^ B) ≤ (N : ℝ) →
        ∃ a d M : ℕ, 0 < d ∧ 1 ≤ M ∧
          (∀ j ∈ Finset.Icc 1 M, a + d * j ∈ Finset.Icc 1 N) ∧
          (N : ℝ) / Real.exp (A * Real.log (4 * (N : ℝ) / (S.card : ℝ)) ^ B) ≤ (M : ℝ) ∧
          ⌈(1 + c0) * ((S.card : ℝ) / (N : ℝ)) * (M : ℝ)⌉₊ ≤
            ((Finset.Icc 1 M).filter (fun j => a + d * j ∈ S)).card

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R2_H2_R2.H2 := by
  intro rounding core K
  obtain ⟨k, hKk, hk5, A, B, c0, hA, hB, hc0, hstep⟩ := core K
  refine ⟨k, hKk, hk5, A, B, c0, hA, hB, hc0, ?_⟩
  intro N S hN hS hfree hpos hcap hscale
  obtain ⟨a, d, M, hd, hM, hinside, hlength, hcount⟩ := hstep N S hN hS hfree hpos hcap hscale
  refine ⟨a, d, M, hd, hM, hinside, hlength, ?_⟩
  exact (rounding (((Finset.Icc 1 M).filter (fun j => a + d * j ∈ S)).card) _).mpr hcount

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R2_H2_R2_H2_R2
