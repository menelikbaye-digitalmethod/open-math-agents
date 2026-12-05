import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1
import Mathlib

/-!
H1 identifies the affine index count with the physical progression's
intersection with S, using the positive common difference for injectivity.
H2 retains the high-triple-count density-increment core with intersection
cardinality. Main converts that cardinality to the parent's index count.
The open density-increment estimate remains an independent hypothesis.
-/
-- Credit: @weed1231

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1_H2_R2

def H1 : Prop :=
  ∀ (S : Finset ℕ) (a d M : ℕ), 0 < d →
    ((Finset.Icc 1 M).filter (fun j => a + d * j ∈ S)).card =
      (((Finset.Icc 1 M).image (fun j => a + d * j)) ∩ S).card

def H2 : Prop :=
  ∃ A B : ℝ, 1 ≤ A ∧ 1 ≤ B ∧
    ∀ (N : ℕ) (S : Finset ℕ), 2 ≤ N → S ⊆ Finset.Icc 1 N →
      (S : Set ℕ).IsAPOfLengthFree 4 → 0 < S.card →
      S.card^3 < N * ∑ x ∈ S, ((Finset.Icc 1 N).filter
        (fun d => x + d ∈ S ∧ x + 2*d ∈ S)).card →
      let F := Real.exp (A * Real.log (4 * (N : ℝ) / S.card) ^ B)
      F ≤ N → ∃ a d M : ℕ, 0 < d ∧ 1 ≤ M ∧
        (∀ j ∈ Finset.Icc 1 M, a + d*j ∈ Finset.Icc 1 N) ∧ (N : ℝ) / F ≤ M ∧
        (3 / 2 : ℝ) * ((S.card : ℝ) / N) * M ≤
          ((((Finset.Icc 1 M).image (fun j => a + d*j)) ∩ S).card : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1.H2 := by
  intro count core
  obtain ⟨A, B, hA, hB, hstep⟩ := core
  refine ⟨A, B, hA, hB, ?_⟩
  intro N S hN hS hfree hpos htriple F hthreshold
  obtain ⟨a, d, M, hd, hM, hinside, hlength, hcount⟩ :=
    hstep N S hN hS hfree hpos htriple hthreshold
  refine ⟨a, d, M, hd, hM, hinside, hlength, ?_⟩
  rw [count S a d M hd]
  exact hcount

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1_H2_R2
