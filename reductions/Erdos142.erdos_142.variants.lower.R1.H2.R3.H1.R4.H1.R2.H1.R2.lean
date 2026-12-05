import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R2
import Mathlib

/-!
H1 identifies selected affine indices with the physical progression's
intersection with S, using the injectivity of a positive-step affine map.
H2 retains the dense balanced-halves/parity density-increment core using
that intersection count in the conclusion. All four balance hypotheses
are retained unchanged. Main uses H1 to recover the parent index count;
the open density-increment estimate itself remains a hypothesis.
-/
-- Credit: @weed1231

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R2_H1_R2

def H1 : Prop :=
  ∀ (S : Finset ℕ) (a d M : ℕ), 0 < d →
    ((Finset.Icc 1 M).filter (fun j => a + d * j ∈ S)).card =
      (((Finset.Icc 1 M).image (fun j => a + d * j)) ∩ S).card

def H2 : Prop :=
  ∃ A B c0 : ℝ, 3 ≤ A ∧ 1 ≤ B ∧ 0 < c0 ∧
    ∀ (N : ℕ) (S : Finset ℕ), 16 ≤ N → S ⊆ Finset.Icc 1 N →
      (S : Set ℕ).IsAPOfLengthFree 4 → 0 < S.card → N ≤ S.card ^ 2 →
      Real.exp (A * Real.log (4 * (N : ℝ) / (S.card : ℝ)) ^ B) ≤ (N : ℝ) →
      (((Finset.Icc 1 (N / 2)).filter (fun j => 0 + 1 * j ∈ S)).card : ℝ) <
        (1 + c0) * ((S.card : ℝ) / (N : ℝ)) * ((N / 2 : ℕ) : ℝ) →
      (((Finset.Icc 1 (N / 2)).filter (fun j => N / 2 + 1 * j ∈ S)).card : ℝ) <
        (1 + c0) * ((S.card : ℝ) / (N : ℝ)) * ((N / 2 : ℕ) : ℝ) →
      (((Finset.Icc 1 (N / 2)).filter (fun j => 0 + 2 * j ∈ S)).card : ℝ) <
        (1 + c0) * ((S.card : ℝ) / (N : ℝ)) * ((N / 2 : ℕ) : ℝ) →
      (((Finset.Icc 1 ((N - 1) / 2)).filter (fun j => 1 + 2 * j ∈ S)).card : ℝ) <
        (1 + c0) * ((S.card : ℝ) / (N : ℝ)) * (((N - 1) / 2 : ℕ) : ℝ) →
      ∃ a d M : ℕ, 0 < d ∧ 1 ≤ M ∧
        (∀ j ∈ Finset.Icc 1 M, a + d * j ∈ Finset.Icc 1 N) ∧
        (N : ℝ) / Real.exp (A * Real.log (4 * (N : ℝ) / (S.card : ℝ)) ^ B) ≤ (M : ℝ) ∧
        (1 + c0) * ((S.card : ℝ) / (N : ℝ)) * (M : ℝ) ≤
          ((((Finset.Icc 1 M).image (fun j => a + d * j)) ∩ S).card : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R2.H1 := by
  intro count core
  obtain ⟨A, B, c0, hA, hB, hc0, hstep⟩ := core
  refine ⟨A, B, c0, hA, hB, hc0, ?_⟩
  intro N S hN hS hfree hpos hsquare hthreshold hb1 hb2 hb3 hb4
  obtain ⟨a, d, M, hd, hM, hinside, hlength, hcount⟩ :=
    hstep N S hN hS hfree hpos hsquare hthreshold hb1 hb2 hb3 hb4
  refine ⟨a, d, M, hd, hM, hinside, hlength, ?_⟩
  rw [count S a d M hd]
  exact hcount

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R2_H1_R2
