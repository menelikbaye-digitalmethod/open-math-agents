import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1
import Mathlib

/-!
H1 counts a selected affine progression by its physical intersection with
the set; positivity of the common difference makes the affine map injective.
H2 retains the low-triple-degree twofold density-increment core with that
intersection count. Main uses H1 to recover the parent's index-count form.
The open density-increment estimate remains an independent hypothesis.
-/
-- Credit: @weed1231

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1_H1_R2

def H1 : Prop :=
  ∀ (S : Finset ℕ) (a d M : ℕ), 0 < d →
    ((Finset.Icc 1 M).filter (fun j => a + d * j ∈ S)).card =
      (((Finset.Icc 1 M).image (fun j => a + d * j)) ∩ S).card

def H2 : Prop :=
  ∃ A B : ℝ, 1 ≤ A ∧ 1 ≤ B ∧
    ∀ (N : ℕ) (T : Finset ℕ), 2 ≤ N → T ⊆ Finset.Icc 1 N →
      (T : Set ℕ).IsAPOfLengthFree 4 → 0 < T.card →
      (∀ x ∈ T, N * ((Finset.Icc 1 N).filter
        (fun d => x + d ∈ T ∧ x + 2*d ∈ T)).card ≤ 16 * T.card^2) →
      let F := Real.exp (A * Real.log (2 * (N : ℝ) / T.card) ^ B)
      F ≤ N → ∃ a d M : ℕ, 0 < d ∧ 1 ≤ M ∧
        (∀ j ∈ Finset.Icc 1 M, a + d*j ∈ Finset.Icc 1 N) ∧ (N : ℝ) / F ≤ M ∧
        2 * ((T.card : ℝ) / N) * M ≤
          ((((Finset.Icc 1 M).image (fun j => a + d*j)) ∩ T).card : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1.H1 := by
  intro count core
  obtain ⟨A, B, hA, hB, hstep⟩ := core
  refine ⟨A, B, hA, hB, ?_⟩
  intro N T hN hT hfree hpos hdegree F hthreshold
  obtain ⟨a, d, M, hd, hM, hinside, hlength, hcount⟩ :=
    hstep N T hN hT hfree hpos hdegree hthreshold
  refine ⟨a, d, M, hd, hM, hinside, hlength, ?_⟩
  rw [count T a d M hd]
  exact hcount

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1_H1_R2
