import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1_H2_R1
import Mathlib

/-!
H1 is the exact natural-ceiling criterion for a real lower bound on a
natural number. H2 writes only the concluding density-increment gain as
the corresponding integer threshold. Main applies H1 under the original
quantifiers. All input assumptions, constant constraints, Fourier conditions,
progression containment and length bounds are preserved. The arithmetic
density-increment core remains open. Original ceiling proof of weed1231
from PR 104909 reused on this distinct parent with credit.
-/
-- Credit: @weed1231

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1_H2_R1_H2_R2

def H1 : Prop :=
  ∀ (n : ℕ) (x : ℝ), x ≤ (n : ℝ) ↔ ⌈x⌉₊ ≤ n

def H2 : Prop :=
  ∃ A B : ℝ, 1 ≤ A ∧ 1 ≤ B ∧
    ∀ (N : ℕ) (S : Finset ℕ), 24 ≤ N → S ⊆ Finset.Icc 1 N →
      (S : Set ℕ).IsAPOfLengthFree 4 → 0 < S.card →
      8 * S.card ≤ 7 * N →
      S.card ^ 3 < N * ∑ x ∈ S, ((Finset.Icc 1 N).filter
        (fun d => x + d ∈ S ∧ x + 2 * d ∈ S)).card →
      (∃ x ∈ S, S.card ^ 2 < N * ((Finset.Icc 1 N).filter
        (fun d => x + d ∈ S ∧ x + 2 * d ∈ S)).card) →
      let F := Real.exp (A * Real.log (4 * (N : ℝ) / S.card) ^ B)
      F ≤ N → ∃ a d M : ℕ, 0 < d ∧ 1 ≤ M ∧
        (∀ j ∈ Finset.Icc 1 M, a + d * j ∈ Finset.Icc 1 N) ∧ (N : ℝ) / F ≤ M ∧
        ⌈(3 / 2 : ℝ) * ((S.card : ℝ) / N) * M⌉₊ ≤ (((Finset.Icc 1 M).filter (fun j => a + d * j ∈ S)).card)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1_H2_R1.H2 := by
  intro rounding core
  unfold H1 at rounding
  unfold H2 at core
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1_H2_R1.H2
  simpa only [← rounding] using core

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1_H2_R1_H2_R2
