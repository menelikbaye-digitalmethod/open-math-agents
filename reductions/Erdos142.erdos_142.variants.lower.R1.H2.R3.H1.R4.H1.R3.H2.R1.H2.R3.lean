import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R3_H2_R1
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

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R3_H2_R1_H2_R3

def H1 : Prop :=
  ∀ (n : ℕ) (x : ℝ), x ≤ (n : ℝ) ↔ ⌈x⌉₊ ≤ n

def H2 : Prop :=
  ∃ A B c0 η : ℝ, 1 ≤ A ∧ 1 ≤ B ∧ 0 < c0 ∧ 0 < η ∧ η ≤ 1 ∧
    ∀ (N : ℕ) (S : Finset ℕ), 16 ≤ N → S ⊆ Finset.Icc 1 N →
      (S : Set ℕ).IsAPOfLengthFree 4 → 0 < S.card → 10 * S.card ≤ 9 * N →
      let F := Real.exp (A * Real.log (4 * (N : ℝ) / (S.card : ℝ)) ^ B)
      let fhat : ℝ → ℂ := fun θ =>
        ∑ n ∈ Finset.Icc 1 N,
          (((if n ∈ S then (1 : ℝ) else 0) - (S.card : ℝ) / (N : ℝ) : ℝ) : ℂ) *
            Complex.exp (((2 * Real.pi * θ * (n : ℝ) : ℝ) : ℂ) * Complex.I)
      F ≤ (N : ℝ) →
      (∀ θ : ℝ, ‖fhat θ‖ < η * (S.card : ℝ)) →
      ∃ a d M : ℕ, 0 < d ∧ 1 ≤ M ∧
        (∀ j ∈ Finset.Icc 1 M, a + d * j ∈ Finset.Icc 1 N) ∧
        (N : ℝ) / F ≤ (M : ℝ) ∧
        ⌈(1 + c0) * ((S.card : ℝ) / (N : ℝ)) * (M : ℝ)⌉₊ ≤ (((Finset.Icc 1 M).filter (fun j => a + d * j ∈ S)).card)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R3_H2_R1.H2 := by
  intro rounding core
  unfold H1 at rounding
  unfold H2 at core
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R3_H2_R1.H2
  simpa only [← rounding] using core

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R3_H2_R1_H2_R3
