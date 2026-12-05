import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-!
H1 counts selected one-based progression indices by the physical affine
progression intersected with S. H2 retains the open inverse-power-loss
density increment with that physical intersection count. Main applies H1
to recover the index count; the scale and density assumptions are unchanged.
-/
-- Credit: @weed1231

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
open Erdos142 Filter Real

def H1 : Prop :=
  ∀ (S : Finset ℕ) (a q M : ℕ), 0 < q →
    ((Finset.Icc 1 M).filter (fun i => a + (i - 1) * q ∈ S)).card =
      (((Finset.Icc 1 M).image (fun i => a + (i - 1) * q)) ∩ S).card

def H2 : Prop :=
  ∀ k : ℕ, 6 ≤ k →
    ∃ (γ L K₀ B₀ : ℝ) (J₀ : ℕ), 0 < γ ∧ γ < 1 ∧ 0 < L ∧ 0 < K₀ ∧
      ∀ j : ℕ, J₀ ≤ j → ∀ (N : ℕ) (S : Finset ℕ), S ⊆ Finset.Icc 1 N →
        (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) →
        (N : ℝ) * exp (-((j + 1 : ℕ) : ℝ)) ≤ S.card →
        K₀ * ((j + 1 : ℕ) : ℝ) ^ (1 - γ) + B₀ ≤ log (log N) →
        ∃ a q M : ℕ, 0 < q ∧ 0 < M ∧
          (∀ i ∈ Finset.Icc 1 M, a + (i - 1) * q ∈ Finset.Icc 1 N) ∧
          (M : ℝ) * exp (-(j : ℝ)) ≤
            (((Finset.Icc 1 M).image (fun i => a + (i - 1) * q)) ∩ S).card ∧
          log (log (N : ℝ)) - log (log (M : ℝ)) ≤ L / ((j + 1 : ℕ) : ℝ) ^ γ

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro count core k hk
  obtain ⟨γ, L, K, B, J, hγ, hγ1, hL, hK, hstep⟩ := core k hk
  refine ⟨γ, L, K, B, J, hγ, hγ1, hL, hK, ?_⟩
  intro j hj N S hsub hfree hden hbudget
  obtain ⟨a, q, M, hq, hM, hinside, hcount, hloss⟩ :=
    hstep j hj N S hsub hfree hden hbudget
  refine ⟨a, q, M, hq, hM, hinside, ?_, hloss⟩
  rw [count S a q M hq]
  exact hcount

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
