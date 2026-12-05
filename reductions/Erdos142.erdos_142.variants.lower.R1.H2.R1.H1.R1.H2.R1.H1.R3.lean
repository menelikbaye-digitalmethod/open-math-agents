import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-!
H1 counts the selected one-based progression indices by the cardinality
of the physical progression intersected with S. Positivity of q and the
lower bound one on the indices ensure injectivity. H2 retains the open
exponential-threshold density increment with that physical intersection
count. Main applies H1 to recover the index count in the target.
-/
-- Credit: @weed1231

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R1_H1_R3

open Erdos142 Filter Real

def H1 : Prop :=
  ∀ (S : Finset ℕ) (a q M : ℕ), 0 < q →
    ((Finset.Icc 1 M).filter (fun i => a + (i - 1) * q ∈ S)).card =
      (((Finset.Icc 1 M).image (fun i => a + (i - 1) * q)) ∩ S).card

def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ (β C B : ℝ) (J : ℕ), 0 < β ∧ β < 1 ∧ 0 < C ∧
    ∀ j : ℕ, J ≤ j → ∀ (N : ℕ) (S : Finset ℕ), S ⊆ Finset.Icc 1 N →
      (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i*d ∈ S) →
      (N : ℝ) * exp (-((j+1 : ℕ) : ℝ)) ≤ S.card →
      C * ((j+1 : ℕ) : ℝ) ^ β + B ≤ log (log N) →
      ∃ a q M : ℕ, 0 < q ∧ 0 < M ∧
        (∀ i ∈ Finset.Icc 1 M, a + (i-1)*q ∈ Finset.Icc 1 N) ∧
        (M : ℝ) * exp (-(j : ℝ)) ≤
          (((Finset.Icc 1 M).image (fun i => a + (i - 1) * q)) ∩ S).card ∧
        log (log (N : ℝ)) - log (log (M : ℝ)) ≤
          C * (((j+1 : ℕ) : ℝ) ^ β - (j : ℝ) ^ β)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro count core k hk
  obtain ⟨β, C, B, J, hβ, hβ1, hC, hstep⟩ := core k hk
  refine ⟨β, C, B, J, hβ, hβ1, hC, ?_⟩
  intro j hj N S hsub hfree hden hbudget
  obtain ⟨a, q, M, hq, hM, hinside, hcount, hloss⟩ :=
    hstep j hj N S hsub hfree hden hbudget
  refine ⟨a, q, M, hq, hM, hinside, ?_, hloss⟩
  rw [count S a q M hq]
  exact hcount

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R1_H1_R3
