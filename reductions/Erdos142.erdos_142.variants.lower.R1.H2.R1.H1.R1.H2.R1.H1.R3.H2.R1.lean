import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R1_H1_R3
import Mathlib

/-!
H1 is the exact natural-ceiling criterion for a real number bounded above
by a natural number. H2 writes the output density-increment threshold as
that integer lower bound on the physical progression intersection count.
Main applies H1 to recover the real threshold. All input assumptions,
progression conditions, constants and logarithmic loss bounds are retained.
The arithmetic density-increment core remains open.
-/
-- Credit: @weed1231

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R1_H1_R3_H2_R1
open Erdos142 Filter Real

def H1 : Prop :=
  ∀ (n : ℕ) (x : ℝ), x ≤ (n : ℝ) ↔ ⌈x⌉₊ ≤ n

def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ (β C B : ℝ) (J : ℕ), 0 < β ∧ β < 1 ∧ 0 < C ∧
    ∀ j : ℕ, J ≤ j → ∀ (N : ℕ) (S : Finset ℕ), S ⊆ Finset.Icc 1 N →
      (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i*d ∈ S) →
      (N : ℝ) * exp (-((j+1 : ℕ) : ℝ)) ≤ S.card →
      C * ((j+1 : ℕ) : ℝ) ^ β + B ≤ log (log N) →
      ∃ a q M : ℕ, 0 < q ∧ 0 < M ∧
        (∀ i ∈ Finset.Icc 1 M, a + (i-1)*q ∈ Finset.Icc 1 N) ∧
        ⌈(M : ℝ) * exp (-(j : ℝ))⌉₊ ≤
          (((Finset.Icc 1 M).image (fun i => a + (i - 1) * q)) ∩ S).card ∧
        log (log (N : ℝ)) - log (log (M : ℝ)) ≤
          C * (((j+1 : ℕ) : ℝ) ^ β - (j : ℝ) ^ β)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R1_H1_R3.H2 := by
  intro rounding core k hk
  obtain ⟨β, C, B, J, hβ, hβ1, hC, hstep⟩ := core k hk
  refine ⟨β, C, B, J, hβ, hβ1, hC, ?_⟩
  intro j hj N S hsub hfree hden hbudget
  obtain ⟨a, q, M, hq, hM, hinside, hcount, hloss⟩ :=
    hstep j hj N S hsub hfree hden hbudget
  refine ⟨a, q, M, hq, hM, hinside, ?_, hloss⟩
  exact (rounding ((((Finset.Icc 1 M).image (fun i => a + (i - 1) * q)) ∩ S).card) _).mpr hcount

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R1_H1_R3_H2_R1
