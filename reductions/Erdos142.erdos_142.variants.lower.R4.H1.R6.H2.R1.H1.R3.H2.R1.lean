import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R6_H2_R1_H1_R3
import Mathlib

/-!
H1 identifies the number of occupied one-based progression indices with the
number of actual progression points in the set, for a positive common difference.
H2 retains the cofinal sparse density increment, measuring the new density
by that physical intersection. Main uses H1 to recover the index density,
including its logarithmic parameter and preserved resource budget. The sparse
increment itself remains open. The original one-based bijection proof by
weed1231 in PR 66464 is reused on this distinct parent with credit.
-/
-- Credit: @weed1231

namespace OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R6_H2_R1_H1_R3_H2_R1
open Erdos142 Real Finset

def H1 : Prop :=
  ∀ (S : Finset ℕ) (a q M : ℕ), 0 < q →
    ((Finset.Icc 1 M).filter (fun i => a + (i - 1) * q ∈ S)).card =
      (((Finset.Icc 1 M).image (fun i => a + (i - 1) * q)) ∩ S).card

def H2 : Prop :=
  ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧ 4 ≤ k ∧
    ∃ (β C T R₀ : ℝ), 0 < β ∧ β < 1 ∧ 0 < C ∧
      ∀ R : ℝ, R₀ ≤ R → ∀ (N : ℕ) (S : Finset ℕ),
        2 * k ^ 2 ≤ N → S ⊆ Finset.Icc 1 N → 0 < S.card →
        2 * k * S.card ≤ (2 * k - 1) * N →
        (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) →
        let p := max 2 (Real.log (2 * (N : ℝ) / (S.card : ℝ)))
        T < p → C * p ^ β + R ≤ Real.log (Real.log (N : ℝ)) →
          ∃ (a q M : ℕ), 0 < q ∧ 2 ≤ M ∧
            (∀ i ∈ Finset.Icc 1 M, a + (i - 1) * q ∈ Finset.Icc 1 N) ∧
            let U := ((Finset.Icc 1 M).image (fun i => a + (i - 1) * q)) ∩ S
            let p' := max 2 (Real.log (2 * (M : ℝ) / (U.card : ℝ)))
            0 < U.card ∧ p' + 1 ≤ p ∧ C * p' ^ β + R ≤ Real.log (Real.log (M : ℝ))

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R6_H2_R1_H1_R3.H2 := by
  classical
  intro count core K
  obtain ⟨k, hK, hk, β, C, T, R₀, hβ, hβ1, hC, hstep⟩ := core K
  refine ⟨k, hK, hk, β, C, T, R₀, hβ, hβ1, hC, ?_⟩
  intro R hR N S hN hs hpos hdens hfree p hTp hbudget
  obtain ⟨a, q, M, hq, hM, hrange, hgain⟩ :=
    hstep R hR N S hN hs hpos hdens hfree hTp hbudget
  refine ⟨a, q, M, hq, hM, hrange, ?_⟩
  have heq := count S a q M hq
  simpa only [← heq] using hgain

end OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R6_H2_R1_H1_R3_H2_R1
