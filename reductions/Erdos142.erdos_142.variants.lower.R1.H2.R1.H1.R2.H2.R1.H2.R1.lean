import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H2_R1
import Mathlib

/-!
H1 counts the selected one-based progression indices by the cardinality of
the physical affine progression intersected with S. The map is injective
on the interval because its indices are at least one and q is positive.
H2 retains the unit log-density increment core, measuring the new density
with that intersection instead. Main converts both the positivity and the
log-density expressions using H1. The open increment estimate is retained.
-/
-- Credit: @weed1231

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H2_R1_H2_R1

open Filter Real

def H1 : Prop :=
  ∀ (S : Finset ℕ) (a q M : ℕ), 0 < q →
    ((Finset.Icc 1 M).filter (fun i => a + (i - 1) * q ∈ S)).card =
      (((Finset.Icc 1 M).image (fun i => a + (i - 1) * q)) ∩ S).card

def H2 : Prop :=
  ∀ k : ℕ, 7 ≤ k → ∃ D₀ L₀ T₀ : ℝ, 0 < D₀ ∧ ∀ (N : ℕ) (S : Finset ℕ),
    2 ≤ N → S ⊆ Finset.Icc 1 N → 0 < S.card →
    (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) →
    let p := max 2 (Real.log (2 * (N : ℝ) / (S.card : ℝ)))
    T₀ < p → L₀ * Real.sqrt p ≤ Real.log (Real.log (N : ℝ)) →
    ∃ a q M : ℕ, 0 < q ∧ 2 ≤ M ∧
      (∀ i ∈ Finset.Icc 1 M, a + (i - 1) * q ∈ Finset.Icc 1 N) ∧
      let U := ((Finset.Icc 1 M).image (fun i => a + (i - 1) * q)) ∩ S
      let p' := max 2 (Real.log (2 * (M : ℝ) / (U.card : ℝ)))
      0 < U.card ∧ p' + 1 ≤ p ∧
        Real.log (Real.log (N : ℝ)) ≤ Real.log (Real.log (M : ℝ)) + D₀ / Real.sqrt p

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H2_R1.H2 := by
  intro count core k hk
  obtain ⟨D, L, T, hD, hstep⟩ := core k hk
  refine ⟨D, L, T, hD, ?_⟩
  intro N S hN hsub hpos hfree
  dsimp only
  intro hT hbudget
  obtain ⟨a, q, M, hq, hM, hinside, hrest⟩ :=
    hstep N S hN hsub hpos hfree hT hbudget
  refine ⟨a, q, M, hq, hM, hinside, ?_⟩
  dsimp only at hrest ⊢
  rw [count S a q M hq]
  exact hrest

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H2_R1_H2_R1
