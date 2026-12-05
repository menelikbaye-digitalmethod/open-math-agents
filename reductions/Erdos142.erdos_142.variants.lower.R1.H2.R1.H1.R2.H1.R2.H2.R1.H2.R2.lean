import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H1_R2_H2_R1
import Mathlib

/-!
H1 converts a log-log budget on an interval of length at least two into
the exact natural-ceiling double-exponential threshold. H2 uses this
integer input budget in the cyclic-to-integer halving density increment.
Main applies H1. Constants, interval and density assumptions, the spectral
premise, progression containment, halved logarithmic density and output
log-log loss are preserved. The density-increment core remains open.
-/
-- Credit: @weed1231

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H1_R2_H2_R1_H2_R2
open Filter Real Finset

def H1 : Prop :=
  ∀ (N : ℕ) (x : ℝ), 2 ≤ N →
    (x ≤ Real.log (Real.log (N : ℝ)) ↔ ⌈Real.exp (Real.exp x)⌉₊ ≤ N)

def H2 : Prop :=
  ∃ D L₀ T₀ : ℝ, 0 < D ∧ ∀ (N : ℕ) (S : Finset ℕ),
    2 ≤ N → S ⊆ Finset.Icc 1 N → 0 < S.card →
    let p := max 2 (Real.log (2 * (N : ℝ) / (S.card : ℝ)))
    T₀ < p → ⌈Real.exp (Real.exp (L₀ * Real.sqrt p))⌉₊ ≤ N →
    (∃ (q : ℕ) (_ : Fact q.Prime), 2 * N < q ∧ q ≤ 4 * N ∧
      let E : Finset (ZMod q) := S.image (fun x : ℕ => (x : ZMod q))
      let δ : ℝ := (E.card : ℝ) / (q : ℝ)
      let f : ZMod q → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - δ
      (q : ℝ) ^ 5 * (δ ^ 5 / 10) ^ 16 ≤
        ∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ∑ h₃ : ZMod q, ∑ h₄ : ZMod q, ∑ x : ZMod q,
          (f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂)) *
          (f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃)) *
          ((f (x + h₄) * f (x + h₁ + h₄) * f (x + h₂ + h₄) * f (x + h₁ + h₂ + h₄)) *
          (f (x + h₃ + h₄) * f (x + h₁ + h₃ + h₄) * f (x + h₂ + h₃ + h₄) * f (x + h₁ + h₂ + h₃ + h₄)))) →
    ∃ a r M : ℕ, 0 < r ∧ 2 ≤ M ∧
      (∀ i ∈ Finset.Icc 1 M, a + (i - 1) * r ∈ Finset.Icc 1 N) ∧
      let U := ((Finset.Icc 1 M).image (fun i => a + (i - 1) * r)) ∩ S
      let p' := max 2 (Real.log (2 * (M : ℝ) / (U.card : ℝ)))
      0 < U.card ∧ p' ≤ p / 2 ∧
        Real.log (Real.log (N : ℝ)) ≤ Real.log (Real.log (M : ℝ)) + D * Real.sqrt p

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H1_R2_H2_R1.H2 := by
  intro bridge core
  obtain ⟨D, L, T, hD, hstep⟩ := core
  refine ⟨D, L, T, hD, ?_⟩
  intro N S hN hsub hpos
  dsimp only
  intro hT hbudget hspectral
  exact hstep N S hN hsub hpos hT ((bridge N _ hN).mp hbudget) hspectral

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H1_R2_H2_R1_H2_R2
