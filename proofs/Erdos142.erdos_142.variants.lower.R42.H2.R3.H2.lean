import OMAReductions.R_Erdos142_erdos_142_variants_lower_R42_H2_R3

-- Step Erdos142.erdos_142.variants.lower.R42.H2.R3.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R42.H2.R3
-- Credit: @dogaozden

namespace ODStep_Erdos142_erdos_142_variants_lower_R42_H2_R3_H2

open EuclideanGeometry 
open scoped BigOperators Classical

/-! Opus-D (@dogaozden): Olivier's theorem: antitone summable u ⇒ n u(n) → 0. -/

private lemma od_olivier (u : ℕ → ℝ) (hu : Antitone u) (h0 : ∀ j, 0 ≤ u j) (hs : Summable u) :
    Filter.Tendsto (fun j : ℕ => (j : ℝ) * u j) Filter.atTop (nhds 0) := by
  have hS : Filter.Tendsto (fun n => ∑ i ∈ Finset.range n, u i) Filter.atTop (nhds (∑' i, u i)) :=
    hs.hasSum.tendsto_sum_nat
  have hdiv : Filter.Tendsto (fun m : ℕ => m / 2) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b => ⟨2 * b, fun a ha => by omega⟩
  have hD : Filter.Tendsto (fun m : ℕ => 2 * (∑ i ∈ Finset.range m, u i
      - ∑ i ∈ Finset.range (m / 2), u i)) Filter.atTop (nhds 0) := by
    have := (hS.sub (hS.comp hdiv)).const_mul 2
    simpa [Function.comp_def, sub_self] using this
  refine squeeze_zero (fun m => mul_nonneg (Nat.cast_nonneg m) (h0 m)) (fun m => ?_) hD
  have hsub : ∑ i ∈ Finset.range m, u i - ∑ i ∈ Finset.range (m / 2), u i
      = ∑ i ∈ Finset.Ico (m / 2) m, u i := (Finset.sum_Ico_eq_sub u (Nat.div_le_self m 2)).symm
  rw [hsub]
  have hcard : ((Finset.Ico (m / 2) m).card : ℝ) * u m ≤ ∑ i ∈ Finset.Ico (m / 2) m, u i := by
    have := Finset.card_nsmul_le_sum (Finset.Ico (m / 2) m) u (u m)
      (fun i hi => hu (Finset.mem_Ico.mp hi).2.le)
    simpa [nsmul_eq_mul] using this
  rw [Nat.card_Ico] at hcard
  have hkm : m ≤ 2 * (m - m / 2) := by omega
  have hm : (m : ℝ) ≤ 2 * ((m - m / 2 : ℕ) : ℝ) := by exact_mod_cast hkm
  have hum := h0 m
  nlinarith

theorem leaf : OMA.R_Erdos142_erdos_142_variants_lower_R42_H2_R3.H2 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R42_H2_R3.H2
  rintro a h0 ha ⟨C, hC⟩ ε hε
  have hs : Summable a := summable_of_sum_range_le h0 hC
  have ht := od_olivier a ha h0 hs
  filter_upwards [(tendsto_order.1 ht).2 ε hε] with j hj
  exact hj.le

end ODStep_Erdos142_erdos_142_variants_lower_R42_H2_R3_H2

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R42_H2_R3.H2 := ODStep_Erdos142_erdos_142_variants_lower_R42_H2_R3_H2.leaf
