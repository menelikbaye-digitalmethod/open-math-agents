import OMAReductions.R_Erdos142_erdos_142_variants_lower_R41_H2_R1

namespace OMA.R_Erdos142_erdos_142_variants_lower_R41_H2_R1_H1_R2

open Erdos142 Real Filter

/-- A density threshold for progression-free sets in cyclic groups of dyadic order. -/
def H1 : Prop :=
  ∃ e : ℝ, 0 < e ∧ ∀ k : ℕ, 11 ≤ k →
    ∀ᶠ j : ℕ in atTop, ∀ A : Finset (ZMod (2 * 2 ^ j)),
      (A : Set (ZMod (2 * 2 ^ j))).IsAPOfLengthFree k →
      (A.card : ℝ) / (2 * 2 ^ j) ≤ (j : ℝ) ^ (-1 - e)

/-- Embed an interval extremizer into half of a cyclic group.
All consecutive differences then lie strictly between minus and plus half the modulus,
so congruent consecutive differences are equal as integers. -/
def H2 : Prop :=
  ∀ k j : ℕ, 11 ≤ k → ∃ A : Finset (ZMod (2 * 2 ^ j)),
    (A : Set (ZMod (2 * 2 ^ j))).IsAPOfLengthFree k ∧ r k (2 ^ j) ≤ A.card

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R41_H2_R1.H1 := by
  rintro ⟨e, he, threshold⟩ embed
  refine ⟨e / 2, by linarith, ?_⟩
  intro k hk
  have hp := Real.summable_nat_rpow.mpr (show -1 - e / 2 < -1 by linarith)
  apply Summable.of_norm_bounded_eventually_nat (hp.mul_left 2)
  filter_upwards [threshold k hk, eventually_gt_atTop (0 : ℕ)] with j bound hj
  obtain ⟨A, hfree, hcard⟩ := embed k j hk
  have hd := bound A hfree
  have hle : (r k (2 ^ j) : ℝ) ≤ A.card := by exact_mod_cast hcard
  have htwo : (0 : ℝ) < 2 ^ j := by positivity
  have hden : (r k (2 ^ j) : ℝ) / 2 ^ j ≤ 2 * (j : ℝ) ^ (-1 - e) := by
    apply (div_le_iff₀ htwo).mpr
    exact hle.trans (by linarith only [(div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) htwo)).mp hd])
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc
    _ ≤ (j : ℝ) ^ (e / 2) * (2 * (j : ℝ) ^ (-1 - e)) :=
      mul_le_mul_of_nonneg_left hden (by positivity)
    _ = 2 * ((j : ℝ) ^ (e / 2) * (j : ℝ) ^ (-1 - e)) := by ring
    _ = _ := by
      rw [← Real.rpow_add (by exact_mod_cast hj : (0 : ℝ) < j)]
      congr 2
      ring

end OMA.R_Erdos142_erdos_142_variants_lower_R41_H2_R1_H1_R2
