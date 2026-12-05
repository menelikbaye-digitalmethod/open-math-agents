import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R13
import Mathlib
/-!
Erdős 142, step lower.R4.H1.R13.H2: a weighted Olivier theorem. If a_j ≥ 0 is nonincreasing
and the series of j ^ ε * a_j converges (ε ≥ 0), then j ^ (1 + ε) * a_j tends to 0.

Proof. For every m the block [m, 2m) has m terms, each with i ^ ε ≥ m ^ ε and a_i ≥ a_(2m), so
  m ^ (1 + ε) * a_(2m) = m * (m ^ ε * a_(2m)) ≤ ∑ i ∈ [m, 2m), i ^ ε * a_i,
and the right side is a difference of two partial sums of a convergent series, so it tends to 0.
For j ≥ 2 put m = j / 2 (rounded down): then 2m ≤ j ≤ 3m, hence
  j ^ (1 + ε) * a_j ≤ 3 ^ (1 + ε) * m ^ (1 + ε) * a_(2m) → 0.
(The case m = 0 of the block bound is 0 ≤ 0, because 1 + ε ≠ 0.)

The block technique is the one of the inline lemmas tendsto_nat_mul_of_antitone_summable
(ε = 0) of the reduction lower.R2 and square_tail (weight j) of lower.R1.H2.R4.
-/

namespace E142Olivier

open Filter
open scoped Topology

/-- The block [m, 2m) of the weighted series dominates m ^ (1 + ε) * a (2m). -/
lemma block_le {a : ℕ → ℝ} {ε : ℝ} (hε : 0 ≤ ε) (hn : ∀ j, 0 ≤ a j) (ha : Antitone a)
    (m : ℕ) :
    (m : ℝ) ^ (1 + ε) * a (2 * m) ≤ ∑ i ∈ Finset.Ico m (2 * m), (i : ℝ) ^ ε * a i := by
  have hsplit : (m : ℝ) ^ (1 + ε) = (m : ℝ) * (m : ℝ) ^ ε :=
    Real.rpow_one_add' (Nat.cast_nonneg m) (by linarith only [hε])
  calc (m : ℝ) ^ (1 + ε) * a (2 * m)
      = ∑ _i ∈ Finset.Ico m (2 * m), (m : ℝ) ^ ε * a (2 * m) := by
        rw [Finset.sum_const, Nat.card_Ico, hsplit, nsmul_eq_mul,
          show 2 * m - m = m by omega]
        ring
    _ ≤ ∑ i ∈ Finset.Ico m (2 * m), (i : ℝ) ^ ε * a i := by
        apply Finset.sum_le_sum
        intro i hi
        obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp hi
        exact mul_le_mul
          (Real.rpow_le_rpow (Nat.cast_nonneg m) (by exact_mod_cast hl) hε) (ha hu.le) (hn _)
          (Real.rpow_nonneg (Nat.cast_nonneg i) ε)

/-- The blocks [m, 2m) of a convergent series tend to zero. -/
lemma block_tendsto {b : ℕ → ℝ} (hs : Summable b) :
    Tendsto (fun m : ℕ => ∑ i ∈ Finset.Ico m (2 * m), b i) atTop (𝓝 0) := by
  have hdouble : Tendsto (fun m : ℕ => 2 * m) atTop atTop :=
    tendsto_atTop_atTop.mpr fun c => ⟨c, fun n h => by omega⟩
  have ht := (hs.tendsto_sum_tsum_nat.comp hdouble).sub hs.tendsto_sum_tsum_nat
  have htail (m : ℕ) := Finset.sum_Ico_eq_sub b (show m ≤ 2 * m by omega)
  simpa only [htail, Function.comp_apply, sub_self] using ht

end E142Olivier

open Filter
open scoped Topology

/-- Weighted Olivier theorem. -/
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R13.H2 := by
  intro a ε hε hn ha hs
  have hhalf : Tendsto (fun n : ℕ => n / 2) atTop atTop :=
    tendsto_atTop_atTop.mpr fun m => ⟨2 * m, fun n hn => by omega⟩
  have hbound : Tendsto (fun j : ℕ => (3 : ℝ) ^ (1 + ε) *
      ∑ i ∈ Finset.Ico (j / 2) (2 * (j / 2)), (i : ℝ) ^ ε * a i) atTop (𝓝 0) := by
    have h := ((E142Olivier.block_tendsto hs).comp hhalf).const_mul ((3 : ℝ) ^ (1 + ε))
    rw [mul_zero] at h
    exact h
  refine squeeze_zero' (Eventually.of_forall fun j =>
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg j) _) (hn j)) ?_ hbound
  filter_upwards [eventually_ge_atTop 2] with j hj
  have hm1 : (j : ℝ) ≤ 3 * ((j / 2 : ℕ) : ℝ) := by
    exact_mod_cast (show j ≤ 3 * (j / 2) by omega)
  have hm0 : (0 : ℝ) ≤ ((j / 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hpow : (j : ℝ) ^ (1 + ε) ≤ (3 : ℝ) ^ (1 + ε) * ((j / 2 : ℕ) : ℝ) ^ (1 + ε) := by
    rw [← Real.mul_rpow (by norm_num) hm0]
    exact Real.rpow_le_rpow (Nat.cast_nonneg j) hm1 (by linarith only [hε])
  have haj : a j ≤ a (2 * (j / 2)) := ha (by omega)
  have h3 : (0 : ℝ) ≤ (3 : ℝ) ^ (1 + ε) := Real.rpow_nonneg (by norm_num) _
  calc (j : ℝ) ^ (1 + ε) * a j
      ≤ ((3 : ℝ) ^ (1 + ε) * ((j / 2 : ℕ) : ℝ) ^ (1 + ε)) * a (2 * (j / 2)) :=
        mul_le_mul hpow haj (hn j) (mul_nonneg h3 (Real.rpow_nonneg hm0 _))
    _ = (3 : ℝ) ^ (1 + ε) * (((j / 2 : ℕ) : ℝ) ^ (1 + ε) * a (2 * (j / 2))) := by ring
    _ ≤ (3 : ℝ) ^ (1 + ε) * ∑ i ∈ Finset.Ico (j / 2) (2 * (j / 2)), (i : ℝ) ^ ε * a i :=
        mul_le_mul_of_nonneg_left (E142Olivier.block_le hε hn ha (j / 2)) h3
