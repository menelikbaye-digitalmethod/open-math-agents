import OMAReductions.R_Bugeaud08_problem_10_8_variants_exceptional_set_dimH_zero_R1_H1_R1

/-!
# Proof of `Bugeaud08.problem_10_8.variants.exceptional_set_dimH_zero.R1.H1.R1.H2`

If a set `A : Set ℝ` admits, for every `ε > 0`, a constant `C` and covers by at most
`C * 2 ^ (ε * n)` closed dyadic intervals of length `2 ^ (-n)` for every `n : ℕ`, then
for every positive `d : ℝ≥0` taking `ε = d` shows `μH[d] A ≤ ENNReal.ofReal C < ∞`,
hence `dimH A ≤ d`. Therefore `dimH A = 0`.
-/

open Filter Set MeasureTheory
open scoped Topology NNReal ENNReal MeasureTheory

private lemma ediam_dyadic_Icc (n : ℕ) (m : ℤ) :
    Metric.ediam (Icc ((m : ℝ) / 2 ^ n) (((m : ℝ) + 1) / 2 ^ n)) ≤
      ENNReal.ofReal ((2 : ℝ)⁻¹ ^ n) := by
  refine Metric.ediam_le fun x hx y hy => ?_
  rw [edist_dist, Real.dist_eq]
  apply ENNReal.ofReal_le_ofReal
  have hdiff : ((m : ℝ) + 1) / (2 : ℝ) ^ n - (m : ℝ) / (2 : ℝ) ^ n = (2 : ℝ)⁻¹ ^ n := by
    rw [← sub_div, show ((m : ℝ) + 1) - (m : ℝ) = 1 by ring, one_div, inv_pow]
  rw [abs_le]
  constructor <;> linarith [hx.1, hx.2, hy.1, hy.2, hdiff]

private lemma inv_two_pow_rpow_mul (d : ℝ) (n : ℕ) :
    (2 : ℝ) ^ (d * (n : ℝ)) * ((2 : ℝ)⁻¹ ^ n) ^ d = 1 := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  have h1 : ((2 : ℝ)⁻¹ ^ n) ^ d = ((2 : ℝ) ^ (d * (n : ℝ)))⁻¹ := by
    rw [← Real.rpow_natCast (2 : ℝ)⁻¹ n, ← Real.rpow_mul (by positivity),
      Real.inv_rpow h2.le, mul_comm (n : ℝ) d]
  rw [h1, mul_inv_cancel₀ (by positivity)]

theorem OMA.solution :
    OMA.R_Bugeaud08_problem_10_8_variants_exceptional_set_dimH_zero_R1_H1_R1.H2 := by
  intro A hA
  refine le_antisymm (dimH_le fun d hd => ?_) zero_le
  by_contra hpos
  have hd_pos : (0 : ℝ) < (d : ℝ) := by
    have h0 : d ≠ 0 := by
      intro h0
      subst h0
      exact hpos (by simp)
    exact NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr h0)
  obtain ⟨C, hC⟩ := hA (d : ℝ) hd_pos
  choose J hJcard hJcov using hC
  let r : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal ((2 : ℝ)⁻¹ ^ n)
  let t : (n : ℕ) → J n → Set ℝ :=
    fun n m => Icc ((m.1 : ℝ) / 2 ^ n) (((m.1 : ℝ) + 1) / 2 ^ n)
  have hr : Tendsto r atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ => (2 : ℝ)⁻¹ ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa only [r, ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal h0
  have ht : ∀ᶠ n in atTop, ∀ m : J n, Metric.ediam (t n m) ≤ r n :=
    Eventually.of_forall fun n m => ediam_dyadic_Icc n m.1
  have hcov : ∀ᶠ n in atTop, A ⊆ ⋃ m : J n, t n m :=
    Eventually.of_forall fun n ξ hξ => by
      obtain ⟨m, hm, hlo, hhi⟩ := hJcov n ξ hξ
      exact mem_iUnion.mpr ⟨⟨m, hm⟩, ⟨hlo, hhi⟩⟩
  have hμ : μH[(d : ℝ)] A ≤
      liminf (fun n => ∑ m : J n, Metric.ediam (t n m) ^ (d : ℝ)) atTop :=
    Measure.hausdorffMeasure_le_liminf_sum (d : ℝ) A r hr t ht hcov
  have hsum_le : ∀ n : ℕ,
      (∑ m : J n, Metric.ediam (t n m) ^ (d : ℝ)) ≤ ENNReal.ofReal C := by
    intro n
    calc
      (∑ m : J n, Metric.ediam (t n m) ^ (d : ℝ))
          ≤ ∑ _m : J n, (r n) ^ (d : ℝ) := by
            refine Finset.sum_le_sum fun m _ => ?_
            exact ENNReal.rpow_le_rpow (ediam_dyadic_Icc n m.1) (NNReal.coe_nonneg d)
      _ = ((J n).card : ℝ≥0∞) * (r n) ^ (d : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      _ = ENNReal.ofReal (((J n).card : ℝ) * ((2 : ℝ)⁻¹ ^ n) ^ (d : ℝ)) := by
            dsimp only [r]
            rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
              ENNReal.ofReal_rpow_of_nonneg (by positivity) (NNReal.coe_nonneg d)]
      _ ≤ ENNReal.ofReal C := by
            apply ENNReal.ofReal_le_ofReal
            calc
              ((J n).card : ℝ) * ((2 : ℝ)⁻¹ ^ n) ^ (d : ℝ)
                  ≤ (C * (2 : ℝ) ^ ((d : ℝ) * (n : ℝ))) * ((2 : ℝ)⁻¹ ^ n) ^ (d : ℝ) :=
                    mul_le_mul_of_nonneg_right (hJcard n) (by positivity)
              _ = C * ((2 : ℝ) ^ ((d : ℝ) * (n : ℝ)) * ((2 : ℝ)⁻¹ ^ n) ^ (d : ℝ)) := by ring
              _ = C := by rw [inv_two_pow_rpow_mul, mul_one]
  have hlim : liminf (fun n => ∑ m : J n, Metric.ediam (t n m) ^ (d : ℝ)) atTop ≤
      ENNReal.ofReal C :=
    liminf_le_of_frequently_le' (Eventually.of_forall hsum_le).frequently
  have hle_top : μH[(d : ℝ)] A ≤ ENNReal.ofReal C := hμ.trans hlim
  rw [hd] at hle_top
  exact ENNReal.ofReal_ne_top (top_le_iff.mp hle_top)
