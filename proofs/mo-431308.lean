import OMAStatements.S_mo_431308
import Mathlib

/-!
Proof of mo-431308. The box kernel `k_n = (n+1) · 1_{[0, 1/(n+1))}` has integral `1` and
`L¹` norm `1` over `[0, 1)`, and its tail beyond `δ` vanishes as soon as `δ ≥ 1/(n+1)`. Any
`δ_n > n^(-c)` (`c = 1/2`) eventually exceeds `1/(n+1)`, so the tails are eventually zero.
-/

open OMA.S_mo_431308 MeasureTheory Set Filter Topology

namespace OMA.P_mo_431308

noncomputable def k (n : ℕ) (t : ℝ) : ℂ :=
  (Iio (1 / ((n : ℝ) + 1))).indicator (fun _ => ((n : ℂ) + 1)) t

theorem tail_zero (n : ℕ) (δ : ℝ) (h : 1 / ((n : ℝ) + 1) ≤ δ) : tail k n δ = 0 := by
  unfold tail
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro t ht
  obtain ⟨⟨h0, _⟩, hd, _⟩ := ht
  rw [abs_of_nonneg h0] at hd
  simp only [k, indicator, mem_Iio]
  rw [if_neg (by linarith)]
  simp

theorem integral_k (n : ℕ) : (∫ t in Ico (0 : ℝ) 1, k n t) = 1 := by
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hle : 1 / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one hpos]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  unfold k
  rw [integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
    setIntegral_const]
  have hset : Iio (1 / ((n : ℝ) + 1)) ∩ Ico 0 1 = Ico 0 (1 / ((n : ℝ) + 1)) := by
    ext t; simp only [mem_inter_iff, mem_Iio, mem_Ico]; constructor
    · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2, h1, by linarith⟩
  rw [Measure.real, hset, Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal (by positivity)]
  rw [Complex.real_smul]
  push_cast
  field_simp

theorem norm_k (n : ℕ) : (∫ t in Ico (0 : ℝ) 1, ‖k n t‖) = 1 := by
  have h : ∀ t, ‖k n t‖ = (Iio (1 / ((n : ℝ) + 1))).indicator (fun _ => ((n : ℝ) + 1)) t := by
    intro t
    simp only [k, indicator]
    split_ifs
    · rw [show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
    · simp
  simp_rw [h]
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hle : 1 / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one hpos]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  rw [integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
    setIntegral_const]
  have hset : Iio (1 / ((n : ℝ) + 1)) ∩ Ico 0 1 = Ico 0 (1 / ((n : ℝ) + 1)) := by
    ext t; simp only [mem_inter_iff, mem_Iio, mem_Ico]; constructor
    · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2, h1, by linarith⟩
  rw [Measure.real, hset, Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul]
  field_simp

theorem integrable_k (n : ℕ) : IntegrableOn (k n) (Ico (0 : ℝ) 1) := by
  unfold k
  exact (integrableOn_const (by simp)).indicator measurableSet_Iio

end OMA.P_mo_431308

open OMA.P_mo_431308 in
theorem OMA.solution : type_of% @OMA.S_mo_431308.main := by
  refine ⟨k, 1 / 2, ⟨integrable_k, integral_k, ⟨1, fun n => (norm_k n).le⟩, ?_⟩,
    ⟨by norm_num, by norm_num⟩, ?_⟩
  · intro δ hδ
    have hδ0 : 0 < δ := hδ.1
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop N] with n hn
    symm
    apply tail_zero
    rw [div_le_iff₀ (by positivity)]
    have : 1 / δ < (n : ℝ) + 1 := by
      have : (N : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    rw [div_lt_iff₀ hδ0] at this
    linarith
  · intro δ hδ
    apply tendsto_const_nhds.congr'
    filter_upwards [hδ, eventually_ge_atTop 1] with n hn hn1
    symm
    apply tail_zero
    have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have hsq : (n : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) + 1 := by
      calc (n : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
        _ = n := Real.rpow_one _
        _ ≤ n + 1 := by linarith
    have hpos : 0 < (n : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
    calc 1 / ((n : ℝ) + 1) ≤ 1 / (n : ℝ) ^ (1 / 2 : ℝ) :=
          one_div_le_one_div_of_le hpos hsq
      _ ≤ δ n := hn.1.le
