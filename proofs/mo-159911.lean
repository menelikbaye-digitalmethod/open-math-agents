import OMAStatements.S_mo_159911

open MeasureTheory Set

open OMA.S_mo_159911

namespace CoercivityCounterexample

theorem continuous_memLp_four {g : ℝ → ℝ} (h : Continuous g) (a b : ℝ) :
    MemLp g 4 (volume.restrict (Icc a b)) := by
  apply (integrable_norm_rpow_iff h.aestronglyMeasurable (by norm_num) (by norm_num)).1
  exact (h.norm.rpow_const (by intro x; right; norm_num)).integrableOn_Icc

theorem sobolev_of_deriv {f df : ℝ → ℝ} (a b : ℝ) (hd : ∀ x, HasDerivAt f (df x) x)
    (hdf : Continuous df) : SobolevDerivative a b f df := by
  have hf : Continuous f := continuous_iff_continuousAt.2 fun x => (hd x).continuousAt
  refine ⟨continuous_memLp_four hf a b, continuous_memLp_four hdf a b, fun t _ => ?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hdf.intervalIntegrable a t)]
  ring

def growth (m : ℕ) (t : ℝ) : ℝ := 1 + (t - 1) ^ (m + 1)

def growthDeriv (m : ℕ) (t : ℝ) : ℝ := ((m : ℝ) + 1) * (t - 1) ^ m

theorem continuous_growth (m : ℕ) : Continuous (growth m) := by
  unfold growth
  fun_prop

theorem continuous_growthDeriv (m : ℕ) : Continuous (growthDeriv m) := by
  unfold growthDeriv
  fun_prop

theorem growth_deriv (m : ℕ) (t : ℝ) : HasDerivAt (growth m) (growthDeriv m t) t := by
  have h := (((hasDerivAt_id t).sub_const (1 : ℝ)).pow (m + 1)).const_add (1 : ℝ)
  change HasDerivAt (fun x : ℝ => 1 + (x - 1) ^ (m + 1)) (growthDeriv m t) t
  simpa [growthDeriv] using h

theorem admissible_growth (m : ℕ) :
    Admissible (n := 2) 1 2 (fun _ => 1) (fun _ => 0) (growth m) (growthDeriv m) where
  matrixSobolev i j := sobolev_of_deriv 1 2 (fun t => hasDerivAt_const t ((1 : Mat 2) i j))
    continuous_const
  specialOrthogonal _ _ := Submonoid.one_mem _
  matrixLeft := rfl
  matrixRight := rfl
  scalarSobolev := sobolev_of_deriv 1 2 (growth_deriv m) (continuous_growthDeriv m)
  increasing := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
    have hp : 0 < t - 1 := sub_pos.mpr ht.1
    unfold growthDeriv
    positivity
  scalarLeft := by simp [growth, zero_pow (Nat.succ_ne_zero m)]
  scalarRight := by norm_num [growth]

theorem energy_bound (m : ℕ) :
    energy (n := 2) 1 2 (growth m) (growthDeriv m) (fun _ => 0) ≤
      80 * ((m : ℝ) + 1) ^ 2 := by
  let r : ℝ := (m : ℝ) + 1
  have hr : 1 ≤ r := le_add_of_nonneg_left (Nat.cast_nonneg m)
  have hzero : matrixSq (0 : Mat 2) = 0 := by simp [matrixSq]
  simp only [energy, hzero, add_zero]
  calc
    _ ≤ ∫ _ in (1 : ℝ)..2, 80 * r ^ 2 := by
      apply intervalIntegral.integral_mono_on (by norm_num)
      · exact ((continuous_growth m).pow 4 |>.mul
          (continuous_const.add ((continuous_growth m).pow 2 |>.mul
            ((continuous_growthDeriv m).pow 2)))).intervalIntegrable _ _
      · exact continuous_const.intervalIntegrable _ _
      intro t ht
      have hlow : 0 ≤ t - 1 := sub_nonneg.mpr ht.1
      have hhigh : t - 1 ≤ 1 := by linarith [ht.2]
      have hf0 : 0 ≤ growth m t := by unfold growth; positivity
      have hf2 : growth m t ≤ 2 := by unfold growth; linarith [show (t - 1) ^ (m + 1) ≤ 1 from pow_le_one₀ hlow hhigh]
      have hd0 : 0 ≤ growthDeriv m t := by unfold growthDeriv; positivity
      have hdr : growthDeriv m t ≤ r := by
        unfold growthDeriv
        exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hlow hhigh)
      have hsq : 1 ≤ r ^ 2 := by nlinarith
      calc
        _ ≤ (2 : ℝ) ^ 4 * (1 + 2 ^ 2 * r ^ 2) := by gcongr
        _ ≤ 80 * r ^ 2 := by nlinarith
    _ = _ := by norm_num [r, intervalIntegral.integral_const]

theorem scalar_norm_bound (m : ℕ) :
    ((m : ℝ) + 1) ^ 3 / 4 ≤ scalarSobolevFourth 1 2 (growth m) (growthDeriv m) := by
  let r : ℝ := (m : ℝ) + 1
  have hr : 0 < r := by dsimp [r]; positivity
  have hp : (∫ t in (1 : ℝ)..2, (growthDeriv m t) ^ 4) = r ^ 4 / (4 * (m : ℝ) + 1) := by
    change (∫ t in (1 : ℝ)..2, (r * (t - 1) ^ m) ^ 4) = _
    simp_rw [mul_pow, ← pow_mul]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_right (fun t : ℝ => t ^ (m * 4)), integral_pow]
    norm_num [Nat.cast_mul, mul_comm (m : ℝ) 4, div_eq_mul_inv]
  calc
    r ^ 3 / 4 = r ^ 4 / (4 * r) := by field_simp
    _ ≤ r ^ 4 / (4 * (m : ℝ) + 1) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      dsimp [r]
      linarith
    _ = ∫ t in (1 : ℝ)..2, (growthDeriv m t) ^ 4 := hp.symm
    _ ≤ scalarSobolevFourth 1 2 (growth m) (growthDeriv m) := by
      apply intervalIntegral.integral_mono_on (by norm_num)
      · exact ((continuous_growthDeriv m).pow 4).intervalIntegrable _ _
      · exact (((continuous_growth m).pow 4).add
          ((continuous_growthDeriv m).pow 4)).intervalIntegrable _ _
      · intro t _
        exact le_add_of_nonneg_left (by positivity)

end CoercivityCounterexample

open CoercivityCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_159911.main) := by
  intro h
  obtain ⟨γ, hγ, hcoercive⟩ := h 2 (by decide) 1 2 (by norm_num)
  obtain ⟨m, hm⟩ := exists_nat_gt (320 / γ)
  let r : ℝ := (m : ℝ) + 1
  have hr : 0 < r := by dsimp [r]; positivity
  have hlarge : 320 < γ * r := by
    have hmr : 320 / γ < r := by dsimp [r]; linarith
    simpa [mul_comm] using (div_lt_iff₀ hγ).1 hmr
  have hnonneg : 0 ≤ matrixSobolevFourth (n := 2) 1 2 (fun _ => 1) (fun _ => 0) :=
    intervalIntegral.integral_nonneg_of_forall (by norm_num) (fun _ => by positivity)
  have hineq : γ * (r ^ 3 / 4) ≤ 80 * r ^ 2 :=
    calc
      _ ≤ γ * (matrixSobolevFourth (n := 2) 1 2 (fun _ => 1) (fun _ => 0) +
          scalarSobolevFourth 1 2 (growth m) (growthDeriv m)) :=
        mul_le_mul_of_nonneg_left ((scalar_norm_bound m).trans (le_add_of_nonneg_left hnonneg)) hγ.le
      _ ≤ energy (n := 2) 1 2 (growth m) (growthDeriv m) (fun _ => 0) :=
        hcoercive _ _ _ _ (admissible_growth m)
      _ ≤ _ := energy_bound m
  have hcancel : (γ * r / 4) * r ^ 2 ≤ 80 * r ^ 2 := by
    calc
      _ = γ * (r ^ 3 / 4) := by ring
      _ ≤ _ := hineq
  have := (mul_le_mul_iff_left₀ (sq_pos_of_pos hr)).1 hcancel
  linarith
