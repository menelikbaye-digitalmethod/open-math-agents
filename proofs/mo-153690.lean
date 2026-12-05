import OMAStatements.S_mo_153690

open OMA.S_mo_153690
open Filter MeasureTheory

namespace DetectionProof

private theorem race_formula (win other s : ℝ) (h : 0 < win + other + s) :
    raceMoment win other s = win / (win + other + s) := by
  have harg (t : ℝ) :
      -(win * t) + (-(other * t) + -(s * t)) = -(win + other + s) * t := by ring
  unfold raceMoment
  simp_rw [mul_assoc, ← Real.exp_add, harg, integral_const_mul]
  rw [integral_exp_mul_Ioi (neg_neg_of_pos h)]
  simp only [mul_zero, Real.exp_zero]
  field_simp [h.ne']

private theorem joint_formula (arrival detection : ℝ) (ha : 0 ≤ arrival) (hd : 0 < detection)
    (s : ℝ) (hs : 0 ≤ s) (m k : ℕ) (hk : 0 < k) :
    jointMoment arrival detection s m k =
      (∏ i ∈ Finset.range m, arrival / (arrival + ((k + i : ℕ) : ℝ) * detection + s)) *
      (((k + m : ℕ) : ℝ) * detection /
        (arrival + ((k + m : ℕ) : ℝ) * detection + s)) := by
  have htot (e : ℕ) (he : 0 < e) : 0 < arrival + (e : ℝ) * detection + s :=
    add_pos_of_pos_of_nonneg
      (add_pos_of_nonneg_of_pos ha (mul_pos (Nat.cast_pos.mpr he) hd)) hs
  induction m generalizing k with
  | zero =>
    rw [jointMoment, race_formula _ _ _ (by linarith only [htot k hk])]
    simp only [Finset.range_zero, Finset.prod_empty, Nat.add_zero, one_mul]
    rw [add_comm ((k : ℝ) * detection) arrival]
  | succ m ih =>
    rw [jointMoment, race_formula _ _ _ (htot k hk), ih (k + 1) (Nat.zero_lt_succ k)]
    rw [Finset.prod_range_succ']
    simp only [Nat.add_zero]
    have hi (i : ℕ) : k + (i + 1) = (k + 1) + i := by omega
    have hprod : (∏ i ∈ Finset.range m,
        arrival / (arrival + ((k + (i + 1) : ℕ) : ℝ) * detection + s)) =
        ∏ i ∈ Finset.range m, arrival / (arrival + (((k + 1) + i : ℕ) : ℝ) * detection + s) := by
      apply Finset.prod_congr rfl
      intro i _
      rw [hi i]
    rw [hprod, hi m]
    ac_rfl

private theorem normalized (arrival detection : ℝ) (k : ℕ)
    (ha : 0 ≤ arrival) (hd : 0 < detection) (hk : 0 < k) :
    Tendsto (fun n => ∑ m ∈ Finset.range n, jointMoment arrival detection 0 m k)
      atTop (nhds 1) := by
  let ratio (i : ℕ) := arrival / (arrival + ((k + i : ℕ) : ℝ) * detection)
  let remaining (n : ℕ) := ∏ i ∈ Finset.range n, ratio i
  have hrate (i : ℕ) : 0 < ((k + i : ℕ) : ℝ) * detection :=
    mul_pos (Nat.cast_pos.mpr (by omega)) hd
  have hden (i : ℕ) : 0 < arrival + ((k + i : ℕ) : ℝ) * detection :=
    add_pos_of_nonneg_of_pos ha (hrate i)
  have hstep (n : ℕ) : jointMoment arrival detection 0 n k = remaining n - remaining (n + 1) := by
    rw [joint_formula arrival detection ha hd 0 le_rfl n k hk]
    simp only [add_zero]
    change remaining n * ((((k + n : ℕ) : ℝ) * detection) /
      (arrival + ((k + n : ℕ) : ℝ) * detection)) = remaining n - remaining (n + 1)
    conv_rhs => rw [show remaining (n + 1) = remaining n * ratio n from Finset.prod_range_succ _ _]
    have hfrac : (((k + n : ℕ) : ℝ) * detection) /
        (arrival + ((k + n : ℕ) : ℝ) * detection) = 1 - ratio n := by
      dsimp only [ratio]
      field_simp [(hden n).ne']
      ring
    rw [hfrac, mul_sub, mul_one]
  have hsum (n : ℕ) :
      (∑ m ∈ Finset.range n, jointMoment arrival detection 0 m k) = 1 - remaining n := by
    induction n with
    | zero => simp [remaining]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, hstep n]
      ring
  have hr₀ (i : ℕ) : 0 ≤ ratio i := div_nonneg ha (hden i).le
  have hr_lt : ratio 0 < 1 := (div_lt_one (hden 0)).2 (by linarith only [hrate 0])
  have hr_bound (i : ℕ) : ratio i ≤ ratio 0 := by
    apply div_le_div_of_nonneg_left ha (hden 0)
    apply add_le_add (le_refl arrival)
    apply mul_le_mul_of_nonneg_right _ hd.le
    exact_mod_cast (show k + 0 ≤ k + i by omega)
  have hremaining₀ (n : ℕ) : 0 ≤ remaining n := Finset.prod_nonneg fun i _ => hr₀ i
  have hremaining (n : ℕ) : remaining n ≤ ratio 0 ^ n := by
    calc
      _ ≤ ∏ _i ∈ Finset.range n, ratio 0 :=
        Finset.prod_le_prod (fun i _ => hr₀ i) (fun i _ => hr_bound i)
      _ = _ := by simp
  have hlim : Tendsto remaining atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_pow_atTop_nhds_zero_of_lt_one (hr₀ 0) hr_lt) hremaining₀ hremaining
  simp only [hsum]
  simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hlim

theorem solution : type_of% @OMA.S_mo_153690.main := by
  intro arrival detection k ha hd hk
  exact ⟨fun s m hs => joint_formula arrival detection ha hd s hs m k hk,
    normalized arrival detection k ha hd hk⟩

end DetectionProof

theorem OMA.solution : type_of% @OMA.S_mo_153690.main := DetectionProof.solution

