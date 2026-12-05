import OMAStatements.S_mo_354723

open MeasureTheory Set intervalIntegral OMA.S_mo_354723

theorem OMA.solution : type_of% @OMA.S_mo_354723.main := by
  intro L hL ⟨C, hC⟩
  let m := min L 1 / 2
  have hm : 0 < m := by dsimp [m]; positivity
  have hm1 : m ≤ 1 := by dsimp [m]; linarith [min_le_right L 1]
  have hm3 : m ^ 3 < L := by
    have : m < L := by dsimp [m]; linarith [min_le_left L 1]
    have : m ^ 3 ≤ m := by nlinarith only [hm, hm1, sq_nonneg m]
    linarith
  let A := (L - m ^ 3) * m ^ 3
  have hA : 0 < A := mul_pos (sub_pos.mpr hm3) (pow_pos hm 3)
  obtain ⟨n, hn⟩ := exists_gt (max (2 * L + 2) (m + 4 * C / A))
  have hnb : 2 * L + 2 < n := (le_max_left _ _).trans_lt hn
  have hnc : m + 4 * C / A < n := (le_max_right _ _).trans_lt hn
  have hn1 : 1 ≤ n := by linarith
  have hn3 : n ≤ n ^ 3 := le_self_pow₀ hn1 (by decide)
  have hnm : 0 < n ^ 3 - m ^ 3 := by linarith
  let s := (L - m ^ 3) / (n ^ 3 - m ^ 3)
  have hs0 : 0 < s := div_pos (sub_pos.mpr hm3) hnm
  have hs2 : s ≤ 1 / 2 := (div_le_iff₀ hnm).mpr (by linarith [pow_pos hm 3])
  have hs1 : s ≤ 1 := by linarith
  have he : s * (n ^ 3 - m ^ 3) = L - m ^ 3 := div_mul_cancel₀ _ hnm.ne'
  let y (x : ℝ) := if x ≤ s then n⁻¹ else m⁻¹
  have hpow (p : ℕ) : (fun x => 1 / y x ^ p) = fun x => if x ≤ s then n ^ p else m ^ p := by
    ext x; dsimp [y]; split_ifs <;> simp
  have lint (a b z : ℝ) (hz : 0 ≤ z) (hzs : z ≤ s) :
      IntervalIntegrable (fun x => if x ≤ s then a else b) volume 0 z ∧
      (∫ x in (0 : ℝ)..z, if x ≤ s then a else b) = z * a := by
    have eq : EqOn (fun x => if x ≤ s then a else b) (fun _ => a) (Icc 0 z) :=
      fun x hx => if_pos (hx.2.trans hzs)
    exact ⟨intervalIntegrable_const.congr (by rw [uIoc_of_le hz]; exact eq.symm.mono Ioc_subset_Icc_self),
      by rw [integral_congr (by simpa [uIcc_of_le hz] using eq), intervalIntegral.integral_const, sub_zero, smul_eq_mul]⟩
  have rint (a b z : ℝ) (hsz : s ≤ z) :
      IntervalIntegrable (fun x => if x ≤ s then a else b) volume s z ∧
      (∫ x in s..z, if x ≤ s then a else b) = (z - s) * b := by
    have eq : EqOn (fun x => if x ≤ s then a else b) (fun _ => b) (Ioc s z) :=
      fun x hx => if_neg hx.1.not_ge
    exact ⟨intervalIntegrable_const.congr (by simpa [uIoc_of_le hsz] using eq.symm),
      by rw [integral_congr_uIoo (by simpa [uIoo_of_le hsz] using eq.mono Ioo_subset_Ioc_self),
        intervalIntegral.integral_const, smul_eq_mul]⟩
  have aint (a b z : ℝ) (hsz : s ≤ z) :
      (∫ x in (0 : ℝ)..z, if x ≤ s then a else b) = s * a + (z - s) * b := by
    rw [← integral_add_adjacent_intervals (lint a b s hs0.le le_rfl).1 (rint a b z hsz).1,
      (lint a b s hs0.le le_rfl).2, (rint a b z hsz).2]
  have hadm : Admissible L y := by
    refine ⟨fun x _ => by dsimp [y]; split_ifs <;> positivity, ?_, ?_, ?_⟩
    · rw [hpow]; exact (lint _ _ s hs0.le le_rfl).1.trans (rint _ _ 1 hs1).1
    · rw [hpow]; exact (lint _ _ s hs0.le le_rfl).1.trans (rint _ _ 1 hs1).1
    · rw [hpow, aint _ _ 1 hs1]; linarith
  have hbd : J y ≤ C := hC ⟨y, hadm, rfl⟩
  let D := n ^ 3 * m ^ 3 * (n - m)
  let F (z : ℝ) := (∫ x in (0 : ℝ)..1, if x ≤ s then n ^ 3 else m ^ 3) *
      (∫ x in (0 : ℝ)..z, if x ≤ s then n ^ 4 else m ^ 4) -
    (∫ x in (0 : ℝ)..z, if x ≤ s then n ^ 3 else m ^ 3) *
      (∫ x in (0 : ℝ)..1, if x ≤ s then n ^ 4 else m ^ 4)
  have hL : EqOn F (fun z => ((1 - s) * D) * z) (Icc 0 s) := fun z hz => by
    dsimp [F, D]; rw [aint _ _ 1 hs1, aint _ _ 1 hs1, (lint _ _ z hz.1 hz.2).2, (lint _ _ z hz.1 hz.2).2]; ring
  have hR : EqOn F (fun z => (s * D) * (1 - z)) (Icc s 1) := fun z hz => by
    dsimp [F, D]; rw [aint _ _ 1 hs1, aint _ _ 1 hs1, aint _ _ z hz.1, aint _ _ z hz.1]; ring
  have hli : IntervalIntegrable F volume 0 s :=
    ((continuous_const.mul continuous_id).intervalIntegrable ..).congr
      (by rw [uIoc_of_le hs0.le]; exact hL.symm.mono Ioc_subset_Icc_self)
  have hri : IntervalIntegrable F volume s 1 :=
    ((continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable ..).congr
      (by rw [uIoc_of_le hs1]; exact hR.symm.mono Ioc_subset_Icc_self)
  have hJ : J y = s * (1 - s) / 2 * D := by
    have h1 : (∫ z in (0 : ℝ)..s, F z) = ((1 - s) * D) * (s ^ 2 / 2) := by
      rw [integral_congr (by simpa only [uIcc_of_le hs0.le] using hL), intervalIntegral.integral_const_mul, integral_id]; ring
    have h2 : (∫ z in s..1, F z) = (s * D) * ((1 - s) - (1 ^ 2 - s ^ 2) / 2) := by
      rw [integral_congr (by simpa only [uIcc_of_le hs1] using hR), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub (f := fun _ => (1 : ℝ)) (g := fun x => x)
          intervalIntegrable_const (continuous_id.intervalIntegrable ..),
        intervalIntegral.integral_const, integral_id, smul_eq_mul, mul_one]
    have h3 : J y = ∫ z in (0 : ℝ)..1, F z := by
      unfold J; refine integral_congr fun z _ => ?_; dsimp [F]; simp only [hpow 3, hpow 4]
    rw [h3, ← integral_add_adjacent_intervals hli hri, h1, h2]; ring
  rw [hJ] at hbd
  have hlt : 4 * C < (n - m) * A := (div_lt_iff₀ hA).mp (by linarith)
  have hsn : L - m ^ 3 ≤ s * n ^ 3 := by linarith [he, mul_nonneg hs0.le (pow_nonneg hm.le 3)]
  have hlow : (L - m ^ 3) * (1 / 2) * m ^ 3 * (n - m) / 2 ≤ s * (1 - s) / 2 * D := by
    have : (L - m ^ 3) * (1 / 2) * m ^ 3 * (n - m) / 2 ≤ (s * n ^ 3) * (1 - s) * m ^ 3 * (n - m) / 2 := by
      gcongr <;> linarith
    dsimp [D]; linarith
  dsimp [A] at hlt; nlinarith only [hlow, hlt, hbd]
