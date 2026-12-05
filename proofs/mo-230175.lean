import OMAStatements.S_mo_230175

namespace OMA.P_mo_230175

open MeasureTheory

private lemma rpow_le_linear {α x : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hx : 0 ≤ x) :
    x ^ α ≤ 1 + α * (x - 1) := by
  have h := Real.geom_mean_le_arith_mean2_weighted hα0 (sub_nonneg.mpr hα1) hx zero_le_one (by ring)
  simp only [Real.one_rpow, mul_one] at h
  linarith

private lemma rpow_neg_anti {r x y : ℝ} (hr : 0 ≤ r) (hx : 0 < x) (hxy : x ≤ y) :
    y ^ (-r) ≤ x ^ (-r) := by
  rw [Real.rpow_neg hx.le, Real.rpow_neg (hx.trans_le hxy).le]
  exact inv_anti₀ (Real.rpow_pos_of_pos hx r) (Real.rpow_le_rpow hx.le hxy hr)

private lemma integrand_eq {a b n α : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbn : b ≤ n) :
    ∫ x in a..b, (1 / (x ^ (1 - α) * (n - x) ^ α)) =
      ∫ x in a..b, (x ^ (α - 1) * (n - x) ^ (-α)) := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
    ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
  rw [show α - 1 = -(1 - α) by ring, Real.rpow_neg (by linarith [hx.1]),
    Real.rpow_neg (by linarith [hx.2])]; ring

private lemma integral_Ioo_le {a b : ℝ} {u v : ℝ → ℝ} (hab : a ≤ b)
    (hu : IntervalIntegrable u volume a b) (hv : IntervalIntegrable v volume a b)
    (h : ∀ x ∈ Set.Ioo a b, u x ≤ v x) : ∫ x in a..b, u x ≤ ∫ x in a..b, v x := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
    ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
  exact setIntegral_mono_on (hu.1.mono_set Set.Ioo_subset_Ioc_self)
    (hv.1.mono_set Set.Ioo_subset_Ioc_self) measurableSet_Ioo h

private lemma term_le_telescope {n j : ℕ} (hn : 2 ≤ n) (hj2 : 2 ≤ j) (hjn : j ≤ n)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1 / 2) :
    ((((j : ℝ) - 1) ^ (-α) - (j : ℝ) ^ (-α)) *
        ((((n : ℝ) - j + 1) ^ (1 - α) - ((n : ℝ) - j) ^ (1 - α)) / (1 - α))) ≤
      (((n : ℝ) - ((j : ℝ) - 1)) ^ (1 - α) / ((j : ℝ) - 1) ^ α -
        ((n : ℝ) - j) ^ (1 - α) / (j : ℝ) ^ α) /
        ((n : ℝ) ^ α * ((n : ℝ) - 1) ^ (1 - α)) := by
  have h1mα : 0 < 1 - α := by linarith
  have hj2' : (2 : ℝ) ≤ j := by exact_mod_cast hj2
  have hn2' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hjn' : (j : ℝ) ≤ n := by exact_mod_cast hjn
  have hj1 : (0 : ℝ) < (j : ℝ) - 1 := by linarith
  have hj : (0 : ℝ) < j := by linarith
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hnj : (0 : ℝ) ≤ (n : ℝ) - j := by linarith
  have hy : (0 : ℝ) < (n : ℝ) - j + 1 := by linarith
  set A : ℝ := ((j : ℝ) - 1) ^ (-α)
  set B : ℝ := (j : ℝ) ^ (-α)
  set C : ℝ := ((n : ℝ) - j + 1) ^ (1 - α)
  set D : ℝ := ((n : ℝ) - j) ^ (1 - α)
  have hB : 0 < B := Real.rpow_pos_of_pos hj _
  have hC : 0 < C := Real.rpow_pos_of_pos hy _
  have hAB : 0 ≤ A - B := sub_nonneg.mpr (rpow_neg_anti hα0.le hj1 (by linarith))
  have hCD : 0 ≤ C - D := sub_nonneg.mpr (Real.rpow_le_rpow hnj (by linarith) h1mα.le)
  have hB_bd : ((j : ℝ) - 1) * (A - B) ≤ α * B := by
    have hdiv : A / B = ((j : ℝ) / ((j : ℝ) - 1)) ^ α := by
      rw [Real.div_rpow hj.le hj1.le, show A = (((j : ℝ) - 1) ^ α)⁻¹ from Real.rpow_neg hj1.le α,
        show B = ((j : ℝ) ^ α)⁻¹ from Real.rpow_neg hj.le α]; field_simp
    have h1 := rpow_le_linear hα0.le (by linarith) (div_nonneg hj.le hj1.le)
    rw [← hdiv, div_le_iff₀ hB] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hj1.le
    have h3 : ((j : ℝ) - 1) * ((1 + α * ((j : ℝ) / ((j : ℝ) - 1) - 1)) * B) =
        ((j : ℝ) - 1) * B + α * B := by field_simp; ring
    linarith
  have hC_bd : ((n : ℝ) - j + 1 - α) * (C - D) ≤ (1 - α) * C := by
    set y : ℝ := (n : ℝ) - j + 1
    set t : ℝ := ((n : ℝ) - j) / y
    have ht0 : 0 ≤ t := div_nonneg hnj hy.le
    have hDC : D / C = t ^ (1 - α) := (Real.div_rpow hnj hy.le (1 - α)).symm
    have hprod : t ≤ (1 + α * (t - 1)) * (D / C) := by
      have hmul := mul_le_mul_of_nonneg_right (rpow_le_linear hα0.le (by linarith) ht0)
        (Real.rpow_nonneg ht0 (1 - α))
      rw [← hDC] at hmul
      refine le_trans ?_ hmul
      rcases eq_or_lt_of_le ht0 with ht | ht
      · rw [← ht, Real.zero_rpow hα0.ne', zero_mul]
      · rw [hDC, ← Real.rpow_add ht, add_sub_cancel, Real.rpow_one]
    have hmul := mul_le_mul_of_nonneg_left (show (1 + α * (t - 1)) * (1 - D / C) ≤ (1 - α) * (1 - t) by linarith)
      (mul_pos hy hC).le
    have hL : y * C * ((1 + α * (t - 1)) * (1 - D / C)) = (y - α) * (C - D) := by
      dsimp only [t, y]; field_simp; ring
    have hR : y * C * ((1 - α) * (1 - t)) = (1 - α) * C := by
      dsimp only [t, y]; field_simp; ring
    linarith
  have hAMGM : (n : ℝ) ^ α * ((n : ℝ) - 1) ^ (1 - α) ≤ (n : ℝ) - α := by
    have h := Real.geom_mean_le_arith_mean2_weighted hα0.le h1mα.le (by linarith : (0 : ℝ) ≤ n) hn1.le (by ring)
    linarith
  have hstep : ((n : ℝ) ^ α * ((n : ℝ) - 1) ^ (1 - α)) * ((A - B) * (C - D)) ≤
      (1 - α) * (A * C - B * D) := by
    have h1 := mul_le_mul_of_nonneg_left hC_bd hAB
    have h2 := mul_le_mul_of_nonneg_right
      (hB_bd.trans (mul_le_mul_of_nonneg_right (show α ≤ 1 - α by linarith) hB.le)) hCD
    have h3 := mul_le_mul_of_nonneg_right hAMGM (mul_nonneg hAB hCD)
    linarith
  have hden : 0 < (n : ℝ) ^ α * ((n : ℝ) - 1) ^ (1 - α) :=
    mul_pos (Real.rpow_pos_of_pos (by linarith) _) (Real.rpow_pos_of_pos hn1 _)
  rw [show ((n : ℝ) - ((j : ℝ) - 1)) ^ (1 - α) / ((j : ℝ) - 1) ^ α -
      ((n : ℝ) - j) ^ (1 - α) / (j : ℝ) ^ α = A * C - B * D by
    rw [show (n : ℝ) - ((j : ℝ) - 1) = (n : ℝ) - j + 1 by ring,
      show A = (((j : ℝ) - 1) ^ α)⁻¹ from Real.rpow_neg hj1.le α,
      show B = ((j : ℝ) ^ α)⁻¹ from Real.rpow_neg hj.le α]; ring,
    le_div_iff₀ hden]
  have hdiv := div_le_div_of_nonneg_right hstep h1mα.le
  rw [mul_div_cancel_left₀ _ h1mα.ne'] at hdiv
  calc (A - B) * ((C - D) / (1 - α)) * ((n : ℝ) ^ α * ((n : ℝ) - 1) ^ (1 - α))
      = (n : ℝ) ^ α * ((n : ℝ) - 1) ^ (1 - α) * ((A - B) * (C - D)) / (1 - α) := by ring
    _ ≤ A * C - B * D := hdiv

private lemma chebyshev_piece {n j : ℕ} (hj2 : 2 ≤ j) (hjn : j ≤ n)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∫ x in ((j : ℝ) - 1)..(j : ℝ), (1 / (x ^ (1 - α) * ((n : ℝ) - x) ^ α)) ≤
      (((j : ℝ) ^ α - ((j : ℝ) - 1) ^ α) / α) *
        ((((n : ℝ) - j + 1) ^ (1 - α) - ((n : ℝ) - j) ^ (1 - α)) / (1 - α)) := by
  have hj2' : (2 : ℝ) ≤ j := by exact_mod_cast hj2
  have hjn' : (j : ℝ) ≤ n := by exact_mod_cast hjn
  have hj1 : (0 : ℝ) < (j : ℝ) - 1 := by linarith
  set a : ℝ := (j : ℝ) - 1
  set b : ℝ := (j : ℝ)
  have hab : a < b := by dsimp [a, b]; linarith
  let f : ℝ → ℝ := fun x => x ^ (α - 1)
  let g : ℝ → ℝ := fun x => ((n : ℝ) - x) ^ (-α)
  have hf_int : ∫ x in a..b, f x = (b ^ α - a ^ α) / α := by
    simpa [f, sub_add_cancel] using integral_rpow (a := a) (b := b) (r := α - 1) (Or.inl (by linarith))
  have hg_int : ∫ x in a..b, g x =
      (((n : ℝ) - a) ^ (1 - α) - ((n : ℝ) - b) ^ (1 - α)) / (1 - α) := by
    have hcomp := intervalIntegral.integral_comp_sub_left (fun u => u ^ (-α)) (n : ℝ) (a := a) (b := b)
    have hr := integral_rpow (a := (n : ℝ) - b) (b := (n : ℝ) - a) (r := -α) (Or.inl (by linarith))
    rw [show -α + 1 = 1 - α by ring] at hr
    simpa [g] using hcomp.trans hr
  have hf_cont : ContinuousOn f (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab.le]
    intro x hx
    exact (Real.continuousAt_rpow_const x (α - 1) (Or.inl (by linarith [hx.1]))).continuousWithinAt
  have hf_ii : IntervalIntegrable f volume a b := hf_cont.intervalIntegrable
  have hg_ii : IntervalIntegrable g volume a b := by
    simpa [g, sub_sub_cancel] using
      (intervalIntegral.intervalIntegrable_rpow' (a := (n : ℝ) - a) (b := (n : ℝ) - b)
        (by linarith : -1 < -α)).comp_sub_left (n : ℝ)
  have hfg_ii : IntervalIntegrable (fun x => f x * g x) volume a b := by
    simpa [mul_comm] using hg_ii.continuousOn_mul hf_cont
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ => x ^ α)
    (fun x => α * x ^ (α - 1)) hab
    (fun x hx => (Real.continuousAt_rpow_const x α (Or.inl (by linarith [hx.1]))).continuousWithinAt)
    (fun x hx => Real.hasDerivAt_rpow_const (Or.inl (by linarith [hx.1])))
  set fbar : ℝ := (b ^ α - a ^ α) / α
  have hfc : f c = fbar := by
    have hba : b - a = 1 := by dsimp [a, b]; ring
    rw [hba, div_one] at hslope
    exact (eq_div_iff hα0.ne').mpr (by linarith)
  have hle : ∫ x in a..b, f x * g x ≤ ∫ x in a..b, (fbar * g x + g c * (f x - fbar)) := by
    refine integral_Ioo_le hab.le hfg_ii
      ((hg_ii.const_mul fbar).add ((hf_ii.sub intervalIntegrable_const).const_mul (g c))) fun x hx => ?_
    have hmono : (f x - f c) * (g x - g c) ≤ 0 := by
      have hf_anti : ∀ u v : ℝ, 0 < u → u ≤ v → f v ≤ f u := fun u v hu huv => by
        show v ^ (α - 1) ≤ u ^ (α - 1)
        rw [show α - 1 = -(1 - α) by ring]
        exact rpow_neg_anti (by linarith) hu huv
      have hg_mono : ∀ u v : ℝ, u ≤ v → v < n → g u ≤ g v := fun u v huv hvn =>
        rpow_neg_anti hα0.le (by linarith) (by linarith)
      rcases le_total x c with hxc | hcx
      · exact mul_nonpos_of_nonneg_of_nonpos
          (sub_nonneg.mpr (hf_anti x c (by linarith [hx.1]) hxc))
          (sub_nonpos.mpr (hg_mono x c hxc (by linarith [hc.2])))
      · exact mul_nonpos_of_nonpos_of_nonneg
          (sub_nonpos.mpr (hf_anti c x (by linarith [hc.1]) hcx))
          (sub_nonneg.mpr (hg_mono c x hcx (by linarith [hx.2])))
    rw [hfc] at hmono; linarith
  have hRHS : ∫ x in a..b, (fbar * g x + g c * (f x - fbar)) = fbar * ∫ x in a..b, g x := by
    rw [intervalIntegral.integral_add (hg_ii.const_mul fbar)
        ((hf_ii.sub intervalIntegrable_const).const_mul (g c)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub hf_ii intervalIntegrable_const, hf_int]
    simp [a, b, fbar]
  rw [integrand_eq hj1.le hab.le hjn']
  rw [hRHS, hg_int, show (n : ℝ) - a = (n : ℝ) - j + 1 by dsimp [a]; ring] at hle
  exact hle

private lemma rhs_lower_bound {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    1 / (α * (n : ℝ) ^ α) ≤
      ∫ x in (0 : ℝ)..1, (1 / (x ^ (1 - α) * ((n : ℝ) - x) ^ α)) := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hbase : IntervalIntegrable (fun x : ℝ => x ^ (α - 1)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hcont : ContinuousOn (fun x : ℝ => ((n : ℝ) - x) ^ (-α)) (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    intro x hx
    exact ((Real.continuousAt_rpow_const ((n : ℝ) - x) (-α) (Or.inl (by linarith [hx.2]))).comp
      (continuous_const.sub continuous_id).continuousAt).continuousWithinAt
  have hL : ∫ x in (0 : ℝ)..1, (x ^ (α - 1) * (n : ℝ) ^ (-α)) = 1 / (α * (n : ℝ) ^ α) := by
    rw [intervalIntegral.integral_mul_const,
      integral_rpow (a := (0 : ℝ)) (b := 1) (r := α - 1) (Or.inl (by linarith)),
      sub_add_cancel, Real.one_rpow, Real.zero_rpow hα0.ne', sub_zero, Real.rpow_neg (by linarith)]
    ring
  rw [← hL, integrand_eq le_rfl zero_le_one (by linarith)]
  refine integral_Ioo_le zero_le_one (hbase.mul_const _)
    (by simpa [mul_comm] using hbase.continuousOn_mul hcont) fun x hx =>
      mul_le_mul_of_nonneg_left (rpow_neg_anti hα0.le (by linarith [hx.2]) (by linarith [hx.1]))
        (Real.rpow_nonneg hx.1.le _)

end OMA.P_mo_230175

open MeasureTheory OMA.P_mo_230175 in
theorem OMA.solution : type_of% @OMA.S_mo_230175.main := by
  intro n hn α hα0 hα1
  have hα_lt1 : α < 1 := by linarith
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  let U : ℕ → ℝ := fun k =>
    (((n : ℝ) - k) ^ (1 - α) / (k : ℝ) ^ α) / (α * ((n : ℝ) ^ α * ((n : ℝ) - 1) ^ (1 - α)))
  have hterm : ∀ j ∈ Finset.Icc 2 n,
      (1 / (((j : ℝ) ^ α) * (((j : ℝ) - 1) ^ α))) *
        ∫ x in ((j : ℝ) - 1)..(j : ℝ), (1 / (x ^ (1 - α) * ((n : ℝ) - x) ^ α)) ≤
      U (j - 1) - U j := by
    intro j hj
    obtain ⟨hj2, hjn⟩ := Finset.mem_Icc.mp hj
    have hj2' : (2 : ℝ) ≤ j := by exact_mod_cast hj2
    have hj1 : (0 : ℝ) < (j : ℝ) - 1 := by linarith
    have hcoeff : 0 < 1 / (((j : ℝ) ^ α) * (((j : ℝ) - 1) ^ α)) :=
      one_div_pos.mpr (mul_pos (Real.rpow_pos_of_pos (by linarith) α) (Real.rpow_pos_of_pos hj1 α))
    have h1 := mul_le_mul_of_nonneg_left (chebyshev_piece hj2 hjn hα0 hα_lt1) hcoeff.le
    have h2 := div_le_div_of_nonneg_right (term_le_telescope hn hj2 hjn hα0 hα1) hα0.le
    have halg : (1 / (((j : ℝ) ^ α) * (((j : ℝ) - 1) ^ α))) *
        ((((j : ℝ) ^ α - ((j : ℝ) - 1) ^ α) / α) *
          ((((n : ℝ) - j + 1) ^ (1 - α) - ((n : ℝ) - j) ^ (1 - α)) / (1 - α))) =
        ((((j : ℝ) - 1) ^ (-α) - (j : ℝ) ^ (-α)) *
          ((((n : ℝ) - j + 1) ^ (1 - α) - ((n : ℝ) - j) ^ (1 - α)) / (1 - α))) / α := by
      rw [Real.rpow_neg hj1.le, Real.rpow_neg (by linarith : (0 : ℝ) ≤ j)]
      field_simp [(Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < j) α).ne',
        (Real.rpow_pos_of_pos hj1 α).ne', hα0.ne', (show 1 - α ≠ 0 by linarith)]
    have hcast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one]
    have hU : ((((n : ℝ) - ((j : ℝ) - 1)) ^ (1 - α) / ((j : ℝ) - 1) ^ α -
        ((n : ℝ) - j) ^ (1 - α) / (j : ℝ) ^ α) /
        ((n : ℝ) ^ α * ((n : ℝ) - 1) ^ (1 - α))) / α = U (j - 1) - U j := by
      simp only [U, hcast]; ring
    linarith
  have htel : ∑ j ∈ Finset.Icc 2 n, (U (j - 1) - U j) = U 1 - U n := by
    have hbij : Finset.Icc 2 n = (Finset.range (n - 1)).image (· + 2) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]; constructor
      · intro h; exact ⟨j - 2, by omega, by omega⟩
      · rintro ⟨i, hi, rfl⟩; omega
    rw [hbij, Finset.sum_image (fun _ _ _ _ h => by omega)]
    simpa [Nat.sub_add_cancel (by omega : 1 ≤ n)] using
      Finset.sum_range_sub' (fun k => U (k + 1)) (n - 1)
  have hU1 : U 1 = 1 / (α * (n : ℝ) ^ α) := by
    simp only [U, Nat.cast_one, Real.one_rpow, div_one]
    field_simp [hα0.ne', (Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < n) α).ne',
      (Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < (n : ℝ) - 1) (1 - α)).ne']
  have hUn : U n = 0 := by simp [U, Real.zero_rpow (show 1 - α ≠ 0 by linarith)]
  calc ∑ j ∈ Finset.Icc 2 n, _ ≤ ∑ j ∈ Finset.Icc 2 n, (U (j - 1) - U j) := Finset.sum_le_sum hterm
    _ = 1 / (α * (n : ℝ) ^ α) := by rw [htel, hU1, hUn, sub_zero]
    _ ≤ _ := rhs_lower_bound hn hα0 hα_lt1
