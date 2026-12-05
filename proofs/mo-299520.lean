import OMAStatements.S_mo_299520

open MeasureTheory Set

namespace OMA.S_mo_299520

private theorem exp_le_one_on {κ s u : ℝ} (hκ : 0 ≤ κ) (hsu : s ≤ u) :
    Real.exp (-(κ * (u - s))) ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hκ (sub_nonneg.mpr hsu)))

private theorem iterated_bound {κ B t : ℝ} {p : ℝ → ℝ}
    (hκ : 0 ≤ κ) (hB : 0 ≤ B) (ht : 0 ≤ t)
    (hcont : ContinuousOn p (Icc 0 t))
    (hnonneg : ∀ u ∈ Icc 0 t, 0 ≤ p u)
    (hbound : ∀ u ∈ Icc 0 t, p u ≤ B) :
    iteratedTerm κ p t ≤ (B * t) ^ 2 := by
  have damped_cont : ContinuousOn (dampedIntegral κ p) (Icc 0 t) := by
    have he : ∀ u : ℝ, dampedIntegral κ p u =
        Real.exp (-(κ * u)) * ∫ s in 0..u, Real.exp (κ * s) * p s := by
      intro u
      rw [dampedIntegral, ← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro s _
      dsimp
      rw [← mul_assoc, ← Real.exp_add]
      congr 2 <;> ring
    rw [funext he]
    have hg : ContinuousOn (fun s : ℝ => Real.exp (κ * s) * p s) (Icc 0 t) :=
      (by fun_prop : Continuous (fun s : ℝ => Real.exp (κ * s))).continuousOn.mul hcont
    have hi := intervalIntegral.continuousOn_primitive_interval' (μ := volume)
      (hg.intervalIntegrable_of_Icc ht) (left_mem_uIcc : (0 : ℝ) ∈ uIcc 0 t)
    rw [uIcc_of_le ht] at hi
    exact (by fun_prop : Continuous (fun s : ℝ => Real.exp (-(κ * s)))).continuousOn.mul hi
  have H (u : ℝ) (hu : u ∈ Icc 0 t) :
      0 ≤ dampedIntegral κ p u ∧ dampedIntegral κ p u ≤ B * t := by
    have hs : Icc (0 : ℝ) u ⊆ Icc 0 t := Icc_subset_Icc_right hu.2
    have hc : ContinuousOn (fun s : ℝ => Real.exp (-(κ * (u - s))) * p s) (Icc 0 u) :=
      (by fun_prop : Continuous (fun s : ℝ => Real.exp (-(κ * (u - s))))).continuousOn.mul
        (hcont.mono hs)
    refine ⟨intervalIntegral.integral_nonneg hu.1 fun s hs₀ =>
      mul_nonneg (Real.exp_nonneg _) (hnonneg s (hs hs₀)), ?_⟩
    calc
      _ ≤ ∫ _s in 0..u, B := by
        apply intervalIntegral.integral_mono_on hu.1 (hc.intervalIntegrable_of_Icc hu.1)
          intervalIntegrable_const
        intro s hs₀
        exact (mul_le_mul_of_nonneg_right (exp_le_one_on hκ hs₀.2) (hnonneg s (hs hs₀))).trans
          (by simpa using hbound s (hs hs₀))
      _ = B * u := by simp [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
      _ ≤ B * t := mul_le_mul_of_nonneg_left hu.2 hB
  have hc : ContinuousOn
      (fun u : ℝ => Real.exp (-(κ * (t - u))) * p u * dampedIntegral κ p u) (Icc 0 t) :=
    ((by fun_prop : Continuous (fun u : ℝ => Real.exp (-(κ * (t - u))))).continuousOn.mul
      hcont).mul damped_cont
  calc
    _ ≤ ∫ _u in 0..t, B * (B * t) := by
      apply intervalIntegral.integral_mono_on ht (hc.intervalIntegrable_of_Icc ht)
        intervalIntegrable_const
      intro u hu
      exact mul_le_mul
        ((mul_le_mul_of_nonneg_right (exp_le_one_on hκ hu.2) (hnonneg u hu)).trans
          (by simpa using hbound u hu))
        (H u hu).2 (H u hu).1 hB
    _ = _ := by simp [intervalIntegral.integral_const, smul_eq_mul]; ring

private theorem bound_before_crossing {T C κ M : ℝ} {p a : ℝ → ℝ}
    (hT : 0 ≤ T) (hC : 0 < C) (hκ : 0 ≤ κ) (hM : 0 < M)
    (hcont : ContinuousOn p (Icc 0 T))
    (hnonneg : ∀ t ∈ Icc 0 T, 0 ≤ p t)
    (hI : ∀ t ∈ Icc 0 T, p t ≤ a t + C * iteratedTerm κ p t)
    (ha : ∀ t ∈ Icc 0 T, a t ≤ M)
    {t : ℝ} (ht : t ∈ Icc 0 T) (hshort : 4 * C * M * t ^ 2 < 1) :
    p t ≤ 2 * M := by
  by_contra! hbig
  have h₀ : p 0 ≤ M := (by simpa [iteratedTerm] using hI 0 ⟨le_rfl, hT⟩ : p 0 ≤ a 0).trans
    (ha 0 ⟨le_rfl, hT⟩)
  let L := Icc (0 : ℝ) t ∩ p ⁻¹' {2 * M}
  have hLclosed : IsClosed L :=
    (hcont.mono (Icc_subset_Icc_right ht.2)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_singleton
  have hLcompact : IsCompact L := isCompact_Icc.of_isClosed_subset hLclosed inter_subset_left
  have hLne : L.Nonempty := by
    obtain ⟨r, hr, hpr⟩ := intermediate_value_Icc ht.1
      (hcont.mono (Icc_subset_Icc_right ht.2))
      (show 2 * M ∈ Icc (p 0) (p t) from ⟨by linarith, hbig.le⟩)
    exact ⟨r, hr, hpr⟩
  obtain ⟨r, hr, hmin⟩ := hLcompact.exists_isMinOn hLne continuousOn_id
  have hrp : p r = 2 * M := hr.2
  have hrt : r ∈ Icc 0 T := ⟨hr.1.1, hr.1.2.trans ht.2⟩
  have hpre : ∀ u ∈ Icc 0 r, p u ≤ 2 * M := by
    intro u hu
    by_contra! hup
    have hur : u < r := lt_of_le_of_ne hu.2 (fun h => by rw [h, hrp] at hup; exact lt_irrefl _ hup)
    obtain ⟨v, hv, hpv⟩ := intermediate_value_Icc hu.1
      (hcont.mono (Icc_subset_Icc_right (hu.2.trans hrt.2)))
      (show 2 * M ∈ Icc (p 0) (p u) from ⟨by linarith, hup.le⟩)
    have hvL : v ∈ L := ⟨⟨hv.1, hv.2.trans (hu.2.trans hr.1.2)⟩, hpv⟩
    exact (not_lt_of_ge (hmin hvL)) (hv.2.trans_lt hur)
  have hrshort : 4 * C * M * r ^ 2 < 1 :=
    lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.1.1 hr.1.2 2) (by positivity)) hshort
  have hmem := iterated_bound hκ (by positivity : 0 ≤ 2 * M) hrt.1
    (hcont.mono (Icc_subset_Icc_right hrt.2))
    (fun u hu => hnonneg u (Icc_subset_Icc_right hrt.2 hu)) hpre
  have hupper := (hI r hrt).trans
    (add_le_add (ha r hrt) (mul_le_mul_of_nonneg_left hmem hC.le))
  rw [hrp] at hupper
  nlinarith [mul_lt_mul_of_pos_left hrshort hM]

end OMA.S_mo_299520

open OMA.S_mo_299520

theorem OMA.solution : type_of% @OMA.S_mo_299520.main := by
  intro T C κ p a hT hC hκ hcont _ hnonneg _ hI M hM ha t ht hshort
  have hpre : ∀ u ∈ Icc 0 t, p u ≤ 2 * M := by
    intro u hu
    have hut : u ∈ Icc 0 T := ⟨hu.1, hu.2.trans ht.2⟩
    have hushort : 4 * C * M * u ^ 2 < 1 :=
      lt_of_le_of_lt
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu.1 hu.2 2) (by positivity)) hshort
    exact bound_before_crossing hT hC hκ.le hM hcont hnonneg hI ha hut hushort
  have hmem := iterated_bound hκ.le (by positivity : 0 ≤ 2 * M) ht.1
    (hcont.mono (Icc_subset_Icc_right ht.2))
    (fun u hu => hnonneg u (Icc_subset_Icc_right ht.2 hu)) hpre
  calc
    _ ≤ a t + C * iteratedTerm κ p t := hI t ht
    _ ≤ a t + C * (2 * M * t) ^ 2 := by gcongr
    _ = _ := by ring
