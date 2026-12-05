import OMAStatements.S_mo_343857
import Mathlib.MeasureTheory.Function.JacobianOneDim

open MeasureTheory

private lemma betaIntegrable_left (α β : ℝ) (hα : 0 < α) :
    IntervalIntegrable (fun x : ℝ => x ^ (α - 1) * (1 - x) ^ (β - 1)) volume 0 (1 / 2) := by
  apply IntervalIntegrable.mul_continuousOn
  · exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
  · apply continuousOn_of_forall_continuousAt
    intro x hx
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hx
    exact ContinuousAt.rpow (by fun_prop) continuousAt_const (Or.inl (by linarith [hx.2]))

private lemma betaIntegrable (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) :
    IntervalIntegrable (fun x : ℝ => x ^ (α - 1) * (1 - x) ^ (β - 1)) volume 0 1 := by
  refine (betaIntegrable_left α β hα).trans ?_
  have h := (betaIntegrable_left β α hβ).comp_sub_left 1
  simpa only [sub_zero, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, sub_sub_cancel, mul_comm] using h.symm

private lemma betaIntegral_pos (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) :
    0 < ∫ x in (0 : ℝ)..1, x ^ (α - 1) * (1 - x) ^ (β - 1) := by
  let f : ℝ → ℝ := fun x => x ^ (α - 1) * (1 - x) ^ (β - 1)
  have hi : IntervalIntegrable f volume 0 1 := betaIntegrable α β hα hβ
  have hsub : 0 < ∫ x in (1 / 4 : ℝ)..(3 / 4), f x := by
    apply intervalIntegral.integral_pos (by norm_num)
    · apply continuousOn_of_forall_continuousAt
      intro x hx
      refine ContinuousAt.mul ?_ ?_
      · exact ContinuousAt.rpow continuousAt_id continuousAt_const (Or.inl (by linarith [hx.1]))
      · exact ContinuousAt.rpow (by fun_prop) continuousAt_const (Or.inl (by linarith [hx.2]))
    · intro x hx
      exact mul_nonneg (Real.rpow_nonneg (by linarith [hx.1]) _) (Real.rpow_nonneg (by linarith [hx.2]) _)
    · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
      change (1 / 2 : ℝ) ^ (α - 1) * (1 - 1 / 2 : ℝ) ^ (β - 1) > 0
      positivity
  have hle : ∫ x in (1 / 4 : ℝ)..(3 / 4), f x ≤ ∫ x in (0 : ℝ)..1, f x := by
    rw [intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_mono_set
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 hi) ?_ ?_
    · exact ae_restrict_of_forall_mem measurableSet_Ioc fun x hx =>
        mul_nonneg (Real.rpow_nonneg hx.1.le _) (Real.rpow_nonneg (by linarith [hx.2]) _)
    · exact Filter.Eventually.of_forall fun _ hx => Set.Ioc_subset_Ioc (by norm_num) (by norm_num) hx
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_343857.main := by
  intro α β t hα hβ hμ ht
  have ht0 : 0 < t := lt_of_lt_of_le (div_pos hα (add_pos hα hβ)) hμ
  let f : ℝ → ℝ := fun x => x ^ (α - 1) * (1 - x) ^ (β - 1)
  let A : ℝ := α / ((α + β) * t)
  let B : ℝ := β / ((α + β) * (1 - t))
  have hA : 0 < A := by positivity
  have hB : 0 < B := div_pos hβ (mul_pos (add_pos hα hβ) (sub_pos.mpr ht))
  have hA0 : A ≠ 0 := hA.ne'
  have hB0 : B ≠ 0 := hB.ne'
  have hAB : A ≤ B := by
    rw [div_le_div_iff₀ (mul_pos (add_pos hα hβ) ht0) (mul_pos (add_pos hα hβ) (sub_pos.mpr ht))]
    have h1 : α ≤ t * (α + β) := (div_le_iff₀ (add_pos hα hβ)).1 hμ
    nlinarith [add_pos hα hβ]
  have hAtBt : A * t + B * (1 - t) = 1 := by
    have h1t : 1 - t ≠ 0 := (sub_pos.mpr ht).ne'
    dsimp [A, B]
    field_simp [ht0.ne', h1t, (add_pos hα hβ).ne']
  have hi01 : IntervalIntegrable f volume 0 1 := betaIntegrable α β hα hβ
  have hf_int_Ioo : IntegrableOn f (Set.Ioo 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 hi01
  let D : ℝ → ℝ := fun x => A * x + B * (1 - x)
  have hD : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < D x := fun x hx =>
    add_pos (mul_pos hA hx.1) (mul_pos hB (sub_pos.mpr hx.2))
  let φ : ℝ → ℝ := fun x => A * x / D x
  let ψ : ℝ → ℝ := fun y => B * y / (B * y + A * (1 - y))
  have hφ_mem : ∀ x ∈ Set.Ioo (0 : ℝ) 1, φ x ∈ Set.Ioo (0 : ℝ) 1 := by
    intro x hx
    have hxD := hD x hx
    refine ⟨div_pos (mul_pos hA hx.1) hxD, (div_lt_one hxD).2 ?_⟩
    dsimp [D]
    linarith [mul_pos hB (sub_pos.mpr hx.2)]
  have hψ_mem : ∀ y ∈ Set.Ioo (0 : ℝ) 1, ψ y ∈ Set.Ioo (0 : ℝ) 1 := by
    intro y hy
    have hDy : 0 < B * y + A * (1 - y) :=
      add_pos (mul_pos hB hy.1) (mul_pos hA (sub_pos.mpr hy.2))
    refine ⟨div_pos (mul_pos hB hy.1) hDy, (div_lt_one hDy).2 ?_⟩
    linarith [mul_pos hA (sub_pos.mpr hy.2)]
  have hφψ : ∀ y ∈ Set.Ioo (0 : ℝ) 1, φ (ψ y) = y := by
    intro y hy
    have hDy : B * y + A * (1 - y) ≠ 0 :=
      (add_pos (mul_pos hB hy.1) (mul_pos hA (sub_pos.mpr hy.2))).ne'
    have hDψ := (hD (ψ y) (hψ_mem y hy)).ne'
    dsimp [φ, ψ, D] at hDψ ⊢
    field_simp [hA0, hB0, hDy, hDψ]
    rw [show A * y + (B * y + A * (1 - y) - B * y) = A by ring, mul_div_cancel_left₀ _ hA0]
  have hψφ : ∀ x ∈ Set.Ioo (0 : ℝ) 1, ψ (φ x) = x := by
    intro x hx
    have hxD := (hD x hx).ne'
    have hDφ : B * φ x + A * (1 - φ x) ≠ 0 :=
      (add_pos (mul_pos hB (hφ_mem x hx).1) (mul_pos hA (sub_pos.mpr (hφ_mem x hx).2))).ne'
    dsimp [φ, ψ, D] at hxD hDφ ⊢
    field_simp [hA0, hB0, hxD, hDφ]
    rw [show B * x + (A * x + B * (1 - x) - A * x) = B by ring, mul_div_cancel_left₀ _ hB0]
  have him : φ '' Set.Ioo 0 1 = Set.Ioo 0 1 := by
    ext y
    refine ⟨?_, fun hy => ⟨ψ y, hψ_mem y hy, hφψ y hy⟩⟩
    rintro ⟨x, hx, rfl⟩
    exact hφ_mem x hx
  have hinj : Set.InjOn φ (Set.Ioo 0 1) := fun x₁ hx₁ x₂ hx₂ h => by
    have := congrArg ψ h
    rwa [hψφ x₁ hx₁, hψφ x₂ hx₂] at this
  let φ' : ℝ → ℝ := fun x => A * B / D x ^ 2
  have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivWithinAt φ (φ' x) (Set.Ioo 0 1) x := by
    intro x hx
    have hnum : HasDerivAt (fun x => A * x) A x := by
      simpa using (hasDerivAt_id x).const_mul A
    have hden : HasDerivAt D (A - B) x := by
      have h1 : HasDerivAt (fun x => A * x) A x := by
        simpa using (hasDerivAt_id x).const_mul A
      have h2 : HasDerivAt (fun x => B * (1 - x)) (-B) x := by
        simpa using ((hasDerivAt_id x).const_sub 1).const_mul B
      simpa [D, sub_eq_add_neg] using h1.fun_add h2
    refine (hnum.div hden (hD x hx).ne').hasDerivWithinAt.congr_deriv ?_
    have hxD : A * x + B * (1 - x) ≠ 0 := (hD x hx).ne'
    dsimp [φ', D]
    field_simp [hxD]
    ring
  have hid : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      |φ' x| • f (φ x) = (A ^ α * B ^ β) * (f x / D x ^ (α + β)) := by
    intro x hx
    have hxD := hD x hx
    have hφ'_pos : 0 < φ' x := div_pos (mul_pos hA hB) (sq_pos_of_pos hxD)
    rw [smul_eq_mul, abs_of_pos hφ'_pos]
    have h1m : 1 - φ x = B * (1 - x) / D x := by
      have hxD' : A * x + B * (1 - x) ≠ 0 := hxD.ne'
      dsimp [φ, D]
      field_simp [hxD']
      ring
    dsimp [f, φ, φ']
    rw [h1m, Real.div_rpow (mul_pos hA hx.1).le hxD.le,
      Real.mul_rpow hA.le hx.1.le,
      Real.div_rpow (mul_pos hB (sub_pos.mpr hx.2)).le hxD.le,
      Real.mul_rpow hB.le (sub_pos.mpr hx.2).le]
    have hAα : A * A ^ (α - 1) = A ^ α := by
      calc A * A ^ (α - 1) = A ^ (1 : ℝ) * A ^ (α - 1) := by rw [Real.rpow_one]
        _ = A ^ (1 + (α - 1)) := (Real.rpow_add hA _ _).symm
        _ = A ^ α := by ring_nf
    have hBβ : B * B ^ (β - 1) = B ^ β := by
      calc B * B ^ (β - 1) = B ^ (1 : ℝ) * B ^ (β - 1) := by rw [Real.rpow_one]
        _ = B ^ (1 + (β - 1)) := (Real.rpow_add hB _ _).symm
        _ = B ^ β := by ring_nf
    have hDαβ : D x ^ (α - 1) * D x ^ (β - 1) * D x ^ 2 = D x ^ (α + β) := by
      rw [← Real.rpow_natCast (D x) 2, ← Real.rpow_add hxD, ← Real.rpow_add hxD]
      ring_nf
    calc A * B / D x ^ 2 *
          (A ^ (α - 1) * x ^ (α - 1) / D x ^ (α - 1) *
            (B ^ (β - 1) * (1 - x) ^ (β - 1) / D x ^ (β - 1)))
        = (A * A ^ (α - 1)) * (B * B ^ (β - 1)) * (x ^ (α - 1) * (1 - x) ^ (β - 1)) /
            (D x ^ (α - 1) * D x ^ (β - 1) * D x ^ 2) := by ring
      _ = A ^ α * B ^ β * (x ^ (α - 1) * (1 - x) ^ (β - 1) / D x ^ (α + β)) := by
          rw [hAα, hBβ, hDαβ]; ring
  have hsub_int : IntegrableOn (fun x => f x / D x ^ (α + β)) (Set.Ioo 0 1) := by
    have h1 := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hderiv hinj f).1
      (by rwa [him])
    have h2 : IntegrableOn (fun x => (A ^ α * B ^ β) * (f x / D x ^ (α + β))) (Set.Ioo 0 1) :=
      h1.congr_fun (fun x hx => hid x hx) measurableSet_Ioo
    have hc : A ^ α * B ^ β ≠ 0 := (mul_pos (Real.rpow_pos_of_pos hA α) (Real.rpow_pos_of_pos hB β)).ne'
    have h3 : IntegrableOn (fun x => (A ^ α * B ^ β)⁻¹ * ((A ^ α * B ^ β) * (f x / D x ^ (α + β))))
        (Set.Ioo 0 1) := h2.const_mul (A ^ α * B ^ β)⁻¹
    exact h3.congr_fun (fun x _ => inv_mul_cancel_left₀ hc _) measurableSet_Ioo
  have hcov : ∫ y in Set.Ioo (0 : ℝ) 1, f y =
      (A ^ α * B ^ β) * ∫ x in Set.Ioo (0 : ℝ) 1, f x / D x ^ (α + β) := by
    have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj f
    rw [him] at h
    rw [h, setIntegral_congr_fun measurableSet_Ioo hid, integral_const_mul]
  have htail_le : ∫ x in t..1, f x ≤ ∫ x in Set.Ioo (0 : ℝ) 1, f x / D x ^ (α + β) := by
    rw [intervalIntegral.integral_of_le ht.le, integral_Ioc_eq_integral_Ioo]
    have ht1_sub : Set.Ioo t 1 ⊆ Set.Ioo 0 1 := Set.Ioo_subset_Ioo ht0.le le_rfl
    have hf_int_t1 : IntegrableOn f (Set.Ioo t 1) := hf_int_Ioo.mono_set ht1_sub
    have hsub_t1 : IntegrableOn (fun x => f x / D x ^ (α + β)) (Set.Ioo t 1) :=
      hsub_int.mono_set ht1_sub
    have hmono1 : ∫ x in Set.Ioo t 1, f x ≤ ∫ x in Set.Ioo t 1, f x / D x ^ (α + β) := by
      refine setIntegral_mono_on hf_int_t1 hsub_t1 measurableSet_Ioo fun x hx => ?_
      have hx01 : x ∈ Set.Ioo (0 : ℝ) 1 := ht1_sub hx
      have hxD_pos : 0 < D x := hD x hx01
      have hxD_le : D x ≤ 1 := by
        dsimp [D]
        nlinarith [hx.1]
      have hpow_pos : 0 < D x ^ (α + β) := Real.rpow_pos_of_pos hxD_pos (α + β)
      have hpow_le : D x ^ (α + β) ≤ 1 :=
        Real.rpow_le_one hxD_pos.le hxD_le (add_pos hα hβ).le
      have hf_nonneg : 0 ≤ f x :=
        mul_nonneg (Real.rpow_nonneg hx01.1.le _) (Real.rpow_nonneg (sub_pos.mpr hx01.2).le _)
      exact le_div_iff₀ hpow_pos |>.2 (mul_le_of_le_one_right hf_nonneg hpow_le)
    have hmono2 : ∫ x in Set.Ioo t 1, f x / D x ^ (α + β) ≤
        ∫ x in Set.Ioo (0 : ℝ) 1, f x / D x ^ (α + β) := by
      refine setIntegral_mono_set hsub_int ?_ (Filter.Eventually.of_forall fun _ hx => ht1_sub hx)
      refine ae_restrict_of_forall_mem measurableSet_Ioo fun x hx => ?_
      exact div_nonneg
        (mul_nonneg (Real.rpow_nonneg hx.1.le _) (Real.rpow_nonneg (sub_pos.mpr hx.2).le _))
        (Real.rpow_pos_of_pos (hD x hx) _).le
    exact hmono1.trans hmono2
  have hI01_eq : ∫ x in (0 : ℝ)..1, f x = ∫ x in Set.Ioo (0 : ℝ) 1, f x := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  have hI01_pos : 0 < ∫ x in (0 : ℝ)..1, f x := betaIntegral_pos α β hα hβ
  have hAB_pos : 0 < A ^ α * B ^ β :=
    mul_pos (Real.rpow_pos_of_pos hA α) (Real.rpow_pos_of_pos hB β)
  have hmain : (∫ x in t..1, f x) / (∫ x in (0 : ℝ)..1, f x) ≤ (A ^ α * B ^ β)⁻¹ := by
    rw [div_le_iff₀ hI01_pos]
    calc ∫ x in t..1, f x
        ≤ ∫ x in Set.Ioo (0 : ℝ) 1, f x / D x ^ (α + β) := htail_le
      _ = (A ^ α * B ^ β)⁻¹ * ∫ y in Set.Ioo (0 : ℝ) 1, f y := by
          rw [hcov, inv_mul_cancel_left₀ hAB_pos.ne']
      _ = (A ^ α * B ^ β)⁻¹ * ∫ x in (0 : ℝ)..1, f x := by rw [← hI01_eq]
  have hrhs : (A ^ α * B ^ β)⁻¹ = ((α + β) * t / α) ^ α * ((α + β) * (1 - t) / β) ^ β := by
    rw [mul_inv, ← Real.inv_rpow hA.le, ← Real.inv_rpow hB.le]
    congr 2 <;> [dsimp [A]; dsimp [B]] <;> field_simp
  rwa [hrhs] at hmain
