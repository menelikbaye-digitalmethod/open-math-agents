import OMAStatements.S_mo_361284

/-!
Proof of the functional inequality from MathOverflow 361284:
Let `f : ℝ → ℝ` be non-negative and locally integrable on `[0, ∞)` with `f^3` locally integrable
such that `(∫₀ᵗ f)^2 ≥ ∫₀ᵗ f^3` for all `t > 0`. Writing `γ = 1 + 2θ` with `θ ∈ (0, 1)`,
concavity of `u ↦ u^θ` gives `f(x)^γ ≤ k_ε(x)^θ f(x) + θ k_ε(x)^(θ-1) (f(x)^3 - 2 F(x) f(x))`
for `k_ε(x) = 2 F(x) + ε`. Evaluating `∫₀ᵗ k_ε(x)^θ f(x) dx` and showing the remainder integral
is non-positive via Fubini's theorem and the level-set preimage `s(u) = inf {x | F(x) ≥ u}`,
then sending `ε → 0⁺`, yields the sharp bound `(1 / (γ + 1)) * (2 F(t))^((γ + 1) / 2)`.
-/

namespace OMA.P_mo_361284

open MeasureTheory Set Filter
open scoped Topology

private lemma rpow_tangent_le {θ h k : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hh : 0 ≤ h)
    (hk : 0 < k) :
    h ^ θ ≤ k ^ θ + θ * k ^ (θ - 1) * (h - k) := by
  have h1θ : 0 ≤ 1 - θ := sub_nonneg.mpr hθ1.le
  have hsum : θ + (1 - θ) = 1 := by ring
  have hyoung := Real.geom_mean_le_arith_mean2_weighted hθ0.le h1θ
    (div_nonneg hh hk.le) zero_le_one hsum
  simp only [Real.one_rpow, mul_one] at hyoung
  have hk_pow : 0 < k ^ θ := Real.rpow_pos_of_pos hk θ
  have hmul := mul_le_mul_of_nonneg_right hyoung hk_pow.le
  rw [Real.div_rpow hh hk.le, div_mul_cancel₀ _ hk_pow.ne'] at hmul
  have hk_split : k ^ θ * k⁻¹ = k ^ (θ - 1) := by
    rw [← Real.rpow_neg_one k, ← Real.rpow_add hk]
    ring_nf
  calc h ^ θ ≤ (θ * (h / k) + (1 - θ)) * k ^ θ := hmul
    _ = k ^ θ + θ * (k ^ θ * k⁻¹) * (h - k) := by have := hk.ne'; field_simp; ring
    _ = k ^ θ + θ * k ^ (θ - 1) * (h - k) := by rw [hk_split]

private lemma intervalIntegrable_of_locallyIntegrableOn {g : ℝ → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (hg : LocallyIntegrableOn g (Ici 0)) :
    IntervalIntegrable g volume 0 t := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht]
  exact (hg.mono_set Icc_subset_Ici_self).integrableOn_isCompact isCompact_Icc

private lemma intervalIntegrable_rpow_between {f : ℝ → ℝ} {t γ : ℝ}
    (ht : 0 ≤ t) (hf_nonneg : ∀ x ≥ 0, 0 ≤ f x)
    (hf1 : IntervalIntegrable f volume 0 t)
    (hf3 : IntervalIntegrable (fun x => f x ^ 3) volume 0 t)
    (hγ1 : 1 ≤ γ) (hγ3 : γ ≤ 3) :
    IntervalIntegrable (fun x => f x ^ γ) volume 0 t := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht] at hf1 hf3 ⊢
  have hsum : IntegrableOn (fun x => f x + f x ^ 3) (Ioc 0 t) := hf1.add hf3
  refine hsum.mono'
    ((continuous_id.rpow continuous_const fun _ => Or.inr (by linarith)).comp_aestronglyMeasurable hf1.1) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  have hfx : 0 ≤ f x := hf_nonneg x hx.1.le
  have hpow : 0 ≤ f x ^ γ := Real.rpow_nonneg hfx γ
  rw [Real.norm_of_nonneg hpow]
  rcases le_or_gt (f x) 1 with hle | hgt
  · have h1 : f x ^ γ ≤ f x ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge' hfx hle (by linarith) hγ1
    rw [Real.rpow_one] at h1
    linarith [pow_nonneg hfx 3]
  · have h3 : f x ^ γ ≤ f x ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hgt.le hγ3
    simp only [Real.rpow_ofNat] at h3
    linarith

private lemma two_mul_integral_primitive_mul {f : ℝ → ℝ} {s : ℝ}
    (hs : 0 ≤ s) (hf : IntervalIntegrable f volume 0 s) :
    2 * ∫ x in (0 : ℝ)..s, (∫ y in (0 : ℝ)..x, f y) * f x = (∫ x in (0 : ℝ)..s, f x) ^ 2 := by
  have hf_on : IntegrableOn f (Ioc 0 s) := (intervalIntegrable_iff_integrableOn_Ioc_of_le hs).mp hf
  have hprod_int : Integrable (fun p : ℝ × ℝ => f p.1 * f p.2)
      ((volume.restrict (Ioc 0 s)).prod (volume.restrict (Ioc 0 s))) :=
    Integrable.mul_prod hf_on.integrable hf_on.integrable
  have hmeas_le : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1} :=
    measurableSet_le measurable_snd measurable_fst
  have hmeas_lt : MeasurableSet {p : ℝ × ℝ | p.2 < p.1} :=
    measurableSet_lt measurable_snd measurable_fst
  have h_le : ∫ x in (0 : ℝ)..s, (∫ y in (0 : ℝ)..x, f y) * f x =
      ∫ x in Ioc 0 s, ∫ y in Ioc 0 s, (if y ≤ x then f y * f x else 0) := by
    rw [intervalIntegral.integral_of_le hs]
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
    rw [intervalIntegral.integral_of_le hx.1.le, ← integral_mul_const]
    have hsub : Ioc 0 x = Ioc 0 s ∩ Iic x := by
      ext y; simp only [mem_Ioc, mem_inter_iff, mem_Iic]; constructor <;> intro h
      · exact ⟨⟨h.1, h.2.trans hx.2⟩, h.2⟩
      · exact ⟨h.1.1, h.2⟩
    rw [hsub, ← setIntegral_indicator measurableSet_Iic (f := fun y => f y * f x)]
    congr 1
  have h_lt : ∫ x in (0 : ℝ)..s, (∫ y in (0 : ℝ)..x, f y) * f x =
      ∫ x in Ioc 0 s, ∫ y in Ioc 0 s, (if y < x then f y * f x else 0) := by
    rw [intervalIntegral.integral_of_le hs]
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
    rw [intervalIntegral.integral_of_le hx.1.le, integral_Ioc_eq_integral_Ioo, ← integral_mul_const]
    have hsub : Ioo 0 x = Ioc 0 s ∩ Iio x := by
      ext y; simp only [mem_Ioo, mem_Ioc, mem_inter_iff, mem_Iio]; constructor <;> intro h
      · exact ⟨⟨h.1, h.2.le.trans hx.2⟩, h.2⟩
      · exact ⟨h.1.1, h.2⟩
    rw [hsub, ← setIntegral_indicator measurableSet_Iio (f := fun y => f y * f x)]
    congr 1
  have h_swap : ∫ x in Ioc 0 s, ∫ y in Ioc 0 s, (if y < x then f y * f x else 0) =
      ∫ x in Ioc 0 s, ∫ y in Ioc 0 s, (if x < y then f x * f y else 0) := by
    have hint : Integrable (Function.uncurry fun x y => if y < x then f y * f x else 0)
        ((volume.restrict (Ioc 0 s)).prod (volume.restrict (Ioc 0 s))) :=
      (hprod_int.swap.indicator hmeas_lt).congr
        (ae_of_all _ fun ⟨x, y⟩ => by simp [Function.uncurry, Set.indicator_apply, mul_comm])
    exact integral_integral_swap hint
  have hint_le : Integrable (fun x => ∫ y in Ioc 0 s, (if y ≤ x then f y * f x else 0))
      (volume.restrict (Ioc 0 s)) :=
    ((hprod_int.swap.indicator hmeas_le).congr
      (g := Function.uncurry fun x y => if y ≤ x then f y * f x else 0)
      (ae_of_all _ fun ⟨x, y⟩ => by
        simp [Function.uncurry, Set.indicator_apply, mul_comm])).integral_prod_left
  have hint_gt : Integrable (fun x => ∫ y in Ioc 0 s, (if x < y then f x * f y else 0))
      (volume.restrict (Ioc 0 s)) := by
    have hmeas_gt : MeasurableSet {p : ℝ × ℝ | p.1 < p.2} :=
      measurableSet_lt measurable_fst measurable_snd
    exact ((hprod_int.indicator hmeas_gt).congr
      (g := Function.uncurry fun x y => if x < y then f x * f y else 0)
      (ae_of_all _ fun ⟨x, y⟩ => by simp [Function.uncurry, Set.indicator_apply])).integral_prod_left
  have hsum_eq : (∫ x in Ioc 0 s, ∫ y in Ioc 0 s, (if y ≤ x then f y * f x else 0)) +
      (∫ x in Ioc 0 s, ∫ y in Ioc 0 s, (if x < y then f x * f y else 0)) =
      (∫ x in (0 : ℝ)..s, f x) ^ 2 := by
    rw [← integral_add hint_le hint_gt]
    have hpt : ∀ x ∈ Ioc 0 s,
        (∫ y in Ioc 0 s, (if y ≤ x then f y * f x else 0)) +
          (∫ y in Ioc 0 s, (if x < y then f x * f y else 0)) =
          f x * ∫ y in Ioc 0 s, f y := by
      intro x _
      have hi1 : Integrable (fun y => if y ≤ x then f y * f x else 0)
          (volume.restrict (Ioc 0 s)) := by
        have h := (hf_on.integrable.mul_const (f x)).indicator (measurableSet_Iic (a := x))
        exact h.congr (ae_of_all _ fun y => by simp [Set.indicator_apply, mem_Iic])
      have hi2 : Integrable (fun y => if x < y then f x * f y else 0)
          (volume.restrict (Ioc 0 s)) := by
        have h := (hf_on.integrable.const_mul (f x)).indicator (measurableSet_Ioi (a := x))
        exact h.congr (ae_of_all _ fun y => by simp [Set.indicator_apply, mem_Ioi])
      rw [← integral_add hi1 hi2, ← integral_const_mul]
      congr 1; ext y
      by_cases hyx : y ≤ x
      · have hnot : ¬ (x < y) := not_lt.mpr hyx
        simp [hyx, hnot, mul_comm]
      · have hlt : x < y := lt_of_not_ge hyx
        simp [hyx, hlt]
    rw [setIntegral_congr_fun measurableSet_Ioc hpt, integral_mul_const,
      ← intervalIntegral.integral_of_le hs, sq]
  linarith [h_le, h_lt, h_swap, hsum_eq]

private lemma exists_preimage_primitive {f : ℝ → ℝ} {t u : ℝ}
    (ht : 0 < t) (hf_nonneg : ∀ x ≥ 0, 0 ≤ f x)
    (hf : IntervalIntegrable f volume 0 t) (hu0 : 0 < u)
    (hut : u ≤ ∫ y in (0 : ℝ)..t, f y) :
    ∃ s ∈ Ioc 0 t, (∫ y in (0 : ℝ)..s, f y) = u ∧
      ∀ x ∈ Ioc 0 t, ((∫ y in (0 : ℝ)..x, f y) < u ↔ x < s) := by
  let F : ℝ → ℝ := fun x => ∫ y in (0 : ℝ)..x, f y
  have hF_cont : ContinuousOn F (Icc 0 t) := by
    rw [← uIcc_of_le ht.le]
    exact intervalIntegral.continuousOn_primitive_interval' hf left_mem_uIcc
  have hF_mono : MonotoneOn F (Icc 0 t) := by
    intro x hx y hy hxy
    apply intervalIntegral.integral_mono_interval le_rfl hx.1 hxy
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
      exact hf_nonneg z hz.1.le
    · exact hf.mono_set (by rw [uIcc_of_le ht.le, uIcc_of_le (hx.1.trans hxy)]; exact Icc_subset_Icc le_rfl hy.2)
  let S : Set ℝ := {x ∈ Icc 0 t | u ≤ F x}
  have hS_ne : S.Nonempty := ⟨t, ⟨⟨ht.le, le_rfl⟩, hut⟩⟩
  have hS_bdd : BddBelow S := ⟨0, fun x hx => hx.1.1⟩
  have hS_closed : IsClosed S :=
    ContinuousOn.preimage_isClosed_of_isClosed hF_cont isClosed_Icc isClosed_Ici
  let s := sInf S
  have hs_mem : s ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have hs_ne0 : s ≠ 0 := by
    intro hs0
    have hF0 : F 0 = 0 := intervalIntegral.integral_same
    have : u ≤ 0 := by simpa [S, hs0, hF0] using hs_mem.2
    linarith
  have hs_pos : 0 < s := lt_of_le_of_ne hs_mem.1.1 (Ne.symm hs_ne0)
  have hs_ioc : s ∈ Ioc 0 t := ⟨hs_pos, hs_mem.1.2⟩
  have hFs_eq : F s = u := by
    refine le_antisymm ?_ hs_mem.2
    by_contra hgt
    push Not at hgt
    have hcont_s : ContinuousWithinAt F (Icc 0 t) s := hF_cont s hs_mem.1
    rw [Metric.continuousWithinAt_iff] at hcont_s
    obtain ⟨δ, hδ_pos, hδ⟩ := hcont_s (F s - u) (sub_pos.mpr hgt)
    let x := max 0 (s - min δ s / 2)
    have hx_lt_s : x < s := by
      refine max_lt hs_pos ?_
      have hmin : 0 < min δ s := lt_min hδ_pos hs_pos
      linarith
    have hx_icc : x ∈ Icc 0 t := ⟨le_max_left _ _, hx_lt_s.le.trans hs_mem.1.2⟩
    have hx_dist : dist x s < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hx_lt_s), neg_sub]
      have hmin_le : min δ s ≤ δ := min_le_left δ s
      have hmin_pos : 0 < min δ s := lt_min hδ_pos hs_pos
      have : s - x ≤ min δ s / 2 := by linarith [le_max_right 0 (s - min δ s / 2)]
      linarith
    have hFx_dist := hδ hx_icc hx_dist
    rw [Real.dist_eq, abs_lt] at hFx_dist
    have hx_in_S : x ∈ S := ⟨hx_icc, by linarith⟩
    exact (csInf_le hS_bdd hx_in_S).not_gt hx_lt_s
  refine ⟨s, hs_ioc, hFs_eq, fun x hx => ?_⟩
  constructor
  · intro hFx_lt
    by_contra hnot
    have hsx : s ≤ x := le_of_not_gt hnot
    have hle := hF_mono hs_mem.1 ⟨hx.1.le, hx.2⟩ hsx
    linarith
  · intro hxs
    by_contra hnot
    have hux : u ≤ F x := le_of_not_gt hnot
    have hx_in_S : x ∈ S := ⟨⟨hx.1.le, hx.2⟩, hux⟩
    exact (csInf_le hS_bdd hx_in_S).not_gt hxs

private lemma integral_rpow_primitive_mul {f : ℝ → ℝ} {t θ ε : ℝ}
    (ht : 0 < t) (hf_nonneg : ∀ x ≥ 0, 0 ≤ f x)
    (hf : IntervalIntegrable f volume 0 t)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hε : 0 < ε) :
    ∫ x in (0 : ℝ)..t, (2 * (∫ y in (0 : ℝ)..x, f y) + ε) ^ θ * f x =
      ((2 * (∫ y in (0 : ℝ)..t, f y) + ε) ^ (1 + θ) - ε ^ (1 + θ)) / (2 * (1 + θ)) := by
  let F : ℝ → ℝ := fun x => ∫ y in (0 : ℝ)..x, f y
  have hf_on : IntegrableOn f (Ioc 0 t) := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mp hf
  have hF_cont : ContinuousOn F (Icc 0 t) := by
    rw [← uIcc_of_le ht.le]
    exact intervalIntegral.continuousOn_primitive_interval' hf left_mem_uIcc
  have hF_nonneg : ∀ x ∈ Icc 0 t, 0 ≤ F x := fun x hx =>
    intervalIntegral.integral_nonneg hx.1 fun z hz => hf_nonneg z hz.1
  rcases eq_or_lt_of_le (hF_nonneg t ⟨ht.le, le_rfl⟩) with hFt0 | hFt_pos
  · have hF0 : ∀ x ∈ Ioc 0 t, F x = 0 := by
      intro x hx
      have h1 : 0 ≤ F x := hF_nonneg x ⟨hx.1.le, hx.2⟩
      have h2 : F x ≤ F t := intervalIntegral.integral_mono_interval le_rfl hx.1.le hx.2
        (ae_restrict_of_forall_mem measurableSet_Ioc fun z hz => hf_nonneg z hz.1.le) hf
      linarith
    have hleft : ∫ x in (0 : ℝ)..t, (2 * F x + ε) ^ θ * f x = ε ^ θ * F t := by
      rw [intervalIntegral.integral_of_le ht.le]
      have hcongr : ∫ x in Ioc 0 t, (2 * F x + ε) ^ θ * f x = ∫ x in Ioc 0 t, ε ^ θ * f x := by
        refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
        rw [hF0 x hx, mul_zero, zero_add]
      rw [hcongr, integral_const_mul, ← intervalIntegral.integral_of_le ht.le]
    change _ = ((2 * F t + ε) ^ (1 + θ) - ε ^ (1 + θ)) / (2 * (1 + θ))
    rw [hleft, ← hFt0]
    simp
  · let w : ℝ → ℝ := fun u => 2 * θ * (2 * u + ε) ^ (θ - 1)
    have h_sub_ftc : ∀ x ∈ Icc 0 t, (2 * F x + ε) ^ θ - ε ^ θ = ∫ u in (0 : ℝ)..(F x), w u := by
      intro x hx
      have hderiv : ∀ u ∈ uIcc 0 (F x), HasDerivAt (fun v => (2 * v + ε) ^ θ) (w u) u := by
        intro u hu
        rw [uIcc_of_le (hF_nonneg x hx)] at hu
        have hpos : 0 < 2 * u + ε := by linarith [hu.1]
        have hd := ((hasDerivAt_id u).const_mul 2 |>.add_const ε).rpow_const (p := θ) (Or.inl hpos.ne')
        refine hd.congr_deriv ?_
        simp only [w, id_eq, mul_one]
      have hcont_d : ContinuousOn w (uIcc 0 (F x)) := by
        rw [uIcc_of_le (hF_nonneg x hx)]
        intro u hu
        have hpos : 0 < 2 * u + ε := by linarith [hu.1]
        exact (ContinuousAt.const_mul
          (((continuousAt_id.const_mul 2).add continuousAt_const).rpow
            continuousAt_const (Or.inl hpos.ne')) (2 * θ)).continuousWithinAt
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (ContinuousOn.intervalIntegrable hcont_d)]
      simp
    have hcont_w : ContinuousOn w (Icc 0 (F t)) := by
      intro u hu
      have hpos : 0 < 2 * u + ε := by linarith [hu.1]
      exact (ContinuousAt.const_mul
        (((continuousAt_id.const_mul 2).add continuousAt_const).rpow
          continuousAt_const (Or.inl hpos.ne')) (2 * θ)).continuousWithinAt
    have hw_int : IntegrableOn w (Ioc 0 (F t)) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hFt_pos.le).mp
        (ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hFt_pos.le]; exact hcont_w))
    have hprod_int : Integrable (fun p : ℝ × ℝ => w p.2 * f p.1)
        ((volume.restrict (Ioc 0 t)).prod (volume.restrict (Ioc 0 (F t)))) := by
      have h := Integrable.mul_prod hf_on.integrable hw_int.integrable
      convert h using 1
      ext ⟨x, u⟩; simp [mul_comm]
    let F0 : ℝ → ℝ := (Icc 0 t).piecewise F (fun _ => 0)
    have hF0_meas : Measurable F0 :=
      ContinuousOn.measurable_piecewise hF_cont continuousOn_const measurableSet_Icc
    have hS_meas : MeasurableSet {p : ℝ × ℝ | p.2 ≤ F0 p.1} :=
      measurableSet_le measurable_snd (hF0_meas.comp measurable_fst)
    let ψ : ℝ → ℝ → ℝ := fun x u => if u ≤ F0 x then w u * f x else 0
    have hψ_int : Integrable (Function.uncurry ψ)
        ((volume.restrict (Ioc 0 t)).prod (volume.restrict (Ioc 0 (F t)))) :=
      (hprod_int.indicator hS_meas).congr
        (ae_of_all _ fun ⟨x, u⟩ => by simp [Function.uncurry, ψ, Set.indicator_apply])
    have h_diff_eq : ∫ x in Ioc 0 t, ((2 * F x + ε) ^ θ - ε ^ θ) * f x =
        ∫ x in Ioc 0 t, ∫ u in Ioc 0 (F t), ψ x u := by
      refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
      have hx_icc : x ∈ Icc 0 t := Ioc_subset_Icc_self hx
      rw [h_sub_ftc x hx_icc, intervalIntegral.integral_of_le (hF_nonneg x hx_icc),
        ← integral_mul_const]
      have hsub : Ioc 0 (F x) = Ioc 0 (F t) ∩ Iic (F0 x) := by
        ext u; simp only [mem_Ioc, mem_inter_iff, mem_Iic, F0, Set.piecewise, hx_icc, ↓reduceIte]
        constructor <;> intro hu
        · exact ⟨⟨hu.1, hu.2.trans (intervalIntegral.integral_mono_interval le_rfl hx.1.le hx.2
            (ae_restrict_of_forall_mem measurableSet_Ioc fun z hz => hf_nonneg z hz.1.le) hf)⟩, hu.2⟩
        · exact ⟨hu.1.1, hu.2⟩
      rw [hsub, ← setIntegral_indicator measurableSet_Iic (f := fun u => w u * f x)]
      congr 1
    have h_swap_eq : ∫ x in Ioc 0 t, ∫ u in Ioc 0 (F t), ψ x u =
        ∫ u in Ioc 0 (F t), w u * (F t - u) := by
      rw [integral_integral_swap hψ_int]
      refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
      obtain ⟨s, hs_ioc, hFs_eq, hs_iff⟩ :=
        exists_preimage_primitive ht hf_nonneg hf hu.1 hu.2
      have hinner : ∫ x in Ioc 0 t, ψ x u = w u * ∫ x in Ioc 0 t, (if u ≤ F0 x then f x else 0) := by
        rw [← integral_const_mul]
        congr 1; ext x; simp [ψ]
      rw [hinner]
      congr 1
      have hcompl : (∫ x in Ioc 0 t, (if u ≤ F0 x then f x else 0)) +
          (∫ x in Ioc 0 t, (if F0 x < u then f x else 0)) = F t := by
        have hi1 : Integrable (fun x => if u ≤ F0 x then f x else 0) (volume.restrict (Ioc 0 t)) :=
          (hf_on.integrable.indicator
            (measurableSet_le (measurable_const : Measurable fun _ : ℝ => u) hF0_meas)).congr
            (ae_of_all _ fun x => by simp [Set.indicator_apply])
        have hi2 : Integrable (fun x => if F0 x < u then f x else 0) (volume.restrict (Ioc 0 t)) :=
          (hf_on.integrable.indicator
            (measurableSet_lt hF0_meas (measurable_const : Measurable fun _ : ℝ => u))).congr
            (ae_of_all _ fun x => by simp [Set.indicator_apply])
        rw [← integral_add hi1 hi2]
        have hpt : ∀ x, (if u ≤ F0 x then f x else 0) + (if F0 x < u then f x else 0) = f x := by
          intro x
          by_cases hux : u ≤ F0 x
          · simp [hux, not_lt.mpr hux]
          · simp [hux, lt_of_not_ge hux]
        simp_rw [hpt, ← intervalIntegral.integral_of_le ht.le]
        rfl
      have hlt_eq : ∫ x in Ioc 0 t, (if F0 x < u then f x else 0) = u := by
        have hsub : Ioo 0 s = Ioc 0 t ∩ {x | F0 x < u} := by
          ext x; simp only [mem_Ioo, mem_Ioc, mem_inter_iff, mem_ofPred_eq]
          constructor
          · intro hx
            have hx_ioc : x ∈ Ioc 0 t := ⟨hx.1, hx.2.le.trans hs_ioc.2⟩
            refine ⟨hx_ioc, ?_⟩
            dsimp only [F0, Set.piecewise]
            rw [if_pos (Ioc_subset_Icc_self hx_ioc)]
            exact (hs_iff x hx_ioc).mpr hx.2
          · rintro ⟨hx_ioc, hlt⟩
            dsimp only [F0, Set.piecewise] at hlt
            rw [if_pos (Ioc_subset_Icc_self hx_ioc)] at hlt
            exact ⟨hx_ioc.1, (hs_iff x hx_ioc).mp hlt⟩
        have hind_eq : (∫ x in Ioc 0 t, (if F0 x < u then f x else 0)) =
            ∫ x in Ioc 0 t, {x | F0 x < u}.indicator f x := by
          refine setIntegral_congr_fun measurableSet_Ioc fun x _ => by simp [Set.indicator_apply]
        rw [hind_eq, setIntegral_indicator (measurableSet_lt hF0_meas measurable_const),
          ← hsub, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs_ioc.1.le,
          hFs_eq]
      linarith
    have h_u_ftc : ∫ u in Ioc 0 (F t), w u * (F t - u) =
        ((2 * F t + ε) ^ (1 + θ) - ε ^ (1 + θ)) / (2 * (1 + θ)) - ε ^ θ * F t := by
      let G : ℝ → ℝ := fun u =>
        (F t - u) * (2 * u + ε) ^ θ + (2 * u + ε) ^ (1 + θ) / (2 * (1 + θ))
      have hderiv : ∀ u ∈ uIcc 0 (F t), HasDerivAt G (w u * (F t - u)) u := by
        intro u hu
        rw [uIcc_of_le hFt_pos.le] at hu
        have hpos : 0 < 2 * u + ε := by linarith [hu.1]
        have hd1 : HasDerivAt (fun v => F t - v) (-1) u := by
          simpa using (hasDerivAt_id u).const_sub (F t)
        have hd2 : HasDerivAt (fun v => (2 * v + ε) ^ θ) (w u) u := by
          have hd := ((hasDerivAt_id u).const_mul 2 |>.add_const ε).rpow_const (p := θ) (Or.inl hpos.ne')
          refine hd.congr_deriv ?_
          simp only [w, id_eq, mul_one]
        have hd3 : HasDerivAt (fun v => (2 * v + ε) ^ (1 + θ) / (2 * (1 + θ)))
            ((2 * u + ε) ^ θ) u := by
          have h1θ : (1 : ℝ) + θ ≠ 0 := by linarith
          have hd := (((hasDerivAt_id u).const_mul 2 |>.add_const ε).rpow_const (p := 1 + θ)
            (Or.inl hpos.ne')).div_const (2 * (1 + θ))
          refine hd.congr_deriv ?_
          simp only [id_eq, mul_one, add_sub_cancel_left]
          field_simp
        exact ((hd1.mul hd2).add hd3).congr_deriv (by ring)
      have hcont_w' : ContinuousOn w (uIcc 0 (F t)) := by rwa [uIcc_of_le hFt_pos.le]
      have hcont_int : ContinuousOn (fun u => w u * (F t - u)) (uIcc 0 (F t)) :=
        hcont_w'.mul (continuousOn_const.sub continuousOn_id)
      rw [← intervalIntegral.integral_of_le hFt_pos.le,
        intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (ContinuousOn.intervalIntegrable hcont_int)]
      simp only [G, sub_self, zero_mul, zero_add, mul_zero]; ring
    have hc_pow : ContinuousOn (fun x => (2 * F x + ε) ^ θ) (uIcc 0 t) := by
      rw [uIcc_of_le ht.le]
      intro x hx
      have hpos : 0 < 2 * F x + ε := by linarith [hF_nonneg x hx]
      exact (((continuousWithinAt_const.mul (hF_cont x hx)).add continuousWithinAt_const).rpow
        continuousWithinAt_const (Or.inl hpos.ne'))
    have hi1 : IntervalIntegrable (fun x => (2 * F x + ε) ^ θ * f x) volume 0 t :=
      hf.continuousOn_mul hc_pow
    have hi2 : IntervalIntegrable (fun x => ε ^ θ * f x) volume 0 t := hf.const_mul (ε ^ θ)
    have h_split : ∫ x in (0 : ℝ)..t, (2 * F x + ε) ^ θ * f x =
        (∫ x in Ioc 0 t, ((2 * F x + ε) ^ θ - ε ^ θ) * f x) + ε ^ θ * F t := by
      have hsub : (∫ x in (0 : ℝ)..t, (2 * F x + ε) ^ θ * f x) -
          (∫ x in (0 : ℝ)..t, ε ^ θ * f x) =
          ∫ x in Ioc 0 t, ((2 * F x + ε) ^ θ - ε ^ θ) * f x := by
        rw [← intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_of_le ht.le]
        congr 1; ext x; ring
      have hconst : ∫ x in (0 : ℝ)..t, ε ^ θ * f x = ε ^ θ * F t :=
        intervalIntegral.integral_const_mul _ _
      linarith
    linarith [h_split, h_diff_eq, h_swap_eq, h_u_ftc]

private lemma integral_weight_mul_diff_nonpos {f : ℝ → ℝ} {t θ ε : ℝ}
    (ht : 0 < t) (hf_nonneg : ∀ x ≥ 0, 0 ≤ f x)
    (hf1 : IntervalIntegrable f volume 0 t)
    (hf3 : IntervalIntegrable (fun x => f x ^ 3) volume 0 t)
    (hcond : ∀ s > 0, ∫ x in (0 : ℝ)..s, f x ^ 3 ≤ (∫ x in (0 : ℝ)..s, f x) ^ 2)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hε : 0 < ε) :
    ∫ x in (0 : ℝ)..t, θ * (2 * (∫ y in (0 : ℝ)..x, f y) + ε) ^ (θ - 1) *
      (f x ^ 3 - 2 * (∫ y in (0 : ℝ)..x, f y) * f x) ≤ 0 := by
  let F : ℝ → ℝ := fun x => ∫ y in (0 : ℝ)..x, f y
  let d : ℝ → ℝ := fun x => f x ^ 3 - 2 * F x * f x
  let g : ℝ → ℝ := fun u => θ * (2 * u + ε) ^ (θ - 1)
  let h : ℝ → ℝ := fun u => 2 * θ * (1 - θ) * (2 * u + ε) ^ (θ - 2)
  have hf_on : IntegrableOn f (Ioc 0 t) := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mp hf1
  have hF_cont : ContinuousOn F (Icc 0 t) := by
    rw [← uIcc_of_le ht.le]
    exact intervalIntegral.continuousOn_primitive_interval' hf1 left_mem_uIcc
  have hF_nonneg : ∀ x ∈ Icc 0 t, 0 ≤ F x := fun x hx =>
    intervalIntegral.integral_nonneg hx.1 fun z hz => hf_nonneg z hz.1
  have hF_cont_u : ContinuousOn F (uIcc 0 t) := by rwa [uIcc_of_le ht.le]
  have h2f_int : IntervalIntegrable (fun x => 2 * F x * f x) volume 0 t :=
    ((hf1.continuousOn_mul hF_cont_u).const_mul 2).congr (fun x _ => by ring)
  have hd_int : IntervalIntegrable d volume 0 t := hf3.sub h2f_int
  have hd_on : IntegrableOn d (Ioc 0 t) := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mp hd_int
  have h_sub_ftc : ∀ x ∈ Icc 0 t, g (F x) - g (F t) = ∫ u in (F x)..(F t), h u := by
    intro x hx
    have hFx_le : F x ≤ F t := intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2
      (ae_restrict_of_forall_mem measurableSet_Ioc fun z hz => hf_nonneg z hz.1.le) hf1
    have hderiv : ∀ u ∈ uIcc (F x) (F t), HasDerivAt (fun v => -g v) (h u) u := by
      intro u hu
      rw [uIcc_of_le hFx_le] at hu
      have hpos : 0 < 2 * u + ε := by linarith [hF_nonneg x hx, hu.1]
      have hd := ((hasDerivAt_id u).const_mul 2 |>.add_const ε).rpow_const (p := θ - 1)
        (Or.inl hpos.ne')
      refine (hd.const_mul θ).neg.congr_deriv ?_
      simp only [h, id_eq, mul_one]
      have hsub : θ - 1 - 1 = θ - 2 := by ring
      rw [hsub]; ring
    have hcont_h : ContinuousOn h (uIcc (F x) (F t)) := by
      rw [uIcc_of_le hFx_le]
      intro u hu
      have hpos : 0 < 2 * u + ε := by linarith [hF_nonneg x hx, hu.1]
      exact (ContinuousAt.const_mul
        (((continuousAt_id.const_mul 2).add continuousAt_const).rpow
          continuousAt_const (Or.inl hpos.ne')) (2 * θ * (1 - θ))).continuousWithinAt
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (ContinuousOn.intervalIntegrable hcont_h)
    linarith
  have hg_cont : ContinuousOn (fun x => g (F x)) (uIcc 0 t) := by
    rw [uIcc_of_le ht.le]
    intro x hx
    have hpos : 0 < 2 * F x + ε := by linarith [hF_nonneg x hx]
    exact ContinuousWithinAt.const_mul
      (((continuousWithinAt_const.mul (hF_cont x hx)).add continuousWithinAt_const).rpow
        continuousWithinAt_const (Or.inl hpos.ne')) θ
  have h1_int : IntervalIntegrable (fun x => g (F x) * d x) volume 0 t := hd_int.continuousOn_mul hg_cont
  have h2_int : IntervalIntegrable (fun x => g (F t) * d x) volume 0 t := hd_int.const_mul (g (F t))
  have hsplit : ∫ x in (0 : ℝ)..t, g (F x) * d x =
      g (F t) * (∫ x in (0 : ℝ)..t, d x) + ∫ x in Ioc 0 t, (g (F x) - g (F t)) * d x := by
    have hsub : (∫ x in (0 : ℝ)..t, g (F x) * d x) - (∫ x in (0 : ℝ)..t, g (F t) * d x) =
        ∫ x in Ioc 0 t, (g (F x) - g (F t)) * d x := by
      rw [← intervalIntegral.integral_sub h1_int h2_int, intervalIntegral.integral_of_le ht.le]
      congr 1; ext x; ring
    have hconst : ∫ x in (0 : ℝ)..t, g (F t) * d x = g (F t) * (∫ x in (0 : ℝ)..t, d x) :=
      intervalIntegral.integral_const_mul _ _
    rw [← hconst, ← hsub]
    ring
  have hfirst_nonpos : g (F t) * (∫ x in (0 : ℝ)..t, d x) ≤ 0 := by
    have hg_nonneg : 0 ≤ g (F t) := by
      have hpos : 0 < 2 * F t + ε := by linarith [hF_nonneg t ⟨ht.le, le_rfl⟩]
      exact mul_nonneg hθ0.le (Real.rpow_nonneg hpos.le _)
    have hd_eq : ∫ x in (0 : ℝ)..t, d x = (∫ x in (0 : ℝ)..t, f x ^ 3) - F t ^ 2 := by
      rw [intervalIntegral.integral_sub hf3 h2f_int]
      have hmul2 : ∫ x in (0 : ℝ)..t, 2 * F x * f x = 2 * ∫ x in (0 : ℝ)..t, F x * f x := by
        rw [← intervalIntegral.integral_const_mul]; congr 1; ext x; ring
      rw [hmul2, two_mul_integral_primitive_mul ht.le hf1]
    have hd_nonpos : ∫ x in (0 : ℝ)..t, d x ≤ 0 := by linarith [hcond t ht]
    exact mul_nonpos_of_nonneg_of_nonpos hg_nonneg hd_nonpos
  have hsecond_nonpos : ∫ x in Ioc 0 t, (g (F x) - g (F t)) * d x ≤ 0 := by
    rcases eq_or_lt_of_le (hF_nonneg t ⟨ht.le, le_rfl⟩) with hFt0 | hFt_pos
    · have hF0 : ∀ x ∈ Icc 0 t, F x = 0 := fun x hx => by
        have h1 := hF_nonneg x hx
        have h2 := intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2
          (ae_restrict_of_forall_mem measurableSet_Ioc fun z hz => hf_nonneg z hz.1.le) hf1
        linarith
      have hzero : ∫ x in Ioc 0 t, (g (F x) - g (F t)) * d x = 0 := by
        rw [setIntegral_eq_zero_of_forall_eq_zero]
        intro x hx
        rw [hF0 x (Ioc_subset_Icc_self hx), ← hFt0, sub_self, zero_mul]
      linarith
    · have hcont_h : ContinuousOn h (Icc 0 (F t)) := by
        intro u hu
        have hpos : 0 < 2 * u + ε := by linarith [hu.1]
        exact (ContinuousAt.const_mul
          (((continuousAt_id.const_mul 2).add continuousAt_const).rpow
            continuousAt_const (Or.inl hpos.ne')) (2 * θ * (1 - θ))).continuousWithinAt
      have hh_int : IntegrableOn h (Ioc 0 (F t)) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hFt_pos.le).mp
          (ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hFt_pos.le]; exact hcont_h))
      have hprod_int : Integrable (fun p : ℝ × ℝ => h p.2 * d p.1)
          ((volume.restrict (Ioc 0 t)).prod (volume.restrict (Ioc 0 (F t)))) := by
        have h := Integrable.mul_prod hd_on.integrable hh_int.integrable
        convert h using 1; ext ⟨x, u⟩; simp [mul_comm]
      let F0 : ℝ → ℝ := (Icc 0 t).piecewise F (fun _ => 0)
      have hF0_meas : Measurable F0 :=
        ContinuousOn.measurable_piecewise hF_cont continuousOn_const measurableSet_Icc
      have hS_meas' : MeasurableSet {p : ℝ × ℝ | F0 p.1 < p.2} :=
        measurableSet_lt (hF0_meas.comp measurable_fst) measurable_snd
      let ψ : ℝ → ℝ → ℝ := fun x u => if F0 x < u then h u * d x else 0
      have hψ_int : Integrable (Function.uncurry ψ)
          ((volume.restrict (Ioc 0 t)).prod (volume.restrict (Ioc 0 (F t)))) :=
        (hprod_int.indicator hS_meas').congr
          (ae_of_all _ fun ⟨x, u⟩ => by simp [Function.uncurry, ψ, Set.indicator_apply])
      have h_eq_double : ∫ x in Ioc 0 t, (g (F x) - g (F t)) * d x =
          ∫ x in Ioc 0 t, ∫ u in Ioc 0 (F t), ψ x u := by
        refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
        have hx_icc : x ∈ Icc 0 t := Ioc_subset_Icc_self hx
        have hFx_le : F x ≤ F t := intervalIntegral.integral_mono_interval le_rfl hx.1.le hx.2
          (ae_restrict_of_forall_mem measurableSet_Ioc fun z hz => hf_nonneg z hz.1.le) hf1
        rw [h_sub_ftc x hx_icc, intervalIntegral.integral_of_le hFx_le, ← integral_mul_const]
        have hsub : Ioc (F x) (F t) = Ioc 0 (F t) ∩ Ioi (F0 x) := by
          ext u; simp only [mem_Ioc, mem_inter_iff, mem_Ioi, F0, Set.piecewise, hx_icc, ↓reduceIte]
          constructor <;> intro hu
          · exact ⟨⟨lt_of_le_of_lt (hF_nonneg x hx_icc) hu.1, hu.2⟩, hu.1⟩
          · exact ⟨hu.2, hu.1.2⟩
        rw [hsub, ← setIntegral_indicator measurableSet_Ioi (f := fun u => h u * d x)]
        congr 1
      rw [h_eq_double, integral_integral_swap hψ_int]
      refine setIntegral_nonpos measurableSet_Ioc fun u hu => ?_
      obtain ⟨s, hs_ioc, hFs_eq, hs_iff⟩ :=
        exists_preimage_primitive ht hf_nonneg hf1 hu.1 hu.2
      have hinner : ∫ x in Ioc 0 t, ψ x u = h u * ∫ x in Ioc 0 t, (if F0 x < u then d x else 0) := by
        rw [← integral_const_mul]
        congr 1; ext x; simp [ψ]
      rw [hinner]
      have h_sub_s : ∫ x in Ioc 0 t, (if F0 x < u then d x else 0) = ∫ x in (0 : ℝ)..s, d x := by
        have hsub : Ioo 0 s = Ioc 0 t ∩ {x | F0 x < u} := by
          ext x; simp only [mem_Ioo, mem_Ioc, mem_inter_iff, mem_ofPred_eq]
          constructor
          · intro hx
            have hx_ioc : x ∈ Ioc 0 t := ⟨hx.1, hx.2.le.trans hs_ioc.2⟩
            refine ⟨hx_ioc, ?_⟩
            dsimp only [F0, Set.piecewise]
            rw [if_pos (Ioc_subset_Icc_self hx_ioc)]
            exact (hs_iff x hx_ioc).mpr hx.2
          · rintro ⟨hx_ioc, hlt⟩
            dsimp only [F0, Set.piecewise] at hlt
            rw [if_pos (Ioc_subset_Icc_self hx_ioc)] at hlt
            exact ⟨hx_ioc.1, (hs_iff x hx_ioc).mp hlt⟩
        have hind_eq : (∫ x in Ioc 0 t, (if F0 x < u then d x else 0)) =
            ∫ x in Ioc 0 t, {x | F0 x < u}.indicator d x := by
          refine setIntegral_congr_fun measurableSet_Ioc fun x _ => by simp [Set.indicator_apply]
        rw [hind_eq, setIntegral_indicator (measurableSet_lt hF0_meas measurable_const),
          ← hsub, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs_ioc.1.le]
      have hs_nonpos : ∫ x in (0 : ℝ)..s, d x ≤ 0 := by
        have hf1_s : IntervalIntegrable f volume 0 s :=
          hf1.mono_set (by rw [uIcc_of_le ht.le, uIcc_of_le hs_ioc.1.le]; exact Icc_subset_Icc_right hs_ioc.2)
        have hf3_s : IntervalIntegrable (fun x => f x ^ 3) volume 0 s :=
          hf3.mono_set (by rw [uIcc_of_le ht.le, uIcc_of_le hs_ioc.1.le]; exact Icc_subset_Icc_right hs_ioc.2)
        have h2f_s : IntervalIntegrable (fun x => 2 * F x * f x) volume 0 s := by
          have hF_s : ContinuousOn F (uIcc 0 s) := by
            rw [uIcc_of_le hs_ioc.1.le]
            exact hF_cont.mono (Icc_subset_Icc_right hs_ioc.2)
          simpa only [mul_assoc] using (hf1_s.continuousOn_mul hF_s).const_mul 2
        rw [intervalIntegral.integral_sub hf3_s h2f_s]
        have hmul2 : ∫ x in (0 : ℝ)..s, 2 * F x * f x = 2 * ∫ x in (0 : ℝ)..s, F x * f x := by
          rw [← intervalIntegral.integral_const_mul]; congr 1; ext x; ring
        rw [hmul2, two_mul_integral_primitive_mul hs_ioc.1.le hf1_s]
        linarith [hcond s hs_ioc.1]
      have hh_nonneg : 0 ≤ h u := by
        have hpos : 0 < 2 * u + ε := by linarith [hu.1]
        exact mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hθ1.le))
          (Real.rpow_nonneg hpos.le _)
      rw [h_sub_s]
      exact mul_nonpos_of_nonneg_of_nonpos hh_nonneg hs_nonpos
  calc ∫ x in (0 : ℝ)..t, g (F x) * d x
      = g (F t) * (∫ x in (0 : ℝ)..t, d x) + ∫ x in Ioc 0 t, (g (F x) - g (F t)) * d x := hsplit
    _ ≤ 0 + 0 := add_le_add hfirst_nonpos hsecond_nonpos
    _ = 0 := zero_add 0

end OMA.P_mo_361284

open MeasureTheory Set Filter OMA.P_mo_361284
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_361284.main := by
  intro f hf_nonneg hf_loc hf3_loc hcond t ht γ hγ
  have hf1 : IntervalIntegrable f volume 0 t :=
    intervalIntegrable_of_locallyIntegrableOn ht.le hf_loc
  have hf3 : IntervalIntegrable (fun x => f x ^ 3) volume 0 t :=
    intervalIntegrable_of_locallyIntegrableOn ht.le hf3_loc
  rcases eq_or_lt_of_le hγ.1 with rfl | hγ1
  · simp_rw [Real.rpow_one]
    rw [show ((1 : ℝ) + 1) / 2 = 1 by norm_num, Real.rpow_one]
    linarith
  rcases eq_or_lt_of_le hγ.2 with rfl | hγ3
  · have h2 : (2 * ∫ x in (0 : ℝ)..t, f x) ^ (((3 : ℝ) + 1) / 2) =
        4 * (∫ x in (0 : ℝ)..t, f x) ^ 2 := by
      have hpow : ((3 : ℝ) + 1) / 2 = (2 : ℕ) := by norm_num
      rw [hpow, Real.rpow_natCast]
      ring
    simp only [Real.rpow_ofNat]
    rw [h2]
    linarith [hcond t ht]
  let θ : ℝ := (γ - 1) / 2
  have hθ0 : 0 < θ := by dsimp [θ]; linarith
  have hθ1 : θ < 1 := by dsimp [θ]; linarith
  have hγ_eq : γ = 1 + 2 * θ := by dsimp [θ]; ring
  have hexp_eq : (γ + 1) / 2 = 1 + θ := by dsimp [θ]; ring
  have hcoef_eq : 1 / (γ + 1) = 1 / (2 * (1 + θ)) := by dsimp [θ]; ring
  let F : ℝ → ℝ := fun x => ∫ y in (0 : ℝ)..x, f y
  have hF_cont : ContinuousOn F (Icc 0 t) := by
    rw [← uIcc_of_le ht.le]
    exact intervalIntegral.continuousOn_primitive_interval' hf1 left_mem_uIcc
  have hF_nonneg : ∀ x ∈ Icc 0 t, 0 ≤ F x := fun x hx =>
    intervalIntegral.integral_nonneg hx.1 fun z hz => hf_nonneg z hz.1
  have hfγ : IntervalIntegrable (fun x => f x ^ γ) volume 0 t :=
    intervalIntegrable_rpow_between ht.le hf_nonneg hf1 hf3 hγ.1 hγ.2
  have heps_bound : ∀ ε > 0,
      ∫ x in (0 : ℝ)..t, f x ^ γ ≤ ((2 * F t + ε) ^ (1 + θ) - ε ^ (1 + θ)) / (2 * (1 + θ)) := by
    intro ε hε
    have hpt : ∀ x ∈ Ioc 0 t,
        f x ^ γ ≤ (2 * F x + ε) ^ θ * f x +
          θ * (2 * F x + ε) ^ (θ - 1) * (f x ^ 3 - 2 * F x * f x) := by
      intro x hx
      have hfx : 0 ≤ f x := hf_nonneg x hx.1.le
      have hkx : 0 < 2 * F x + ε := by linarith [hF_nonneg x (Ioc_subset_Icc_self hx)]
      have htan := rpow_tangent_le hθ0 hθ1 (sq_nonneg (f x)) hkx
      have hpow_fx : f x ^ γ = (f x ^ 2) ^ θ * f x := by
        rw [← Real.rpow_natCast (f x) 2, ← Real.rpow_mul hfx, hγ_eq]
        rcases eq_or_lt_of_le hfx with h0 | hpos
        · simp [← h0, show (1 : ℝ) + 2 * θ ≠ 0 by linarith, show (2 : ℝ) * θ ≠ 0 by linarith]
        · rw [← Real.rpow_add_one hpos.ne']
          congr 1; ring
      have hmono := mul_le_mul_of_nonneg_right htan hfx
      have hk_ge : 2 * F x ≤ 2 * F x + ε := by linarith
      have hθw : 0 ≤ θ * (2 * F x + ε) ^ (θ - 1) :=
        mul_nonneg hθ0.le (Real.rpow_nonneg hkx.le _)
      have hswap : (f x ^ 2 - (2 * F x + ε)) * f x ≤ f x ^ 3 - 2 * F x * f x := by
        nlinarith
      calc f x ^ γ = (f x ^ 2) ^ θ * f x := hpow_fx
        _ ≤ ((2 * F x + ε) ^ θ + θ * (2 * F x + ε) ^ (θ - 1) * (f x ^ 2 - (2 * F x + ε))) * f x := hmono
        _ = (2 * F x + ε) ^ θ * f x + θ * (2 * F x + ε) ^ (θ - 1) * ((f x ^ 2 - (2 * F x + ε)) * f x) := by ring
        _ ≤ (2 * F x + ε) ^ θ * f x + θ * (2 * F x + ε) ^ (θ - 1) * (f x ^ 3 - 2 * F x * f x) := by
          gcongr
    have hiA : IntervalIntegrable (fun x => (2 * F x + ε) ^ θ * f x) volume 0 t := by
      refine hf1.continuousOn_mul ?_
      rw [uIcc_of_le ht.le]
      intro x hx
      have hpos : 0 < 2 * F x + ε := by linarith [hF_nonneg x hx]
      exact (((continuousWithinAt_const.mul (hF_cont x hx)).add continuousWithinAt_const).rpow
        continuousWithinAt_const (Or.inl hpos.ne'))
    have hiB : IntervalIntegrable
        (fun x => θ * (2 * F x + ε) ^ (θ - 1) * (f x ^ 3 - 2 * F x * f x)) volume 0 t := by
      have hd_int : IntervalIntegrable (fun x => f x ^ 3 - 2 * F x * f x) volume 0 t := by
        refine hf3.sub ((hf1.continuousOn_mul (by rwa [uIcc_of_le ht.le])).const_mul 2 |>.congr ?_)
        intro x _; ring
      have hcB : ContinuousOn (fun x => θ * (2 * F x + ε) ^ (θ - 1)) (uIcc 0 t) := by
        rw [uIcc_of_le ht.le]
        intro x hx
        have hpos : 0 < 2 * F x + ε := by linarith [hF_nonneg x hx]
        exact ContinuousWithinAt.const_mul
          (((continuousWithinAt_const.mul (hF_cont x hx)).add continuousWithinAt_const).rpow
            continuousWithinAt_const (Or.inl hpos.ne')) θ
      exact hd_int.continuousOn_mul hcB
    have hint_le : ∫ x in (0 : ℝ)..t, f x ^ γ ≤
        ∫ x in (0 : ℝ)..t, ((2 * F x + ε) ^ θ * f x +
          θ * (2 * F x + ε) ^ (θ - 1) * (f x ^ 3 - 2 * F x * f x)) := by
      rw [intervalIntegral.integral_of_le ht.le, intervalIntegral.integral_of_le ht.le]
      apply integral_mono_ae
      · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mp hfγ
      · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mp (hiA.add hiB)
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        exact hpt x hx
    have hA_eq := integral_rpow_primitive_mul ht hf_nonneg hf1 hθ0 hθ1 hε
    have hB_le := integral_weight_mul_diff_nonpos ht hf_nonneg hf1 hf3 hcond hθ0 hθ1 hε
    rw [intervalIntegral.integral_add hiA hiB] at hint_le
    linarith
  have hid : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := continuousWithinAt_id
  have htend : Tendsto (fun ε : ℝ => ((2 * F t + ε) ^ (1 + θ) - ε ^ (1 + θ)) / (2 * (1 + θ)))
      (𝓝[>] 0) (𝓝 (((2 * F t + 0) ^ (1 + θ) - (0 : ℝ) ^ (1 + θ)) / (2 * (1 + θ)))) := by
    refine Tendsto.div_const ?_ _
    refine Tendsto.sub ?_ ?_
    · exact ((tendsto_const_nhds.add hid).rpow tendsto_const_nhds (Or.inr (by linarith)))
    · exact (hid.rpow tendsto_const_nhds (Or.inr (by linarith)))
  have hlim : ∫ x in (0 : ℝ)..t, f x ^ γ ≤ (2 * F t) ^ (1 + θ) / (2 * (1 + θ)) := by
    have hle := ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun ε (hε : ε ∈ Ioi 0) =>
      heps_bound ε hε)
    rw [add_zero, Real.zero_rpow (by linarith), sub_zero] at hle
    exact hle
  rw [hexp_eq, hcoef_eq]
  simpa only [one_div, one_mul, mul_comm, div_eq_mul_inv] using hlim
