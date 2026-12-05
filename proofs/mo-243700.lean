import OMAStatements.S_mo_243700
import Mathlib

open MeasureTheory Set in
theorem OMA.aux243_int {L : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hae : ∀ᵐ y ∂μ, y ∈ Icc 0 L) (g : ℝ → ℝ) (hg : Measurable g) (C : ℝ)
    (hC : ∀ y ∈ Icc 0 L, |g y| ≤ C) : Integrable g μ :=
  Integrable.of_bound hg.aestronglyMeasurable C (hae.mono fun y hy => by
    rw [Real.norm_eq_abs]; exact hC y hy)

open MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_243700.main := by
  intro L bhat μ _ b φ hL hb0 hbL hsupp hconc hb0' hbL' hble hbmaps hφmaps hinv hφb
  have hbid : ∀ x ∈ Icc (0:ℝ) L, b x = x := by
    intro x hx
    apply le_antisymm (hble x hx)
    have h0 : (0:ℝ) ∈ Icc 0 L := ⟨le_refl _, hL.le⟩
    have hLm : L ∈ Icc 0 L := ⟨hL.le, le_refl _⟩
    have ha1 : (0:ℝ) ≤ 1 - x / L := by
      rw [sub_nonneg, div_le_one hL]; exact hx.2
    have ha2 : (0:ℝ) ≤ x / L := div_nonneg hx.1 hL.le
    have := hconc.2 h0 hLm ha1 ha2 (by ring)
    simp only [smul_eq_mul, hb0', hbL', mul_zero, zero_add] at this
    have e : x / L * L = x := div_mul_cancel₀ x hL.ne'
    rw [e] at this
    exact this
  have hφid : ∀ x ∈ Icc (0:ℝ) L, φ x = x := by
    intro x hx
    have := hinv.2 hx
    rwa [hbid x hx] at this
  set m := ∫ y, y ∂μ with hm
  have hbm : bhat = m := by rw [← hφb, hφid bhat ⟨hb0, hbL.le⟩]
  have hae : ∀ᵐ y ∂μ, y ∈ Icc (0:ℝ) L := by
    have := μ.support_mem_ae
    rw [hsupp] at this
    exact this
  have hInt : Integrable (fun y : ℝ => y) μ :=
    OMA.aux243_int hae _ measurable_id L (fun y hy => by rw [abs_of_nonneg hy.1]; exact hy.2)
  have hmean : ∀ x : ℝ, ∫ y, (y - x) ∂μ = m - x := by
    intro x
    rw [integral_sub hInt (integrable_const x)]
    simp [hm]
  have hm0 : 0 ≤ m := hbm ▸ hb0
  have hmL : m ≤ L := hbm ▸ hbL.le
  set k : ℝ → ℝ → ℝ := fun x y => if x < y then 2*y - x - x else y - x with hk
  have hkmeas : ∀ x, Measurable (k x) := fun x =>
    Measurable.ite (measurableSet_lt measurable_const measurable_id) (by fun_prop) (by fun_prop)
  have hkint : ∀ x, Integrable (k x) μ := by
    intro x
    refine OMA.aux243_int hae _ (hkmeas x) (2*L + 2*|x|) (fun y hy => ?_)
    have := abs_nonneg x
    have := le_abs_self x
    have := neg_abs_le x
    have := hy.1
    have := hy.2
    simp only [hk]
    split_ifs <;> (rw [abs_le]; constructor <;> linarith)
  set hh : ℝ → ℝ := fun x => ∫ y, k x y ∂μ with hhh
  have hh_anti : Antitone hh := fun x x' hxx' =>
    integral_mono (hkint x') (hkint x) (fun y => by simp only [hk]; split_ifs <;> linarith)
  have hh_int : Integrable hh μ := by
    refine OMA.aux243_int hae _ hh_anti.measurable (2*L) (fun x hx => ?_)
    have := norm_integral_le_of_norm_le_const (μ := μ) (f := k x) (C := 2*L) (hae.mono fun y hy => by
      have := hx.1
      have := hx.2
      have := hy.1
      have := hy.2
      rw [Real.norm_eq_abs]
      simp only [hk]
      split_ifs <;> (rw [abs_le]; constructor <;> linarith))
    simpa using this
  have hh_lb : ∀ x, 2 * (m - x) ≤ hh x := by
    intro x
    have e : ∫ y, 2*(y - x) ∂μ = 2*(m-x) := by rw [integral_const_mul, hmean]
    rw [← e]
    exact integral_mono ((hInt.sub (integrable_const x)).const_mul 2) (hkint x)
      (fun y => by simp only [hk]; split_ifs <;> linarith)
  have hmx : Integrable (fun x : ℝ => m - x) μ := (integrable_const m).sub hInt
  have hpay : ∀ s, OMA.S_mo_243700.payoff μ b m s =
      ∫ x in Iic s, hh x ∂μ + μ.real (Ioc s m) * ∫ x in Ioc s m, (m - x) ∂μ := by
    intro s
    unfold OMA.S_mo_243700.payoff
    congr 1
    · apply setIntegral_congr_ae measurableSet_Iic
      filter_upwards [hae] with x hx _
      simp only [hhh, hk, hbid x hx]
    · simp_rw [hmean]
      rw [setIntegral_const, smul_eq_mul]
  intro z hz z' hz' hlt
  have hzL : z ∈ Icc (0:ℝ) L := ⟨hz.1, by linarith [hz.2]⟩
  have hz'L : z' ∈ Icc (0:ℝ) L := ⟨hz'.1, by linarith [hz'.2]⟩
  show OMA.S_mo_243700.payoff μ b (φ bhat) (φ z) < OMA.S_mo_243700.payoff μ b (φ bhat) (φ z')
  rw [hφb, hφid z hzL, hφid z' hz'L, hpay, hpay]
  have hs'm : z' ≤ m := hbm ▸ hz'.2
  set s := z
  set s' := z'
  have eq1 : ∫ x in Iic s', hh x ∂μ = ∫ x in Iic s, hh x ∂μ + ∫ x in Ioc s s', hh x ∂μ := by
    rw [← Iic_union_Ioc_eq_Iic hlt.le, setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
      hh_int.integrableOn hh_int.integrableOn]
  have eq2 : μ.real (Ioc s m) = μ.real (Ioc s s') + μ.real (Ioc s' m) := by
    rw [← Ioc_union_Ioc_eq_Ioc hlt.le hs'm,
      measureReal_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc]
  have eq3 : ∫ x in Ioc s m, (m - x) ∂μ = ∫ x in Ioc s s', (m - x) ∂μ + ∫ x in Ioc s' m, (m - x) ∂μ := by
    rw [← Ioc_union_Ioc_eq_Ioc hlt.le hs'm, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl)
      measurableSet_Ioc hmx.integrableOn hmx.integrableOn]
  rw [eq1, eq2, eq3]
  set δ := μ.real (Ioc s s')
  set F' := μ.real (Ioc s' m)
  set J := ∫ x in Ioc s s', (m - x) ∂μ
  set G' := ∫ x in Ioc s' m, (m - x) ∂μ
  set H := ∫ x in Ioc s s', hh x ∂μ
  have hδ0 : 0 ≤ δ := measureReal_nonneg
  have hF0 : 0 ≤ F' := measureReal_nonneg
  have hsum : δ + F' ≤ 1 := by
    rw [← eq2]
    simp
  have hH : 2 * J ≤ H := by
    have : ∫ x in Ioc s s', 2 * (m - x) ∂μ ≤ H :=
      setIntegral_mono (hmx.const_mul 2).integrableOn hh_int.integrableOn hh_lb
    rwa [integral_const_mul] at this
  have hJ0 : 0 ≤ J := setIntegral_nonneg measurableSet_Ioc (fun x hx => by linarith [hx.2])
  have hG' : G' ≤ m - s' := by
    have : G' ≤ ∫ x in Ioc s' m, (m - s') ∂μ :=
      setIntegral_mono_on hmx.integrableOn integrableOn_const measurableSet_Ioc
        (fun x hx => by linarith [hx.1])
    rw [setIntegral_const, smul_eq_mul] at this
    have h1 : F' ≤ 1 := by linarith
    have h2 : 0 ≤ m - s' := by linarith
    nlinarith
  have hstrict : δ * (m - s') < J := by
    have hsplit : J = ∫ x in Ioc s s', ((m - s') + (s' - x)) ∂μ := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro x _
      ring
    have hs'x : Integrable (fun x : ℝ => s' - x) μ := (integrable_const s').sub hInt
    have hc : Integrable (fun _ : ℝ => m - s') (μ.restrict (Ioc s s')) := integrable_const _
    have hd : Integrable (fun x : ℝ => s' - x) (μ.restrict (Ioc s s')) := hs'x.integrableOn
    rw [hsplit, integral_add hc hd, setIntegral_const, smul_eq_mul]
    have hpos : 0 < ∫ x in Ioc s s', (s' - x) ∂μ := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae
        ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun x hx => by show (0:ℝ) ≤ s' - x; linarith [hx.2]))
        hs'x.integrableOn]
      have hmid : (s + s') / 2 ∈ μ.support := by
        rw [hsupp]
        constructor <;> linarith [hz.1, hz'L.2]
      have hpos' : 0 < μ (Ioo s s') :=
        (Measure.mem_support_iff_forall _).mp hmid (Ioo s s')
          (Ioo_mem_nhds (by linarith) (by linarith))
      refine lt_of_lt_of_le hpos' (measure_mono ?_)
      intro x hx
      refine ⟨?_, hx.1, hx.2.le⟩
      simp only [Function.mem_support]
      linarith [hx.2]
    linarith
  have e : (δ + F') * (J + G') = (δ + F') * J + δ * G' + F' * G' := by ring
  have h1 : (δ + F') * J ≤ J := by nlinarith
  have h2 : δ * G' ≤ δ * (m - s') := mul_le_mul_of_nonneg_left hG' hδ0
  linarith
