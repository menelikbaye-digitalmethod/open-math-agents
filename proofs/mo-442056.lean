import OMAStatements.S_mo_442056
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

open MeasureTheory Set WithLp
open scoped BigOperators ENNReal RealInnerProductSpace

namespace OMA.S_mo_442056

private abbrev E := EuclideanSpace ℝ (Fin 3)
private abbrev S := UnitSphere 3

private noncomputable def coordinateBasis : Fin 3 → E := EuclideanSpace.basisFun (Fin 3) ℝ

private noncomputable def shifts : E := toLp 2 ![1, 0, 2]

private noncomputable def exponents : Fin 3 → ℝ := ![3 / 4, 3 / 4, 1 / 4]

private noncomputable def product (θ : S) : ℝ≥0∞ :=
  ∏ j, factor (coordinateBasis j) (shifts.ofLp j) (exponents j) θ

private def cap (t : ℝ) : Set S :=
  {θ | 0 ≤ (θ : E) 0 ∧ |(θ : E) 1| ≤ t ^ 4 / 2 ∧ |(θ : E) 2| ≤ t ^ 4 / 2}

private theorem measurableSet_cap (t : ℝ) : MeasurableSet (cap t) := by
  have hc (j : Fin 3) : Continuous (fun θ : S => (θ : E) j) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) j).comp continuous_subtype_val
  exact (isClosed_le continuous_const (hc 0)).measurableSet.inter
    ((isClosed_le (hc 1).abs continuous_const).measurableSet.inter
      (isClosed_le (hc 2).abs continuous_const).measurableSet)

private theorem norm_sq (y : E) :
    ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]

private theorem sphere_norm (θ : S) : ‖(θ : E)‖ = 1 := by
  have h := θ.property
  simp only [Metric.mem_sphere, dist_zero_right] at h
  exact h

private theorem coord_le_norm (y : E) (j : Fin 3) : |y j| ≤ ‖y‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y j

private theorem coneMeasure_apply {A : Set S} (hA : MeasurableSet A) :
    coneMeasure 3 A = (volume : Measure E)
      (Subtype.val '' ({y : ({0}ᶜ : Set E) | (homeomorphUnitSphereProd E y).1 ∈ A} ∩
        Subtype.val ⁻¹' Metric.ball (0 : E) 1)) := by
  have hdir : Measurable (fun y : ({0}ᶜ : Set E) => (homeomorphUnitSphereProd E y).1) :=
    (homeomorphUnitSphereProd E).continuous.measurable.fst
  rw [coneMeasure, Measure.map_apply hdir hA, Measure.restrict_apply (hdir hA),
    comap_subtype_coe_apply (measurableSet_singleton (0 : E)).compl]
  rfl

/-- A rectangular box inside the solid cone over the cap gives its surface measure bound. -/
private theorem cap_measure (t : ℝ) (ht : 0 < t) (ht₁ : t ≤ 1) :
    ENNReal.ofReal (t ^ 8 / 256) ≤ coneMeasure 3 (cap t) := by
  rw [coneMeasure_apply (measurableSet_cap t)]
  let a : Fin 3 → ℝ := ![1 / 4, 0, 0]
  let b : Fin 3 → ℝ := ![1 / 2, t ^ 4 / 8, t ^ 4 / 8]
  have hcone : toLp 2 '' Icc a b ⊆
      Subtype.val '' ({y : ({0}ᶜ : Set E) |
          (homeomorphUnitSphereProd E y).1 ∈ cap t} ∩
        Subtype.val ⁻¹' Metric.ball (0 : E) 1) := by
    rintro _ ⟨z, hz, rfl⟩
    have h0 : 1 / 4 ≤ z 0 ∧ z 0 ≤ 1 / 2 := ⟨hz.1 0, hz.2 0⟩
    have h1 : 0 ≤ z 1 ∧ z 1 ≤ t ^ 4 / 8 := ⟨hz.1 1, hz.2 1⟩
    have h2 : 0 ≤ z 2 ∧ z 2 ≤ t ^ 4 / 8 := ⟨hz.1 2, hz.2 2⟩
    let y : E := toLp 2 z
    have hnorm : 1 / 4 ≤ ‖y‖ := h0.1.trans <| by
      simpa only [show y 0 = z 0 from rfl, abs_of_nonneg (by linarith [h0.1] : 0 ≤ z 0)]
        using coord_le_norm y 0
    have hp : 0 < ‖y‖ := by linarith
    have ht4 : t ^ 4 ≤ 1 := pow_le_one₀ ht.le ht₁
    have hn1 : ‖y‖ < 1 := by
      have hs0 : (z 0) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by linarith [h0.1]) h0.2 2
      have hs1 : (z 1) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 :=
        pow_le_pow_left₀ h1.1 (by linarith [h1.2]) 2
      have hs2 : (z 2) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 :=
        pow_le_pow_left₀ h2.1 (by linarith [h2.2]) 2
      have hsum : ‖y‖ ^ 2 = (z 0) ^ 2 + (z 1) ^ 2 + (z 2) ^ 2 := norm_sq y
      by_contra! h
      nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) h 2]
    let θ : S := ⟨‖y‖⁻¹ • y, by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']⟩
    have hcoord (j : Fin 3) : (θ : E) j = z j / ‖y‖ := by
      change ‖y‖⁻¹ * z j = z j / ‖y‖
      rw [div_eq_mul_inv, mul_comm]
    have hsmall (u : ℝ) (hu : 0 ≤ u ∧ u ≤ t ^ 4 / 8) :
        |u / ‖y‖| ≤ t ^ 4 / 2 := by
      rw [abs_of_nonneg (div_nonneg hu.1 hp.le), div_le_iff₀ hp]
      nlinarith [mul_nonneg (pow_nonneg ht.le 4) (sub_nonneg.mpr hnorm)]
    have hθ : θ ∈ cap t := by
      change 0 ≤ (θ : E) 0 ∧ |(θ : E) 1| ≤ t ^ 4 / 2 ∧ |(θ : E) 2| ≤ t ^ 4 / 2
      simp only [hcoord]
      exact ⟨div_nonneg (by linarith [h0.1]) hp.le, hsmall _ h1, hsmall _ h2⟩
    have hy : y ∈ ({0}ᶜ : Set E) := by simpa using norm_pos_iff.mp hp
    refine ⟨⟨y, hy⟩, ⟨?_, ?_⟩, rfl⟩
    · have heq : (homeomorphUnitSphereProd E ⟨y, hy⟩).1 = θ := by
        apply Subtype.ext
        simp only [homeomorphUnitSphereProd_apply_fst_coe, θ]
      change (homeomorphUnitSphereProd E ⟨y, hy⟩).1 ∈ cap t
      rwa [heq]
    · simpa only [mem_preimage, Metric.mem_ball, dist_zero_right] using hn1
  have hbox : (volume : Measure E) (toLp 2 '' Icc a b) =
      ENNReal.ofReal (t ^ 8 / 256) := by
    have hm := PiLp.volume_preserving_toLp (Fin 3)
    rw [← hm.map_eq]
    have hmeas := (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding
    change (Measure.map (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)) volume)
      ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)) '' Icc a b) = _
    rw [hmeas.map_apply, hmeas.injective.preimage_image, Real.volume_Icc_pi,
      Fin.prod_univ_three]
    change ENNReal.ofReal (1 / 2 - 1 / 4) *
      ENNReal.ofReal (t ^ 4 / 8 - 0) * ENNReal.ofReal (t ^ 4 / 8 - 0) = _
    simp only [sub_zero]
    rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2 - 1 / 4),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  rw [← hbox]
  exact measure_mono hcone

private theorem negative_power_lower {u v a : ℝ} (huv : u ≤ v) (ha : 0 ≤ a) :
    (ENNReal.ofReal v) ^ (-a) ≤ (ENNReal.ofReal u) ^ (-a) := by
  rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
  exact ENNReal.inv_le_inv.mpr
    (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal huv) ha)

private theorem power_on_scale {t : ℝ} (ht : 0 < t) {a : ℝ} {m n : ℕ}
    (h : (m : ℝ) * a = n) :
    (ENNReal.ofReal (t ^ m)) ^ (-a) = ENNReal.ofReal ((t ^ n)⁻¹) := by
  rw [ENNReal.ofReal_pow ht.le, ENNReal.rpow_neg, ← ENNReal.rpow_natCast,
    ← ENNReal.rpow_mul, h, ENNReal.rpow_natCast, ← ENNReal.ofReal_pow ht.le,
    ENNReal.ofReal_inv_of_pos (pow_pos ht n)]

private theorem product_lower {t : ℝ} (ht : 0 < t) {θ : S} (hθ : θ ∈ cap t) :
    ENNReal.ofReal ((t ^ 9)⁻¹ / 2) ≤ product θ := by
  change 0 ≤ (θ : E) 0 ∧ |(θ : E) 1| ≤ t ^ 4 / 2 ∧ |(θ : E) 2| ≤ t ^ 4 / 2 at hθ
  obtain ⟨h0, h1, h2⟩ := hθ
  have hunit := sphere_norm θ
  have hsum := norm_sq (θ : E)
  rw [hunit, one_pow] at hsum
  have hzero : |(θ : E) 0 - 1| ≤ t ^ 8 := by
    have h0le : (θ : E) 0 ≤ 1 := by
      simpa [abs_of_nonneg h0, hunit] using coord_le_norm (θ : E) 0
    have hs1 : ((θ : E) 1) ^ 2 ≤ (t ^ 4 / 2) ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
    have hs2 : ((θ : E) 2) ^ 2 ≤ (t ^ 4 / 2) ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h2 2
    rw [abs_of_nonpos (sub_nonpos.mpr h0le)]
    nlinarith [mul_nonneg h0 (sub_nonneg.mpr h0le), pow_nonneg ht.le 8]
  have hone : |(θ : E) 1 - 0| ≤ t ^ 4 := by
    simp only [sub_zero]
    linarith [pow_nonneg ht.le 4]
  have htwo : |(θ : E) 2 - 2| ≤ 2 ^ (4 : ℕ) := by
    have h := coord_le_norm (θ : E) 2
    rw [hunit] at h
    have hh := abs_le.mp h
    rw [abs_le]
    constructor <;> linarith [hh.1, hh.2]
  have H0 := (power_on_scale ht (a := 3 / 4) (m := 8) (n := 6) (by norm_num)).ge.trans
    (negative_power_lower hzero (by norm_num))
  have H1 := (power_on_scale ht (a := 3 / 4) (m := 4) (n := 3) (by norm_num)).ge.trans
    (negative_power_lower hone (by norm_num))
  have H2 := (power_on_scale (t := 2) (by norm_num) (a := 1 / 4) (m := 4) (n := 1)
    (by norm_num)).ge.trans (negative_power_lower htwo (by norm_num))
  have hprod := mul_le_mul' (mul_le_mul' H0 H1) H2
  have hscale : ENNReal.ofReal ((t ^ 9)⁻¹ / 2) =
      ENNReal.ofReal ((t ^ 6)⁻¹) * ENNReal.ofReal ((t ^ 3)⁻¹) *
        ENNReal.ofReal (((2 : ℝ) ^ (1 : ℕ))⁻¹) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  rw [hscale, product, Fin.prod_univ_three]
  simp only [factor, coordinateBasis, EuclideanSpace.inner_basisFun_real]
  exact hprod

private theorem raw_integral_top :
    (∫⁻ θ, product θ ∂coneMeasure 3) = ⊤ := by
  by_contra h
  let L := ∫⁻ θ, product θ ∂coneMeasure 3
  have hfinite : L ≠ ⊤ := h
  have hlower (t : ℝ) (ht : 0 < t) (ht₁ : t ≤ 1) :
      ENNReal.ofReal (1 / (512 * t)) ≤ L := by
    calc
      _ = ENNReal.ofReal ((t ^ 9)⁻¹ / 2) * ENNReal.ofReal (t ^ 8 / 256) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp
        norm_num
      _ ≤ ENNReal.ofReal ((t ^ 9)⁻¹ / 2) * coneMeasure 3 (cap t) :=
        mul_le_mul' le_rfl (cap_measure t ht ht₁)
      _ = ∫⁻ θ, (cap t).indicator (fun _ => ENNReal.ofReal ((t ^ 9)⁻¹ / 2)) θ
          ∂coneMeasure 3 :=
        (lintegral_indicator_const (measurableSet_cap t) _).symm
      _ ≤ L := by
        apply lintegral_mono
        intro θ
        by_cases hθ : θ ∈ cap t
        · simp only [indicator_of_mem hθ]
          exact product_lower ht hθ
        · simp [indicator_of_notMem hθ]
  let t := 1 / (512 * (L.toReal + 1))
  have ht : 0 < t := by dsimp [t]; positivity
  have ht₁ : t ≤ 1 := by
    dsimp [t]
    rw [div_le_one (by positivity)]
    linarith [ENNReal.toReal_nonneg (a := L)]
  have hb := ENNReal.toReal_mono hfinite (hlower t ht ht₁)
  rw [ENNReal.toReal_ofReal (by positivity)] at hb
  have htval : 1 / (512 * t) = L.toReal + 1 := by
    dsimp [t]
    field_simp
  rw [htval] at hb
  linarith [ENNReal.toReal_nonneg (a := L)]

private theorem probability_integral_top :
    (∫⁻ θ, product θ ∂sphereProbability 3) = ⊤ := by
  have hfinite : coneMeasure 3 univ < ⊤ := by
    rw [coneMeasure_apply MeasurableSet.univ]
    have hsub : Subtype.val '' ({y : ({0}ᶜ : Set E) |
          (homeomorphUnitSphereProd E y).1 ∈ (univ : Set S)} ∩
        Subtype.val ⁻¹' Metric.ball (0 : E) 1) ⊆ Metric.ball (0 : E) 1 := by
      rintro _ ⟨y, hy, rfl⟩
      exact hy.2
    exact (measure_mono hsub).trans_lt measure_ball_lt_top
  have hminv : (coneMeasure 3 univ)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr hfinite.ne
  unfold sphereProbability
  rw [lintegral_smul_measure, raw_integral_top, smul_eq_mul, ENNReal.mul_top hminv]

end OMA.S_mo_442056

open OMA.S_mo_442056 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_442056.main) := by
  intro h
  have he (i j : Fin 3) (hij : i ≠ j) :
      ⟪coordinateBasis i, coordinateBasis j⟫ = 0 :=
    (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.inner_eq_zero hij
  have hx : shifts ∉ Metric.sphere (0 : E) 1 := by
    intro hs
    have hu := sphere_norm ⟨shifts, hs⟩
    have hsq := norm_sq shifts
    change ‖shifts‖ = 1 at hu
    rw [hu] at hsq
    change (1 : ℝ) ^ 2 = 1 ^ 2 + 0 ^ 2 + 2 ^ 2 at hsq
    norm_num at hsq
  have hinj : Function.Injective shifts.ofLp := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num [shifts] at hij
  have ha (j : Fin 3) : 0 < exponents j ∧ exponents j < 1 := by
    fin_cases j <;> norm_num [exponents]
  have hsum : (∑ j, exponents j) < (3 : ℝ) - 1 := by
    rw [Fin.sum_univ_three]
    change (3 / 4 : ℝ) + 3 / 4 + 1 / 4 < 3 - 1
    norm_num
  obtain ⟨p, hp, _, C, _, hfinite, hbound⟩ :=
    h 3 (by omega) coordinateBasis shifts exponents he hx hinj ha hsum
  have hright : ENNReal.ofReal C *
      ∏ j, (∫⁻ θ, factor (coordinateBasis j) (shifts.ofLp j) (p * exponents j) θ
        ∂sphereProbability 3) ^ (1 / p) < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.prod_lt_top
      (fun j _ => (ENNReal.rpow_lt_top_iff_of_pos
        (one_div_pos.mpr (by linarith only [hp]))).mpr (hfinite j)))
  change (∫⁻ θ, product θ ∂sphereProbability 3) ≤ _ at hbound
  exact (hbound.trans_lt hright).ne probability_integral_top
