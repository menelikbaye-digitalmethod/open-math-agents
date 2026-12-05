import OMAStatements.S_mo_306100

namespace OMA.X_mo_306100

open OMA.S_mo_306100 MeasureTheory Set Filter
open scoped Topology

noncomputable def coordinate (t : ℝ) : ℝ := t / Real.sqrt (1 + t ^ 2)

theorem coordinate_identity (t : ℝ) : 1 - coordinate t ^ 2 = 1 / (1 + t ^ 2) := by
  unfold coordinate
  rw [div_pow, Real.sq_sqrt (by positivity : 0 ≤ 1 + t ^ 2)]
  field_simp
  ring

theorem coordinate_deriv (t : ℝ) :
    HasDerivAt coordinate (1 / ((1 + t ^ 2) * Real.sqrt (1 + t ^ 2))) t := by
  unfold coordinate
  have ht : 0 < 1 + t ^ 2 := by positivity
  have h0 : HasDerivAt (fun x : ℝ => x) 1 t := hasDerivAt_id' t
  have h : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * t) t := by
    simpa using (h0.pow 2).const_add (1 : ℝ)
  have hs := Real.sq_sqrt ht.le
  have hsn : Real.sqrt (1 + t ^ 2) ≠ 0 := (Real.sqrt_pos_of_pos ht).ne'
  have hh := h0.fun_div (h.sqrt ht.ne') hsn
  have hnum : Real.sqrt (1 + t ^ 2) - t * (2 * t / (2 * Real.sqrt (1 + t ^ 2))) =
      1 / Real.sqrt (1 + t ^ 2) := by
    field_simp
    nlinarith
  refine hh.congr_deriv ?_
  rw [one_mul, hnum, hs, div_div, mul_comm]

theorem quadratic_reduce (A t : ℝ) :
    radical A (coordinate t) =
      (1 + 2 * A * t * (1 + t ^ 2) - A ^ 2 * (1 + t ^ 2) ^ 2) / (1 + t ^ 2) ^ 2 := by
  have ht : 0 < 1 + t ^ 2 := by positivity
  have hs : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos_of_pos ht
  have hs2 := Real.sq_sqrt ht.le
  have hr : radical A (coordinate t) = (1 - coordinate t ^ 2) ^ 2 +
      2 * A * coordinate t * Real.sqrt (1 - coordinate t ^ 2) - A ^ 2 := by
    unfold radical
    ring
  have hprod : coordinate t * Real.sqrt (1 - coordinate t ^ 2) = t / (1 + t ^ 2) := by
    rw [coordinate_identity, Real.sqrt_div zero_le_one, Real.sqrt_one, coordinate,
      div_mul_div_comm, mul_one, ← pow_two, hs2]
  rw [hr, mul_assoc (2 * A), hprod, coordinate_identity]
  field_simp

theorem endpoint_coordinate (a : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) :
    coordinate (tLeft a) = zLeft a ∧ coordinate (tRight a) = zRight a := by
  let U := Real.sqrt (a * (a + 2))
  let B := Real.sqrt (1 - a ^ 2)
  have hu : 0 < U := by dsimp [U]; positivity
  have hu2 : U ^ 2 = a * (a + 2) := Real.sq_sqrt (by positivity)
  have hb0 : 0 ≤ B := Real.sqrt_nonneg _
  have hb2 : B ^ 2 = 1 - a ^ 2 := Real.sq_sqrt (by nlinarith)
  have hb1 : B ≤ 1 := by nlinarith [sq_nonneg a]
  have hden : 0 < a * U := by positivity
  have hcalc (ε : ℝ) (hε : ε ^ 2 = 1) (hpos : 0 < a + 1 + ε * B) :
      coordinate ((1 + ε * (a + 1) * B) / (a * U)) =
        (a ^ 2 + a + ε * (a + 2) * B) / (2 * (a + 1)) := by
    have hs : Real.sqrt (1 + ((1 + ε * (a + 1) * B) / (a * U)) ^ 2) =
        (a + 1 + ε * B) / (a * U) := by
      apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (div_nonneg hpos.le hden.le)).mp
      rw [Real.sq_sqrt (by positivity)]
      field_simp
      linear_combination a ^ 2 * hu2 +
        ((a + 1) ^ 2 - 1) * (B ^ 2 * hε + hb2)
    unfold coordinate
    rw [hs]
    field_simp
    linear_combination -(a + 2) * (B ^ 2 * hε + hb2)
  constructor
  · have hl := hcalc (-1) (by norm_num) (by linarith)
    rw [show (-1 : ℝ) * (a + 1) * B = -((a + 1) * B) by ring,
      show (-1 : ℝ) * (a + 2) * B = -((a + 2) * B) by ring, ← sub_eq_add_neg,
      ← sub_eq_add_neg] at hl
    exact hl
  · simpa [tRight, zRight, U, B] using hcalc 1 (by norm_num) (by linarith)

theorem root_order (a : ℝ) (ha : 0 < a) (ha1 : a < 1) : tLeft a < tRight a := by
  unfold tLeft tRight
  have hB : 0 < Real.sqrt (1 - a ^ 2) := Real.sqrt_pos_of_pos (by nlinarith)
  have hD : 0 < a * Real.sqrt (a * (a + 2)) := by positivity
  apply (div_lt_div_iff_of_pos_right hD).2
  linarith [mul_pos (show 0 < a + 1 by positivity) hB]

theorem parameter_zero : parameter 0 = 0 := by norm_num [parameter]

theorem parameter_one : parameter 1 = 3 * Real.sqrt 3 / 4 := by
  have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  norm_num [parameter]
  rw [pow_succ, h]

theorem parameter_cover (A : ℝ) (h0 : 0 ≤ A) (h1 : A ≤ 3 * Real.sqrt 3 / 4) :
    ∃ a ∈ Icc (0 : ℝ) 1, parameter a = A := by
  have hc : ContinuousOn parameter (Icc 0 1) := by
    intro a ha
    apply ContinuousAt.continuousWithinAt
    have hp : 0 ≤ a := ha.1
    unfold parameter
    fun_prop (disch := positivity)
  apply intermediate_value_Icc zero_le_one hc
  rw [parameter_zero, parameter_one]
  exact ⟨h0, h1⟩

theorem parameter_positive (a : ℝ) (ha : 0 < a) : 0 < parameter a := by
  unfold parameter
  positivity

theorem height_positive (a : ℝ) (ha : 0 < a) : 0 < height a := by
  unfold height
  positivity

set_option maxHeartbeats 1500000 in
theorem factored_quartic (a t : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) :
    1 + 2 * parameter a * t * (1 + t ^ 2) - parameter a ^ 2 * (1 + t ^ 2) ^ 2 =
      parameter a ^ 2 * (t - tLeft a) * (tRight a - t) *
        ((t - pairCenter a) ^ 2 + height a ^ 2) := by
  let v := a * (a + 2)
  let U := Real.sqrt v
  let q := U * t
  let B := Real.sqrt (1 - a ^ 2)
  let W := Real.sqrt ((a + 1) * (a + 3))
  have hu : 0 < U := by dsimp [U, v]; positivity
  have hv : 0 < v := by dsimp [v]; positivity
  have hu2 : U ^ 2 = v := Real.sq_sqrt hv.le
  have hb2 : B ^ 2 = 1 - a ^ 2 := Real.sq_sqrt (by nlinarith)
  have hw2 : W ^ 2 = (a + 1) * (a + 3) := Real.sq_sqrt (by positivity)
  have ha1' : a + 1 ≠ 0 := by positivity
  have ha2 : a + 2 ≠ 0 := by positivity
  let P := (a + 1) ^ 2 * (1 - a ^ 2) - (a * q - 1) ^ 2
  let S := ((a + 2) * q - 1) ^ 2 + (a + 1) ^ 2 * ((a + 1) * (a + 3))
  have hreal : (t - tLeft a) * (tRight a - t) = P / (a * U) ^ 2 := by
    change (t - (1 - (a + 1) * B) / (a * U)) * ((1 + (a + 1) * B) / (a * U) - t) =
      P / (a * U) ^ 2
    dsimp only [P, q]
    field_simp [ha.ne', hu.ne']
    linear_combination (a + 1) ^ 2 * hb2
  have hcomplex : (t - pairCenter a) ^ 2 + height a ^ 2 = S / ((a + 2) * U) ^ 2 := by
    change (t - 1 / ((a + 2) * U)) ^ 2 + ((a + 1) * W / ((a + 2) * U)) ^ 2 =
      S / ((a + 2) * U) ^ 2
    dsimp only [S, q]
    field_simp [ha2, hu.ne']
    linear_combination (a + 1) ^ 2 * hw2
  have hnorm : parameter a ^ 2 / ((a * U) ^ 2 * ((a + 2) * U) ^ 2) =
      1 / (4 * (a + 1) ^ 2 * v) := by
    have hUprod : a * U * ((a + 2) * U) = U ^ 4 := by
      calc
        _ = v * U ^ 2 := by dsimp only [v]; ring
        _ = _ := by rw [← hu2]; ring
    rw [← mul_pow, hUprod, ← hu2]
    change (U ^ 3 / (2 * (a + 1))) ^ 2 / (U ^ 4) ^ 2 =
      1 / (4 * (a + 1) ^ 2 * U ^ 2)
    field_simp [hu.ne', ha1']
    ring
  let T (x : ℝ) := 4 * (a + 1) ^ 2 * x + 4 * (a + 1) * x ^ 2 * q +
    4 * (a + 1) * x * q ^ 3 - x ^ 4 - 2 * x ^ 3 * q ^ 2 - x ^ 2 * q ^ 4
  have hT : P * S = T v := by
    dsimp only [P, S, T, v]
    ring
  calc
    _ = T v / (4 * (a + 1) ^ 2 * v) := by
      rw [← hu2]
      change 1 + 2 * (U ^ 3 / (2 * (a + 1))) * t * (1 + t ^ 2) -
        (U ^ 3 / (2 * (a + 1))) ^ 2 * (1 + t ^ 2) ^ 2 =
        T (U ^ 2) / (4 * (a + 1) ^ 2 * U ^ 2)
      dsimp only [T, q]
      field_simp [ha1', hu.ne']
      ring
    _ = _ := by
      rw [← hT, mul_assoc (parameter a ^ 2) (t - tLeft a), hreal, hcomplex]
      calc
        _ = P * S * (1 / (4 * (a + 1) ^ 2 * v)) := by ring
        _ = _ := by rw [← hnorm]; field_simp [ha.ne', hu.ne', ha2]

theorem rootDistance_positive (r u v : ℝ) (hv : 0 < v) : 0 < rootDistance r u v := by
  unfold rootDistance
  positivity

theorem rootDistance_square (r u v : ℝ) : rootDistance r u v ^ 2 = (r - u) ^ 2 + v ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem ellipticParameter_range {l r u v : ℝ} (hlr : l < r) (hv : 0 < v) :
    0 ≤ ellipticParameter l r u v ∧ ellipticParameter l r u v < 1 := by
  let U := rootDistance l u v
  let V := rootDistance r u v
  let D := (l - u) * (r - u) + v ^ 2
  have hU : 0 < U := rootDistance_positive _ _ _ hv
  have hV : 0 < V := rootDistance_positive _ _ _ hv
  have hUV : 0 < U * V := by positivity
  have hgap : 0 < (U * V) ^ 2 - D ^ 2 := by
    rw [mul_pow, show U ^ 2 = _ from rootDistance_square l u v,
      show V ^ 2 = _ from rootDistance_square r u v]
    have he : ((l - u) ^ 2 + v ^ 2) * ((r - u) ^ 2 + v ^ 2) - D ^ 2 =
        v ^ 2 * (r - l) ^ 2 := by dsimp [D]; ring
    rw [he]
    positivity
  have hD : |D| < U * V := by
    apply (sq_lt_sq₀ (abs_nonneg _) hUV.le).1
    rw [sq_abs]
    linarith
  have h₁ : -1 < D / (U * V) := (lt_div_iff₀ hUV).2 (by linarith [(abs_lt.mp hD).1])
  have h₂ : D / (U * V) ≤ 1 := (div_le_iff₀ hUV).2 (by linarith [(abs_lt.mp hD).2])
  change 0 ≤ (1 - D / (U * V)) / 2 ∧ (1 - D / (U * V)) / 2 < 1
  constructor <;> linarith

noncomputable def ellipticDensity (m θ : ℝ) : ℝ := 1 / Real.sqrt (1 - m * Real.sin θ ^ 2)

theorem ellipticRad_positive {m : ℝ} (hm : 0 ≤ m) (hm1 : m < 1) (θ : ℝ) :
    0 < 1 - m * Real.sin θ ^ 2 := by
  have h := mul_le_mul_of_nonneg_left (Real.sin_sq_le_one θ) hm
  linarith

theorem ellipticDensity_continuous {m : ℝ} (hm : 0 ≤ m) (hm1 : m < 1) :
    Continuous (ellipticDensity m) := by
  unfold ellipticDensity
  apply continuous_const.div (Real.continuous_sqrt.comp (by fun_prop))
  exact fun θ => (Real.sqrt_pos_of_pos (ellipticRad_positive hm hm1 θ)).ne'

theorem ellipticK_double {m : ℝ} (hm : 0 ≤ m) (hm1 : m < 1) :
    (∫ θ in (0 : ℝ)..Real.pi / 2, ellipticDensity m (2 * θ)) = ellipticK m := by
  let f := ellipticDensity m
  have hf := ellipticDensity_continuous hm hm1
  have hr : ∫ θ in Real.pi / 2..Real.pi, f θ = ∫ θ in (0 : ℝ)..Real.pi / 2, f θ := by
    have haux := intervalIntegral.integral_comp_sub_left
      (f := f) (a := 0) (b := Real.pi / 2) Real.pi
    have hzero : Real.pi - Real.pi / 2 = Real.pi / 2 := by ring
    simpa only [f, ellipticDensity, Real.sin_pi_sub, hzero, sub_zero] using haux.symm
  have h := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ := volume) 0 (Real.pi / 2)) (hf.intervalIntegrable (Real.pi / 2) Real.pi)
  change (∫ θ in (0 : ℝ)..Real.pi / 2, f (2 * θ)) =
    ∫ θ in (0 : ℝ)..Real.pi / 2, f θ
  rw [intervalIntegral.integral_comp_mul_left f (show (2 : ℝ) ≠ 0 by norm_num)]
  rw [mul_zero, show 2 * (Real.pi / 2) = Real.pi by ring, ← h, hr, smul_eq_mul]
  ring

noncomputable def angleDen (U V θ : ℝ) : ℝ :=
  V * Real.cos θ ^ 2 + U * Real.sin θ ^ 2

theorem angleDen_pos {U V : ℝ} (hU : 0 < U) (hV : 0 < V) (θ : ℝ) :
    0 < angleDen U V θ := by
  have hm : 0 < min U V := lt_min hU hV
  have hle : min U V ≤ angleDen U V θ := by
    have hs := mul_le_mul_of_nonneg_right (min_le_left U V) (sq_nonneg (Real.sin θ))
    have hc := mul_le_mul_of_nonneg_right (min_le_right U V) (sq_nonneg (Real.cos θ))
    calc
      min U V = min U V * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by simp
      _ ≤ angleDen U V θ := by unfold angleDen; linarith
  exact hm.trans_le hle

noncomputable def angleMap (l r U V θ : ℝ) : ℝ :=
  l + (r - l) * U * Real.sin θ ^ 2 / angleDen U V θ

noncomputable def angleSlope (l r U V θ : ℝ) : ℝ :=
  2 * (r - l) * U * V * Real.sin θ * Real.cos θ / angleDen U V θ ^ 2

theorem angleMap_deriv (l r U V θ : ℝ) (hU : 0 < U) (hV : 0 < V) :
    HasDerivAt (angleMap l r U V) (angleSlope l r U V θ) θ := by
  have hs : HasDerivAt (fun x => Real.sin x ^ 2) (2 * Real.sin θ * Real.cos θ) θ := by
    simpa using (Real.hasDerivAt_sin θ).fun_pow 2
  have hc : HasDerivAt (fun x => Real.cos x ^ 2) (2 * Real.cos θ * -Real.sin θ) θ := by
    simpa using (Real.hasDerivAt_cos θ).fun_pow 2
  have hnum := hs.const_mul ((r - l) * U)
  have hden : HasDerivAt (angleDen U V) (2 * (U - V) * Real.sin θ * Real.cos θ) θ := by
    have hd := (hc.const_mul V).add (hs.const_mul U)
    refine hd.congr_deriv ?_
    ring
  have hd := ((hnum.fun_div hden (angleDen_pos hU hV θ).ne').const_add l)
  refine hd.congr_deriv ?_
  unfold angleSlope
  congr 1
  unfold angleDen
  linear_combination
    (2 * (r - l) * U * V * Real.sin θ * Real.cos θ) * Real.sin_sq_add_cos_sq θ

theorem angleMap_ends (l r U V : ℝ) (hU : 0 < U) :
    angleMap l r U V 0 = l ∧ angleMap l r U V (Real.pi / 2) = r := by
  constructor
  · simp [angleMap, angleDen]
  · simp [angleMap, angleDen, hU.ne']

theorem angleMap_factors (l r U V θ : ℝ) (hU : 0 < U) (hV : 0 < V) :
    (angleMap l r U V θ - l) * (r - angleMap l r U V θ) =
      (r - l) ^ 2 * (U * V) * Real.sin θ ^ 2 * Real.cos θ ^ 2 / angleDen U V θ ^ 2 := by
  unfold angleMap
  have hD := (angleDen_pos hU hV θ).ne'
  field_simp [hD]
  unfold angleDen
  ring

set_option maxHeartbeats 700000 in
theorem angleMap_quadratic (l r u v θ : ℝ) (hv : 0 < v) :
    let U := rootDistance l u v
    let V := rootDistance r u v
    (angleMap l r U V θ - u) ^ 2 + v ^ 2 =
      (U * V) ^ 2 * (1 - ellipticParameter l r u v * Real.sin (2 * θ) ^ 2) /
        angleDen U V θ ^ 2 := by
  intro U V
  let m := ellipticParameter l r u v
  let D := (l - u) * (r - u) + v ^ 2
  let H := angleDen U V θ
  have hU : 0 < U := rootDistance_positive _ _ _ hv
  have hV : 0 < V := rootDistance_positive _ _ _ hv
  have hH : 0 < H := angleDen_pos hU hV θ
  have hU2 : U ^ 2 = (l - u) ^ 2 + v ^ 2 := rootDistance_square l u v
  have hV2 : V ^ 2 = (r - u) ^ 2 + v ^ 2 := rootDistance_square r u v
  have hm : 2 * m * (U * V) = U * V - D := by
    change 2 * ((1 - D / (U * V)) / 2) * (U * V) = U * V - D
    field_simp [hU.ne', hV.ne']
  change (angleMap l r U V θ - u) ^ 2 + v ^ 2 =
    (U * V) ^ 2 * (1 - m * Real.sin (2 * θ) ^ 2) / H ^ 2
  have ht : angleMap l r U V θ - u =
      ((l - u) * V * Real.cos θ ^ 2 + (r - u) * U * Real.sin θ ^ 2) / H := by
    unfold angleMap
    change l + (r - l) * U * Real.sin θ ^ 2 / H - u = _
    field_simp [hH.ne']
    dsimp [H, angleDen]
    ring
  apply (eq_div_iff (pow_ne_zero 2 hH.ne')).2
  calc
    _ = ((l - u) * V * Real.cos θ ^ 2 + (r - u) * U * Real.sin θ ^ 2) ^ 2 +
      v ^ 2 * H ^ 2 := by rw [ht, div_pow]; field_simp [hH.ne']
    _ = V ^ 2 * ((l - u) ^ 2 + v ^ 2) * Real.cos θ ^ 4 +
      2 * U * V * D * Real.cos θ ^ 2 * Real.sin θ ^ 2 +
      U ^ 2 * ((r - u) ^ 2 + v ^ 2) * Real.sin θ ^ 4 := by
        dsimp [H, angleDen, D]; ring
    _ = _ := by
      rw [← hU2, ← hV2, Real.sin_two_mul]
      have hrad : 1 - m * (2 * Real.sin θ * Real.cos θ) ^ 2 =
          (Real.sin θ ^ 2 + Real.cos θ ^ 2) ^ 2 -
            4 * m * Real.cos θ ^ 2 * Real.sin θ ^ 2 := by simp; ring
      rw [hrad]
      linear_combination 2 * U * V * Real.cos θ ^ 2 * Real.sin θ ^ 2 * hm

noncomputable def leftDistance (a : ℝ) : ℝ := rootDistance (tLeft a) (pairCenter a) (height a)

noncomputable def rightDistance (a : ℝ) : ℝ := rootDistance (tRight a) (pairCenter a) (height a)

noncomputable def realModulus (a : ℝ) : ℝ := ellipticParameter (tLeft a) (tRight a) (pairCenter a) (height a)

noncomputable def ellipticFactor (a : ℝ) : ℝ :=
  2 / (parameter a * Real.sqrt (leftDistance a * rightDistance a))

noncomputable def curveParameter (a : ℝ) : ℝ → ℝ :=
  angleMap (tLeft a) (tRight a) (leftDistance a) (rightDistance a)

noncomputable def curve (a : ℝ) (θ : ℝ) : ℝ := coordinate (curveParameter a θ)

noncomputable def curveSlope (a θ : ℝ) : ℝ :=
  (1 / ((1 + curveParameter a θ ^ 2) * Real.sqrt (1 + curveParameter a θ ^ 2))) *
    angleSlope (tLeft a) (tRight a) (leftDistance a) (rightDistance a) θ

theorem curve_deriv (a θ : ℝ) (ha : 0 < a) : HasDerivAt (curve a) (curveSlope a θ) θ := by
  have hv := height_positive a ha
  have hU : 0 < leftDistance a := rootDistance_positive _ _ _ hv
  have hV : 0 < rightDistance a := rootDistance_positive _ _ _ hv
  exact (coordinate_deriv (curveParameter a θ)).comp θ (angleMap_deriv _ _ _ _ _ hU hV)

set_option maxHeartbeats 1200000 in
theorem curve_integrand {a θ : ℝ} (ha : 0 < a) (ha1 : a < 1) (hθ : θ ∈ Ioo 0 (Real.pi / 2)) :
    integrand a (curve a θ) * curveSlope a θ =
      ellipticFactor a * ellipticDensity (realModulus a) (2 * θ) := by
  let A := parameter a
  let l := tLeft a
  let r := tRight a
  let u := pairCenter a
  let v := height a
  let U := leftDistance a
  let V := rightDistance a
  let H := angleDen U V θ
  let T := curveParameter a θ
  let S := 1 + T ^ 2
  let G := 1 - realModulus a * Real.sin (2 * θ) ^ 2
  let c := Real.cos θ
  let s := Real.sin θ
  have ha' : 0 < A := parameter_positive a ha
  have hlr : l < r := root_order a ha ha1
  have hv : 0 < v := height_positive a ha
  have hU : 0 < U := rootDistance_positive _ _ _ hv
  have hV : 0 < V := rootDistance_positive _ _ _ hv
  have hH : 0 < H := angleDen_pos hU hV θ
  have hS : 0 < S := by dsimp only [S]; positivity
  have hm := ellipticParameter_range (u := u) hlr hv
  have hG : 0 < G := ellipticRad_positive hm.1 hm.2 _
  have hs : 0 < s := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
  have hc : 0 < c := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  have h1 : 1 - coordinate T ^ 2 = 1 / S := coordinate_identity T
  have hr : radical A (coordinate T) =
      A ^ 2 * ((T - l) * (r - T)) * ((T - u) ^ 2 + v ^ 2) / S ^ 2 := by
    rw [quadratic_reduce, factored_quartic a T ha ha1.le]
    change A ^ 2 * (T - l) * (r - T) * ((T - u) ^ 2 + v ^ 2) / S ^ 2 = _
    ring
  have hL : (T - l) * (r - T) = (r - l) ^ 2 * (U * V) * s ^ 2 * c ^ 2 / H ^ 2 :=
    angleMap_factors _ _ _ _ _ hU hV
  have hQ : (T - u) ^ 2 + v ^ 2 = (U * V) ^ 2 * G / H ^ 2 :=
    angleMap_quadratic _ _ _ _ _ hv
  have hnonneg : 0 ≤ (1 - coordinate T ^ 2) * radical A (coordinate T) := by
    rw [h1, hr, hL, hQ]
    positivity
  have hroot : Real.sqrt ((1 - coordinate T ^ 2) * radical A (coordinate T)) =
      A * (r - l) * U * V * Real.sqrt (U * V) * s * c * Real.sqrt G /
        (H ^ 2 * (S * Real.sqrt S)) := by
    have hright : 0 ≤ A * (r - l) * U * V * Real.sqrt (U * V) * s * c * Real.sqrt G /
        (H ^ 2 * (S * Real.sqrt S)) :=
      div_nonneg (by positivity) (by positivity)
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) hright).mp
    rw [Real.sq_sqrt hnonneg, h1, hr, hL, hQ]
    simp only [div_pow, mul_pow, Real.sq_sqrt (mul_nonneg hU.le hV.le),
      Real.sq_sqrt hG.le, Real.sq_sqrt hS.le]
    field_simp [hH.ne', hS.ne']
  change (1 / Real.sqrt ((1 - coordinate T ^ 2) * radical A (coordinate T))) *
      (1 / (S * Real.sqrt S) * (2 * (r - l) * U * V * s * c / H ^ 2)) =
    (2 / (A * Real.sqrt (U * V))) * (1 / Real.sqrt G)
  rw [hroot]
  have hsS : 0 < Real.sqrt S := Real.sqrt_pos_of_pos hS
  have hsUV : 0 < Real.sqrt (U * V) := Real.sqrt_pos_of_pos (mul_pos hU hV)
  have hsG : 0 < Real.sqrt G := Real.sqrt_pos_of_pos hG
  have hd : 0 < r - l := sub_pos.mpr hlr
  field_simp [ha'.ne', hd.ne', hU.ne', hV.ne', hH.ne', hS.ne', hsS.ne', hsUV.ne',
    hsG.ne', hs.ne', hc.ne']

theorem integral_real_form {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    IntervalIntegrable (integrand a) volume (zLeft a) (zRight a) ∧
    (∫ y in zLeft a..zRight a, integrand a y) = closedForm a := by
  let g (θ : ℝ) := ellipticFactor a * ellipticDensity (realModulus a) (2 * θ)
  let f (θ : ℝ) := integrand a (curve a θ) * curveSlope a θ
  have hpi := Real.pi_div_two_pos
  have hdir (θ : ℝ) (_ : θ ∈ Ioo 0 (Real.pi / 2)) :=
    curve_deriv a θ ha
  have hden (θ : ℝ) (hθ : θ ∈ Ioo 0 (Real.pi / 2)) : 0 ≤ curveSlope a θ := by
    have hsin : 0 < Real.sin θ :=
      Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
    have hcos : 0 < Real.cos θ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    have hsub := sub_pos.mpr (root_order a ha ha1)
    have hv := height_positive a ha
    have hu : 0 < leftDistance a := rootDistance_positive _ _ _ hv
    have hw : 0 < rightDistance a := rootDistance_positive _ _ _ hv
    unfold curveSlope angleSlope
    positivity
  have hcont : ContinuousOn (curve a) (uIcc (0 : ℝ) (Real.pi / 2)) :=
    (continuous_iff_continuousAt.2 fun θ => (curve_deriv a θ ha).continuousAt).continuousOn
  obtain ⟨hleft, hright⟩ := endpoint_coordinate a ha ha1.le
  have hends := angleMap_ends (tLeft a) (tRight a) (leftDistance a) (rightDistance a)
    (rootDistance_positive _ _ _ (height_positive a ha))
  have h0 : curve a 0 = zLeft a := by
    unfold curve
    change coordinate (angleMap _ _ _ _ _) = _
    rw [hends.1, hleft]
  have h2 : curve a (Real.pi / 2) = zRight a := by
    unfold curve
    change coordinate (angleMap _ _ _ _ _) = _
    rw [hends.2, hright]
  have hder : ∀ θ ∈ Ioo (min 0 (Real.pi / 2)) (max 0 (Real.pi / 2)),
      HasDerivAt (curve a) (curveSlope a θ) θ := by
    simpa only [min_eq_left hpi.le, max_eq_right hpi.le] using hdir
  have hnonneg : ∀ θ ∈ Ioo (min 0 (Real.pi / 2)) (max 0 (Real.pi / 2)),
      0 ≤ curveSlope a θ := by
    simpa only [min_eq_left hpi.le, max_eq_right hpi.le] using hden
  have hgm := ellipticParameter_range (u := pairCenter a) (root_order a ha ha1) (height_positive a ha)
  have hgc : Continuous g := continuous_const.mul
    ((ellipticDensity_continuous hgm.1 hgm.2).comp (by fun_prop))
  have hgi : IntervalIntegrable g volume 0 (Real.pi / 2) := hgc.intervalIntegrable _ _
  have heq : f =ᵐ[volume.restrict (Ioo (0 : ℝ) (Real.pi / 2))] g :=
    (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun _ h =>
      curve_integrand ha ha1 h)
  have hfi : IntervalIntegrable f volume 0 (Real.pi / 2) := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hpi.le] at hgi ⊢
    exact hgi.congr heq.symm
  constructor
  · have hi := (intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonneg
      (g := integrand a) hcont hder hnonneg).1 hfi
    simpa only [h0, h2] using hi
  · have hchange := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
      (g := integrand a) hcont hder hnonneg
    rw [h0, h2] at hchange
    rw [← hchange]
    change (∫ θ in (0 : ℝ)..Real.pi / 2, f θ) = closedForm a
    have heqi : (∫ θ in (0 : ℝ)..Real.pi / 2, f θ) =
        ∫ θ in (0 : ℝ)..Real.pi / 2, g θ := by
      simp only [intervalIntegral.integral_of_le hpi.le, integral_Ioc_eq_integral_Ioo]
      exact integral_congr_ae heq
    rw [heqi]
    unfold g
    rw [intervalIntegral.integral_const_mul, ellipticK_double (m := realModulus a) hgm.1 hgm.2]
    rfl

theorem coordinate_range (t : ℝ) : coordinate t ∈ Ioo (-1 : ℝ) 1 := by
  have hp : 0 < 1 / (1 + t ^ 2) := by positivity
  have hsq : coordinate t ^ 2 < 1 := by linarith [coordinate_identity t]
  constructor
  · by_contra! hn
    nlinarith
  · by_contra! hn
    nlinarith

theorem integrand_zero_change (t : ℝ) :
    integrand 0 (coordinate t) * (1 / ((1 + t ^ 2) * Real.sqrt (1 + t ^ 2))) = 1 := by
  let D := 1 + t ^ 2
  have hD : 0 < D := by dsimp [D]; positivity
  have hT : 0 < Real.sqrt D := Real.sqrt_pos_of_pos hD
  have hr : radical (parameter 0) (coordinate t) = 1 / D ^ 2 := by
    rw [parameter_zero, quadratic_reduce]
    simp [D]
  have he : Real.sqrt ((1 / D) * (1 / D ^ 2)) = 1 / (D * Real.sqrt D) := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).1
    rw [Real.sq_sqrt (by positivity), div_pow, mul_pow, Real.sq_sqrt hD.le]
    field_simp [hD.ne']
  unfold integrand
  rw [coordinate_identity, hr]
  change (1 / Real.sqrt ((1 / D) * (1 / D ^ 2))) * (1 / (D * Real.sqrt D)) = 1
  rw [he]
  field_simp [hD.ne', hT.ne']

theorem zero_diverges :
    ¬ IntervalIntegrable (integrand 0) volume (zLeft 0) (zRight 0) := by
  intro hint
  have hl : zLeft 0 = -1 := by norm_num [zLeft]
  have hr : zRight 0 = 1 := by norm_num [zRight]
  rw [hl, hr] at hint
  have hmono : StrictMono coordinate := by
    apply strictMono_of_deriv_pos
    intro t
    rw [(coordinate_deriv t).deriv]
    positivity
  let J := ∫ y in (-1 : ℝ)..1, integrand 0 y
  let R := |J| + 1
  have hR : 0 < R := by dsimp only [R]; positivity
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a := -R) (b := R) (f := coordinate) (g := integrand 0)
    ((continuous_iff_continuousAt.2 fun t => (coordinate_deriv t).continuousAt).continuousOn)
    (fun t _ => coordinate_deriv t) (fun t _ => by positivity)
  have hlen : (∫ y in coordinate (-R)..coordinate R, integrand 0 y) = 2 * R := by
    rw [← hsub]
    simp only [Function.comp_apply, integrand_zero_change, intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hle := intervalIntegral.integral_mono_interval
    (coordinate_range (-R)).1.le (hmono.monotone (by linarith))
    (coordinate_range R).2.le (Eventually.of_forall fun _ => by unfold integrand; positivity) hint
  rw [hlen] at hle
  change 2 * R ≤ J at hle
  dsimp only [R] at hle
  linarith [le_abs_self J, abs_nonneg J]

theorem elliptic_bounds {m : ℝ} (hm : 0 ≤ m) (hm1 : m < 1) :
    Real.pi / 2 ≤ ellipticK m ∧ ellipticK m ≤ (Real.pi / 2) / Real.sqrt (1 - m) := by
  have hi : IntervalIntegrable (ellipticDensity m) volume 0 (Real.pi / 2) :=
    (ellipticDensity_continuous hm hm1).intervalIntegrable _ _
  have hpi := Real.pi_div_two_pos.le
  have hOne : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 (Real.pi / 2) :=
    intervalIntegrable_const
  constructor
  · have hl := intervalIntegral.integral_mono_on hpi hOne hi (fun θ _ => by
      unfold ellipticDensity
      apply (le_div_iff₀ (Real.sqrt_pos_of_pos (ellipticRad_positive hm hm1 θ))).2
      rw [one_mul]
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (show 1 - m * Real.sin θ ^ 2 ≤ 1 by
        linarith [mul_nonneg hm (sq_nonneg (Real.sin θ))]))
    simpa [ellipticK, ellipticDensity] using hl
  · have hu := intervalIntegral.integral_mono_on hpi hi
      (intervalIntegrable_const (c := 1 / Real.sqrt (1 - m))) (fun θ _ => by
        unfold ellipticDensity
        apply one_div_le_one_div_of_le (Real.sqrt_pos_of_pos (by linarith))
        apply Real.sqrt_le_sqrt
        linarith [mul_le_mul_of_nonneg_left (Real.sin_sq_le_one θ) hm])
    simpa [ellipticK, ellipticDensity, div_eq_mul_inv] using hu

theorem end_values : realModulus 1 = 0 ∧ ellipticFactor 1 = 4 / 3 := by
  have heq : tLeft 1 = tRight 1 := by norm_num [tLeft, tRight]
  have hv := height_positive 1 zero_lt_one
  have hU : 0 < leftDistance 1 := rootDistance_positive _ _ _ hv
  have hdist : rightDistance 1 = leftDistance 1 := by unfold leftDistance rightDistance; rw [heq]
  have hm : realModulus 1 = 0 := by
    unfold realModulus ellipticParameter
    rw [← heq, ← sq (rootDistance (tLeft 1) (pairCenter 1) (height 1)), rootDistance_square,
      ← sq (tLeft 1 - pairCenter 1)]
    rw [div_self (by positivity)]
    norm_num
  let S := Real.sqrt (3 : ℝ)
  let W := Real.sqrt (8 : ℝ)
  have hs : 0 < S := by dsimp only [S]; positivity
  have hs2 : S ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hw2 : W ^ 2 = 8 := Real.sq_sqrt (by norm_num)
  have hp : parameter 1 = 3 * S / 4 := parameter_one
  have hl : tLeft 1 = 1 / S := by norm_num [tLeft, S]
  have hu : pairCenter 1 = 1 / (3 * S) := by norm_num [pairCenter, S]
  have hh : height 1 = 2 * W / (3 * S) := by norm_num [height, S, W]
  have hU2 : leftDistance 1 ^ 2 = (2 / S) ^ 2 := by
    unfold leftDistance
    rw [rootDistance_square, hl, hu, hh]
    rw [show 1 / S - 1 / (3 * S) = 2 / (3 * S) by field_simp [hs.ne']; ring]
    simp only [div_pow, mul_pow, hs2, hw2]
    norm_num
  have he : leftDistance 1 = 2 / S :=
    (sq_eq_sq₀ hU.le (by positivity)).1 hU2
  refine ⟨hm, ?_⟩
  unfold ellipticFactor
  rw [hp, hdist, ← sq, Real.sqrt_sq hU.le, he]
  field_simp [hs.ne']

theorem endpoint_limit :
    Tendsto (fun a : ℝ => ∫ y in zLeft a..zRight a, integrand a y)
      (𝓝[<] (1 : ℝ)) (𝓝 (2 * Real.pi / 3)) := by
  have hnear : ∀ᶠ a : ℝ in 𝓝[<] (1 : ℝ), 0 < a ∧ a < 1 := by
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one),
      @self_mem_nhdsWithin ℝ _ 1 (Iio 1)] with a h₁ h₂
    exact ⟨h₁, h₂⟩
  obtain ⟨hm₀, hfac₀⟩ := end_values
  have hmcont : ContinuousAt realModulus 1 := by
    unfold realModulus ellipticParameter rootDistance tLeft tRight pairCenter height
    fun_prop (disch := positivity)
  have hfaccont : ContinuousAt ellipticFactor 1 := by
    unfold ellipticFactor parameter leftDistance rightDistance rootDistance tLeft tRight pairCenter height
    fun_prop (disch := positivity)
  have hmt : Tendsto realModulus (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    rw [← hm₀]
    exact hmcont.tendsto.mono_left nhdsWithin_le_nhds
  have hft : Tendsto ellipticFactor (𝓝[<] (1 : ℝ)) (𝓝 (4 / 3)) := by
    rw [← hfac₀]
    exact hfaccont.tendsto.mono_left nhdsWithin_le_nhds
  have hupper : Tendsto (fun m : ℝ => (Real.pi / 2) / Real.sqrt (1 - m))
      (𝓝 0) (𝓝 (Real.pi / 2)) := by
    have hc : ContinuousAt (fun m : ℝ => (Real.pi / 2) / Real.sqrt (1 - m)) 0 := by
      fun_prop (disch := norm_num)
    simpa using hc.tendsto
  have hK : Tendsto (fun a => ellipticK (realModulus a)) (𝓝[<] (1 : ℝ)) (𝓝 (Real.pi / 2)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hupper.comp hmt)
    · filter_upwards [hnear] with a ha
      have h := ellipticParameter_range (u := pairCenter a) (root_order a ha.1 ha.2)
        (height_positive a ha.1)
      exact (elliptic_bounds h.1 h.2).1
    · filter_upwards [hnear] with a ha
      have h := ellipticParameter_range (u := pairCenter a) (root_order a ha.1 ha.2)
        (height_positive a ha.1)
      exact (elliptic_bounds h.1 h.2).2
  have hlim : Tendsto closedForm (𝓝[<] (1 : ℝ)) (𝓝 (2 * Real.pi / 3)) := by
    rw [show 2 * Real.pi / 3 = 4 / 3 * (Real.pi / 2) by ring]
    exact hft.mul hK
  apply hlim.congr'
  filter_upwards [hnear] with a ha
  exact (integral_real_form ha.1 ha.2).2.symm

end OMA.X_mo_306100

open OMA.S_mo_306100 OMA.X_mo_306100

theorem OMA.solution : type_of% @OMA.S_mo_306100.main := by
  refine ⟨parameter_cover, fun _ ha ha1 => integral_real_form ha ha1, zero_diverges, ?_,
    endpoint_limit⟩
  have h : zLeft 1 = zRight 1 := by norm_num [zLeft, zRight]
  rw [h, intervalIntegral.integral_same]
