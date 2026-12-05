import OMAStatements.S_mo_262592

open OMA.S_mo_262592 (k a q slope orbit decay regularHeun)
open MeasureTheory Topology

private lemma k_pos : (0 : ℝ) < k := by unfold k; norm_num

private lemma a_pos : (0 : ℝ) < a := by unfold a; norm_num

private lemma one_add_k_mul_pos {z : ℝ} (hz : 0 ≤ z) : 0 < 1 + k * z := by
  have hk := k_pos
  nlinarith

private lemma orbit_pos {x : ℝ} (hx : x ≠ 0) : 0 < orbit x := by
  unfold orbit
  have h1 : 0 < |x| ^ (12 / 19 : ℝ) := Real.rpow_pos_of_pos (abs_pos.mpr hx) _
  have h2 : 0 < (1 + k * x ^ 2) ^ (-2673170 / 3616327 : ℝ) :=
    Real.rpow_pos_of_pos (one_add_k_mul_pos (sq_nonneg x)) _
  have h3 : 0 < Real.exp (1776 / 1573 * x ^ 2) := Real.exp_pos _
  positivity

private lemma abs_rpow_hasDerivAt {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ => |t| ^ (12 / 19 : ℝ)) ((12 / 19 : ℝ) * |x| ^ (12 / 19 : ℝ) / x) x := by
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · have hev : (fun t : ℝ => |t| ^ (12 / 19 : ℝ)) =ᶠ[nhds x] fun t : ℝ => (-t) ^ (12 / 19 : ℝ) :=
      Filter.Eventually.mono (Iio_mem_nhds hlt) fun t ht => by dsimp only; rw [abs_of_neg ht]
    have hpos : 0 < -x := neg_pos.mpr hlt
    have hd : HasDerivAt (fun t : ℝ => (-t) ^ (12 / 19 : ℝ))
        ((12 / 19 : ℝ) * (-x) ^ (12 / 19 - 1 : ℝ) * (-1)) x :=
      (Real.hasDerivAt_rpow_const (Or.inl hpos.ne')).comp x (hasDerivAt_neg x)
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [Real.rpow_sub hpos, Real.rpow_one, abs_of_neg hlt]
    field_simp
  · have hev : (fun t : ℝ => |t| ^ (12 / 19 : ℝ)) =ᶠ[nhds x] fun t : ℝ => t ^ (12 / 19 : ℝ) :=
      Filter.Eventually.mono (Ioi_mem_nhds hgt) fun t ht => by dsimp only; rw [abs_of_pos ht]
    have hd : HasDerivAt (fun t : ℝ => t ^ (12 / 19 : ℝ))
        ((12 / 19 : ℝ) * x ^ (12 / 19 - 1 : ℝ)) x :=
      Real.hasDerivAt_rpow_const (Or.inl hgt.ne')
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [Real.rpow_sub hgt, Real.rpow_one, abs_of_pos hgt]
    field_simp

private lemma orbit_hasDerivAt {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt orbit (slope x (orbit x)) x := by
  have h1 := abs_rpow_hasDerivAt hx
  have hbase : 0 < 1 + k * x ^ 2 := one_add_k_mul_pos (sq_nonneg x)
  have hinner2 : HasDerivAt (fun t : ℝ => 1 + k * t ^ 2) (k * (2 * x)) x := by
    simpa using (((hasDerivAt_pow 2 x).const_mul k).const_add 1)
  have h2 : HasDerivAt (fun t : ℝ => (1 + k * t ^ 2) ^ (-2673170 / 3616327 : ℝ))
      ((-2673170 / 3616327 : ℝ) * (1 + k * x ^ 2) ^ (-2673170 / 3616327 - 1 : ℝ) * (k * (2 * x))) x := by
    simpa only [Function.comp_def] using
      (Real.hasDerivAt_rpow_const (x := 1 + k * x ^ 2) (p := -2673170 / 3616327)
        (Or.inl hbase.ne')).comp x hinner2
  have hinner3 : HasDerivAt (fun t : ℝ => 1776 / 1573 * t ^ 2) (1776 / 1573 * (2 * x)) x := by
    simpa using ((hasDerivAt_pow 2 x).const_mul (1776 / 1573 : ℝ))
  have h3 : HasDerivAt (fun t : ℝ => Real.exp (1776 / 1573 * t ^ 2))
      (Real.exp (1776 / 1573 * x ^ 2) * (1776 / 1573 * (2 * x))) x :=
    (Real.hasDerivAt_exp _).comp x hinner3
  have hmul := (h1.mul h2).mul h3
  refine hmul.congr_deriv ?_
  rw [Real.rpow_sub hbase, Real.rpow_one]
  dsimp only [Pi.mul_apply]
  unfold orbit OMA.S_mo_262592.slope k
  have h1kx : 1 + x ^ 2 * (121 / 304 : ℝ) ≠ 0 := by positivity
  field_simp
  ring

private lemma conj1 : ∀ x c : ℝ, x ≠ 0 →
    HasDerivAt (fun t => c * orbit t) (slope x (c * orbit x)) x := by
  intro x c hx
  refine ((orbit_hasDerivAt hx).const_mul c).congr_deriv ?_
  simp only [OMA.S_mo_262592.slope]
  ring

private lemma conj2 : ∀ x y c : ℝ, slope (-x) (c * y) = -(c * slope x y) := by
  intro x y c
  simp only [OMA.S_mo_262592.slope, neg_sq, neg_mul, div_neg]
  ring

private lemma conj3 : ∀ y : ℝ → ℝ,
    (∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt y (slope x (y x)) x) →
    ∃ c : ℝ, ∀ x ∈ Set.Ioi (0 : ℝ), y x = c * orbit x := by
  intro y hy
  let r : ℝ → ℝ := fun t => y t / orbit t
  have hr : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt r 0 x := by
    intro x hx
    have horb : 0 < orbit x := orbit_pos hx.ne'
    refine ((hy x hx).div (orbit_hasDerivAt hx.ne') horb.ne').congr_deriv ?_
    simp only [OMA.S_mo_262592.slope]
    ring
  have hdiff : DifferentiableOn ℝ r (Set.Ioi 0) :=
    fun x hx => (hr x hx).differentiableAt.differentiableWithinAt
  have hderiv : Set.EqOn (deriv r) 0 (Set.Ioi 0) :=
    fun x hx => (hr x hx).deriv
  obtain ⟨c, hc⟩ := isOpen_Ioi.exists_is_const_of_deriv_eq_zero isPreconnected_Ioi hdiff hderiv
  refine ⟨c, fun x hx => ?_⟩
  have hcx := hc x hx
  have horb : orbit x ≠ 0 := (orbit_pos hx.ne').ne'
  dsimp [r] at hcx
  exact (div_eq_iff horb).mp hcx

private noncomputable def F (z : ℝ) : ℝ :=
  (1 + k * z) ^ q * (1 - z) ^ (-3 / 2 : ℝ)

private lemma F_zero : F 0 = 1 := by
  simp [F]

private lemma F_pos {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) : 0 < F z := by
  unfold F
  have hA : 0 < 1 + k * z := one_add_k_mul_pos hz0
  have hB : 0 < 1 - z := sub_pos.mpr hz1
  exact mul_pos (Real.rpow_pos_of_pos hA _) (Real.rpow_pos_of_pos hB _)

private lemma F_continuousAt {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) : ContinuousAt F z := by
  have hA : 0 < 1 + k * z := one_add_k_mul_pos hz0
  have hB : 0 < 1 - z := sub_pos.mpr hz1
  have cA : ContinuousAt (fun t : ℝ => (1 + k * t) ^ q) z :=
    (continuousAt_const.add (continuousAt_const.mul continuousAt_id)).rpow_const (Or.inl hA.ne')
  have cB : ContinuousAt (fun t : ℝ => (1 - t) ^ (-3 / 2 : ℝ)) z :=
    (continuousAt_const.sub continuousAt_id).rpow_const (Or.inl hB.ne')
  exact cA.mul cB

private lemma F_hasDerivAt {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    HasDerivAt F (F z * (q / (z + 1 / k) - (3 / 2 : ℝ) / (z - 1))) z := by
  have hA : 0 < 1 + k * z := one_add_k_mul_pos hz0
  have hB : 0 < 1 - z := sub_pos.mpr hz1
  have dA0 : HasDerivAt (fun t : ℝ => 1 + k * t) k z := by
    simpa using ((hasDerivAt_id z).const_mul k).const_add 1
  have dA : HasDerivAt (fun t : ℝ => (1 + k * t) ^ q) (q * (1 + k * z) ^ (q - 1) * k) z := by
    simpa only [Function.comp_def] using
      (Real.hasDerivAt_rpow_const (x := 1 + k * z) (p := q) (Or.inl hA.ne')).comp z dA0
  have dB0 : HasDerivAt (fun t : ℝ => 1 - t) (-1) z := by
    refine ((hasDerivAt_id z).neg.const_add 1).congr_deriv ?_
    ring
  have dB : HasDerivAt (fun t : ℝ => (1 - t) ^ (-3 / 2 : ℝ))
      ((-3 / 2 : ℝ) * (1 - z) ^ (-3 / 2 - 1 : ℝ) * (-1)) z := by
    simpa only [Function.comp_def] using
      (Real.hasDerivAt_rpow_const (x := 1 - z) (p := -3 / 2) (Or.inl hB.ne')).comp z dB0
  refine (dA.mul dB).congr_deriv ?_
  rw [Real.rpow_sub hA, Real.rpow_one, Real.rpow_sub hB, Real.rpow_one]
  unfold F
  have hk : k ≠ 0 := k_pos.ne'
  have hA' : 1 + k * z ≠ 0 := hA.ne'
  have hB' : 1 - z ≠ 0 := hB.ne'
  have hzk : z + 1 / k ≠ 0 := by
    have : 0 < z + 1 / k := add_pos_of_nonneg_of_pos hz0 (one_div_pos.mpr k_pos)
    exact this.ne'
  have hz1n : z - 1 ≠ 0 := sub_ne_zero.mpr hz1.ne
  rw [show z + 1 / k = (1 + k * z) / k by field_simp; ring]
  field_simp
  ring

private noncomputable def g (u : ℝ) : ℝ :=
  u ^ (29 / 19 : ℝ) * (1 + k * u ^ 2) ^ q / (1 - u ^ 2) ^ (3 / 2 : ℝ)

private lemma g_eq_F {u : ℝ} (hu : u ^ 2 < 1) : g u = u ^ (29 / 19 : ℝ) * F (u ^ 2) := by
  have hB : 0 ≤ 1 - u ^ 2 := by linarith
  unfold g F
  rw [div_eq_mul_inv, mul_assoc]
  congr 1
  rw [← Real.rpow_neg hB]
  norm_num

private lemma g_continuousOn : ContinuousOn g (Set.Ico 0 1) := by
  intro u hu
  have hA : 0 < 1 + k * u ^ 2 := one_add_k_mul_pos (sq_nonneg u)
  have hu2 : u ^ 2 < 1 := by nlinarith [hu.1, hu.2]
  have hB : 0 < 1 - u ^ 2 := sub_pos.mpr hu2
  have c1 : ContinuousAt (fun t : ℝ => t ^ (29 / 19 : ℝ)) u :=
    continuousAt_id.rpow_const (Or.inr (by norm_num))
  have c2 : ContinuousAt (fun t : ℝ => (1 + k * t ^ 2) ^ q) u :=
    (continuousAt_const.add (continuousAt_const.mul (continuousAt_id.pow 2))).rpow_const
      (Or.inl hA.ne')
  have c3 : ContinuousAt (fun t : ℝ => (1 - t ^ 2) ^ (3 / 2 : ℝ)) u :=
    (continuousAt_const.sub (continuousAt_id.pow 2)).rpow_const (Or.inl hB.ne')
  have c3nz : (1 - u ^ 2) ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hB _).ne'
  exact ((c1.mul c2).div c3 c3nz).continuousWithinAt

private lemma g_intervalIntegrable {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) :
    IntervalIntegrable g volume 0 b := by
  refine (g_continuousOn.mono ?_).intervalIntegrable_of_Icc hb0
  intro u hu
  exact ⟨hu.1, lt_of_le_of_lt hu.2 hb1⟩

private lemma decay_hasDerivAt {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt decay (g u) u := by
  have hcont : ContinuousAt g u :=
    (g_continuousOn.mono Set.Ioo_subset_Ico_self).continuousAt (isOpen_Ioo.mem_nhds hu)
  exact intervalIntegral.integral_hasDerivAt_right (g_intervalIntegrable hu.1.le hu.2)
    ((g_continuousOn.mono Set.Ioo_subset_Ico_self).stronglyMeasurableAtFilter isOpen_Ioo u hu) hcont

private noncomputable def w (z : ℝ) : ℝ :=
  if z ≤ 0 then 1 else 2 * a * z ^ (-a) * decay (Real.sqrt z)

private lemma decay_eq_w : ∀ e ∈ Set.Ico (0 : ℝ) 1,
    decay e = (e ^ 2) ^ a / (2 * a) * w (e ^ 2) := by
  intro e he
  rcases eq_or_lt_of_le he.1 with rfl | he_pos
  · simp [decay, Real.zero_rpow a_pos.ne']
  · have he2 : 0 < e ^ 2 := sq_pos_of_pos he_pos
    have hnot : ¬ e ^ 2 ≤ 0 := not_le.mpr he2
    unfold w
    rw [if_neg hnot, Real.sqrt_sq he.1]
    have hinv : (e ^ 2) ^ a * (e ^ 2) ^ (-a) = 1 := by
      rw [← Real.rpow_add he2]
      simp
    have ha0 : a ≠ 0 := a_pos.ne'
    calc decay e
        = ((e ^ 2) ^ a * (e ^ 2) ^ (-a)) * decay e := by rw [hinv, one_mul]
      _ = (e ^ 2) ^ a / (2 * a) * (2 * a * (e ^ 2) ^ (-a) * decay e) := by field_simp

private lemma w_hasDerivAt {z : ℝ} (hz : z ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt w (a * (F z - w z) / z) z := by
  have hz0 : 0 < z := hz.1
  have hz1 : z < 1 := hz.2
  have hs0 : 0 < Real.sqrt z := Real.sqrt_pos.mpr hz0
  have hs1 : Real.sqrt z < 1 := Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1) |>.mpr (by simpa using hz1)
  have hs_mem : Real.sqrt z ∈ Set.Ioo (0 : ℝ) 1 := ⟨hs0, hs1⟩
  have hdec : HasDerivAt (fun t => decay (Real.sqrt t))
      (g (Real.sqrt z) * (1 / (2 * Real.sqrt z))) z :=
    (decay_hasDerivAt hs_mem).comp z (Real.hasDerivAt_sqrt hz0.ne')
  have hpow : HasDerivAt (fun t : ℝ => 2 * a * t ^ (-a)) (2 * a * (-a * z ^ (-a - 1))) z :=
    (Real.hasDerivAt_rpow_const (Or.inl hz0.ne')).const_mul (2 * a)
  have hprod := hpow.mul hdec
  have hev : w =ᶠ[nhds z] fun t => 2 * a * t ^ (-a) * decay (Real.sqrt t) := by
    refine Filter.Eventually.mono (Ioi_mem_nhds hz0) fun t ht => ?_
    simp [w, not_le.mpr ht]
  refine (hprod.congr_of_eventuallyEq hev).congr_deriv ?_
  have hwz : w z = 2 * a * z ^ (-a) * decay (Real.sqrt z) := by
    simp [w, not_le.mpr hz0]
  have hz_pow_sub : z ^ (-a - 1) = z ^ (-a) / z := by
    rw [Real.rpow_sub hz0, Real.rpow_one]
  have hgs : g (Real.sqrt z) * (1 / (2 * Real.sqrt z)) =
      (1 / 2 : ℝ) * z ^ (a - 1) * F z := by
    rw [g_eq_F (by rw [Real.sq_sqrt hz0.le]; exact hz1), Real.sq_sqrt hz0.le]
    have hsqrt_pow : Real.sqrt z ^ (29 / 19 : ℝ) * (1 / Real.sqrt z) = z ^ (a - 1) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hz0.le, one_div (z ^ (1 / 2 : ℝ)),
        ← Real.rpow_neg hz0.le, ← Real.rpow_add hz0]
      unfold a
      norm_num
    calc Real.sqrt z ^ (29 / 19 : ℝ) * F z * (1 / (2 * Real.sqrt z))
        = (1 / 2 : ℝ) * (Real.sqrt z ^ (29 / 19 : ℝ) * (1 / Real.sqrt z)) * F z := by ring
      _ = (1 / 2 : ℝ) * z ^ (a - 1) * F z := by rw [hsqrt_pow]
  have hz_aa : z ^ (-a) * z ^ (a - 1) = z⁻¹ := by
    rw [← Real.rpow_add hz0]
    have : -a + (a - 1) = (-1 : ℝ) := by ring
    rw [this, Real.rpow_neg_one]
  rw [hgs, hz_pow_sub]
  calc 2 * a * (-a * (z ^ (-a) / z)) * decay (Real.sqrt z) +
        2 * a * z ^ (-a) * ((1 / 2 : ℝ) * z ^ (a - 1) * F z)
      = -a * (2 * a * z ^ (-a) * decay (Real.sqrt z)) / z +
          a * (z ^ (-a) * z ^ (a - 1)) * F z := by ring
    _ = -a * w z / z + a * z⁻¹ * F z := by rw [hwz, hz_aa]
    _ = a * (F z - w z) / z := by ring

private lemma w_regularHeun_ode {z : ℝ} (hz : z ∈ Set.Ioo (0 : ℝ) 1) :
    DifferentiableAt ℝ w z ∧ DifferentiableAt ℝ (deriv w) z ∧
    deriv (deriv w) z +
      ((1 + a) / z + (3 / 2 : ℝ) / (z - 1) - q / (z + 1 / k)) * deriv w z +
      (a * (3 / 2 - q) * z + a * (3 / (2 * k) + q)) /
        (z * (z - 1) * (z + 1 / k)) * w z = 0 := by
  have hz0 : z ≠ 0 := hz.1.ne'
  have hw1 : HasDerivAt w (a * (F z - w z) / z) z := w_hasDerivAt hz
  have hdw : DifferentiableAt ℝ w z := hw1.differentiableAt
  have hev : deriv w =ᶠ[nhds z] fun t => a * (F t - w t) / t := by
    refine Filter.Eventually.mono (isOpen_Ioo.mem_nhds hz) fun t ht => ?_
    exact (w_hasDerivAt ht).deriv
  have hF := F_hasDerivAt hz.1.le hz.2
  have hnum : HasDerivAt (fun t => a * (F t - w t))
      (a * (F z * (q / (z + 1 / k) - (3 / 2 : ℝ) / (z - 1)) - a * (F z - w z) / z)) z :=
    (hF.sub hw1).const_mul a
  have hquo : HasDerivAt (fun t => a * (F t - w t) / t)
      (((a * (F z * (q / (z + 1 / k) - (3 / 2 : ℝ) / (z - 1)) - a * (F z - w z) / z)) * z -
        a * (F z - w z) * 1) / z ^ 2) z :=
    hnum.div (hasDerivAt_id z) hz0
  have hw2 : HasDerivAt (deriv w) _ z := hquo.congr_of_eventuallyEq hev
  refine ⟨hdw, hw2.differentiableAt, ?_⟩
  rw [hw2.deriv, hw1.deriv]
  have hk : k ≠ 0 := k_pos.ne'
  have h1zk : 1 + z * k ≠ 0 := by
    have := k_pos
    have := hz.1
    positivity
  have hzk : z + 1 / k ≠ 0 :=
    (add_pos_of_pos_of_nonneg hz.1 (one_div_nonneg.mpr k_pos.le)).ne'
  have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr hz.2.ne
  rw [show z + 1 / k = (1 + z * k) / k by field_simp; ring]
  field_simp
  ring

private lemma integral_rpow_29_19 (e : ℝ) :
    ∫ u in (0 : ℝ)..e, u ^ (29 / 19 : ℝ) = e ^ (48 / 19 : ℝ) / (48 / 19 : ℝ) := by
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) e,
      HasDerivAt (fun t : ℝ => t ^ (48 / 19 : ℝ) / (48 / 19 : ℝ)) (x ^ (29 / 19 : ℝ)) x := by
    intro x _
    have h1 := Real.hasDerivAt_rpow_const (x := x) (p := 48 / 19) (Or.inr (by norm_num))
    refine (h1.div_const (48 / 19 : ℝ)).congr_deriv ?_
    norm_num
  have hint : IntervalIntegrable (fun u : ℝ => u ^ (29 / 19 : ℝ)) volume 0 e :=
    (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 29 / 19)).intervalIntegrable 0 e
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  simp [Real.zero_rpow (by norm_num : (48 / 19 : ℝ) ≠ 0)]

private lemma w_continuousWithinAt : ContinuousWithinAt w (Set.Ici 0) 0 := by
  have hw0 : w 0 = 1 := by simp [w]
  have hIoi : Filter.Tendsto w (nhdsWithin 0 (Set.Ioi 0)) (𝓝 1) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have hsq : ContinuousAt (fun u : ℝ => u ^ 2) 0 := (continuous_pow 2).continuousAt
    have hF0 : ContinuousAt F ((fun u : ℝ => u ^ 2) 0) := by
      simpa using F_continuousAt (z := (0 : ℝ)) le_rfl one_pos
    have hcont : ContinuousAt (fun u : ℝ => F (u ^ 2)) 0 :=
      ContinuousAt.comp (g := F) (f := fun u : ℝ => u ^ 2) hF0 hsq
    obtain ⟨δ₁, hδ₁, hFδ⟩ := Metric.continuousAt_iff.mp hcont (ε / 2) (half_pos hε)
    refine ⟨min (δ₁ ^ 2) (1 / 2), lt_min (sq_pos_of_pos hδ₁) (by norm_num), fun {z} hz_mem hz_dist => ?_⟩
    have hz0 : 0 < z := hz_mem
    rw [Real.dist_eq, sub_zero, abs_of_pos hz0] at hz_dist
    have hz_d1 : z < δ₁ ^ 2 := lt_of_lt_of_le hz_dist (min_le_left _ _)
    have hz_half : z < 1 / 2 := lt_of_lt_of_le hz_dist (min_le_right _ _)
    have hz1 : z < 1 := lt_trans hz_half (by norm_num)
    let e := Real.sqrt z
    have he0 : 0 < e := Real.sqrt_pos.mpr hz0
    have he1 : e < 1 := Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1) |>.mpr (by simpa using hz1)
    have he_d1 : e < δ₁ := Real.sqrt_lt' hδ₁ |>.mpr hz_d1
    have hbound : ∀ u ∈ Set.Icc (0 : ℝ) e, ‖u ^ (29 / 19 : ℝ) * (F (u ^ 2) - 1)‖ ≤
        (ε / 2) * u ^ (29 / 19 : ℝ) := by
      intro u hu
      have hu_abs : dist u 0 < δ₁ := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hu.1]
        exact lt_of_le_of_lt hu.2 he_d1
      have hFu : |F (u ^ 2) - 1| < ε / 2 := by
        have := hFδ hu_abs
        simpa [Real.dist_eq, F_zero] using this
      have hur : 0 ≤ u ^ (29 / 19 : ℝ) := Real.rpow_nonneg hu.1 _
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hur]
      nlinarith
    have hint_diff : IntervalIntegrable (fun u => u ^ (29 / 19 : ℝ) * (F (u ^ 2) - 1)) volume 0 e := by
      have hg_int := g_intervalIntegrable he0.le he1
      have hr_int : IntervalIntegrable (fun u : ℝ => u ^ (29 / 19 : ℝ)) volume 0 e :=
        (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 29 / 19)).intervalIntegrable 0 e
      refine (hg_int.sub hr_int).congr ?_
      intro u hu
      rw [Set.uIoc_of_le he0.le] at hu
      have hu2 : u ^ 2 < 1 := by
        have h1 : u < 1 := lt_of_le_of_lt hu.2 he1
        nlinarith [hu.1.le, h1]
      dsimp only
      rw [g_eq_F hu2]
      ring
    have hint_rhs : IntervalIntegrable (fun u : ℝ => (ε / 2) * u ^ (29 / 19 : ℝ)) volume 0 e :=
      ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 29 / 19)).const_mul _).intervalIntegrable 0 e
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le he0.le
      (Filter.Eventually.of_forall fun u hu => hbound u ⟨hu.1.le, hu.2⟩) hint_rhs
    have hrhs_val : ∫ u in (0 : ℝ)..e, (ε / 2) * u ^ (29 / 19 : ℝ) =
        (ε / 2) * (z ^ a / (2 * a)) := by
      rw [intervalIntegral.integral_const_mul, integral_rpow_29_19 e]
      have hea : e ^ (48 / 19 : ℝ) = z ^ a := by
        dsimp [e]
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hz0.le]
        unfold a
        norm_num
      have h2a : (48 / 19 : ℝ) = 2 * a := by unfold a; norm_num
      rw [hea, h2a]
    have hdiff_val : w z - 1 = 2 * a * z ^ (-a) *
        ∫ u in (0 : ℝ)..e, u ^ (29 / 19 : ℝ) * (F (u ^ 2) - 1) := by
      have hg_eq : ∫ u in (0 : ℝ)..e, u ^ (29 / 19 : ℝ) * (F (u ^ 2) - 1) =
          decay e - z ^ a / (2 * a) := by
        have hg_int := g_intervalIntegrable he0.le he1
        have hr_int : IntervalIntegrable (fun u : ℝ => u ^ (29 / 19 : ℝ)) volume 0 e :=
        (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 29 / 19)).intervalIntegrable 0 e
        have hcongr : ∫ u in (0 : ℝ)..e, u ^ (29 / 19 : ℝ) * (F (u ^ 2) - 1) =
            ∫ u in (0 : ℝ)..e, (g u - u ^ (29 / 19 : ℝ)) := by
          refine intervalIntegral.integral_congr fun u hu => ?_
          rw [Set.uIcc_of_le he0.le] at hu
          have hu2 : u ^ 2 < 1 := by
            have h1 : u < 1 := lt_of_le_of_lt hu.2 he1
            nlinarith [hu.1, h1]
          rw [g_eq_F hu2]
          ring
        rw [hcongr, intervalIntegral.integral_sub hg_int hr_int, integral_rpow_29_19 e]
        have hea : e ^ (48 / 19 : ℝ) = z ^ a := by
          dsimp [e]
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hz0.le]
          unfold a
          norm_num
        have h2a : (48 / 19 : ℝ) = 2 * a := by unfold a; norm_num
        rw [hea, h2a]
        rfl
      rw [hg_eq]
      have hwz : w z = 2 * a * z ^ (-a) * decay e := by simp [w, not_le.mpr hz0, e]
      have hinv : z ^ (-a) * z ^ a = 1 := by
        rw [← Real.rpow_add hz0]
        simp
      have ha0 : a ≠ 0 := a_pos.ne'
      rw [hwz]
      calc 2 * a * z ^ (-a) * decay e - 1
          = 2 * a * z ^ (-a) * decay e - z ^ (-a) * z ^ a := by rw [hinv]
        _ = 2 * a * z ^ (-a) * (decay e - z ^ a / (2 * a)) := by field_simp
    have ha_pos := a_pos
    have hcoeff_nonneg : 0 ≤ 2 * a * z ^ (-a) := by positivity
    rw [Real.dist_eq, hdiff_val, abs_mul, abs_of_nonneg hcoeff_nonneg]
    have hmul_le := mul_le_mul_of_nonneg_left (hnorm.trans_eq hrhs_val) hcoeff_nonneg
    have hsimp : 2 * a * z ^ (-a) * ((ε / 2) * (z ^ a / (2 * a))) = ε / 2 := by
      have hinv : z ^ (-a) * z ^ a = 1 := by
        rw [← Real.rpow_add hz0]
        simp
      have ha0 : a ≠ 0 := a_pos.ne'
      calc 2 * a * z ^ (-a) * ((ε / 2) * (z ^ a / (2 * a)))
          = (z ^ (-a) * z ^ a) * (ε / 2) := by field_simp
        _ = ε / 2 := by rw [hinv, one_mul]
    rw [hsimp] at hmul_le
    exact lt_of_le_of_lt hmul_le (half_lt_self hε)
  rw [ContinuousWithinAt, hw0]
  have hIci : Set.Ici (0 : ℝ) = insert 0 (Set.Ioi 0) := by
    ext x
    simp [le_iff_eq_or_lt, eq_comm]
  rw [hIci, nhdsWithin_insert, Filter.tendsto_sup]
  exact ⟨tendsto_pure_nhds w 0 |>.congr (fun x => rfl) |>.mono_right (le_of_eq (by simp [hw0])), hIoi⟩

private lemma regularHeun_unique : ∀ v : ℝ → ℝ, regularHeun v → Set.EqOn v w (Set.Ico 0 1) := by
  intro v hv
  let u : ℝ → ℝ := fun z => (z * deriv v z + a * v z) / F z
  have hu_deriv : ∀ z ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt u 0 z := by
    intro z hz
    obtain ⟨hdv, hddv, hode⟩ := hv.2.2 z hz
    have hv1 : HasDerivAt v (deriv v z) z := hdv.hasDerivAt
    have hv2 : HasDerivAt (deriv v) (deriv (deriv v) z) z := hddv.hasDerivAt
    have htop : HasDerivAt (fun t => t * deriv v t + a * v t)
        (1 * deriv v z + z * deriv (deriv v) z + a * deriv v z) z :=
      ((hasDerivAt_id z).mul hv2).add (hv1.const_mul a)
    have hF := F_hasDerivAt hz.1.le hz.2
    have hFpos : F z ≠ 0 := (F_pos hz.1.le hz.2).ne'
    refine (htop.div hF hFpos).congr_deriv ?_
    have hz0 : z ≠ 0 := hz.1.ne'
    have hk : k ≠ 0 := k_pos.ne'
    have h1zk : 1 + z * k ≠ 0 := by
      have := k_pos
      have := hz.1
      positivity
    have hzk : z + 1 / k ≠ 0 :=
      (add_pos_of_pos_of_nonneg hz.1 (one_div_nonneg.mpr k_pos.le)).ne'
    have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr hz.2.ne
    have hode' := hode
    rw [show z + 1 / k = (1 + z * k) / k by field_simp; ring] at hode' ⊢
    field_simp at hode' ⊢
    linear_combination hode'
  have hu_diff : DifferentiableOn ℝ u (Set.Ioo 0 1) :=
    fun z hz => (hu_deriv z hz).differentiableAt.differentiableWithinAt
  have hu_eq0 : Set.EqOn (deriv u) 0 (Set.Ioo 0 1) :=
    fun z hz => (hu_deriv z hz).deriv
  obtain ⟨C, hC⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo hu_diff hu_eq0
  let Δ : ℝ → ℝ := fun z => z ^ a * v z - (C / a) * (z ^ a * w z)
  have hΔ_deriv : ∀ z ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt Δ 0 z := by
    intro z hz
    have hz0 : 0 < z := hz.1
    have hzp : HasDerivAt (fun t : ℝ => t ^ a) (a * z ^ (a - 1)) z :=
      Real.hasDerivAt_rpow_const (Or.inl hz0.ne')
    have hdv := (hv.2.2 z hz).1.hasDerivAt
    have hdw := w_hasDerivAt hz
    have h1 : HasDerivAt (fun t : ℝ => t ^ a * v t)
        (a * z ^ (a - 1) * v z + z ^ a * deriv v z) z := hzp.mul hdv
    have h2 : HasDerivAt (fun t : ℝ => (C / a) * (t ^ a * w t))
        ((C / a) * (a * z ^ (a - 1) * w z + z ^ a * (a * (F z - w z) / z))) z :=
      (hzp.mul hdw).const_mul (C / a)
    refine (h1.sub h2).congr_deriv ?_
    have hzpow : z ^ a = z * z ^ (a - 1) := by
      have : z ^ a = z ^ (1 + (a - 1)) := by ring_nf
      rw [this, Real.rpow_add hz0, Real.rpow_one]
    have hCu := hC z hz
    dsimp [u] at hCu
    have hFpos : F z ≠ 0 := (F_pos hz0.le hz.2).ne'
    have hlin : z * deriv v z + a * v z = C * F z := (div_eq_iff hFpos).mp hCu
    have ha0 : a ≠ 0 := a_pos.ne'
    have hz0n : z ≠ 0 := hz0.ne'
    rw [hzpow]
    calc a * z ^ (a - 1) * v z + z * z ^ (a - 1) * deriv v z -
          C / a * (a * z ^ (a - 1) * w z + z * z ^ (a - 1) * (a * (F z - w z) / z))
        = z ^ (a - 1) * (z * deriv v z + a * v z) -
            z ^ (a - 1) * (C * F z) := by field_simp; ring
      _ = 0 := by rw [hlin]; ring
  have hΔ_diff : DifferentiableOn ℝ Δ (Set.Ioo 0 1) :=
    fun z hz => (hΔ_deriv z hz).differentiableAt.differentiableWithinAt
  have hΔ_eq0 : Set.EqOn (deriv Δ) 0 (Set.Ioo 0 1) :=
    fun z hz => (hΔ_deriv z hz).deriv
  obtain ⟨K, hK⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo hΔ_diff hΔ_eq0
  have hpow0 : Filter.Tendsto (fun z : ℝ => z ^ a) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) :=
    Filter.Tendsto.rpow_const_nhds_zero (Filter.tendsto_id.mono_left nhdsWithin_le_nhds) a_pos
  have hv0 : Filter.Tendsto v (nhdsWithin 0 (Set.Ioi 0)) (𝓝 1) := by
    have := hv.2.1.tendsto.mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
    rwa [hv.1] at this
  have hw0 : Filter.Tendsto w (nhdsWithin 0 (Set.Ioi 0)) (𝓝 1) := by
    have := w_continuousWithinAt.tendsto.mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
    simpa [w] using this
  have hΔ0 : Filter.Tendsto Δ (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
    have hlim := ((hpow0.mul hv0).sub (((hpow0.mul hw0).const_mul (C / a))))
    convert hlim using 1
    simp
  have hΔK : Filter.Tendsto Δ (nhdsWithin 0 (Set.Ioi 0)) (𝓝 K) := by
    refine tendsto_const_nhds.congr' ?_
    refine Filter.Eventually.mono (Ioo_mem_nhdsGT one_pos) fun z hz => (hK z hz).symm
  have hK0 : K = 0 := tendsto_nhds_unique hΔK hΔ0
  have hv_prop : ∀ z ∈ Set.Ioo (0 : ℝ) 1, v z = (C / a) * w z := by
    intro z hz
    have hΔz : Δ z = 0 := hK0 ▸ hK z hz
    have hpow_pos : z ^ a ≠ 0 := (Real.rpow_pos_of_pos hz.1 _).ne'
    dsimp [Δ] at hΔz
    have heq : z ^ a * v z = z ^ a * ((C / a) * w z) := by linarith
    exact mul_left_cancel₀ hpow_pos heq
  have hCa : C / a = 1 := by
    have hlim_rhs : Filter.Tendsto (fun z => (C / a) * w z) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (C / a)) := by
      simpa using hw0.const_mul (C / a)
    have hlim_lhs : Filter.Tendsto (fun z => (C / a) * w z) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 1) :=
      hv0.congr' (Filter.Eventually.mono (Ioo_mem_nhdsGT one_pos) fun z hz => hv_prop z hz)
    exact tendsto_nhds_unique hlim_rhs hlim_lhs
  intro z hz
  rcases eq_or_lt_of_le hz.1 with rfl | hz0
  · rw [hv.1]
    simp [w]
  · rw [hv_prop z ⟨hz0, hz.2⟩, hCa, one_mul]

theorem OMA.solution : type_of% @OMA.S_mo_262592.main := by
  refine ⟨conj1, conj2, conj3, ?_⟩
  refine ⟨w, ⟨by simp [w], w_continuousWithinAt, fun z hz => w_regularHeun_ode hz⟩,
    decay_eq_w, regularHeun_unique⟩
