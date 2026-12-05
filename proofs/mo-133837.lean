import OMAStatements.S_mo_133837

/-!
# Explicit homeomorphism between C([0, 1], ℝ) and C([0, 1], ℝ) \ {0}

We apply Bessaga's incomplete-norm construction directly with the L¹ norm
`N(g) = ∫ x in 0..1, |g x|` and the explicit family of continuous ramps
`p(t)(x) = max 0 (min 1 (1 + (x - 1/2) / min t (1/2)))` converging in L¹ as `t → 0+`
to the step function `u = 1_{(1/2, 1]}` (which is not equal a.e. to any continuous function).
Monotonicity of `t ↦ q(t)` makes the L¹ distance an exact difference of integrals, giving
the `(1/2)`-Lipschitz bound directly without dyadic interpolation or dense sequences.
-/

namespace OMA.Mo133837

open MeasureTheory

noncomputable section

private abbrev I := Set.Icc (0 : ℝ) 1
private abbrev X := C(I, ℝ)

private def ext (f : X) (x : ℝ) : ℝ := f (Set.projIcc 0 1 zero_le_one x)

private lemma ext_continuous (f : X) : Continuous (ext f) :=
  f.continuous.comp continuous_projIcc

private lemma ext_mem (f : X) {x : ℝ} (hx : x ∈ I) : ext f x = f ⟨x, hx⟩ := by
  simp [ext, Set.projIcc_of_mem zero_le_one hx]

private def u (x : ℝ) : ℝ := if x ≤ 1 / 2 then 0 else 1

private def ramp (d x : ℝ) : ℝ := max 0 (min 1 (1 + (x - 1 / 2) / d))

private def p (t : ℝ) : X :=
  ⟨fun x => ramp (min t (1 / 2)) x, by unfold ramp; fun_prop⟩

private def q (t x : ℝ) : ℝ :=
  if t ≤ 0 then u x else ramp (min t (1 / 2)) x

private def N (g : ℝ → ℝ) : ℝ := ∫ x in (0 : ℝ)..1, |g x|

private lemma u_intbl_left : IntervalIntegrable u volume 0 (1 / 2) :=
  (intervalIntegrable_const (c := (0 : ℝ))).congr fun _ hx => by
    rw [Set.uIoc_of_le (by norm_num)] at hx
    exact (if_pos hx.2).symm

private lemma u_intbl_right : IntervalIntegrable u volume (1 / 2) 1 :=
  (intervalIntegrable_const (c := (1 : ℝ))).congr fun _ hx => by
    rw [Set.uIoc_of_le (by norm_num)] at hx
    exact (if_neg (not_le.mpr hx.1)).symm

private lemma q_intbl (t : ℝ) : IntervalIntegrable (q t) volume 0 1 := by
  unfold q
  split_ifs
  · exact u_intbl_left.trans u_intbl_right
  · exact (by unfold ramp; fun_prop : Continuous _).intervalIntegrable 0 1

private lemma ramp_eq_one {d x : ℝ} (hd : 0 < d) (hx : 1 / 2 ≤ x) : ramp d x = 1 := by
  have h1 : 1 ≤ 1 + (x - 1 / 2) / d := by
    have : 0 ≤ (x - 1 / 2) / d := div_nonneg (by linarith) hd.le
    linarith
  rw [ramp, min_eq_left h1, max_eq_right zero_le_one]

private lemma eq_zero_of_integral_abs_eq_zero {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : Continuous f) (h0 : ∫ x in a..b, |f x| = 0) : Set.EqOn f 0 (Set.Icc a b) := by
  have hoo : Set.EqOn f 0 (Set.Ioo a b) := fun y hy => by
    by_contra hfy
    have hpos : 0 < ∫ x in a..b, |f x| := by
      rw [intervalIntegral.integral_pos_iff_support_of_nonneg_ae
        (Filter.Eventually.of_forall fun _ => abs_nonneg _) (hf.abs.intervalIntegrable a b)]
      refine ⟨hab, lt_of_lt_of_le ?_ (measure_mono
        (Set.inter_subset_inter_right _ Set.Ioo_subset_Ioc_self))⟩
      exact ((isOpen_ne_fun hf.abs continuous_const).inter isOpen_Ioo).measure_pos _
        ⟨y, abs_ne_zero.mpr hfy, hy⟩
    linarith
  rw [← closure_Ioo hab.ne]
  exact hoo.closure hf continuous_const

private lemma abs_N_sub_N_le {g h : ℝ → ℝ}
    (hg : IntervalIntegrable g volume 0 1) (hh : IntervalIntegrable h volume 0 1) :
    |N g - N h| ≤ N (g - h) := by
  have h1 : ∀ a b : ℝ → ℝ, IntervalIntegrable a volume 0 1 → IntervalIntegrable b volume 0 1 →
      N a - N b ≤ N (a - b) := fun a b ha hb => by
    unfold N
    rw [← intervalIntegral.integral_sub ha.abs hb.abs]
    exact intervalIntegral.integral_mono_on zero_le_one (ha.abs.sub hb.abs) (ha.sub hb).abs
      fun x _ => sub_le_iff_le_add.mpr (by simpa [sub_add_cancel] using abs_add_le (a x - b x) (b x))
  exact abs_sub_le_iff.mpr ⟨h1 g h hg hh, by simpa [N, abs_sub_comm] using h1 h g hh hg⟩

private lemma N_ext_le (f : X) : N (ext f) ≤ ‖f‖ := by
  calc ∫ x in (0 : ℝ)..1, |ext f x|
      ≤ ∫ _ in (0 : ℝ)..1, ‖f‖ :=
        intervalIntegral.integral_mono_on zero_le_one
          ((ext_continuous f).abs.intervalIntegrable 0 1) intervalIntegrable_const fun x _ => by
            simpa [ext, Real.norm_eq_abs] using f.norm_coe_le_norm _
    _ = ‖f‖ := by simp

private lemma N_ext_pos {f : X} (hf : f ≠ 0) : 0 < N (ext f) := by
  refine lt_of_le_of_ne (intervalIntegral.integral_nonneg zero_le_one fun _ _ => abs_nonneg _)
    fun h0 => hf (ContinuousMap.ext fun x => ?_)
  simpa [ext_mem f x.2] using
    eq_zero_of_integral_abs_eq_zero zero_lt_one (ext_continuous f) h0.symm x.2

private lemma N_ext_sub_u_ne_zero (z : X) : N (ext z - u) ≠ 0 := by
  intro h0
  have hL : IntervalIntegrable (fun x => |ext z x - u x|) volume 0 (1 / 2) :=
    (((ext_continuous z).intervalIntegrable 0 (1 / 2)).sub u_intbl_left).abs
  have hR : IntervalIntegrable (fun x => |ext z x - u x|) volume (1 / 2) 1 :=
    (((ext_continuous z).intervalIntegrable (1 / 2) 1).sub u_intbl_right).abs
  have h1 : ∫ x in (0 : ℝ)..(1 / 2), |ext z x - u x| = ∫ x in (0 : ℝ)..(1 / 2), |ext z x| :=
    intervalIntegral.integral_congr_Ioo_of_le (by norm_num) fun _ hx => by
      simp only [u, if_pos hx.2.le, sub_zero]
  have h2 : ∫ x in (1 / 2 : ℝ)..1, |ext z x - u x| = ∫ x in (1 / 2 : ℝ)..1, |ext z x - 1| :=
    intervalIntegral.integral_congr_Ioo_of_le (by norm_num) fun _ hx => by
      simp only [u, if_neg (not_le.mpr hx.1)]
  have hsplit : (∫ x in (0 : ℝ)..(1 / 2), |ext z x|) + ∫ x in (1 / 2 : ℝ)..1, |ext z x - 1| = 0 := by
    rw [← h1, ← h2, intervalIntegral.integral_add_adjacent_intervals hL hR]
    exact h0
  have hn1 : 0 ≤ ∫ x in (0 : ℝ)..(1 / 2), |ext z x| :=
    intervalIntegral.integral_nonneg (by norm_num) fun _ _ => abs_nonneg _
  have hn2 : 0 ≤ ∫ x in (1 / 2 : ℝ)..1, |ext z x - 1| :=
    intervalIntegral.integral_nonneg (by norm_num) fun _ _ => abs_nonneg _
  have hz0 : ext z (1 / 2) = 0 :=
    eq_zero_of_integral_abs_eq_zero (a := 0) (b := 1 / 2) (by norm_num)
      (ext_continuous z) (by linarith) ⟨by norm_num, le_rfl⟩
  have hz1 : ext z (1 / 2) - 1 = 0 :=
    eq_zero_of_integral_abs_eq_zero (a := 1 / 2) (b := 1) (f := fun x => ext z x - 1) (by norm_num)
      ((ext_continuous z).sub continuous_const) (by linarith) ⟨le_rfl, by norm_num⟩
  linarith

private lemma integral_ramp {d : ℝ} (hd0 : 0 < d) (hd : d ≤ 1 / 2) :
    ∫ x in (0 : ℝ)..1, ramp d x = 1 / 2 + d / 2 := by
  have hc : Continuous (ramp d) := by unfold ramp; fun_prop
  have h1 : ∫ x in (0 : ℝ)..(1 / 2 - d), ramp d x = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun x hx => ?_,
      intervalIntegral.integral_zero]
    rw [Set.uIcc_of_le (by linarith)] at hx
    have hle : 1 + (x - 1 / 2) / d ≤ 0 := by
      have : (x - 1 / 2) / d ≤ -1 := (div_le_iff₀ hd0).mpr (by linarith [hx.2])
      linarith
    rw [ramp, min_eq_right (hle.trans zero_le_one), max_eq_left hle]
  have h2 : ∫ x in (1 / 2 - d)..(1 / 2), ramp d x = d / 2 := by
    rw [intervalIntegral.integral_congr (g := fun x => 1 + (x - 1 / 2) / d) fun x hx => ?_]
    · have hid : IntervalIntegrable (fun x : ℝ => x) volume (1 / 2 - d) (1 / 2) :=
        continuous_id.intervalIntegrable _ _
      rw [intervalIntegral.integral_add intervalIntegrable_const
          ((hid.sub intervalIntegrable_const).div_const d),
        intervalIntegral.integral_div,
        intervalIntegral.integral_sub hid intervalIntegrable_const, integral_id]
      simp only [intervalIntegral.integral_const, smul_eq_mul]
      field_simp
      ring
    · rw [Set.uIcc_of_le (by linarith)] at hx
      have hge : 0 ≤ 1 + (x - 1 / 2) / d := by
        have : -1 ≤ (x - 1 / 2) / d := (le_div_iff₀ hd0).mpr (by linarith [hx.1])
        linarith
      have hle : 1 + (x - 1 / 2) / d ≤ 1 := by
        have : (x - 1 / 2) / d ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith [hx.2]) hd0.le
        linarith
      rw [ramp, min_eq_right hle, max_eq_right hge]
  have h3 : ∫ x in (1 / 2 : ℝ)..1, ramp d x = 1 / 2 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) fun _ hx =>
      ramp_eq_one hd0 (by rw [Set.uIcc_of_le (by norm_num)] at hx; exact hx.1),
      intervalIntegral.integral_const]
    norm_num
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 (1 / 2))
      (hc.intervalIntegrable (1 / 2) 1),
    ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 (1 / 2 - d))
      (hc.intervalIntegrable (1 / 2 - d) (1 / 2)), h1, h2, h3]
  ring

private lemma integral_q (t : ℝ) :
    ∫ x in (0 : ℝ)..1, q t x = 1 / 2 + max 0 (min t (1 / 2)) / 2 := by
  unfold q
  split_ifs with ht
  · have hm : max 0 (min t (1 / 2)) = 0 := max_eq_left ((min_le_left _ _).trans ht)
    have hL : ∫ x in (0 : ℝ)..(1 / 2), u x = ∫ _ in (0 : ℝ)..(1 / 2), (0 : ℝ) :=
      intervalIntegral.integral_congr_Ioo_of_le (by norm_num) fun _ hx => if_pos hx.2.le
    have hR : ∫ x in (1 / 2 : ℝ)..1, u x = ∫ _ in (1 / 2 : ℝ)..1, (1 : ℝ) :=
      intervalIntegral.integral_congr_Ioo_of_le (by norm_num) fun _ hx => if_neg (not_le.mpr hx.1)
    rw [hm, ← intervalIntegral.integral_add_adjacent_intervals u_intbl_left u_intbl_right, hL, hR]
    norm_num
  · have hpos : 0 < min t (1 / 2) := lt_min (not_le.mp ht) (by norm_num)
    rw [max_eq_right hpos.le, integral_ramp hpos (min_le_right _ _)]

private lemma q_mono {s t : ℝ} (hst : s ≤ t) (x : ℝ) : q s x ≤ q t x := by
  unfold q
  split_ifs with hs ht ht
  · exact le_rfl
  · have hd : 0 < min t (1 / 2) := lt_min (not_le.mp ht) (by norm_num)
    unfold u
    split_ifs with hx
    · exact le_max_left _ _
    · rw [ramp_eq_one hd (not_le.mp hx).le]
  · linarith
  · have hds : 0 < min s (1 / 2) := lt_min (not_le.mp hs) (by norm_num)
    have hdt : 0 < min t (1 / 2) := lt_min (not_le.mp ht) (by norm_num)
    have hle : min s (1 / 2) ≤ min t (1 / 2) := min_le_min_right _ hst
    by_cases hx : x ≤ 1 / 2
    · have hdiv : (x - 1 / 2) / min s (1 / 2) ≤ (x - 1 / 2) / min t (1 / 2) := by
        rw [div_le_div_iff₀ hds hdt]
        nlinarith
      exact max_le_max_left 0 (min_le_min_left 1 (by linarith))
    · rw [ramp_eq_one hds (not_le.mp hx).le, ramp_eq_one hdt (not_le.mp hx).le]

private lemma N_q_sub_q (s t : ℝ) : N (q t - q s) ≤ (1 / 2 : ℝ) * |t - s| := by
  have hle : ∀ a b : ℝ, a ≤ b → N (q b - q a) ≤ (1 / 2 : ℝ) * (b - a) := fun a b hab => by
    have heq : N (q b - q a) = (∫ x in (0 : ℝ)..1, q b x) - ∫ x in (0 : ℝ)..1, q a x := by
      rw [← intervalIntegral.integral_sub (q_intbl b) (q_intbl a)]
      exact intervalIntegral.integral_congr fun x _ =>
        abs_of_nonneg (sub_nonneg.mpr (q_mono hab x))
    rw [heq, integral_q, integral_q]
    have hm : min b (1 / 2) - (b - a) ≤ min a (1 / 2) :=
      le_min (by linarith [min_le_left b (1 / 2)]) (by linarith [min_le_right b (1 / 2)])
    have hlip : max 0 (min b (1 / 2)) ≤ max 0 (min a (1 / 2)) + (b - a) :=
      max_le (by linarith [le_max_left 0 (min a (1 / 2))])
        (by linarith [le_max_right 0 (min a (1 / 2))])
    linarith
  rcases le_total s t with hst | hts
  · rw [abs_of_nonneg (sub_nonneg.mpr hst)]; exact hle s t hst
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hts)]
    simpa [N, abs_sub_comm] using hle t s hts

private def F (z : X) (t : ℝ) : ℝ := N (ext z - q t)

private lemma F_contracting (z : X) : ContractingWith (1 / 2 : NNReal) (F z) := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun s t => ?_⟩
  change |N (ext z - q s) - N (ext z - q t)| ≤ (1 / 2 : ℝ) * |s - t|
  calc |N (ext z - q s) - N (ext z - q t)|
      ≤ N ((ext z - q s) - (ext z - q t)) :=
        abs_N_sub_N_le (((ext_continuous z).intervalIntegrable 0 1).sub (q_intbl s))
          (((ext_continuous z).intervalIntegrable 0 1).sub (q_intbl t))
    _ = N (q t - q s) := by congr 1; funext x; simp [Pi.sub_apply]
    _ ≤ (1 / 2 : ℝ) * |t - s| := N_q_sub_q s t
    _ = (1 / 2 : ℝ) * |s - t| := by rw [abs_sub_comm]

private def τ (z : X) : ℝ := (F_contracting z).fixedPoint (F z)

private lemma τ_eq (z : X) : N (ext z - q (τ z)) = τ z :=
  (F_contracting z).fixedPoint_isFixedPt

private lemma τ_pos (z : X) : 0 < τ z := by
  have hnn : 0 ≤ τ z := by
    rw [← τ_eq z]; exact intervalIntegral.integral_nonneg zero_le_one fun _ _ => abs_nonneg _
  refine lt_of_le_of_ne hnn fun h0 => N_ext_sub_u_ne_zero z ?_
  have hq : q (τ z) = u := funext fun x => by simp only [q, if_pos h0.symm.le]
  rw [← hq, τ_eq z, ← h0]

private lemma τ_continuous : Continuous τ := by
  refine (LipschitzWith.of_dist_le_mul (K := (2 : NNReal)) fun z z' => ?_).continuous
  rw [Real.dist_eq, dist_eq_norm]
  have h1 : |N (ext z - q (τ z)) - N (ext z' - q (τ z))| ≤ ‖z - z'‖ := by
    calc |N (ext z - q (τ z)) - N (ext z' - q (τ z))|
        ≤ N ((ext z - q (τ z)) - (ext z' - q (τ z))) :=
          abs_N_sub_N_le (((ext_continuous z).intervalIntegrable 0 1).sub (q_intbl _))
            (((ext_continuous z').intervalIntegrable 0 1).sub (q_intbl _))
      _ = N (ext (z - z')) := by congr 1; funext x; simp [ext, Pi.sub_apply]
      _ ≤ ‖z - z'‖ := N_ext_le (z - z')
  have h2 : |N (ext z' - q (τ z)) - N (ext z' - q (τ z'))| ≤ (1 / 2 : ℝ) * |τ z - τ z'| := by
    simpa [F, Real.dist_eq] using (F_contracting z').2.dist_le_mul (τ z) (τ z')
  have htri : |τ z - τ z'| ≤ |N (ext z - q (τ z)) - N (ext z' - q (τ z))| +
      |N (ext z' - q (τ z)) - N (ext z' - q (τ z'))| := by
    calc |τ z - τ z'|
        = |N (ext z - q (τ z)) - N (ext z' - q (τ z'))| := by rw [τ_eq z, τ_eq z']
      _ ≤ _ := abs_sub_le _ _ _
  norm_num at *
  linarith

private lemma N_ext_continuous : Continuous (fun f : X => N (ext f)) :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun f h => by
    rw [Real.dist_eq, dist_eq_norm]
    simpa using (abs_N_sub_N_le ((ext_continuous f).intervalIntegrable 0 1)
      ((ext_continuous h).intervalIntegrable 0 1)).trans (N_ext_le (f - h))).continuous

private lemma p_continuous : Continuous (fun t : {t : ℝ // 0 < t} => p t.1) := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  change Continuous (fun tx : {t : ℝ // 0 < t} × I => ramp (min tx.1.1 (1 / 2)) tx.2.1)
  unfold ramp
  have hne : ∀ tx : {t : ℝ // 0 < t} × I, min tx.1.1 (1 / 2 : ℝ) ≠ 0 :=
    fun tx => (lt_min tx.1.2 (by norm_num)).ne'
  fun_prop (disch := assumption)

private lemma N_ext_sub_p {z : X} {t : ℝ} (ht : 0 < t) :
    N (ext (z - p t)) = N (ext z - q t) := by
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [Set.uIcc_of_le zero_le_one] at hx
  simp [ext_mem _ hx, p, q, not_le.mpr ht]

private lemma Ψ_ne_zero (z : X) : z - p (τ z) ≠ 0 := by
  intro h0
  have hN : N (ext (z - p (τ z))) = τ z := (N_ext_sub_p (τ_pos z)).trans (τ_eq z)
  rw [h0] at hN
  have hzero : N (ext (0 : X)) = 0 := by simp [N, ext]
  linarith [τ_pos z]

private def Ψ (z : X) : {f : X // f ≠ 0} :=
  ⟨z - p (τ z), Ψ_ne_zero z⟩

private def Φ (y : {f : X // f ≠ 0}) : X :=
  y.1 + p (N (ext y.1))

private lemma Φ_Ψ (z : X) : Φ (Ψ z) = z := by
  change (z - p (τ z)) + p (N (ext (z - p (τ z)))) = z
  rw [N_ext_sub_p (τ_pos z), τ_eq z, sub_add_cancel]

private lemma Ψ_Φ (y : {f : X // f ≠ 0}) : Ψ (Φ y) = y := by
  apply Subtype.ext
  change Φ y - p (τ (Φ y)) = y.1
  have ht0 : 0 < N (ext y.1) := N_ext_pos y.2
  have hfix : N (ext (Φ y) - q (N (ext y.1))) = N (ext y.1) := by
    rw [← N_ext_sub_p ht0, Φ, add_sub_cancel_right]
  have hτ : N (ext y.1) = τ (Φ y) := (F_contracting (Φ y)).fixedPoint_unique hfix
  rw [← hτ]
  exact add_sub_cancel_right y.1 (p (N (ext y.1)))

private lemma Ψ_continuous : Continuous Ψ :=
  (continuous_id.sub (p_continuous.comp (τ_continuous.subtype_mk τ_pos))).subtype_mk _

private lemma Φ_continuous : Continuous Φ :=
  continuous_subtype_val.add
    (p_continuous.comp ((N_ext_continuous.comp continuous_subtype_val).subtype_mk fun y => N_ext_pos y.2))

end

end OMA.Mo133837

theorem OMA.solution : type_of% @OMA.S_mo_133837.main :=
  ⟨{
    toFun := OMA.Mo133837.Ψ
    invFun := OMA.Mo133837.Φ
    left_inv := OMA.Mo133837.Φ_Ψ
    right_inv := OMA.Mo133837.Ψ_Φ
    continuous_toFun := OMA.Mo133837.Ψ_continuous
    continuous_invFun := OMA.Mo133837.Φ_continuous
  }⟩
