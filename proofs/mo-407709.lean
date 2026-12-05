import OMAStatements.S_mo_407709

open Set Filter Metric Laplacian InnerProductSpace
open scoped NNReal Topology

namespace OMA.Mo407709

-- Cap the square and scale the derivative coordinates to apply Picard–Lindelöf
-- on an interval long enough to see the first positive return to zero.
noncomputable def cap (x : ℝ) : ℝ := min |x| 100

noncomputable def field (x : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1 + x.2.1 / 200, x.2.2 / 200, -(40000 * cap x.1 ^ 2))

lemma cap_nonneg (x : ℝ) : 0 ≤ cap x := le_min (abs_nonneg _) (by norm_num)
lemma cap_le (x : ℝ) : cap x ≤ 100 := min_le_right _ _

lemma field_lip : LipschitzWith 8000000 field := by
  have hcap : LipschitzWith 1 cap := by
    apply LipschitzWith.min_const
    exact LipschitzWith.of_dist_le_mul (by
      intro x y
      simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using abs_abs_sub_abs_le_abs_sub x y)
  have hsquare : LipschitzWith 200 (fun x : ℝ => cap x ^ 2) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have h := hcap.dist_le_mul x y
    simp only [Real.dist_eq, NNReal.coe_one, one_mul] at h
    simp only [Real.dist_eq, NNReal.coe_ofNat]
    rw [show cap x ^ 2 - cap y ^ 2 = (cap x - cap y) * (cap x + cap y) by ring,
      abs_mul, abs_of_nonneg (add_nonneg (cap_nonneg _) (cap_nonneg _))]
    calc
      _ ≤ |cap x - cap y| * 200 := by
        gcongr
        linarith [cap_le x, cap_le y]
      _ ≤ _ := by linarith
  have hF : LipschitzWith 1 (fun x : ℝ => x / 200) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [Real.dist_eq, ← sub_div, abs_div, NNReal.coe_one, one_mul]
    rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 200)]
    linarith [abs_nonneg (x-y)]
  have hthird : LipschitzWith 8000000 (fun x : ℝ => -(40000 * cap x ^ 2)) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have h := hsquare.dist_le_mul x y
    simp only [Real.dist_eq, NNReal.coe_ofNat] at h ⊢
    rw [show -(40000 * cap x ^ 2) - -(40000 * cap y ^ 2) =
      -40000 * (cap x ^ 2 - cap y ^ 2) by ring, abs_mul]
    norm_num
    linarith
  have hfst := (LipschitzWith.const (α := ℝ × ℝ × ℝ) (1 : ℝ)).add
    (hF.comp (LipschitzWith.prod_fst.comp
      (LipschitzWith.prod_snd : LipschitzWith 1 (Prod.snd : (ℝ × ℝ × ℝ) → ℝ × ℝ))))
  have hsnd := hF.comp (LipschitzWith.prod_snd.comp
    (LipschitzWith.prod_snd : LipschitzWith 1 (Prod.snd : (ℝ × ℝ × ℝ) → ℝ × ℝ)))
  have h := hfst.prodMk (hsnd.prodMk (hthird.comp
    (LipschitzWith.prod_fst : LipschitzWith 1 (Prod.fst : (ℝ × ℝ × ℝ) → ℝ))))
  change LipschitzWith 8000000 (fun x : ℝ × ℝ × ℝ =>
    (1 + x.2.1 / 200, x.2.2 / 200, -(40000 * cap x.1 ^ 2)))
  simpa [Function.comp_def] using h

lemma field_norm (x : ℝ × ℝ × ℝ)
    (hx : x ∈ closedBall (0 : ℝ × ℝ × ℝ) 100000000000) : ‖field x‖ ≤ 1000000000 := by
  simp only [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Real.norm_eq_abs] at hx
  simp only [field, Prod.norm_def, max_le_iff, Real.norm_eq_abs]
  refine ⟨abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩, ?_⟩
  · linarith [(abs_le.mp hx.2.1).1]
  · linarith [(abs_le.mp hx.2.1).2]
  · linarith [(abs_le.mp hx.2.2).1]
  · linarith [(abs_le.mp hx.2.2).2]
  · rw [abs_neg, abs_of_nonneg (by positivity)]
    have hn := cap_nonneg x.1
    have h₁ := cap_le x.1
    nlinarith [mul_nonneg hn (sub_nonneg.mpr h₁)]

lemma curve : ∃ α : ℝ → ℝ × ℝ × ℝ, α 0 = 0 ∧
    ∀ t ∈ Ioo (-100 : ℝ) 100, HasDerivAt α (field (α t)) t := by
  let t₀ : Icc (-100 : ℝ) 100 := ⟨0, by norm_num⟩
  have H : IsPicardLindelof (fun _ => field) t₀ 0 100000000000 0 1000000000 8000000 := by
    exact IsPicardLindelof.of_time_independent
      (fun x hx => field_norm x (by simpa using hx)) field_lip.lipschitzOnWith
      (by norm_num [t₀])
  obtain ⟨α, hα, h⟩ := H.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨α, hα, fun t ht =>
    (h t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)⟩

-- If w(99) were nonnegative, concavity would make w nonnegative on [0, 99].
-- The initial slope then forces z(1) ≤ -1/32, contradicting w(99) ≥ 0.
lemma shooting {w v z q : ℝ → ℝ}
    (hw : ∀ t ∈ Ioo (-100 : ℝ) 100, HasDerivAt w (v t) t)
    (hv : ∀ t ∈ Ioo (-100 : ℝ) 100, HasDerivAt v (z t) t)
    (hz : ∀ t ∈ Ioo (-100 : ℝ) 100, HasDerivAt z (-(q (w t)) ^ 2) t)
    (hq : ∀ x, q x = min |x| 100)
    (hw₀ : w 0 = 0) (hv₀ : v 0 = 1) (hz₀ : z 0 = 0) :
    ∃ b ∈ Ioo (0 : ℝ) 100, w b = 0 ∧ ∀ x ∈ Icc (0 : ℝ) b, 0 ≤ w x ∧ w x ≤ x := by
  have hsub : Icc (0 : ℝ) 99 ⊆ Ioo (-100 : ℝ) 100 :=
    fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have mvt {f d : ℝ → ℝ} (hf : ∀ t ∈ Ioo (-100 : ℝ) 100, HasDerivAt f (d t) t)
      {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 99) (hab : a < b) :
      ∃ c ∈ Ioo a b, d c * (b - a) = f b - f a := by
    have hs : Icc a b ⊆ Ioo (-100 : ℝ) 100 :=
      fun x hx => hsub ⟨ha.trans hx.1, hx.2.trans hb⟩
    obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope f d hab
      ((HasDerivAt.continuousOn hf).mono hs) (fun x hx => hf x (hs (Ioo_subset_Icc_self hx)))
    exact ⟨c, hc, (eq_div_iff (sub_ne_zero.mpr hab.ne')).mp he⟩
  have noninc {f d : ℝ → ℝ} (hf : ∀ t ∈ Ioo (-100 : ℝ) 100, HasDerivAt f (d t) t)
      {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 99) (hab : a ≤ b)
      (hd : ∀ t ∈ Ioo a b, d t ≤ 0) : f b ≤ f a := by
    rcases hab.eq_or_lt with rfl | hab
    · exact le_rfl
    obtain ⟨c, hc, he⟩ := mvt hf ha hb hab
    have := mul_nonpos_of_nonpos_of_nonneg (hd c hc) (sub_nonneg.mpr hab.le)
    linarith
  have hzmon {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 99) (hab : a ≤ b) : z b ≤ z a :=
    noninc hz ha hb hab fun _ _ => neg_nonpos.mpr (sq_nonneg _)
  have hzn {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 99) : z x ≤ 0 := by
    simpa only [hz₀] using hzmon le_rfl hx.2 hx.1
  have hvmon {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 99) (hab : a ≤ b) : v b ≤ v a :=
    noninc hv ha hb hab fun c hc => hzn ⟨by linarith [hc.1], by linarith [hc.2]⟩
  have hvl {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 99) : v x ≤ 1 := by
    simpa only [hv₀] using hvmon le_rfl hx.2 hx.1
  have hwl {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 99) : w x ≤ x := by
    rcases hx.1.eq_or_lt with he | he
    · rw [← he, hw₀]
    obtain ⟨c, hc, heq⟩ := mvt hw le_rfl hx.2 he
    have hc' := hvl ⟨hc.1.le, hc.2.le.trans hx.2⟩
    have := mul_le_mul_of_nonneg_right hc' he.le
    rw [hw₀] at heq
    linarith
  have chord {b : ℝ} (hb : b ≤ 99) (hwb : 0 ≤ w b) :
      ∀ x ∈ Icc (0 : ℝ) b, 0 ≤ w x := by
    intro x hx
    by_contra! hn
    have hx₀ : 0 < x := lt_of_le_of_ne hx.1 (by rintro rfl; linarith)
    have hxb : x < b := lt_of_le_of_ne hx.2 (by rintro rfl; linarith)
    obtain ⟨c, hc, hec⟩ := mvt hw le_rfl (hx.2.trans hb) hx₀
    obtain ⟨d, hd, hed⟩ := mvt hw hx.1 hb hxb
    have hcd := hvmon hc.1.le (hd.2.le.trans hb) (hc.2.le.trans hd.1.le)
    have hcneg : v c < 0 := by
      rw [hw₀, sub_zero, sub_zero] at hec
      exact neg_of_mul_neg_left (hec ▸ hn) hx₀.le
    have hdpos : 0 < v d := by
      have hp : 0 < v d * (b - x) := by rw [hed]; linarith
      exact pos_of_mul_pos_left hp (sub_nonneg.mpr hx.2)
    linarith
  have hcross : w 99 < 0 := by
    by_contra! h
    have hn := chord le_rfl h
    have hzlower {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : -x ≤ z x := by
      rcases hx.1.eq_or_lt with he | he
      · rw [← he, hz₀, neg_zero]
      obtain ⟨c, hc, heq⟩ := mvt hz le_rfl (by linarith [hx.2]) he
      have hc99 : c ∈ Icc (0 : ℝ) 99 := ⟨hc.1.le, by linarith [hc.2, hx.2]⟩
      have hq₁ : q (w c) = w c := by
        rw [hq, abs_of_nonneg (hn c hc99), min_eq_left (by linarith [hwl hc99, hc99.2])]
      have hs : w c ^ 2 ≤ 1 := by
        have hcw := hwl hc99
        have hnw := hn c hc99
        nlinarith [mul_nonneg hnw (show 0 ≤ 1 - w c by linarith [hc.2, hx.2])]
      have hm := mul_le_mul_of_nonneg_right (show -1 ≤ -(q (w c)) ^ 2 by
        rw [hq₁]; linarith) he.le
      rw [hz₀] at heq
      linarith
    have hvbound {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : 1 - x ≤ v x := by
      rcases hx.1.eq_or_lt with he | he
      · rw [← he, hv₀, sub_zero]
      obtain ⟨c, hc, heq⟩ := mvt hv le_rfl (by linarith [hx.2]) he
      have hz' := hzlower ⟨hc.1.le, hc.2.le.trans hx.2⟩
      have hm := mul_le_mul_of_nonneg_right
        (show -1 ≤ z c by linarith [hc.2, hx.2]) he.le
      rw [hv₀] at heq
      linarith
    have hwbound {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : x - x ^ 2 / 2 ≤ w x := by
      let f := fun t : ℝ => w t - (t - t ^ 2 / 2)
      have hd (t : ℝ) (ht : t ∈ Ioo (-100 : ℝ) 100) :
          HasDerivAt f (v t - (1 - t)) t := by
        have hpoly := (hasDerivAt_id' t).sub (((hasDerivAt_id' t).pow 2).div_const (2 : ℝ))
        have h := (hw t ht).sub hpoly
        change HasDerivAt f (v t - (1 - ((2 : ℝ) * t ^ (2 - 1 : ℕ) * 1) / 2)) t at h
        convert h using 0
        ring_nf
      rcases hx.1.eq_or_lt with he | he
      · rw [← he]; simp [hw₀]
      obtain ⟨c, hc, heq⟩ := mvt hd le_rfl (by linarith [hx.2]) he
      have hm := mul_nonneg
        (sub_nonneg.mpr (hvbound ⟨hc.1.le, hc.2.le.trans hx.2⟩)) he.le
      dsimp [f] at heq
      rw [hw₀] at heq
      linarith
    have hz₁ : z 1 ≤ -(1/32 : ℝ) := by
      obtain ⟨c, hc, heq⟩ := mvt hz (a := 1/2) (b := 1) (by norm_num) (by norm_num) (by norm_num)
      have hc99 : c ∈ Icc (0 : ℝ) 99 := ⟨by linarith [hc.1], by linarith [hc.2]⟩
      have hq₁ : q (w c) = w c := by
        rw [hq, abs_of_nonneg (hn c hc99), min_eq_left (by linarith [hwl hc99, hc99.2])]
      have hc₀ : 0 ≤ c := hc99.1
      have hc₁ : c ≤ 1 := hc.2.le
      have hlow := hwbound ⟨hc₀, hc₁⟩
      have hquarter : (1/4 : ℝ) ≤ w c := by
        nlinarith [mul_nonneg hc₀ (sub_nonneg.mpr hc₁), hc.1]
      have hsq : (1/16 : ℝ) ≤ w c ^ 2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hquarter) (show 0 ≤ w c + 1/4 by linarith)]
      rw [hq₁] at heq
      linarith [hzn (x := 1/2) (by norm_num : (1/2 : ℝ) ∈ Icc 0 99)]
    have hvlate {x : ℝ} (hx : x ∈ Icc (1 : ℝ) 99) : v x ≤ 1 - (x-1)/32 := by
      have h₁ := hvl (x := 1) (by norm_num : (1 : ℝ) ∈ Icc 0 99)
      rcases hx.1.eq_or_lt with he | he
      · rw [← he]; linarith
      obtain ⟨c, hc, heq⟩ := mvt hv (a := 1) (by norm_num) hx.2 he
      have hz' := (hzmon (show (0 : ℝ) ≤ 1 by norm_num) (hc.2.le.trans hx.2) hc.1.le).trans hz₁
      have hm := mul_le_mul_of_nonneg_right hz' (sub_nonneg.mpr he.le)
      linarith
    let f := fun t : ℝ => w t - (t - (t-1)^2/64)
    have hd (t : ℝ) (ht : t ∈ Ioo (-100 : ℝ) 100) :
        HasDerivAt f (v t - (1 - (t-1)/32)) t := by
      have h := (hw t ht).sub ((hasDerivAt_id' t).sub
        ((((hasDerivAt_id' t).sub_const 1).pow 2).div_const (64 : ℝ)))
      change HasDerivAt f (v t - (1 - ((2 : ℝ) * (t - 1) ^ (2 - 1 : ℕ) * 1) / 64)) t at h
      convert h using 0
      ring_nf
    have hf := noninc hd (a := 1) (b := 99) (by norm_num) le_rfl (by norm_num)
      (fun t ht => sub_nonpos.mpr (hvlate (Ioo_subset_Icc_self ht)))
    dsimp [f] at hf
    have hw₁ := hwl (x := 1) (by norm_num : (1 : ℝ) ∈ Icc 0 99)
    linarith
  have hzero : (0 : ℝ) ∈ Ioo (-100 : ℝ) 100 := by norm_num
  have hp : ∀ᶠ x in 𝓝 (0 : ℝ), 0 < v x :=
    (hv 0 hzero).continuousAt.eventually (lt_mem_nhds (by rw [hv₀]; norm_num))
  obtain ⟨ε, hε, hε'⟩ := Metric.mem_nhds_iff.mp hp
  let a := min (ε / 2) 1
  have ha : 0 < a := lt_min (by positivity) (by norm_num)
  have ha₁ : a ≤ 1 := min_le_right _ _
  have hae : a < ε := (min_le_left _ _).trans_lt (by linarith)
  have hapos : 0 < w a := by
    obtain ⟨c, hc, heq⟩ := mvt hw le_rfl (by linarith) ha
    have hc' : c ∈ ball (0 : ℝ) ε := by
      rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hc.1]
      exact hc.2.trans hae
    have hvc : 0 < v c := hε' hc'
    rw [hw₀, sub_zero, sub_zero] at heq
    exact heq ▸ mul_pos hvc ha
  have ha99 : a ≤ 99 := by linarith
  have hcont : ContinuousOn w (Icc a 99) := (HasDerivAt.continuousOn hw).mono
    (fun x hx => hsub ⟨ha.le.trans hx.1, hx.2⟩)
  obtain ⟨b, hb, hwb⟩ := intermediate_value_Icc' ha99 hcont
    (show (0 : ℝ) ∈ Icc (w 99) (w a) from ⟨hcross.le, hapos.le⟩)
  exact ⟨b, ⟨ha.trans_le hb.1, by linarith [hb.2]⟩, hwb,
    fun x hx => ⟨chord hb.2 hwb.ge x hx, hwl ⟨hx.1, hx.2.trans hb.2⟩⟩⟩

lemma smooth_interval {b : ℝ} (hb : 0 < b) :
    OMA.S_mo_407709.SmoothBoundary (Ioo (-b) b) := by
  have h : -b < b := by linarith
  intro x hx
  rw [frontier_Ioo h, mem_insert_iff, mem_singleton_iff] at hx
  rcases hx with rfl | rfl
  · refine ⟨fun y => -b - y, by fun_prop, sub_self _, ?_, ?_⟩
    · intro hzero
      have hd := (hasDerivAt_id' (-b)).const_sub (-b)
      have hval := congrArg (fun f : ℝ →L[ℝ] ℝ => f 1) hzero
      rw [fderiv_apply_one_eq_deriv, hd.deriv] at hval
      norm_num at hval
    · filter_upwards [eventually_lt_nhds h] with y hy
      exact ⟨fun hm => sub_neg.mpr hm.1, fun hn => ⟨sub_neg.mp hn, hy⟩⟩
  · refine ⟨fun y => y - x, by fun_prop, sub_self _, ?_, ?_⟩
    · intro hzero
      have hd := (hasDerivAt_id' x).sub_const x
      have hval := congrArg (fun f : ℝ →L[ℝ] ℝ => f 1) hzero
      rw [fderiv_apply_one_eq_deriv, hd.deriv] at hval
      norm_num at hval
    · filter_upwards [eventually_gt_nhds h] with y hy
      exact ⟨fun hm => sub_neg.mpr hm.2, fun hn => ⟨hy, sub_neg.mp hn⟩⟩

lemma regular_step {s : Set ℝ} (hs : IsOpen s) {f d : ℝ → ℝ} {n : ℕ}
    (hf : ∀ x ∈ s, HasDerivAt f (d x) x) (hd : ContDiffOn ℝ n d s) :
    ContDiffOn ℝ ((n : WithTop ℕ∞) + 1) f s := by
  apply (contDiffOn_succ_iff_deriv_of_isOpen hs).mpr
  refine ⟨fun x hx => (hf x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  exact hd.congr (fun x hx => (hf x hx).deriv)

lemma candidate {w v z : ℝ → ℝ} {b : ℝ} (hb : b ∈ Ioo (0 : ℝ) 100)
    (hw : ∀ t ∈ Ioo (-100 : ℝ) 100, HasDerivAt w (v t) t)
    (hv : ∀ t ∈ Ioo (-100 : ℝ) 100, HasDerivAt v (z t) t)
    (hz : ∀ t ∈ Ioo (-100 : ℝ) 100, HasDerivAt z (-(min |w t| 100) ^ 2) t)
    (hv₀ : v 0 = 1) (hwb : w b = 0)
    (hodd : ∀ t ∈ Ioo (-100 : ℝ) 100, w (-t) = -w t)
    (hbound : ∀ x ∈ Icc (0 : ℝ) b, 0 ≤ w x ∧ w x ≤ x) :
    ∃ u : ℝ → ℝ,
      ContDiffOn ℝ 4 u (Ioo (-b) b) ∧ ContDiffOn ℝ 1 u (closure (Ioo (-b) b)) ∧
      (∀ x ∈ frontier (Ioo (-b) b), u x = 0 ∧ fderivWithin ℝ u (closure (Ioo (-b) b)) x = 0) ∧
      (∀ x ∈ Ioo (-b) b, (Δ (Δ u)) x + ‖fderiv ℝ u x‖ ^ (2 : ℝ) = 0) ∧
      ¬ ∀ x ∈ Ioo (-b) b, u x = 0 := by
  let J := Ioo (-100 : ℝ) 100
  let U := fun t : ℝ => ∫ x in (0 : ℝ)..t, w x
  let u := fun t : ℝ => U t - U b
  have hbJ : b ∈ J := ⟨by linarith [hb.1], hb.2⟩
  have h0 : (0 : ℝ) ∈ J := by norm_num [J]
  have hsub : Icc (-b) b ⊆ J := fun t ht => ⟨by linarith [ht.1, hb.2], ht.2.trans_lt hb.2⟩
  have hcont : ContinuousOn w J := HasDerivAt.continuousOn hw
  have hUIcc (t : ℝ) (ht : t ∈ J) : uIcc 0 t ⊆ J := by
    intro y hy
    exact ⟨(lt_min h0.1 ht.1).trans_le hy.1, hy.2.trans_lt (max_lt h0.2 ht.2)⟩
  have hU (t : ℝ) (ht : t ∈ J) : HasDerivAt U (w t) t := by
    exact intervalIntegral.integral_hasDerivAt_right ((hcont.mono (hUIcc t ht)).intervalIntegrable)
      (hcont.stronglyMeasurableAtFilter isOpen_Ioo t ht) (hcont.continuousAt (isOpen_Ioo.mem_nhds ht))
  have hu (t : ℝ) (ht : t ∈ J) : HasDerivAt u (w t) t := (hU t ht).sub_const _
  have hbeven : U (-b) = U b := by
    dsimp [U]
    have H : (∫ t in (0 : ℝ)..b, w (-t)) = ∫ t in (0 : ℝ)..b, -w t :=
      intervalIntegral.integral_congr (fun t ht => hodd t (hUIcc b hbJ ht))
    rw [intervalIntegral.integral_comp_neg, neg_zero, intervalIntegral.integral_neg,
      intervalIntegral.integral_symm (a := (0 : ℝ)) (b := -b)] at H
    exact neg_injective H
  have hb' : -b < b := by linarith [hb.1]
  have hclos : closure (Ioo (-b) b) = Icc (-b) b := closure_Ioo hb'.ne
  have hzcont : ContDiffOn ℝ 0 (fun t => -(min |w t| 100) ^ 2) J := by
    rw [contDiffOn_zero]
    exact ((hcont.abs.inf continuousOn_const).pow 2).neg
  have hz1 : ContDiffOn ℝ 1 z J := regular_step isOpen_Ioo hz (n := 0) hzcont
  have hv2 : ContDiffOn ℝ 2 v J := regular_step isOpen_Ioo hv (n := 1) hz1
  have hw3 : ContDiffOn ℝ 3 w J := regular_step isOpen_Ioo hw (n := 2) hv2
  have hu4 : ContDiffOn ℝ 4 u J := regular_step isOpen_Ioo hu (n := 3) hw3
  refine ⟨u, hu4.mono (Ioo_subset_Icc_self.trans hsub), ?_, ?_, ?_, ?_⟩
  · rw [hclos]
    exact (hu4.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 4)).mono hsub
  · intro x hx
    rw [frontier_Ioo hb', mem_insert_iff, mem_singleton_iff] at hx
    have hxJ : x ∈ J := hsub (hx.elim
      (fun h => h.symm ▸ left_mem_Icc.mpr hb'.le) (fun h => h.symm ▸ right_mem_Icc.mpr hb'.le))
    have hxC : x ∈ Icc (-b) b := hx.elim
      (fun h => h.symm ▸ left_mem_Icc.mpr hb'.le) (fun h => h.symm ▸ right_mem_Icc.mpr hb'.le)
    have hwx : w x = 0 := hx.elim (fun h => by rw [h, hodd b hbJ, hwb, neg_zero])
      (fun h => h ▸ hwb)
    refine ⟨hx.elim (fun h => by rw [h]; exact sub_eq_zero.mpr hbeven)
      (fun h => by rw [h]; exact sub_self _), ?_⟩
    rw [hclos, fderivWithin_eq_fderiv (uniqueDiffOn_Icc hb' x hxC) (hu x hxJ).differentiableAt,
      (hu x hxJ).hasFDerivAt.fderiv, hwx]
    simp
  · intro x hx
    have hxJ := hsub (Ioo_subset_Icc_self hx)
    have habs : |w x| ≤ 100 := by
      rcases le_or_gt 0 x with h | h
      · have H := hbound x ⟨h, hx.2.le⟩
        rw [abs_of_nonneg H.1]
        linarith [H.2, hx.2, hb.2]
      · have H := hbound (-x) ⟨by linarith, by linarith [hx.1]⟩
        rw [hodd x hxJ] at H
        rw [← abs_neg, abs_of_nonneg H.1]
        linarith [H.2, hx.1, hb.2]
    have h₃ : deriv v =ᶠ[𝓝 x] z :=
      (isOpen_Ioo.eventually_mem hxJ).mono (fun t ht => (hv t ht).deriv)
    have hΔ : (Δ u) =ᶠ[𝓝 x] v := by
      filter_upwards [isOpen_Ioo.eventually_mem hxJ] with t ht
      rw [laplacian_eq_iteratedDeriv_real, show (2 : ℕ) = 1 + 1 by decide,
        iteratedDeriv_succ', iteratedDeriv_one]
      exact (EventuallyEq.deriv_eq ((isOpen_Ioo.eventually_mem ht).mono
        (fun y hy => (hu y hy).deriv))).trans (hw t ht).deriv
    rw [laplacian_eq_iteratedDeriv_real, hΔ.iteratedDeriv_eq 2,
      show (2 : ℕ) = 1 + 1 by decide, iteratedDeriv_succ', iteratedDeriv_one,
      h₃.deriv_eq, (hz x hxJ).deriv, min_eq_left habs,
      ← norm_deriv_eq_norm_fderiv, (hu x hxJ).deriv, Real.norm_eq_abs,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [sq_abs]
    ring
  · intro hh
    have hx : (0 : ℝ) ∈ Ioo (-b) b := ⟨by linarith [hb.1], hb.1⟩
    have hder : w =ᶠ[𝓝 (0 : ℝ)] (fun _ => 0) := by
      filter_upwards [isOpen_Ioo.eventually_mem hx] with t ht
      have he : u =ᶠ[𝓝 t] (fun _ => 0) :=
        (isOpen_Ioo.eventually_mem ht).mono fun y hy => hh y hy
      rw [← (hu t (hsub (Ioo_subset_Icc_self ht))).deriv, he.deriv_eq]
      simp
    have hzero := hder.deriv_eq
    rw [(hw 0 h0).deriv, hv₀, deriv_const] at hzero
    norm_num at hzero

lemma deriv_fst {G H : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {f : ℝ → G × H}
    {y : G × H} {t : ℝ} (h : HasDerivAt f y t) :
    HasDerivAt (fun x => (f x).1) y.1 t := by
  simpa using h.hasFDerivAt.fst.hasDerivAt

lemma deriv_snd {G H : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {f : ℝ → G × H}
    {y : G × H} {t : ℝ} (h : HasDerivAt f y t) :
    HasDerivAt (fun x => (f x).2) y.2 t := by
  simpa using h.hasFDerivAt.snd.hasDerivAt

lemma symmetry {α : ℝ → ℝ × ℝ × ℝ} (h₀ : α 0 = 0)
    (hα : ∀ t ∈ Ioo (-100 : ℝ) 100, HasDerivAt α (field (α t)) t) :
    ∀ t ∈ Ioo (-100 : ℝ) 100, (α (-t)).1 = -(α t).1 := by
  let β := fun t : ℝ => (-(α (-t)).1, (α (-t)).2.1, -(α (-t)).2.2)
  have hβ : ∀ t ∈ Ioo (-100 : ℝ) 100, HasDerivAt β (field (β t)) t := by
    intro t ht
    have h := hα (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have h₁ := ((deriv_fst h).comp t (hasDerivAt_neg' t)).neg
    have h₂ := (deriv_fst (deriv_snd h)).comp t (hasDerivAt_neg' t)
    have h₃ := ((deriv_snd (deriv_snd h)).comp t (hasDerivAt_neg' t)).neg
    change HasDerivAt β (1 + (α (-t)).2.1 / 200,
      -(α (-t)).2.2 / 200, -(40000 * cap (-(α (-t)).1) ^ 2)) t
    simpa [β, field, cap, Function.comp_def, neg_div] using h₁.prodMk (h₂.prodMk h₃)
  have hEq : EqOn α β (Ioo (-100 : ℝ) 100) :=
    ODE_solution_unique_of_mem_Ioo (v := fun _ => field) (s := fun _ => univ)
      (fun _ _ => field_lip.lipschitzOnWith) (t₀ := 0) (by norm_num)
      (fun t ht => ⟨hα t ht, mem_univ _⟩) (fun t ht => ⟨hβ t ht, mem_univ _⟩)
      (by simpa [β, h₀] using (show (0 : ℝ × ℝ × ℝ) = (0, 0, 0) from rfl))
  intro t ht
  have h := congrArg Prod.fst (hEq ht)
  change (α t).1 = -(α (-t)).1 at h
  linarith

end OMA.Mo407709

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_407709.main) := by
  intro hmain
  obtain ⟨α, h₀, hα⟩ := OMA.Mo407709.curve
  let w := fun t : ℝ => (α t).1
  let v := fun t : ℝ => 1 + (α t).2.1 / 200
  let z := fun t : ℝ => (α t).2.2 / 40000
  have hw (t : ℝ) (ht : t ∈ Ioo (-100 : ℝ) 100) : HasDerivAt w (v t) t :=
    OMA.Mo407709.deriv_fst (hα t ht)
  have hv (t : ℝ) (ht : t ∈ Ioo (-100 : ℝ) 100) : HasDerivAt v (z t) t := by
    have h := ((OMA.Mo407709.deriv_fst (OMA.Mo407709.deriv_snd (hα t ht))).div_const
      (200 : ℝ)).const_add 1
    change HasDerivAt v ((α t).2.2 / 200 / 200) t at h
    change HasDerivAt v ((α t).2.2 / 40000) t
    convert h using 0
    ring_nf
  have hz (t : ℝ) (ht : t ∈ Ioo (-100 : ℝ) 100) :
      HasDerivAt z (-(OMA.Mo407709.cap (w t)) ^ 2) t := by
    have h := (OMA.Mo407709.deriv_snd (OMA.Mo407709.deriv_snd (hα t ht))).div_const (40000 : ℝ)
    change HasDerivAt z (-(40000 * OMA.Mo407709.cap (w t) ^ 2) / 40000) t at h
    convert h using 0
    ring_nf
  have hw₀ : w 0 = 0 := by simp [w, h₀]
  have hv₀ : v 0 = 1 := by simp [v, h₀]
  have hz₀ : z 0 = 0 := by simp [z, h₀]
  obtain ⟨b, hb, hwb, hbound⟩ :=
    OMA.Mo407709.shooting hw hv hz (fun _ => rfl) hw₀ hv₀ hz₀
  obtain ⟨u, h4, h1, hclamp, heq, hne⟩ :=
    OMA.Mo407709.candidate hb hw hv hz hv₀ hwb (OMA.Mo407709.symmetry h₀ hα) hbound
  have hb' : -b < b := by linarith [hb.1]
  exact hne (hmain ℝ (Ioo (-b) b) isOpen_Ioo (Metric.isBounded_Ioo _ _)
    (isConnected_Ioo hb') (OMA.Mo407709.smooth_interval hb.1) 2 (by norm_num)
    u h4 h1 hclamp heq)
