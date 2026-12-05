import OMAStatements.S_mo_358903
import Mathlib

namespace OMA.P_mo_358903

abbrev Sph := OMA.S_mo_358903.sphereModel 2

lemma sph_eq (p : Sph) : p.1 0 ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2 = 1 := by
  have h := p.2
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one] at h
  simpa [Fin.sum_univ_three] using h

noncomputable def dd (p : Sph) : ℝ := p.1 0 / p.1 2 - p.1 1 / p.1 2 * Real.sin (p.1 1 / p.1 2)

def XX : Set Sph := {p | 0 < p.1 2 ∧ dd p ≠ 0}

noncomputable def rr (a b : ℝ) : ℝ := Real.sqrt (1 + a ^ 2 + b ^ 2)

lemma rr_pos (a b : ℝ) : 0 < rr a b := Real.sqrt_pos.mpr (by positivity)

lemma rr_sq (a b : ℝ) : rr a b ^ 2 = 1 + a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)

noncomputable def PP (a b : ℝ) : Sph :=
  ⟨WithLp.toLp 2 ![a * (rr a b)⁻¹, b * (rr a b)⁻¹, (rr a b)⁻¹], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one]
    have h1 := rr_sq a b
    have h2 := rr_pos a b
    simp [Fin.sum_univ_three]
    field_simp
    linarith⟩

lemma PP0 (a b : ℝ) : (PP a b).1 0 = a * (rr a b)⁻¹ := rfl
lemma PP1 (a b : ℝ) : (PP a b).1 1 = b * (rr a b)⁻¹ := rfl
lemma PP2 (a b : ℝ) : (PP a b).1 2 = (rr a b)⁻¹ := rfl

lemma PP_w (a b : ℝ) : 0 < (PP a b).1 2 := by rw [PP2]; exact inv_pos.mpr (rr_pos a b)

lemma dd_PP (a b : ℝ) : dd (PP a b) = a - b * Real.sin b := by
  have h := (rr_pos a b).ne'
  rw [dd, PP0, PP1, PP2]
  have e1 : a * (rr a b)⁻¹ / (rr a b)⁻¹ = a := by field_simp
  have e2 : b * (rr a b)⁻¹ / (rr a b)⁻¹ = b := by field_simp
  rw [e1, e2]

lemma PP_self (p : Sph) (hw : 0 < p.1 2) : PP (p.1 0 / p.1 2) (p.1 1 / p.1 2) = p := by
  have hs := sph_eq p
  have hr : rr (p.1 0 / p.1 2) (p.1 1 / p.1 2) = (p.1 2)⁻¹ := by
    have : 1 + (p.1 0 / p.1 2) ^ 2 + (p.1 1 / p.1 2) ^ 2 = ((p.1 2)⁻¹) ^ 2 := by
      field_simp
      linarith
    rw [rr, this, Real.sqrt_sq (inv_pos.mpr hw).le]
  apply Subtype.ext
  ext i
  fin_cases i
  · show (PP _ _).1 0 = p.1 0
    rw [PP0, hr]; field_simp
  · show (PP _ _).1 1 = p.1 1
    rw [PP1, hr]; field_simp
  · show (PP _ _).1 2 = p.1 2
    rw [PP2, hr]; simp

lemma cont_PP : Continuous fun q : ℝ × ℝ => PP q.1 q.2 := by
  have hri : Continuous fun q : ℝ × ℝ => (rr q.1 q.2)⁻¹ :=
    Continuous.inv₀ (by unfold rr; fun_prop) (fun q => (rr_pos q.1 q.2).ne')
  apply Continuous.subtype_mk
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact (continuous_fst).mul hri
  · exact (continuous_snd).mul hri
  · exact hri

lemma cont_coord (i : Fin 3) : Continuous fun p : Sph => p.1 i :=
  ((PiLp.continuous_apply 2 _ i)).comp continuous_subtype_val

lemma contOn_B : ContinuousOn (fun p : Sph => p.1 1 / p.1 2) {p | 0 < p.1 2} :=
  (cont_coord 1).continuousOn.div (cont_coord 2).continuousOn (fun p hp => ne_of_gt hp)

lemma contOn_dd : ContinuousOn dd {p | 0 < p.1 2} := by
  unfold dd
  exact ((cont_coord 0).continuousOn.div (cont_coord 2).continuousOn (fun p hp => ne_of_gt hp)).sub
    (contOn_B.mul (Real.continuous_sin.comp_continuousOn contOn_B))

lemma cont_dd_X : Continuous fun p : XX => dd p.1 :=
  contOn_dd.comp_continuous continuous_subtype_val (fun p => p.2.1)

lemma cont_B_X : Continuous fun p : XX => p.1.1 1 / p.1.1 2 :=
  contOn_B.comp_continuous continuous_subtype_val (fun p => p.2.1)

/-- the unit vector of the line -/
noncomputable def e0 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]

lemma e0_norm : ‖e0‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
  simp [e0]

lemma s0_abs (s : OMA.S_mo_358903.sphereModel 0) : |s.1 0| = 1 := by
  have h := s.2
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one] at h
  have h2 : |s.1 0| ^ 2 = 1 := by simpa using h
  nlinarith [abs_nonneg (s.1 0)]

noncomputable def ff : C(XX, OMA.S_mo_358903.sphereModel 0) where
  toFun p := ⟨(dd p.1 / |dd p.1|) • e0, by
    rw [mem_sphere_zero_iff_norm, norm_smul, e0_norm, mul_one, Real.norm_eq_abs, abs_div, abs_abs]
    exact div_self (abs_ne_zero.mpr p.2.2)⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (cont_dd_X.div (continuous_abs.comp cont_dd_X) (fun p => abs_ne_zero.mpr p.2.2)).smul
      continuous_const

noncomputable def gg : C(OMA.S_mo_358903.sphereModel 0, XX) where
  toFun s := ⟨PP (s.1 0) 0, PP_w _ _, by
    rw [dd_PP]
    have := s0_abs s
    intro h
    simp at h
    rw [h] at this
    simp at this⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    have h : Continuous fun s : OMA.S_mo_358903.sphereModel 0 => ((s.1 0, (0 : ℝ)) : ℝ × ℝ) :=
      ((PiLp.continuous_apply 2 _ (0 : Fin 1)).comp continuous_subtype_val).prodMk continuous_const
    exact cont_PP.comp h

lemma fg (s : OMA.S_mo_358903.sphereModel 0) : ff (gg s) = s := by
  apply Subtype.ext
  show (dd (PP (s.1 0) 0) / |dd (PP (s.1 0) 0)|) • e0 = s.1
  rw [dd_PP]
  have h := s0_abs s
  ext i
  have hi : i = 0 := Subsingleton.elim _ _
  subst hi
  simp [e0, h]

noncomputable def bt (x : unitInterval × XX) : ℝ := (x.1 : ℝ) * (x.2.1.1 1 / x.2.1.1 2)

noncomputable def dt (x : unitInterval × XX) : ℝ :=
  dd x.2.1 * ((x.1 : ℝ) + (1 - (x.1 : ℝ)) / |dd x.2.1|)

lemma cont_bt : Continuous bt :=
  (continuous_subtype_val.comp continuous_fst).mul (cont_B_X.comp continuous_snd)

lemma cont_dt : Continuous dt := by
  have h1 : Continuous fun x : unitInterval × XX => dd x.2.1 := cont_dd_X.comp continuous_snd
  have h2 : Continuous fun x : unitInterval × XX => (x.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  exact h1.mul (h2.add ((continuous_const.sub h2).div (continuous_abs.comp h1)
    (fun x => abs_ne_zero.mpr x.2.2.2)))

lemma dt_ne (x : unitInterval × XX) : dt x ≠ 0 := by
  have hd : 0 < |dd x.2.1| := abs_pos.mpr x.2.2.2
  have h0 : 0 ≤ (x.1 : ℝ) := x.1.2.1
  have h1 : (x.1 : ℝ) ≤ 1 := x.1.2.2
  have hq : 0 ≤ (1 - (x.1 : ℝ)) / |dd x.2.1| := div_nonneg (by linarith) hd.le
  apply mul_ne_zero x.2.2.2
  rcases h0.lt_or_eq with h | h
  · linarith
  · rw [← h]
    have : 0 < (1 - 0) / |dd x.2.1| := by rw [sub_zero]; exact one_div_pos.mpr hd
    linarith

noncomputable def HH : ContinuousMap.Homotopy (gg.comp ff) (ContinuousMap.id XX) where
  toFun x := ⟨PP (dt x + bt x * Real.sin (bt x)) (bt x), PP_w _ _, by
    rw [dd_PP, add_sub_cancel_right]; exact dt_ne x⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact cont_PP.comp ((cont_dt.add (cont_bt.mul (Real.continuous_sin.comp cont_bt))).prodMk cont_bt)
  map_zero_left p := by
    apply Subtype.ext
    show PP _ _ = PP _ _
    have hb : bt (0, p) = 0 := by simp [bt]
    have hd : dt (0, p) = dd p.1 / |dd p.1| := by simp [dt, div_eq_mul_inv]
    rw [hb, hd]
    congr 1
    show _ = (dd p.1 / |dd p.1|) • e0 0
    simp [e0]
  map_one_left p := by
    apply Subtype.ext
    show PP _ _ = p.1
    have hb : bt (1, p) = p.1.1 1 / p.1.1 2 := by simp [bt]
    have hd : dt (1, p) = dd p.1 := by simp [dt]
    rw [hb, hd]
    have : dd p.1 + p.1.1 1 / p.1.1 2 * Real.sin (p.1.1 1 / p.1.1 2) = p.1.1 0 / p.1.1 2 := by
      unfold dd; ring
    rw [this]
    exact PP_self p.1 p.2.1

noncomputable def hequiv : ContinuousMap.HomotopyEquiv XX (OMA.S_mo_358903.sphereModel 0) where
  toFun := ff
  invFun := gg
  left_inv := ⟨HH⟩
  right_inv := by
    have : ff.comp gg = ContinuousMap.id _ := by
      ext1 s
      exact fg s
    rw [this]

lemma lim_helper (F : ℝ → ℝ) (hF : Continuous F) (t0 : ℝ) (h0 : 0 < t0)
    (h : ∀ t ∈ Set.Ico 0 t0, 0 ≤ F t) : 0 ≤ F t0 := by
  have hc : IsClosed {t | 0 ≤ F t} := isClosed_le continuous_const hF
  have hs : Set.Icc 0 t0 ⊆ {t | 0 ≤ F t} := by
    rw [← closure_Ico (ne_of_lt h0)]
    exact closure_minimal h hc
  exact hs ⟨h0.le, le_rfl⟩

lemma zero_of_hits (F : ℝ → ℝ) (hF : Continuous F) (t0 : ℝ)
    (h : ∀ δ > 0, ∃ t, |t - t0| < δ ∧ F t = 0) : F t0 = 0 := by
  by_contra hne
  have ho : IsOpen {t | F t ≠ 0} := isOpen_ne_fun hF continuous_const
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp ho t0 hne
  obtain ⟨t, ht, hz⟩ := h δ hδ
  exact hsub (by rw [Metric.mem_ball, Real.dist_eq]; exact ht) hz

lemma ivt_unb (b : ℝ → ℝ) (s t0 : ℝ) (hb : ContinuousOn b (Set.Ico s t0))
    (hunb : ∀ M, ∃ t ∈ Set.Ico s t0, M < b t) (c : ℝ) (hc : b s ≤ c) :
    ∃ t ∈ Set.Ico s t0, b t = c := by
  obtain ⟨t1, ht1, hlt⟩ := hunb c
  have hsub : Set.Icc s t1 ⊆ Set.Ico s t0 := fun x hx => ⟨hx.1, lt_of_le_of_lt hx.2 ht1.2⟩
  obtain ⟨t, ht, hte⟩ := intermediate_value_Icc ht1.1 (hb.mono hsub) ⟨hc, hlt.le⟩
  exact ⟨t, hsub ht, hte⟩

lemma key (U V W : ℝ → ℝ) (hU : Continuous U) (hV : Continuous V) (hW : Continuous W)
    (hsq : ∀ t, U t ^ 2 + V t ^ 2 + W t ^ 2 = 1) (h0 : 0 < W 0) (h1 : W 1 < 0)
    (hY : ∀ t, 0 < W t → U t = V t * Real.sin (V t / W t)) : False := by
  set S : Set ℝ := {t | 0 ≤ t ∧ W t ≤ 0} with hS
  have hSc : IsClosed S :=
    (isClosed_le continuous_const continuous_id).inter (isClosed_le hW continuous_const)
  have hSne : S.Nonempty := ⟨1, by norm_num, h1.le⟩
  have hSb : BddBelow S := ⟨0, fun t ht => ht.1⟩
  have ht0 : sInf S ∈ S := hSc.csInf_mem hSne hSb
  have hpos : ∀ t, 0 ≤ t → t < sInf S → 0 < W t := by
    intro t ht htl
    by_contra hn
    exact absurd (csInf_le hSb ⟨ht, not_lt.mp hn⟩) (not_le.mpr htl)
  generalize sInf S = t0 at ht0 hpos
  have ht0pos : 0 < t0 := by
    rcases ht0.1.lt_or_eq with h | h
    · exact h
    · exfalso
      have h2 := ht0.2
      rw [← h] at h2
      exact absurd h2 (not_le.mpr h0)
  have hW0 : W t0 = 0 :=
    le_antisymm ht0.2 (lim_helper W hW t0 ht0pos fun t ht => (hpos t ht.1 ht.2).le)
  have hF : 0 ≤ V t0 ^ 2 - U t0 ^ 2 :=
    lim_helper (fun t => V t ^ 2 - U t ^ 2) (by fun_prop) t0 ht0pos (fun t ht => by
      have h := hY t (hpos t ht.1 ht.2)
      have hs := Real.sin_sq_le_one (V t / W t)
      show 0 ≤ V t ^ 2 - U t ^ 2
      rw [h]
      nlinarith [mul_nonneg (sq_nonneg (V t)) (sub_nonneg.mpr hs)])
  have hv0 : V t0 ≠ 0 := by
    intro h
    have h3 := hsq t0
    rw [hW0, h] at h3
    rw [h] at hF
    nlinarith
  obtain ⟨e, he, hev⟩ : ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ 0 < e * V t0 := by
    rcases lt_or_gt_of_ne hv0 with h | h
    · exact ⟨-1, Or.inr rfl, by linarith⟩
    · exact ⟨1, Or.inl rfl, by linarith⟩
  have hit : ∀ δ > 0, ∀ φ : ℕ → ℝ, (∀ n : ℕ, (n : ℝ) ≤ φ n) →
      ∃ t, |t - t0| < δ ∧ 0 < W t ∧ ∃ n, V t / W t = e * φ n := by
    intro δ hδ φ hφ
    set s := max 0 (t0 - δ / 2) with hs
    have hs0 : 0 ≤ s := le_max_left _ _
    have hst : s < t0 := max_lt ht0pos (by linarith)
    have hsδ : t0 - δ / 2 ≤ s := le_max_right _ _
    set b : ℝ → ℝ := fun t => e * (V t / W t) with hbdef
    have hb : ContinuousOn b (Set.Ico s t0) :=
      continuousOn_const.mul (hV.continuousOn.div hW.continuousOn
        (fun t ht => (hpos t (le_trans hs0 ht.1) ht.2).ne'))
    have hunb : ∀ M, ∃ t ∈ Set.Ico s t0, M < b t := by
      intro M
      have hM : 0 < |M| + 1 := by positivity
      have ho1 : IsOpen {t | e * V t0 / 2 < e * V t} :=
        isOpen_lt continuous_const (continuous_const.mul hV)
      have ho2 : IsOpen {t | W t < e * V t0 / 2 / (|M| + 1)} := isOpen_lt hW continuous_const
      have hm : t0 ∈ {t | e * V t0 / 2 < e * V t} ∩ {t | W t < e * V t0 / 2 / (|M| + 1)} := by
        refine ⟨by show e * V t0 / 2 < e * V t0; linarith, ?_⟩
        show W t0 < e * V t0 / 2 / (|M| + 1)
        rw [hW0]; positivity
      obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp (ho1.inter ho2) t0 hm
      refine ⟨max s (t0 - r / 2), ⟨le_max_left _ _, max_lt hst (by linarith)⟩, ?_⟩
      set t := max s (t0 - r / 2) with ht
      have htl : t < t0 := max_lt hst (by linarith)
      have htr : t0 - r / 2 ≤ t := le_max_right _ _
      have hmem := hsub (show t ∈ Metric.ball t0 r by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
      have hw : 0 < W t := hpos t (le_trans hs0 (le_max_left _ _)) htl
      have h5 : e * V t0 / 2 < e * V t := hmem.1
      have h6 : W t < e * V t0 / 2 / (|M| + 1) := hmem.2
      rw [lt_div_iff₀ hM] at h6
      show M < e * (V t / W t)
      rw [← mul_div_assoc, lt_div_iff₀ hw]
      have : M * W t ≤ |M| * W t := mul_le_mul_of_nonneg_right (le_abs_self M) hw.le
      nlinarith
    obtain ⟨t, ht, hte⟩ := ivt_unb b s t0 hb hunb (φ ⌈|b s|⌉₊)
      (le_trans (le_abs_self _) (le_trans (Nat.le_ceil _) (hφ _)))
    refine ⟨t, ?_, hpos t (le_trans hs0 ht.1) ht.2, ⌈|b s|⌉₊, ?_⟩
    · rw [abs_lt]; constructor <;> linarith [ht.1, ht.2]
    · have : e * (V t / W t) = φ ⌈|b s|⌉₊ := hte
      rcases he with rfl | rfl <;> linarith
  have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hsin0 : ∀ n : ℕ, Real.sin (e * (n * Real.pi)) = 0 := by
    intro n
    rcases he with rfl | rfl
    · rw [one_mul]; exact Real.sin_nat_mul_pi n
    · rw [neg_one_mul, Real.sin_neg, Real.sin_nat_mul_pi, neg_zero]
  have hsin1 : ∀ n : ℕ, Real.sin (e * (n * Real.pi + Real.pi / 2)) ^ 2 = 1 := by
    intro n
    have hc : Real.cos (n * Real.pi) ^ 2 = 1 := by
      have h := Real.sin_sq_add_cos_sq (n * Real.pi)
      rw [Real.sin_nat_mul_pi] at h
      simpa using h
    rcases he with rfl | rfl
    · rw [one_mul, Real.sin_add_pi_div_two]; exact hc
    · rw [neg_one_mul, Real.sin_neg, neg_sq, Real.sin_add_pi_div_two]; exact hc
  have hU0 : U t0 = 0 := by
    apply zero_of_hits U hU t0
    intro δ hδ
    obtain ⟨t, htd, hw, n, hn⟩ := hit δ hδ (fun n => n * Real.pi) (fun n => by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith)
    exact ⟨t, htd, by rw [hY t hw, hn, hsin0, mul_zero]⟩
  have hVU : V t0 ^ 2 - U t0 ^ 2 = 0 := by
    apply zero_of_hits (fun t => V t ^ 2 - U t ^ 2) (by fun_prop) t0
    intro δ hδ
    obtain ⟨t, htd, hw, n, hn⟩ := hit δ hδ (fun n => n * Real.pi + Real.pi / 2) (fun n => by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith)
    refine ⟨t, htd, ?_⟩
    show V t ^ 2 - U t ^ 2 = 0
    rw [hY t hw, hn, mul_pow, hsin1, mul_one, sub_self]
  rw [hU0] at hVU
  apply hv0
  have : V t0 ^ 2 = 0 := by linarith
  exact pow_eq_zero_iff (two_ne_zero) |>.mp this

end OMA.P_mo_358903

theorem OMA.solution : type_of% @OMA.S_mo_358903.main := by
  intro h
  have h0 := h 2 0 OMA.P_mo_358903.XX ⟨OMA.P_mo_358903.hequiv⟩ 0
  have hsub : Subsingleton (ZerothHomotopy ↥(OMA.P_mo_358903.XXᶜ)) := by
    have h2 : OMA.S_mo_358903.predicted ↥(OMA.P_mo_358903.XXᶜ) (((2 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) - 1)
        (Int.ofNat 0) = Subsingleton (ZerothHomotopy ↥(OMA.P_mo_358903.XXᶜ)) := by
      simp only [OMA.S_mo_358903.predicted]
      norm_num
    rw [← h2]
    exact h0
  have hN : OMA.P_mo_358903.PP 0 0 ∈ OMA.P_mo_358903.XXᶜ := by
    intro hx
    apply hx.2
    rw [OMA.P_mo_358903.dd_PP]
    simp
  have hSo : -OMA.P_mo_358903.PP 0 0 ∈ OMA.P_mo_358903.XXᶜ := by
    intro hx
    have h1 := hx.1
    have h3 := OMA.P_mo_358903.PP_w 0 0
    have h4 : (-OMA.P_mo_358903.PP 0 0).1 2 = -(OMA.P_mo_358903.PP 0 0).1 2 := rfl
    rw [h4] at h1
    linarith
  have hj : Joined (⟨_, hN⟩ : ↥(OMA.P_mo_358903.XXᶜ)) ⟨_, hSo⟩ :=
    Quotient.exact (Subsingleton.elim (α := ZerothHomotopy ↥(OMA.P_mo_358903.XXᶜ)) ⟦_⟧ ⟦_⟧)
  obtain ⟨γ⟩ := hj
  have hc : ∀ i : Fin 3, Continuous fun t : ℝ => (γ.extend t).1.1 i := fun i =>
    (OMA.P_mo_358903.cont_coord i).comp (continuous_subtype_val.comp γ.continuous_extend)
  refine OMA.P_mo_358903.key (fun t => (γ.extend t).1.1 0) (fun t => (γ.extend t).1.1 1)
    (fun t => (γ.extend t).1.1 2) (hc 0) (hc 1) (hc 2)
    (fun t => OMA.P_mo_358903.sph_eq _) ?_ ?_ ?_
  · show 0 < (γ.extend 0).1.1 2
    rw [γ.extend_zero]
    exact OMA.P_mo_358903.PP_w 0 0
  · show (γ.extend 1).1.1 2 < 0
    rw [γ.extend_one]
    have h3 := OMA.P_mo_358903.PP_w 0 0
    have h4 : (-OMA.P_mo_358903.PP 0 0).1 2 = -(OMA.P_mo_358903.PP 0 0).1 2 := rfl
    show (-OMA.P_mo_358903.PP 0 0).1 2 < 0
    rw [h4]; linarith
  · intro t hw
    have hmem := (γ.extend t).2
    have hd : OMA.P_mo_358903.dd (γ.extend t).1 = 0 := by
      by_contra hne
      exact hmem ⟨hw, hne⟩
    unfold OMA.P_mo_358903.dd at hd
    have hw' : (γ.extend t).1.1 2 ≠ 0 := ne_of_gt hw
    show (γ.extend t).1.1 0 = (γ.extend t).1.1 1 * Real.sin ((γ.extend t).1.1 1 / (γ.extend t).1.1 2)
    field_simp at hd
    linarith
