import OMAStatements.S_mo_182470

open Filter Set

private noncomputable def tent (ε center x : ℝ) : ℝ :=
  max 0 (1 - |x - center| / ε)

private lemma tent_continuous (ε center : ℝ) : Continuous (tent ε center) :=
  continuous_const.max (continuous_const.sub (((continuous_id.sub continuous_const).abs).div_const ε))

private lemma tent_nonneg (ε center x : ℝ) : 0 ≤ tent ε center x :=
  le_max_left _ _

private lemma tent_le_one {ε : ℝ} (hε : 0 < ε) (center x : ℝ) :
    tent ε center x ≤ 1 := by
  unfold tent
  refine max_le zero_le_one ?_
  have : 0 ≤ |x - center| / ε := div_nonneg (abs_nonneg _) hε.le
  linarith

private lemma tent_center (ε center : ℝ) : tent ε center center = 1 := by
  simp [tent]

private lemma tent_zero_of_le_abs {ε : ℝ} (hε : 0 < ε) {center x : ℝ}
    (h : ε ≤ |x - center|) : tent ε center x = 0 := by
  unfold tent
  rw [max_eq_left_iff]
  have : 1 ≤ |x - center| / ε := (one_le_div hε).mpr h
  linarith

private lemma cadlag_of_continuous {a : unitInterval → ℝ} (ha : Continuous a) :
    OMA.S_mo_182470.Cadlag a := by
  refine ⟨fun t => ha.continuousWithinAt, fun t _ => ⟨a t, ?_⟩⟩
  exact ha.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

private lemma id_timeChange_mem :
    OMA.S_mo_182470.IsTimeChange id ∧ (id : unitInterval → unitInterval) OMA.S_mo_182470.half =
      OMA.S_mo_182470.half :=
  ⟨⟨strictMono_id, continuous_id, Function.bijective_id, rfl, rfl⟩, rfl⟩

private lemma unifDist_bddAbove {a b : unitInterval → ℝ}
    (ha : ∀ t, 0 ≤ a t ∧ a t ≤ 1) (hb : ∀ t, 0 ≤ b t ∧ b t ≤ 1) :
    BddAbove (Set.range fun t : unitInterval => |a t - b t|) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨t, rfl⟩
  have h1 := ha t
  have h2 := hb t
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

private lemma unifIdDist_bddAbove (l : unitInterval → unitInterval) :
    BddAbove (Set.range fun t : unitInterval => |(l t : ℝ) - (t : ℝ)|) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨t, rfl⟩
  have h1 := unitInterval.nonneg (l t)
  have h2 := unitInterval.le_one (l t)
  have h3 := unitInterval.nonneg t
  have h4 := unitInterval.le_one t
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

private lemma unifIdDist_nonneg (l : unitInterval → unitInterval) :
    0 ≤ OMA.S_mo_182470.unifIdDist l := by
  unfold OMA.S_mo_182470.unifIdDist
  exact le_trans (abs_nonneg _) (le_ciSup (unifIdDist_bddAbove l) 0)

private noncomputable def shiftSlope1 (ε : ℝ) : ℝ :=
  (1 / 2 - 2 * ε) / (1 / 2 + ε)

private noncomputable def shiftSlope3 (ε : ℝ) : ℝ :=
  (1 / 2) / (1 / 2 - 3 * ε)

private noncomputable def shiftPhi (ε x : ℝ) : ℝ :=
  max (shiftSlope1 ε * x) (max (x - 3 * ε) (1 - shiftSlope3 ε * (1 - x)))

private lemma shiftSlope1_pos {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 10) :
    0 < shiftSlope1 ε := by
  unfold shiftSlope1
  exact div_pos (by linarith) (by linarith)

private lemma shiftSlope1_lt_one {ε : ℝ} (hε0 : 0 < ε) :
    shiftSlope1 ε < 1 := by
  unfold shiftSlope1
  rw [div_lt_one (by linarith)]
  linarith

private lemma shiftSlope3_gt_one {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 10) :
    1 < shiftSlope3 ε := by
  unfold shiftSlope3
  rw [one_lt_div (by linarith)]
  linarith

private lemma shiftPhi_strictMono {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 10) :
    StrictMono (shiftPhi ε) := by
  intro x y hxy
  have hm1 := shiftSlope1_pos hε0 hε1
  have hm3 : 0 < shiftSlope3 ε := lt_trans zero_lt_one (shiftSlope3_gt_one hε0 hε1)
  unfold shiftPhi
  have h1 : shiftSlope1 ε * x < shiftSlope1 ε * y := mul_lt_mul_of_pos_left hxy hm1
  have h2 : x - 3 * ε < y - 3 * ε := by linarith
  have h3 : 1 - shiftSlope3 ε * (1 - x) < 1 - shiftSlope3 ε * (1 - y) := by nlinarith
  exact max_lt_max h1 (max_lt_max h2 h3)

private lemma shiftPhi_continuous (ε : ℝ) : Continuous (shiftPhi ε) := by
  unfold shiftPhi
  exact (continuous_const.mul continuous_id).max
    ((continuous_id.sub continuous_const).max
      (continuous_const.sub (continuous_const.mul (continuous_const.sub continuous_id))))

private lemma shiftPhi_zero {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 10) :
    shiftPhi ε 0 = 0 := by
  have hm3 := shiftSlope3_gt_one hε0 hε1
  unfold shiftPhi
  have h1 : 0 - 3 * ε ≤ 0 := by linarith
  have h2 : 1 - shiftSlope3 ε * (1 - 0) ≤ 0 := by linarith
  have h0 : shiftSlope1 ε * 0 = 0 := by ring
  rw [h0]
  exact max_eq_left (max_le h1 h2)

private lemma shiftPhi_one {ε : ℝ} (hε0 : 0 < ε) (_hε1 : ε ≤ 1 / 10) :
    shiftPhi ε 1 = 1 := by
  have hm1 := shiftSlope1_lt_one hε0
  unfold shiftPhi
  have h1 : shiftSlope1 ε * 1 ≤ 1 := by linarith
  have h2 : 1 - 3 * ε ≤ 1 := by linarith
  have h3 : 1 - shiftSlope3 ε * (1 - 1) = 1 := by ring
  rw [h3, max_eq_right h2, max_eq_right h1]

private lemma shiftPhi_mem {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 10)
    (t : unitInterval) : shiftPhi ε (t : ℝ) ∈ unitInterval := by
  have hm := (shiftPhi_strictMono hε0 hε1).monotone
  have h0 : 0 ≤ shiftPhi ε (t : ℝ) := by
    simpa [shiftPhi_zero hε0 hε1] using hm (unitInterval.nonneg t)
  have h1 : shiftPhi ε (t : ℝ) ≤ 1 := by
    simpa [shiftPhi_one hε0 hε1] using hm (unitInterval.le_one t)
  exact ⟨h0, h1⟩

private noncomputable def shiftMap {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 10)
    (t : unitInterval) : unitInterval :=
  ⟨shiftPhi ε (t : ℝ), shiftPhi_mem hε0 hε1 t⟩

private lemma shiftMap_isTimeChange {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 10) :
    OMA.S_mo_182470.IsTimeChange (shiftMap hε0 hε1) := by
  have hsm : StrictMono (shiftMap hε0 hε1) := fun a b hab =>
    shiftPhi_strictMono hε0 hε1 hab
  have hcont : Continuous (shiftMap hε0 hε1) :=
    Continuous.subtype_mk ((shiftPhi_continuous ε).comp continuous_subtype_val) _
  have hsurj : Function.Surjective (shiftMap hε0 hε1) := by
    intro y
    have hy : (y : ℝ) ∈ Set.Icc (shiftPhi ε 0) (shiftPhi ε 1) := by
      rw [shiftPhi_zero hε0 hε1, shiftPhi_one hε0 hε1]
      exact ⟨unitInterval.nonneg y, unitInterval.le_one y⟩
    have hiv := intermediate_value_Icc zero_le_one (shiftPhi_continuous ε).continuousOn
    obtain ⟨x, hx, hfx⟩ := hiv hy
    exact ⟨⟨x, hx⟩, Subtype.ext hfx⟩
  refine ⟨hsm, hcont, ⟨hsm.injective, hsurj⟩, ?_, ?_⟩
  · exact Subtype.ext (shiftPhi_zero hε0 hε1)
  · exact Subtype.ext (shiftPhi_one hε0 hε1)

private lemma shiftPhi_le_self {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 10)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    shiftPhi ε x ≤ x := by
  have hm1 := shiftSlope1_lt_one hε0
  have hm3 := shiftSlope3_gt_one hε0 hε1
  unfold shiftPhi
  refine max_le ?_ (max_le ?_ ?_)
  · nlinarith
  · linarith
  · nlinarith

private lemma shiftMap_id_dist_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 10) :
    OMA.S_mo_182470.unifIdDist (shiftMap hε0 hε1) ≤ 3 * ε := by
  unfold OMA.S_mo_182470.unifIdDist
  refine ciSup_le fun t => ?_
  have hle : shiftPhi ε (t : ℝ) ≤ (t : ℝ) :=
    shiftPhi_le_self hε0 hε1 (unitInterval.nonneg t) (unitInterval.le_one t)
  have hge : (t : ℝ) - 3 * ε ≤ shiftPhi ε (t : ℝ) :=
    le_max_of_le_right (le_max_left _ _)
  change |shiftPhi ε (t : ℝ) - (t : ℝ)| ≤ 3 * ε
  rw [abs_of_nonpos (sub_nonpos.mpr hle)]
  linarith

private lemma shiftPhi_at_x1 {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 10) :
    shiftPhi ε (1 / 2 + ε) = 1 / 2 - 2 * ε := by
  have hm1_val : shiftSlope1 ε * (1 / 2 + ε) = 1 / 2 - 2 * ε := by
    unfold shiftSlope1
    have hden : (1 / 2 + ε : ℝ) ≠ 0 := by linarith
    field_simp
  have hm3_val : 1 - shiftSlope3 ε * (1 - (1 / 2 + ε)) ≤ 1 / 2 - 2 * ε := by
    have hm3 := shiftSlope3_gt_one hε0 hε1
    have h12 : 1 - shiftSlope3 ε * (1 / 2 - 3 * ε) = 1 / 2 := by
      unfold shiftSlope3
      rw [div_mul_cancel₀ _ (by linarith)]
      ring
    nlinarith
  unfold shiftPhi
  rw [hm1_val]
  have hmid : (1 / 2 + ε) - 3 * ε = 1 / 2 - 2 * ε := by ring
  rw [hmid, max_eq_left hm3_val, max_self]

private lemma shiftPhi_at_x2 {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 10) :
    shiftPhi ε (1 / 2 + 3 * ε) = 1 / 2 := by
  have hm3_val : 1 - shiftSlope3 ε * (1 - (1 / 2 + 3 * ε)) = 1 / 2 := by
    unfold shiftSlope3
    rw [show (1 - (1 / 2 + 3 * ε) : ℝ) = 1 / 2 - 3 * ε by ring, div_mul_cancel₀ _ (by linarith)]
    ring
  have hm1_val : shiftSlope1 ε * (1 / 2 + 3 * ε) ≤ 1 / 2 := by
    have hm1 := shiftSlope1_lt_one hε0
    have h11 : shiftSlope1 ε * (1 / 2 + ε) = 1 / 2 - 2 * ε := by
      unfold shiftSlope1
      rw [div_mul_cancel₀ _ (by linarith)]
    nlinarith
  unfold shiftPhi
  have hmid : (1 / 2 + 3 * ε) - 3 * ε = 1 / 2 := by ring
  rw [hmid, hm3_val, max_self, max_eq_right hm1_val]

private lemma shiftPhi_eq_sub_on_mid {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 10)
    {x : ℝ} (hx1 : 1 / 2 + ε ≤ x) (hx2 : x ≤ 1 / 2 + 3 * ε) :
    shiftPhi ε x = x - 3 * ε := by
  have hm1 := shiftSlope1_lt_one hε0
  have hm3 := shiftSlope3_gt_one hε0 hε1
  have hm1_at : shiftSlope1 ε * (1 / 2 + ε) = (1 / 2 + ε) - 3 * ε := by
    unfold shiftSlope1
    rw [div_mul_cancel₀ _ (by linarith)]
    ring
  have hm3_at : 1 - shiftSlope3 ε * (1 - (1 / 2 + 3 * ε)) = (1 / 2 + 3 * ε) - 3 * ε := by
    unfold shiftSlope3
    rw [show (1 - (1 / 2 + 3 * ε) : ℝ) = 1 / 2 - 3 * ε by ring, div_mul_cancel₀ _ (by linarith)]
    ring
  have hle1 : shiftSlope1 ε * x ≤ x - 3 * ε := by nlinarith
  have hle3 : 1 - shiftSlope3 ε * (1 - x) ≤ x - 3 * ε := by nlinarith
  unfold shiftPhi
  rw [max_eq_left hle3, max_eq_right hle1]

private lemma f_comp_shift_eq_g {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 10)
    (t : unitInterval) :
    tent ε (1 / 2 - ε) ((shiftMap hε0 hε1 t : unitInterval) : ℝ) =
      tent ε (1 / 2 + 2 * ε) (t : ℝ) := by
  change tent ε (1 / 2 - ε) (shiftPhi ε (t : ℝ)) = tent ε (1 / 2 + 2 * ε) (t : ℝ)
  have hm := (shiftPhi_strictMono hε0 hε1).monotone
  rcases le_or_gt (t : ℝ) (1 / 2 + ε) with h1 | h1
  · have hphi : shiftPhi ε (t : ℝ) ≤ 1 / 2 - 2 * ε :=
      (hm h1).trans_eq (shiftPhi_at_x1 hε0 hε1)
    have ha1 : ε ≤ |shiftPhi ε (t : ℝ) - (1 / 2 - ε)| := by
      rw [abs_of_nonpos (by linarith)]
      linarith
    have ha2 : ε ≤ |(t : ℝ) - (1 / 2 + 2 * ε)| := by
      rw [abs_of_nonpos (by linarith)]
      linarith
    rw [tent_zero_of_le_abs hε0 ha1, tent_zero_of_le_abs hε0 ha2]
  · rcases le_or_gt (t : ℝ) (1 / 2 + 3 * ε) with h2 | h2
    · rw [shiftPhi_eq_sub_on_mid hε0 hε1 h1.le h2]
      have hmid : (t : ℝ) - 3 * ε - (1 / 2 - ε) = (t : ℝ) - (1 / 2 + 2 * ε) := by ring
      unfold tent
      rw [hmid]
    · have hphi : 1 / 2 ≤ shiftPhi ε (t : ℝ) :=
        (shiftPhi_at_x2 hε0 hε1).symm.trans_le (hm h2.le)
      have ha1 : ε ≤ |shiftPhi ε (t : ℝ) - (1 / 2 - ε)| := by
        rw [abs_of_nonneg (by linarith)]
        linarith
      have ha2 : ε ≤ |(t : ℝ) - (1 / 2 + 2 * ε)| := by
        rw [abs_of_nonneg (by linarith)]
        linarith
      rw [tent_zero_of_le_abs hε0 ha1, tent_zero_of_le_abs hε0 ha2]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_182470.main) := by
  rintro ⟨c, C, hc, _, hmain⟩
  set ε : ℝ := min (c / 4) (1 / 10)
  have hε0 : 0 < ε := lt_min (by linarith) (by norm_num)
  have hε1 : ε ≤ 1 / 10 := min_le_right _ _
  have hεc : ε ≤ c / 4 := min_le_left _ _
  set f : unitInterval → ℝ := fun t => tent ε (1 / 2 - ε) (t : ℝ)
  set g : unitInterval → ℝ := fun t => tent ε (1 / 2 + 2 * ε) (t : ℝ)
  have hf_cad : OMA.S_mo_182470.Cadlag f :=
    cadlag_of_continuous ((tent_continuous ε (1 / 2 - ε)).comp continuous_subtype_val)
  have hg_cad : OMA.S_mo_182470.Cadlag g :=
    cadlag_of_continuous ((tent_continuous ε (1 / 2 + 2 * ε)).comp continuous_subtype_val)
  have hf_bounds : ∀ t : unitInterval, 0 ≤ f t ∧ f t ≤ 1 := fun t =>
    ⟨tent_nonneg _ _ _, tent_le_one hε0 _ _⟩
  have hg_bounds : ∀ t : unitInterval, 0 ≤ g t ∧ g t ≤ 1 := fun t =>
    ⟨tent_nonneg _ _ _, tent_le_one hε0 _ _⟩
  have hrho2 : 1 ≤ OMA.S_mo_182470.rho2 f g := by
    unfold OMA.S_mo_182470.rho2
    have : Nonempty {l : unitInterval → unitInterval //
        OMA.S_mo_182470.IsTimeChange l ∧ l OMA.S_mo_182470.half = OMA.S_mo_182470.half} :=
      ⟨⟨id, id_timeChange_mem⟩⟩
    refine le_ciInf fun l => ?_
    set p : unitInterval := ⟨1 / 2 + 2 * ε, by constructor <;> linarith⟩
    have hp_gt : OMA.S_mo_182470.half < p := by
      change (OMA.S_mo_182470.half : ℝ) < (p : ℝ)
      simp [OMA.S_mo_182470.half, p]
      linarith
    have hlp_gt : (1 / 2 : ℝ) < (l.val p : ℝ) := by
      have hhalf : l.val OMA.S_mo_182470.half = OMA.S_mo_182470.half := l.prop.2
      have h1 : l.val OMA.S_mo_182470.half < l.val p := l.prop.1.1 hp_gt
      rw [hhalf] at h1
      change (OMA.S_mo_182470.half : ℝ) < (l.val p : ℝ) at h1
      simpa [OMA.S_mo_182470.half] using h1
    have hflp : f (l.val p) = 0 := by
      apply tent_zero_of_le_abs hε0
      rw [abs_of_nonneg (by linarith)]
      linarith
    have hgp : g p = 1 := tent_center ε (1 / 2 + 2 * ε)
    have hdist : 1 ≤ OMA.S_mo_182470.unifDist (f ∘ l.val) g := by
      unfold OMA.S_mo_182470.unifDist
      dsimp only [Function.comp_apply]
      have hbdd := unifDist_bddAbove (fun t => hf_bounds (l.val t)) hg_bounds
      have hle := le_ciSup hbdd p
      rw [hflp, hgp] at hle
      simpa using hle
    exact le_trans hdist (le_max_left _ _)
  have hrho : OMA.S_mo_182470.rho f g ≤ 3 * ε := by
    unfold OMA.S_mo_182470.rho
    have hbdd : BddBelow (Set.range fun l : {l : unitInterval → unitInterval //
        OMA.S_mo_182470.IsTimeChange l} =>
        max (OMA.S_mo_182470.unifDist (f ∘ l.val) g) (OMA.S_mo_182470.unifIdDist l.val)) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨l, rfl⟩
      exact le_trans (unifIdDist_nonneg l.val) (le_max_right _ _)
    set l0 : {l : unitInterval → unitInterval // OMA.S_mo_182470.IsTimeChange l} :=
      ⟨shiftMap hε0 hε1, shiftMap_isTimeChange hε0 hε1⟩
    have hunif : OMA.S_mo_182470.unifDist (f ∘ l0.val) g = 0 := by
      unfold OMA.S_mo_182470.unifDist
      have heq : (fun t : unitInterval => |(f ∘ l0.val) t - g t|) = fun _ => (0 : ℝ) := by
        ext t
        rw [Function.comp_apply]
        dsimp only [f, g, l0]
        rw [f_comp_shift_eq_g hε0 hε1 t, sub_self, abs_zero]
      rw [heq]
      simp
    have hid := shiftMap_id_dist_le hε0 hε1
    have hle := ciInf_le hbdd l0
    rw [hunif] at hle
    exact le_trans hle (max_le (by linarith) hid)
  have hf_half : f OMA.S_mo_182470.half = 0 := by
    apply tent_zero_of_le_abs hε0
    simp [OMA.S_mo_182470.half, abs_of_pos hε0]
  have hg_half : g OMA.S_mo_182470.half = 0 := by
    apply tent_zero_of_le_abs hε0
    have : (OMA.S_mo_182470.half : ℝ) - (1 / 2 + 2 * ε) = -(2 * ε) := by
      simp [OMA.S_mo_182470.half]
    rw [this, abs_of_neg (by linarith)]
    linarith
  have hrho1 : OMA.S_mo_182470.rho1 f g ≤ 3 * ε := by
    unfold OMA.S_mo_182470.rho1
    rw [hf_half, hg_half]
    simpa using hrho
  have hbound := (hmain f g hf_cad hg_cad).1
  nlinarith
