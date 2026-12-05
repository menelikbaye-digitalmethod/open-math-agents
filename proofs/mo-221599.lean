import OMAStatements.S_mo_221599

open OMA.S_mo_221599
open MeasureTheory Set
open scoped ENNReal BigOperators

private def leftSite : Plane := (0,-1)
private def rightSite : Plane := (0,1)
private def apex (h : ℝ) : Plane := (h,0)
private noncomputable def mid (h : ℝ) : Plane := (h/2,0)

private noncomputable def sites (h : ℝ) : Finset Plane :=
  {leftSite, rightSite, apex h}

private noncomputable def value (h : ℝ) (p : Plane) : ℝ := by
  classical
  exact if p = apex h then 1 else 0

private theorem mem_sites (h : ℝ) (p : Plane) :
    p ∈ sites h ↔ p = leftSite ∨ p = rightSite ∨ p = apex h := by
  classical
  simp [sites]

private theorem left_ne_apex (h : ℝ) : leftSite ≠ apex h := by
  intro he
  have hh := congrArg Prod.snd he
  norm_num [leftSite, apex] at hh

private theorem right_ne_apex (h : ℝ) : rightSite ≠ apex h := by
  intro he
  have hh := congrArg Prod.snd he
  norm_num [rightSite, apex] at hh

private theorem mid_ne_apex {h : ℝ} (hh : 0 < h) : mid h ≠ apex h := by
  intro he
  have ha := congrArg Prod.fst he
  change h/2 = h at ha
  linarith

private theorem mid_not_mem {h : ℝ} (hh : 0 < h) : mid h ∉ sites h := by
  rw [mem_sites]
  rintro (he | he | he)
  · have hh' := congrArg Prod.snd he
    norm_num [mid, leftSite] at hh'
  · have hh' := congrArg Prod.snd he
    norm_num [mid, rightSite] at hh'
  · exact mid_ne_apex hh he

private noncomputable def width (h v : ℝ) : ℝ := 1/2 + h*v/2 - h^2/8
private noncomputable def apexWidth (h v : ℝ) : ℝ := 1/2 + h*v - h^2/2

private theorem mid_cell {h : ℝ} (hh : 0 < h) (p : Plane) :
    p ∈ cell (sites h) (mid h) ↔
      p.1 ≤ 3*h/4 ∧ -p.2 ≤ width h p.1 ∧ p.2 ≤ width h p.1 := by
  have hL : sqDist p (mid h) ≤ sqDist p leftSite ↔ -p.2 ≤ width h p.1 := by
    unfold sqDist mid leftSite width
    constructor <;> intro H <;> dsimp at * <;> linarith only [H]
  have hR : sqDist p (mid h) ≤ sqDist p rightSite ↔ p.2 ≤ width h p.1 := by
    unfold sqDist mid rightSite width
    constructor <;> intro H <;> dsimp at * <;> linarith only [H]
  have hC : sqDist p (mid h) ≤ sqDist p (apex h) ↔ p.1 ≤ 3*h/4 := by
    calc
      _ ↔ h*(p.1-3*h/4) ≤ 0 := by
        unfold sqDist mid apex
        constructor <;> intro H <;> dsimp at * <;> linarith only [H]
      _ ↔ _ := by
        constructor
        · intro H
          by_contra! ht
          exact (not_lt_of_ge H) (mul_pos hh (sub_pos.mpr ht))
        · intro H
          exact mul_nonpos_of_nonneg_of_nonpos hh.le (sub_nonpos.mpr H)
  constructor
  · intro hm
    exact ⟨hC.1 (hm _ ((mem_sites h _).2 (Or.inr (Or.inr rfl)))),
      hL.1 (hm _ ((mem_sites h _).2 (Or.inl rfl))),
      hR.1 (hm _ ((mem_sites h _).2 (Or.inr (Or.inl rfl))))⟩
  · rintro ⟨hc, hl, hr⟩ z hz
    rcases (mem_sites h z).1 hz with rfl | rfl | rfl
    · exact hL.2 hl
    · exact hR.2 hr
    · exact hC.2 hc

private theorem apex_cell (h : ℝ) (p : Plane) :
    p ∈ cell (sites h) (apex h) ↔ -p.2 ≤ apexWidth h p.1 ∧ p.2 ≤ apexWidth h p.1 := by
  have hL : sqDist p (apex h) ≤ sqDist p leftSite ↔ -p.2 ≤ apexWidth h p.1 := by
    unfold sqDist apex leftSite apexWidth
    constructor <;> intro H <;> dsimp at * <;> linarith only [H]
  have hR : sqDist p (apex h) ≤ sqDist p rightSite ↔ p.2 ≤ apexWidth h p.1 := by
    unfold sqDist apex rightSite apexWidth
    constructor <;> intro H <;> dsimp at * <;> linarith only [H]
  constructor
  · intro hc
    exact ⟨hL.1 (hc _ ((mem_sites h _).2 (Or.inl rfl))),
      hR.1 (hc _ ((mem_sites h _).2 (Or.inr (Or.inl rfl))))⟩
  · rintro ⟨hl, hr⟩ z hz
    rcases (mem_sites h z).1 hz with rfl | rfl | rfl
    · exact hL.2 hl
    · exact hR.2 hr
    · rfl

private theorem mid_measurable {h : ℝ} (hh : 0 < h) :
    MeasurableSet (cell (sites h) (mid h)) := by
  have hs : cell (sites h) (mid h) =
      {p : Plane | p.1 ≤ 3*h/4} ∩ ({p : Plane | -p.2 ≤ width h p.1} ∩
        {p : Plane | p.2 ≤ width h p.1}) := by
    ext p
    exact mid_cell hh p
  rw [hs]
  unfold width
  exact (measurableSet_le measurable_fst measurable_const).inter
    ((measurableSet_le (by fun_prop) (by fun_prop)).inter
      (measurableSet_le (by fun_prop) (by fun_prop)))

private noncomputable def expandVertical (h v : ℝ) : ℝ := 2*v-3*h/4

private theorem overlap_preimage {h : ℝ} (hh : 0 < h) :
    (Prod.map (expandVertical h) id) ⁻¹' cell (sites h) (mid h) =
      cell (sites h) (mid h) ∩ cell (sites h) (apex h) := by
  ext p
  change (expandVertical h p.1, p.2) ∈ cell (sites h) (mid h) ↔
    p ∈ cell (sites h) (mid h) ∧ p ∈ cell (sites h) (apex h)
  rw [mid_cell hh, mid_cell hh, apex_cell]
  have htop : expandVertical h p.1 ≤ 3*h/4 ↔ p.1 ≤ 3*h/4 := by
    unfold expandVertical
    constructor <;> intro H <;> linarith
  have hwidth : width h (expandVertical h p.1) = apexWidth h p.1 := by
    unfold expandVertical width apexWidth
    ring
  change (expandVertical h p.1 ≤ 3*h/4 ∧ -p.2 ≤ width h (expandVertical h p.1) ∧
    p.2 ≤ width h (expandVertical h p.1)) ↔ _
  rw [htop, hwidth]
  constructor
  · rintro ⟨ht, hl, hr⟩
    have hc : apexWidth h p.1 ≤ width h p.1 := by
      unfold apexWidth width
      nlinarith only [mul_le_mul_of_nonneg_left ht hh.le]
    exact ⟨⟨ht, hl.trans hc, hr.trans hc⟩, ⟨hl, hr⟩⟩
  · rintro ⟨⟨ht, _, _⟩, hl, hr⟩
    exact ⟨ht, hl, hr⟩

private theorem expand_map (h : ℝ) :
    Measure.map (expandVertical h) (volume : Measure ℝ) =
      ENNReal.ofReal (1/2) • (volume : Measure ℝ) := by
  have hm : expandVertical h = (fun x => x + (-3*h/4)) ∘ (fun x => 2*x) := by
    funext x
    change 2*x-3*h/4 = 2*x + (-3*h/4)
    ring
  rw [hm, ← Measure.map_map (by fun_prop) (by fun_prop),
    Real.map_volume_mul_left (by norm_num : (2 : ℝ) ≠ 0), Measure.map_smul,
    (measurePreserving_add_right (volume : Measure ℝ) (-3*h/4)).map_eq]
  norm_num

private theorem half_overlap {h : ℝ} (hh : 0 < h) :
    volume (cell (sites h) (mid h) ∩ cell (sites h) (apex h)) =
      ENNReal.ofReal (1/2) * volume (cell (sites h) (mid h)) := by
  have hmeas : Measurable (expandVertical h) := by unfold expandVertical; fun_prop
  have hm : Measure.map (Prod.map (expandVertical h) id) (volume : Measure Plane) =
      ENNReal.ofReal (1/2) • (volume : Measure Plane) := by
    change Measure.map (Prod.map (expandVertical h) id)
      ((volume : Measure ℝ).prod volume) = ENNReal.ofReal (1/2) • ((volume : Measure ℝ).prod volume)
    rw [← Measure.map_prod_map _ _ hmeas measurable_id, expand_map, Measure.map_id,
      Measure.prod_smul_left]
  rw [← overlap_preimage hh, ← Measure.map_apply (hmeas.prodMap measurable_id) (mid_measurable hh),
    hm, Measure.smul_apply, smul_eq_mul]

private theorem mid_area {h : ℝ} (hh : 0 < h) (hh₁ : h ≤ 1) :
    0 < volume (cell (sites h) (mid h)) ∧ volume (cell (sites h) (mid h)) < ⊤ := by
  have hsq : h^2 ≤ 1 := by nlinarith [mul_nonneg hh.le (sub_nonneg.mpr hh₁)]
  constructor
  · have hrect : Icc (0 : ℝ) (h/2) ×ˢ Icc (-1/4 : ℝ) (1/4) ⊆ cell (sites h) (mid h) := by
      rintro p ⟨⟨hv₀, hv₁⟩, hu₀, hu₁⟩
      apply (mid_cell hh p).2
      have hw : 1/4 ≤ width h p.1 := by
        unfold width
        nlinarith only [hsq, mul_nonneg hh.le hv₀]
      exact ⟨by linarith, by linarith, hu₁.trans hw⟩
    apply lt_of_lt_of_le _ (measure_mono hrect)
    change 0 < ((volume : Measure ℝ).prod volume)
      (Icc (0 : ℝ) (h/2) ×ˢ Icc (-1/4 : ℝ) (1/4))
    rw [Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
    have h₁ : 0 < ENNReal.ofReal (h/2-0) := ENNReal.ofReal_pos.mpr (by linarith)
    have h₂ : 0 < ENNReal.ofReal ((1/4 : ℝ)-(-1/4)) := ENNReal.ofReal_pos.mpr (by norm_num)
    exact pos_iff_ne_zero.mpr (mul_ne_zero h₁.ne' h₂.ne')
  · have hrect : cell (sites h) (mid h) ⊆ Icc (-(1/h) : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := by
      intro p hp
      rcases (mid_cell hh p).1 hp with ⟨hv, hl, hr⟩
      have hw₀ : 0 ≤ width h p.1 := by linarith only [hl, hr]
      have hw₁ : width h p.1 ≤ 1 := by
        unfold width
        nlinarith only [hsq, mul_le_mul_of_nonneg_left hv hh.le]
      have hv₀ : -(1/h) ≤ p.1 := by
        rw [← neg_div]
        apply (div_le_iff₀ hh).2
        unfold width at hw₀
        nlinarith only [hw₀, sq_nonneg h]
      exact ⟨⟨hv₀, by linarith⟩, ⟨by linarith, hr.trans hw₁⟩⟩
    apply lt_of_le_of_lt (measure_mono hrect)
    change ((volume : Measure ℝ).prod volume) (Icc (-(1/h)) 1 ×ˢ Icc (-1 : ℝ) 1) < ⊤
    rw [Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
    finiteness

private theorem mid_value {h : ℝ} (hh : 0 < h) (hh₁ : h ≤ 1) :
    interpolant (sites h) (value h) (mid h) = 1/2 := by
  classical
  unfold interpolant
  rw [if_neg (mid_not_mem hh), Finset.sum_eq_single (apex h)]
  · have harea := mid_area hh hh₁
    rw [half_overlap hh, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)]
    simp only [value, if_true, mul_one]
    have hn : (volume (cell (sites h) (mid h))).toReal ≠ 0 := by
      exact (ENNReal.toReal_pos harea.1.ne' harea.2.ne).ne'
    field_simp
  · intro b _ hne
    simp [value, hne]
  · intro hn
    exact False.elim (hn ((mem_sites h _).2 (Or.inr (Or.inr rfl))))

private theorem data_bound (h : ℝ) : 0 ≤ dataLip (sites h) (value h) ∧
    dataLip (sites h) (value h) ≤ 1 := by
  have one_div_le (a b : Plane) (hd : 1 ≤ euclidDist a b) :
      1 / euclidDist a b ≤ 1 := by
    exact (div_le_iff₀ (zero_lt_one.trans_le hd)).2 (by simpa using hd)
  have hval : ∀ a ∈ sites h, ∀ b ∈ sites h,
      |value h a - value h b| / euclidDist a b ≤ 1 := by
    intro a ha b hb
    rcases (mem_sites h a).1 ha with rfl | rfl | rfl <;>
      rcases (mem_sites h b).1 hb with rfl | rfl | rfl <;>
      simp only [value, if_neg (left_ne_apex h), if_neg (right_ne_apex h), if_true,
        sub_self, abs_zero, zero_div, zero_le_one]
    all_goals
      norm_num only [zero_sub, sub_zero, abs_neg, abs_one]
      apply one_div_le
      simp only [euclidDist, sqDist, leftSite, rightSite, apex]
      apply (Real.le_sqrt (by norm_num) (by positivity)).2
      nlinarith [sq_nonneg h]
  have hz : (0 : ℝ) ∈ {r : ℝ | ∃ a ∈ sites h, ∃ b ∈ sites h,
      r = |value h a - value h b| / euclidDist a b} := by
    have ha := (mem_sites h (apex h)).2 (Or.inr (Or.inr rfl))
    exact ⟨apex h, ha, apex h, ha, by simp⟩
  unfold dataLip
  exact ⟨le_csSup ⟨1, fun _ ⟨a, ha, b, hb, hr⟩ => hr ▸ hval a ha b hb⟩ hz,
    csSup_le ⟨0,hz⟩ (fun _ ⟨a, ha, b, hb, hr⟩ => hr ▸ hval a ha b hb)⟩

theorem OMA.solution : type_of% @OMA.S_mo_221599.main := by
  classical
  rintro ⟨C,hC⟩
  let h := 1/(|C|+1)
  have hh : 0 < h := by dsimp [h]; positivity
  have hh₁ : h ≤ 1 := by
    dsimp [h]
    exact (div_le_iff₀ (by positivity)).2 (by linarith [abs_nonneg C])
  have ha := (mem_sites h (apex h)).2 (Or.inr (Or.inr rfl))
  have hbound := hC (sites h) ⟨apex h, ha⟩ (value h) (mid h) (apex h)
    (Or.inr (mid_area hh hh₁)) (Or.inl ha) (mid_ne_apex hh)
  have hapex : interpolant (sites h) (value h) (apex h) = 1 := by
    simp [interpolant, ha, value]
  have hd : euclidDist (mid h) (apex h) = h/2 := by
    unfold euclidDist sqDist mid apex
    change Real.sqrt ((h/2-h)^2+(0-0)^2) = h/2
    rw [show (h/2-h)^2+(0-0)^2 = (h/2)^2 by ring, Real.sqrt_sq (by positivity)]
  rw [mid_value hh hh₁, hapex, hd, show |(1:ℝ)/2-1| = 1/2 by norm_num] at hbound
  have hdiv : (1:ℝ)/2/(h/2) = |C|+1 := by
    dsimp [h]
    field_simp
  rw [hdiv] at hbound
  have hb := data_bound h
  have hmax := mul_le_mul (le_abs_self C) hb.2 hb.1 (abs_nonneg C)
  linarith
