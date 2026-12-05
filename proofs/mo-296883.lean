import OMAStatements.S_mo_296883

namespace OMA.P_mo_296883

open scoped ContDiff Pointwise

private noncomputable def phi (y : ℝ) : ℝ :=
  Real.exp 4 * expNegInvGlue ((y / 2) ^ 2)

private lemma phi_nonneg (y : ℝ) : 0 ≤ phi y :=
  mul_nonneg (Real.exp_pos 4).le (expNegInvGlue.nonneg _)

private lemma phi_zero : phi 0 = 0 := by
  simp [phi, expNegInvGlue.zero_of_nonpos]

private lemma phi_neg (y : ℝ) : phi (-y) = phi y := by
  have h : (-y / 2) ^ 2 = (y / 2) ^ 2 := by ring
  simp [phi, h]

private lemma phi_abs (y : ℝ) : phi |y| = phi y := by
  have h : (|y| / 2) ^ 2 = (y / 2) ^ 2 := by
    rw [div_pow, sq_abs, ← div_pow]
  simp [phi, h]

private lemma phi_eq_pos {y : ℝ} (hy : y ≠ 0) :
    phi y = Real.exp 4 * Real.exp (-4 / y ^ 2) := by
  have hy2 : 0 < (y / 2) ^ 2 := sq_pos_of_ne_zero (div_ne_zero hy two_ne_zero)
  simp only [phi, expNegInvGlue, if_neg (not_le_of_gt hy2)]
  congr 2
  field_simp
  ring

private lemma phi_one : phi 1 = 1 := by
  rw [phi_eq_pos one_ne_zero, ← Real.exp_add]
  norm_num

private lemma phi_contDiff : ContDiff ℝ ∞ phi :=
  contDiff_const.mul (expNegInvGlue.contDiff.comp ((contDiff_id.div_const 2).pow 2))

private lemma phi_continuous : Continuous phi :=
  phi_contDiff.continuous

private lemma phi_differentiable : Differentiable ℝ phi :=
  phi_contDiff.differentiable (by simp)

private lemma phi_pos_of_ne {y : ℝ} (hy : y ≠ 0) : 0 < phi y := by
  rw [phi_eq_pos hy]
  positivity

private lemma phi_strictMonoOn : StrictMonoOn phi (Set.Ici 0) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le (Set.mem_Ici.mp hx) with rfl | hx_pos
  · rw [phi_zero]
    exact phi_pos_of_ne hxy.ne'
  · have hy_pos : 0 < y := hx_pos.trans hxy
    rw [phi_eq_pos hx_pos.ne', phi_eq_pos hy_pos.ne']
    apply mul_lt_mul_of_pos_left _ (Real.exp_pos 4)
    rw [Real.exp_lt_exp]
    have hx2 : 0 < x ^ 2 := sq_pos_of_pos hx_pos
    have hxy2 : x ^ 2 < y ^ 2 := by nlinarith
    have hdiv : 4 / y ^ 2 < 4 / x ^ 2 :=
      div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 4) hx2 hxy2
    rw [neg_div, neg_div]
    linarith

private lemma phi_mono_abs {a b : ℝ} (h : |a| ≤ |b|) : phi a ≤ phi b := by
  rw [← phi_abs a, ← phi_abs b]
  exact phi_strictMonoOn.monotoneOn (abs_nonneg a) (abs_nonneg b) h

private lemma phi_strictMono_abs {a b : ℝ} (h : |a| < |b|) : phi a < phi b := by
  rw [← phi_abs a, ← phi_abs b]
  exact phi_strictMonoOn (abs_nonneg a) (abs_nonneg b) h

private lemma phi_lt_one_iff {y : ℝ} : phi y < 1 ↔ |y| < 1 := by
  rw [← phi_abs y]
  constructor
  · intro h
    by_contra hle
    push Not at hle
    have h1 : phi 1 ≤ phi |y| :=
      phi_strictMonoOn.monotoneOn (Set.mem_Ici.mpr zero_le_one) (Set.mem_Ici.mpr (abs_nonneg y)) hle
    rw [phi_one] at h1
    linarith
  · intro h
    have h1 := phi_strictMonoOn (Set.mem_Ici.mpr (abs_nonneg y)) (Set.mem_Ici.mpr zero_le_one) h
    rwa [phi_one] at h1

private lemma phi_le_one_iff {y : ℝ} : phi y ≤ 1 ↔ |y| ≤ 1 := by
  rw [← phi_abs y]
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    have h1 : phi 1 < phi |y| :=
      phi_strictMonoOn (Set.mem_Ici.mpr zero_le_one) (Set.mem_Ici.mpr (abs_nonneg y)) hlt
    rw [phi_one] at h1
    linarith
  · intro h
    have h1 :=
      phi_strictMonoOn.monotoneOn (Set.mem_Ici.mpr (abs_nonneg y)) (Set.mem_Ici.mpr zero_le_one) h
    rwa [phi_one] at h1

private lemma deriv_phi_pos {y : ℝ} (hy : 0 < y) :
    deriv phi y = 8 / y ^ 3 * phi y := by
  have hy0 : y ≠ 0 := hy.ne'
  have hf : HasDerivAt (fun z => Real.exp 4 * Real.exp (-4 / z ^ 2))
      (8 / y ^ 3 * (Real.exp 4 * Real.exp (-4 / y ^ 2))) y := by
    have h1 : HasDerivAt (fun z : ℝ => -4 / z ^ 2) (8 / y ^ 3) y := by
      have hp : HasDerivAt (fun z : ℝ => z ^ 2) (2 * y) y := by
        simpa using (hasDerivAt_pow 2 y)
      have hd := (hasDerivAt_const y (-4 : ℝ)).div hp (pow_ne_zero 2 hy0)
      have heq : (0 * y ^ 2 - -4 * (2 * y)) / (y ^ 2) ^ 2 = 8 / y ^ 3 := by
        rw [div_eq_div_iff (pow_ne_zero 2 (pow_ne_zero 2 hy0)) (pow_ne_zero 3 hy0)]
        ring
      rwa [heq] at hd
    have h2 := ((Real.hasDerivAt_exp (-4 / y ^ 2)).comp y h1).const_mul (Real.exp 4)
    have heq2 : Real.exp 4 * (Real.exp (-4 / y ^ 2) * (8 / y ^ 3)) =
        8 / y ^ 3 * (Real.exp 4 * Real.exp (-4 / y ^ 2)) := by ring
    rwa [heq2] at h2
  have hev : (fun z => Real.exp 4 * Real.exp (-4 / z ^ 2)) =ᶠ[nhds y] phi := by
    filter_upwards [lt_mem_nhds hy] with z hz
    exact (phi_eq_pos hz.ne').symm
  have hd : HasDerivAt phi (8 / y ^ 3 * phi y) y := by
    rw [phi_eq_pos hy0]
    exact hf.congr_of_eventuallyEq hev.symm
  exact hd.deriv

private lemma deriv_phi_zero : deriv phi 0 = 0 := by
  have h0 : HasDerivAt phi (deriv phi 0) (-0) := by
    rw [neg_zero]
    exact (phi_differentiable 0).hasDerivAt
  have hneg : HasDerivAt (fun z => phi (-z)) (deriv phi 0 * (-1)) 0 :=
    (h0.comp 0 (hasDerivAt_neg 0) : HasDerivAt (fun z => phi (-z)) (deriv phi 0 * (-1)) 0)
  have heq : (fun z => phi (-z)) = phi := funext phi_neg
  rw [heq] at hneg
  have h0' : HasDerivAt phi (deriv phi 0) 0 := (phi_differentiable 0).hasDerivAt
  have := h0'.unique hneg
  linarith

private lemma deriv_phi_neg (y : ℝ) : deriv phi (-y) = -deriv phi y := by
  have h0 : HasDerivAt phi (deriv phi (-y)) (-y) := (phi_differentiable (-y)).hasDerivAt
  have hneg : HasDerivAt (fun z => phi (-z)) (deriv phi (-y) * (-1)) y :=
    (h0.comp y (hasDerivAt_neg y) : HasDerivAt (fun z => phi (-z)) (deriv phi (-y) * (-1)) y)
  have heq : (fun z => phi (-z)) = phi := funext phi_neg
  rw [heq] at hneg
  have := hneg.unique (phi_differentiable y).hasDerivAt
  linarith

private lemma deriv_phi_pos_val {y : ℝ} (hy : 0 < y) : 0 < deriv phi y := by
  rw [deriv_phi_pos hy]
  exact mul_pos (div_pos (by norm_num) (pow_pos hy 3)) (phi_pos_of_ne hy.ne')

private lemma deriv2_phi_pos {y : ℝ} (hy : 0 < y) (hy1 : y ≤ 1) :
    0 < deriv (deriv phi) y := by
  have hy0 : y ≠ 0 := hy.ne'
  have hf : HasDerivAt (fun z => 8 / z ^ 3 * phi z)
      ((-24 / y ^ 4) * phi y + (8 / y ^ 3) * (8 / y ^ 3 * phi y)) y := by
    have h1 : HasDerivAt (fun z : ℝ => 8 / z ^ 3) (-24 / y ^ 4) y := by
      have hp : HasDerivAt (fun z : ℝ => z ^ 3) (3 * y ^ 2) y := by
        simpa using (hasDerivAt_pow 3 y)
      have hd := (hasDerivAt_const y (8 : ℝ)).div hp (pow_ne_zero 3 hy0)
      have heq : (0 * y ^ 3 - 8 * (3 * y ^ 2)) / (y ^ 3) ^ 2 = -24 / y ^ 4 := by
        rw [div_eq_div_iff (pow_ne_zero 2 (pow_ne_zero 3 hy0)) (pow_ne_zero 4 hy0)]
        ring
      rwa [heq] at hd
    have h2 : HasDerivAt phi (8 / y ^ 3 * phi y) y := by
      rw [← deriv_phi_pos hy]
      exact (phi_differentiable y).hasDerivAt
    exact h1.mul h2
  have hev : (fun z => 8 / z ^ 3 * phi z) =ᶠ[nhds y] deriv phi := by
    filter_upwards [lt_mem_nhds hy] with z hz
    exact (deriv_phi_pos hz).symm
  have hd := hf.congr_of_eventuallyEq hev.symm
  rw [hd.deriv]
  have hval : (-24 / y ^ 4) * phi y + (8 / y ^ 3) * (8 / y ^ 3 * phi y) =
      8 * (8 - 3 * y ^ 2) / y ^ 6 * phi y := by
    field_simp
    ring
  rw [hval]
  have hy2 : 3 * y ^ 2 < 8 := by nlinarith
  exact mul_pos (div_pos (by linarith) (pow_pos hy 6)) (phi_pos_of_ne hy0)

private lemma strictConvexOn_phi : StrictConvexOn ℝ (Set.Icc (-1 : ℝ) 1) phi := by
  apply StrictMonoOn.strictConvexOn_of_deriv (convex_Icc (-1) 1) phi_continuous.continuousOn
  rw [interior_Icc]
  have hderiv_diff : Differentiable ℝ (deriv phi) :=
    ((contDiff_infty_iff_deriv.mp phi_contDiff).2.differentiable (by simp))
  have hmono_pos : StrictMonoOn (deriv phi) (Set.Ioo 0 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo 0 1) hderiv_diff.continuous.continuousOn
    intro x hx
    rw [interior_Ioo] at hx
    exact deriv2_phi_pos hx.1 hx.2.le
  have hmono_neg : StrictMonoOn (deriv phi) (Set.Ioo (-1) 0) := by
    intro a ha b hb hab
    have hba := hmono_pos ⟨neg_pos.mpr hb.2, neg_lt.mp hb.1⟩ ⟨neg_pos.mpr ha.2, neg_lt.mp ha.1⟩
      (neg_lt_neg hab)
    have ha' := deriv_phi_neg a
    have hb' := deriv_phi_neg b
    linarith
  intro a ha b hb hab
  rcases lt_trichotomy a 0 with ha_neg | rfl | ha_pos
  · rcases lt_trichotomy b 0 with hb_neg | rfl | hb_pos
    · exact hmono_neg ⟨ha.1, ha_neg⟩ ⟨hb.1, hb_neg⟩ hab
    · have ha' := deriv_phi_neg a
      have hp := deriv_phi_pos_val (neg_pos.mpr ha_neg)
      rw [deriv_phi_zero]
      linarith
    · have h1 := deriv_phi_pos_val (neg_pos.mpr ha_neg)
      have h2 := deriv_phi_pos_val hb_pos
      have ha' := deriv_phi_neg a
      linarith
  · rw [deriv_phi_zero]
    exact deriv_phi_pos_val hab
  · exact hmono_pos ⟨ha_pos, ha.2⟩ ⟨ha_pos.trans hab, hb.2⟩ hab

private lemma phi_taylor_bound :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y k : ℝ, |y| ≤ 1 → |k| ≤ 1 →
      phi (y + k) ≤ phi y + deriv phi y * k + M * k ^ 2 := by
  have hcd1 : ContDiff ℝ ∞ (deriv phi) := (contDiff_infty_iff_deriv.mp phi_contDiff).2
  have hcont2 : Continuous (deriv (deriv phi)) := hcd1.continuous_deriv (by simp)
  have hdiff1 : Differentiable ℝ (deriv phi) := hcd1.differentiable (by simp)
  obtain ⟨M0, hM0⟩ := (isCompact_Icc (a := (-2 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    hcont2.continuousOn
  have h_lip : ∀ a b : ℝ, a ∈ Set.Icc (-2 : ℝ) 2 → b ∈ Set.Icc (-2 : ℝ) 2 → a ≤ b →
      |deriv phi b - deriv phi a| ≤ M0 * (b - a) := by
    intro a b ha hb hab
    have hsub := norm_image_sub_le_of_norm_deriv_le_segment' (a := a) (b := b)
      (f := deriv phi) (f' := deriv (deriv phi)) (C := M0)
      (fun z _ => (hdiff1 z).hasDerivAt.hasDerivWithinAt)
      (fun z hz => hM0 z ⟨ha.1.trans hz.1, hz.2.le.trans hb.2⟩)
      b ⟨hab, le_rfl⟩
    simpa [Real.norm_eq_abs] using hsub
  refine ⟨max M0 0, le_max_right _ _, fun y k hy hk => ?_⟩
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · have h_mvt : ∃ ξ ∈ Set.Ioo (min y (y + k)) (max y (y + k)),
        deriv phi ξ = (phi (y + k) - phi y) / ((y + k) - y) := by
      rcases lt_or_gt_of_ne hk0 with hk_neg | hk_pos
      · have hlt : y + k < y := by linarith
        obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope phi (deriv phi) hlt
          phi_continuous.continuousOn (fun z _ => (phi_differentiable z).hasDerivAt)
        refine ⟨ξ, ?_, ?_⟩
        · simpa [min_eq_right hlt.le, max_eq_left hlt.le] using hξ
        · rw [hslope]
          have h1 : phi y - phi (y + k) = -(phi (y + k) - phi y) := by ring
          have h2 : y - (y + k) = -((y + k) - y) := by ring
          rw [h1, h2, neg_div_neg_eq]
      · have hlt : y < y + k := by linarith
        obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope phi (deriv phi) hlt
          phi_continuous.continuousOn (fun z _ => (phi_differentiable z).hasDerivAt)
        refine ⟨ξ, ?_, hslope⟩
        simpa [min_eq_left hlt.le, max_eq_right hlt.le] using hξ
    obtain ⟨ξ, hξ, hslope⟩ := h_mvt
    have hdiff_phi : phi (y + k) - phi y = deriv phi ξ * k := by
      have hk' : (y + k) - y = k := by ring
      rw [hk'] at hslope
      rw [hslope, div_mul_cancel₀ _ hk0]
    have hy_abs : -1 ≤ y ∧ y ≤ 1 := abs_le.mp hy
    have hk_abs : -1 ≤ k ∧ k ≤ 1 := abs_le.mp hk
    have hξ_mem : ξ ∈ Set.Icc (-2 : ℝ) 2 := by
      have hmin : (-2 : ℝ) ≤ min y (y + k) := le_min (by linarith) (by linarith)
      have hmax : max y (y + k) ≤ 2 := max_le (by linarith) (by linarith)
      exact ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
    have hy_mem : y ∈ Set.Icc (-2 : ℝ) 2 := ⟨by linarith, by linarith⟩
    have hderiv_diff : |deriv phi ξ - deriv phi y| ≤ M0 * |ξ - y| := by
      rcases le_total y ξ with hyξ | hξy
      · rw [abs_of_nonneg (sub_nonneg.2 hyξ)]
        exact h_lip y ξ hy_mem hξ_mem hyξ
      · rw [← neg_sub y ξ, abs_neg, abs_of_nonneg (sub_nonneg.2 hξy), abs_sub_comm]
        exact h_lip ξ y hξ_mem hy_mem hξy
    have hξy : |ξ - y| ≤ |k| := by
      have h1 : min y (y + k) ≤ ξ := hξ.1.le
      have h2 : ξ ≤ max y (y + k) := hξ.2.le
      rw [abs_le]
      rcases le_total 0 k with hk_pos | hk_neg
      · rw [abs_of_nonneg hk_pos]
        rw [min_eq_left (by linarith)] at h1
        rw [max_eq_right (by linarith)] at h2
        constructor <;> linarith
      · rw [abs_of_nonpos hk_neg]
        rw [min_eq_right (by linarith)] at h1
        rw [max_eq_left (by linarith)] at h2
        constructor <;> linarith
    have hM0_nn : 0 ≤ M0 := by
      have := norm_nonneg (deriv (deriv phi) y)
      exact this.trans (hM0 y hy_mem)
    have hbound1 : (deriv phi ξ - deriv phi y) * k ≤ M0 * k ^ 2 := by
      calc (deriv phi ξ - deriv phi y) * k
          ≤ |(deriv phi ξ - deriv phi y) * k| := le_abs_self _
        _ = |deriv phi ξ - deriv phi y| * |k| := abs_mul _ _
        _ ≤ (M0 * |ξ - y|) * |k| := mul_le_mul_of_nonneg_right hderiv_diff (abs_nonneg k)
        _ ≤ (M0 * |k|) * |k| := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hξy hM0_nn) (abs_nonneg k)
        _ = M0 * k ^ 2 := by rw [mul_assoc, ← sq, sq_abs]
    have hM_le : M0 * k ^ 2 ≤ max M0 0 * k ^ 2 :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg k)
    linarith

private structure MyVec where
  x : ℝ
  y : ℝ

private lemma myvec_ext {u v : MyVec} (hx : u.x = v.x) (hy : u.y = v.y) : u = v := by
  cases u
  cases v
  congr

private noncomputable def F (v : MyVec) : ℝ :=
  v.x ^ 2 + phi v.y

private lemma F_nonneg (v : MyVec) : 0 ≤ F v :=
  add_nonneg (sq_nonneg _) (phi_nonneg _)

private lemma phi_half_lt : phi (1 / 2) < 1 / 2 := by
  rw [phi_eq_pos (by norm_num), ← Real.exp_add]
  have h4 : (4 : ℝ) + -4 / (1 / 2) ^ 2 = -12 := by norm_num
  rw [h4, Real.exp_neg]
  have hexp : (13 : ℝ) ≤ Real.exp 12 := by
    have := Real.add_one_le_exp (12 : ℝ)
    linarith
  exact inv_lt_of_inv_lt₀ (by norm_num) (by linarith)

section NormSetup

local instance : Zero MyVec := ⟨⟨0, 0⟩⟩
local instance : Add MyVec := ⟨fun u v => ⟨u.x + v.x, u.y + v.y⟩⟩
local instance : Neg MyVec := ⟨fun u => ⟨-u.x, -u.y⟩⟩
local instance : Sub MyVec := ⟨fun u v => ⟨u.x - v.x, u.y - v.y⟩⟩
local instance : SMul ℝ MyVec := ⟨fun c u => ⟨c * u.x, c * u.y⟩⟩

local instance : AddCommGroup MyVec where
  add_assoc _ _ _ := myvec_ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := myvec_ext (zero_add _) (zero_add _)
  add_zero _ := myvec_ext (add_zero _) (add_zero _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := myvec_ext (neg_add_cancel _) (neg_add_cancel _)
  add_comm _ _ := myvec_ext (add_comm _ _) (add_comm _ _)
  sub_eq_add_neg _ _ := myvec_ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)

local instance : Module ℝ MyVec where
  one_smul _ := myvec_ext (one_mul _) (one_mul _)
  mul_smul _ _ _ := myvec_ext (mul_assoc _ _ _) (mul_assoc _ _ _)
  smul_zero _ := myvec_ext (mul_zero _) (mul_zero _)
  smul_add _ _ _ := myvec_ext (mul_add _ _ _) (mul_add _ _ _)
  add_smul _ _ _ := myvec_ext (add_mul _ _ _) (add_mul _ _ _)
  zero_smul _ := myvec_ext (zero_mul _) (zero_mul _)

private def ballS : Set MyVec := {v | F v < 1}

private lemma ballS_zero : (0 : MyVec) ∈ ballS := by
  change F 0 < 1
  change (0 : ℝ) ^ 2 + phi 0 < 1
  simp [phi_zero]

private lemma F_smul_le {c : ℝ} {v : MyVec} (hc : |c| ≤ 1) : F (c • v) ≤ F v := by
  have hc2 : c ^ 2 ≤ 1 := by
    have := abs_le.mp hc
    nlinarith
  have h1 : (c * v.x) ^ 2 ≤ v.x ^ 2 := by
    rw [mul_pow]
    nlinarith [sq_nonneg v.x]
  have h2 : phi (c * v.y) ≤ phi v.y := by
    apply phi_mono_abs
    rw [abs_mul]
    nlinarith [abs_nonneg v.y]
  change (c * v.x) ^ 2 + phi (c * v.y) ≤ v.x ^ 2 + phi v.y
  linarith

private lemma ballS_balanced : Balanced ℝ ballS := by
  intro c hc
  rw [Set.smul_set_subset_iff]
  intro v hv
  rw [Real.norm_eq_abs] at hc
  change F (c • v) < 1
  exact (F_smul_le hc).trans_lt hv

private lemma ballS_convex : Convex ℝ ballS := by
  intro v hv w hw a b ha hb hab
  have hvy_abs : |v.y| < 1 := phi_lt_one_iff.mp (lt_of_le_of_lt (le_add_of_nonneg_left (sq_nonneg v.x)) hv)
  have hwy_abs : |w.y| < 1 := phi_lt_one_iff.mp (lt_of_le_of_lt (le_add_of_nonneg_left (sq_nonneg w.x)) hw)
  have hvy : v.y ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp hvy_abs.le
  have hwy : w.y ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp hwy_abs.le
  have hx : (a * v.x + b * w.x) ^ 2 ≤ a * v.x ^ 2 + b * w.x ^ 2 := by
    have hdiff : a * v.x ^ 2 + b * w.x ^ 2 - (a * v.x + b * w.x) ^ 2 =
        a * b * (v.x - w.x) ^ 2 := by
      calc a * v.x ^ 2 + b * w.x ^ 2 - (a * v.x + b * w.x) ^ 2
          = (a + b) * (a * v.x ^ 2 + b * w.x ^ 2) - (a * v.x + b * w.x) ^ 2 := by rw [hab, one_mul]
        _ = a * b * (v.x - w.x) ^ 2 := by ring
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (v.x - w.x))]
  have hy := strictConvexOn_phi.convexOn.2 hvy hwy ha hb hab
  change F (a • v + b • w) < 1
  change F v < 1 at hv
  change F w < 1 at hw
  simp only [smul_eq_mul] at hy
  have hFx : F (a • v + b • w) = (a * v.x + b * w.x) ^ 2 + phi (a * v.y + b * w.y) := rfl
  have hFv : F v = v.x ^ 2 + phi v.y := rfl
  have hFw : F w = w.x ^ 2 + phi w.y := rfl
  have hlt : a * F v + b * F w < 1 := by
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1
      linarith
    · have h1 : a * F v < a * 1 := mul_lt_mul_of_pos_left hv ha_pos
      have h2 : b * F w ≤ b * 1 := mul_le_mul_of_nonneg_left hw.le hb
      linarith
  have h_sum_lt : a * (v.x ^ 2 + phi v.y) + b * (w.x ^ 2 + phi w.y) < 1 := by
    rw [← hFv, ← hFw]
    exact hlt
  have h_eq_sum : a * v.x ^ 2 + b * w.x ^ 2 + (a * phi v.y + b * phi w.y) =
      a * (v.x ^ 2 + phi v.y) + b * (w.x ^ 2 + phi w.y) := by ring
  have h_res : (a * v.x + b * w.x) ^ 2 + phi (a * v.y + b * w.y) < 1 := by
    linarith only [hx, hy, h_sum_lt, h_eq_sum]
  rw [← hFx] at h_res
  exact h_res

private lemma ballS_absorbent : Absorbent ℝ ballS := by
  intro v
  refine Absorbs.of_norm ⟨2 * max |v.x| |v.y| + 2, fun a ha => ?_⟩
  rw [Real.norm_eq_abs] at ha
  have ha_pos : 0 < |a| := by
    have : (0 : ℝ) ≤ max |v.x| |v.y| := le_max_of_le_left (abs_nonneg _)
    linarith
  have ha_ne : a ≠ 0 := abs_pos.mp ha_pos
  refine Set.singleton_subset_iff.mpr ⟨a⁻¹ • v, ?_, smul_inv_smul₀ ha_ne _⟩
  change F (a⁻¹ • v) < 1
  have hax : |a⁻¹ * v.x| ≤ 1 / 2 := by
    rw [abs_mul, abs_inv, inv_mul_le_iff₀ ha_pos]
    have := le_max_left |v.x| |v.y|
    linarith
  have hay : |a⁻¹ * v.y| ≤ 1 / 2 := by
    rw [abs_mul, abs_inv, inv_mul_le_iff₀ ha_pos]
    have := le_max_right |v.x| |v.y|
    linarith
  have hfx : (a⁻¹ * v.x) ^ 2 ≤ 1 / 4 := by
    have := abs_le.mp hax
    nlinarith
  have hfy : phi (a⁻¹ * v.y) ≤ phi (1 / 2) := by
    apply phi_mono_abs
    rwa [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  change (a⁻¹ * v.x) ^ 2 + phi (a⁻¹ * v.y) < 1
  linarith [phi_half_lt]

private noncomputable def gSemi : Seminorm ℝ MyVec :=
  gaugeSeminorm ballS_balanced ballS_convex ballS_absorbent

private lemma gSemi_eq_zero {v : MyVec} (hv : gSemi v = 0) : v = 0 := by
  by_contra hv0
  have hxy : v.x ≠ 0 ∨ v.y ≠ 0 := by
    by_contra h
    push Not at h
    exact hv0 (myvec_ext h.1 h.2)
  have hnot : ∃ t : ℝ, 0 < t ∧ (t • v) ∉ ballS := by
    rcases hxy with hx | hy
    · refine ⟨2 / |v.x|, div_pos two_pos (abs_pos.mpr hx), ?_⟩
      change ¬ F ((2 / |v.x|) • v) < 1
      have hsq : ((2 / |v.x|) * v.x) ^ 2 = 4 := by
        rw [mul_pow, div_pow, sq_abs]
        field_simp [hx]
        norm_num
      change ¬ (((2 / |v.x|) * v.x) ^ 2 + phi ((2 / |v.x|) * v.y) < 1)
      linarith [phi_nonneg ((2 / |v.x|) * v.y), hsq]
    · refine ⟨2 / |v.y|, div_pos two_pos (abs_pos.mpr hy), ?_⟩
      change ¬ F ((2 / |v.y|) • v) < 1
      have habs : |(2 / |v.y|) * v.y| = 2 := by
        rw [abs_mul, abs_of_pos (div_pos two_pos (abs_pos.mpr hy)),
          div_mul_cancel₀ _ (abs_ne_zero.mpr hy)]
      have hle : (1 : ℝ) ≤ phi ((2 / |v.y|) * v.y) := by
        rw [← phi_one]
        apply phi_mono_abs
        rw [habs, abs_one]
        norm_num
      change ¬ (((2 / |v.y|) * v.x) ^ 2 + phi ((2 / |v.y|) * v.y) < 1)
      linarith [sq_nonneg ((2 / |v.y|) * v.x), hle]
  obtain ⟨t, ht, hmem⟩ := hnot
  have h1 : 1 ≤ gauge ballS (t • v) :=
    one_le_gauge_of_notMem (ballS_convex.starConvex ballS_zero) (ballS_absorbent.absorbs) hmem
  have h2 : gauge ballS (t • v) = t * gSemi v := by
    change gSemi (t • v) = t * gSemi v
    rw [map_smul_eq_mul, Real.norm_of_nonneg ht.le]
  rw [h2, hv, mul_zero] at h1
  linarith

private lemma gSemi_lt_one_iff {v : MyVec} : gSemi v < 1 ↔ F v < 1 := by
  constructor
  · intro h
    exact setOfPred_gauge_lt_one_subset_self ballS_convex ballS_zero ballS_absorbent h
  · intro hv
    have hcont : ContinuousAt (fun t : ℝ => F (t⁻¹ • v)) 1 := by
      have h1 : ContinuousAt (fun t : ℝ => (t⁻¹ * v.x) ^ 2) 1 :=
        ((continuousAt_inv₀ one_ne_zero).mul continuousAt_const).pow 2
      have h2 : ContinuousAt (fun t : ℝ => phi (t⁻¹ * v.y)) 1 :=
        (phi_continuous.continuousAt).comp ((continuousAt_inv₀ one_ne_zero).mul continuousAt_const)
      exact h1.add h2
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont (1 - F v) (by linarith)
    set t : ℝ := max (1 / 2) (1 - δ / 2)
    have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have ht1 : t < 1 := max_lt (by norm_num) (by linarith)
    have hdist : dist t 1 < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht1)]
      have : 1 - δ / 2 ≤ t := le_max_right _ _
      linarith
    have hlt := hball hdist
    rw [Real.dist_eq, abs_lt] at hlt
    have ht_mem : t⁻¹ • v ∈ ballS := by
      change F (t⁻¹ • v) < 1
      have : F ((1 : ℝ)⁻¹ • v) = F v := by
        change ((1 : ℝ)⁻¹ * v.x) ^ 2 + phi ((1 : ℝ)⁻¹ * v.y) = v.x ^ 2 + phi v.y
        simp
      linarith [hlt.2]
    have hle : gSemi v ≤ t := by
      change gauge ballS v ≤ t
      exact gauge_le_of_mem ht0.le ⟨t⁻¹ • v, ht_mem, smul_inv_smul₀ ht0.ne' _⟩
    exact hle.trans_lt ht1

private lemma gSemi_le_one_iff {v : MyVec} : gSemi v ≤ 1 ↔ F v ≤ 1 := by
  constructor
  · intro hv
    by_contra hlt
    push Not at hlt
    have hcont : ContinuousAt (fun t : ℝ => F (t • v)) 1 := by
      have h1 : ContinuousAt (fun t : ℝ => (t * v.x) ^ 2) 1 :=
        (continuousAt_id.mul continuousAt_const).pow 2
      have h2 : ContinuousAt (fun t : ℝ => phi (t * v.y)) 1 :=
        (phi_continuous.continuousAt).comp (continuousAt_id.mul continuousAt_const)
      exact h1.add h2
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont (F v - 1) (by linarith)
    set t : ℝ := max (1 / 2) (1 - δ / 2)
    have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have ht1 : t < 1 := max_lt (by norm_num) (by linarith)
    have hdist : dist t 1 < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht1)]
      have : 1 - δ / 2 ≤ t := le_max_right _ _
      linarith
    have hlt' := hball hdist
    rw [Real.dist_eq, abs_lt] at hlt'
    have hFt : 1 < F (t • v) := by
      have : F ((1 : ℝ) • v) = F v := by
        change ((1 : ℝ) * v.x) ^ 2 + phi ((1 : ℝ) * v.y) = v.x ^ 2 + phi v.y
        simp
      linarith [hlt'.1]
    have hnot : ¬ (gSemi (t • v) < 1) := by
      rw [gSemi_lt_one_iff]
      linarith
    have hnorm : gSemi (t • v) = t * gSemi v := by
      rw [map_smul_eq_mul, Real.norm_of_nonneg ht0.le]
    nlinarith
  · intro hv
    by_cases hv0 : v = 0
    · subst hv0; simp
    have hv_ne : v.x ≠ 0 ∨ v.y ≠ 0 := by
      by_contra h
      push Not at h
      exact hv0 (myvec_ext h.1 h.2)
    refine le_of_forall_pos_lt_add fun ε hε => ?_
    set r : ℝ := 1 + ε
    have hr1 : 1 < r := by linarith
    have hr_pos : 0 < r := zero_lt_one.trans hr1
    have hr_inv : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr1
    have hFr : F (r⁻¹ • v) < F v := by
      change (r⁻¹ * v.x) ^ 2 + phi (r⁻¹ * v.y) < v.x ^ 2 + phi v.y
      have h1 : (r⁻¹ * v.x) ^ 2 ≤ v.x ^ 2 := by
        rw [mul_pow]
        have : r⁻¹ ^ 2 ≤ 1 := by nlinarith [inv_pos.mpr hr_pos]
        nlinarith [sq_nonneg v.x]
      have h2 : phi (r⁻¹ * v.y) ≤ phi v.y := by
        apply phi_mono_abs
        rw [abs_mul, abs_of_pos (inv_pos.mpr hr_pos)]
        nlinarith [abs_nonneg v.y]
      rcases hv_ne with hx | hy
      · have hx2 : 0 < v.x ^ 2 := sq_pos_of_ne_zero hx
        have h1' : (r⁻¹ * v.x) ^ 2 < v.x ^ 2 := by
          rw [mul_pow]
          have : r⁻¹ ^ 2 < 1 := by nlinarith [inv_pos.mpr hr_pos]
          nlinarith
        linarith
      · have h2' : phi (r⁻¹ * v.y) < phi v.y := by
          apply phi_strictMono_abs
          rw [abs_mul, abs_of_pos (inv_pos.mpr hr_pos)]
          exact mul_lt_of_lt_one_left (abs_pos.mpr hy) hr_inv
        linarith
    have hlt_norm : gSemi (r⁻¹ • v) < 1 := gSemi_lt_one_iff.mpr (hFr.trans_le hv)
    rw [map_smul_eq_mul, Real.norm_of_nonneg (inv_pos.mpr hr_pos).le] at hlt_norm
    have := mul_lt_mul_of_pos_left hlt_norm hr_pos
    rw [← mul_assoc, mul_inv_cancel₀ hr_pos.ne', one_mul, mul_one] at this
    linarith

private lemma gSemi_smul_le (c : ℝ) (v : MyVec) :
    gSemi (c • v) ≤ ‖c‖ * gSemi v := by
  rw [map_smul_eq_mul]

private noncomputable abbrev myVecNormedAddCommGroup : NormedAddCommGroup MyVec :=
  letI : Norm MyVec := ⟨fun v => gSemi v⟩
  NormedAddCommGroup.ofCore
    ({ norm_nonneg := fun v => apply_nonneg gSemi v
       norm_smul := fun c v => by
         change gSemi (c • v) = ‖c‖ * gSemi v
         rw [map_smul_eq_mul]
       norm_triangle := fun x y => map_add_le_add gSemi x y
       norm_eq_zero_iff := fun v => ⟨gSemi_eq_zero, fun h => by subst h; exact map_zero gSemi⟩ } :
      NormedSpace.Core ℝ MyVec)

private noncomputable abbrev myVecNormedSpace :
    @NormedSpace ℝ MyVec _ myVecNormedAddCommGroup.toSeminormedAddCommGroup :=
  letI : SeminormedAddCommGroup MyVec := myVecNormedAddCommGroup.toSeminormedAddCommGroup
  { one_smul := fun _ => myvec_ext (one_mul _) (one_mul _)
    mul_smul := fun _ _ _ => myvec_ext (mul_assoc _ _ _) (mul_assoc _ _ _)
    smul_zero := fun _ => myvec_ext (mul_zero _) (mul_zero _)
    smul_add := fun _ _ _ => myvec_ext (mul_add _ _ _) (mul_add _ _ _)
    add_smul := fun _ _ _ => myvec_ext (add_mul _ _ _) (add_mul _ _ _)
    zero_smul := fun _ => myvec_ext (zero_mul _) (zero_mul _)
    norm_smul_le := fun c v => gSemi_smul_le c v }

end NormSetup

private noncomputable instance : NormedAddCommGroup MyVec := myVecNormedAddCommGroup
private noncomputable instance : NormedSpace ℝ MyVec := myVecNormedSpace

private lemma norm_eq_gSemi (v : MyVec) : ‖v‖ = gSemi v := rfl

private lemma norm_lt_one_iff {v : MyVec} : ‖v‖ < 1 ↔ F v < 1 := by
  rw [norm_eq_gSemi]
  exact gSemi_lt_one_iff

private lemma norm_le_one_iff {v : MyVec} : ‖v‖ ≤ 1 ↔ F v ≤ 1 := by
  rw [norm_eq_gSemi]
  exact gSemi_le_one_iff

private lemma norm_eq_one_iff {v : MyVec} : ‖v‖ = 1 ↔ F v = 1 := by
  constructor
  · intro h
    have hle : F v ≤ 1 := norm_le_one_iff.mp h.le
    have hnot : ¬ (F v < 1) := by
      rw [← norm_lt_one_iff, h]
      exact lt_irrefl 1
    linarith
  · intro h
    have hle : ‖v‖ ≤ 1 := norm_le_one_iff.mpr h.le
    have hnot : ¬ (‖v‖ < 1) := by
      rw [norm_lt_one_iff, h]
      exact lt_irrefl 1
    linarith

private lemma abs_x_le_norm (v : MyVec) : |v.x| ≤ ‖v‖ := by
  by_cases hv : v = 0
  · subst hv; simp [show (0 : MyVec).x = 0 from rfl]
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have h1 : ‖(‖v‖⁻¹) • v‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
  have hF := norm_eq_one_iff.mp h1
  have hx2 : (‖v‖⁻¹ * v.x) ^ 2 ≤ 1 := by
    change (‖v‖⁻¹ * v.x) ^ 2 + phi (‖v‖⁻¹ * v.y) = 1 at hF
    linarith [phi_nonneg (‖v‖⁻¹ * v.y)]
  have hax : |‖v‖⁻¹ * v.x| ≤ 1 := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  rw [abs_mul, abs_of_pos (inv_pos.mpr hv_pos), inv_mul_le_iff₀ hv_pos, mul_one] at hax
  exact hax

private lemma abs_y_le_norm (v : MyVec) : |v.y| ≤ ‖v‖ := by
  by_cases hv : v = 0
  · subst hv; simp [show (0 : MyVec).y = 0 from rfl]
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have h1 : ‖(‖v‖⁻¹) • v‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
  have hF := norm_eq_one_iff.mp h1
  have hy1 : phi (‖v‖⁻¹ * v.y) ≤ 1 := by
    change (‖v‖⁻¹ * v.x) ^ 2 + phi (‖v‖⁻¹ * v.y) = 1 at hF
    linarith [sq_nonneg (‖v‖⁻¹ * v.x)]
  have hay := phi_le_one_iff.mp hy1
  rw [abs_mul, abs_of_pos (inv_pos.mpr hv_pos), inv_mul_le_iff₀ hv_pos, mul_one] at hay
  exact hay

private lemma norm_le_abs_add (v : MyVec) : ‖v‖ ≤ |v.x| + |v.y| := by
  have he1 : ‖(⟨1, 0⟩ : MyVec)‖ = 1 := by
    rw [norm_eq_one_iff]
    change (1 : ℝ) ^ 2 + phi 0 = 1
    simp [phi_zero]
  have he2 : ‖(⟨0, 1⟩ : MyVec)‖ = 1 := by
    rw [norm_eq_one_iff]
    change (0 : ℝ) ^ 2 + phi 1 = 1
    simp [phi_one]
  have hv : v = v.x • (⟨1, 0⟩ : MyVec) + v.y • (⟨0, 1⟩ : MyVec) := by
    apply myvec_ext
    · change v.x = v.x * 1 + v.y * 0; ring
    · change v.y = v.x * 0 + v.y * 1; ring
  calc ‖v‖ = ‖v.x • (⟨1, 0⟩ : MyVec) + v.y • (⟨0, 1⟩ : MyVec)‖ := by rw [← hv]
    _ ≤ ‖v.x • (⟨1, 0⟩ : MyVec)‖ + ‖v.y • (⟨0, 1⟩ : MyVec)‖ := norm_add_le _ _
    _ = |v.x| + |v.y| := by simp [norm_smul, he1, he2]

private lemma continuous_myVec_x : Continuous (fun v : MyVec => v.x) := by
  rw [Metric.continuous_iff]
  intro u ε hε
  refine ⟨ε, hε, fun v hv => ?_⟩
  rw [dist_eq_norm] at hv
  rw [Real.dist_eq]
  exact (abs_x_le_norm (v - u)).trans_lt hv

private lemma continuous_myVec_y : Continuous (fun v : MyVec => v.y) := by
  rw [Metric.continuous_iff]
  intro u ε hε
  refine ⟨ε, hε, fun v hv => ?_⟩
  rw [dist_eq_norm] at hv
  rw [Real.dist_eq]
  exact (abs_y_le_norm (v - u)).trans_lt hv

private lemma continuous_of_prod : Continuous (fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : MyVec)) := by
  rw [Metric.continuous_iff]
  intro p ε hε
  refine ⟨ε / 2, half_pos hε, fun q hq => ?_⟩
  rw [dist_eq_norm] at hq
  rw [dist_eq_norm]
  have h1 : |q.1 - p.1| ≤ ‖q - p‖ := by
    simpa [Real.norm_eq_abs] using norm_fst_le (q - p)
  have h2 : |q.2 - p.2| ≤ ‖q - p‖ := by
    simpa [Real.norm_eq_abs] using norm_snd_le (q - p)
  have h3 := norm_le_abs_add (⟨q.1, q.2⟩ - ⟨p.1, p.2⟩ : MyVec)
  have h3x : (⟨q.1, q.2⟩ - ⟨p.1, p.2⟩ : MyVec).x = q.1 - p.1 := rfl
  have h3y : (⟨q.1, q.2⟩ - ⟨p.1, p.2⟩ : MyVec).y = q.2 - p.2 := rfl
  rw [h3x, h3y] at h3
  linarith only [hq, h1, h2, h3]

private lemma myVec_completeSpace : CompleteSpace MyVec := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  have hux : CauchySeq (fun n => (u n).x) := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    exact ⟨N, fun m hm n hn => by
      rw [Real.dist_eq]
      exact (abs_x_le_norm (u m - u n)).trans_lt (by simpa [dist_eq_norm] using hN m hm n hn)⟩
  have huy : CauchySeq (fun n => (u n).y) := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    exact ⟨N, fun m hm n hn => by
      rw [Real.dist_eq]
      exact (abs_y_le_norm (u m - u n)).trans_lt (by simpa [dist_eq_norm] using hN m hm n hn)⟩
  obtain ⟨x0, hx0⟩ := cauchySeq_tendsto_of_complete hux
  obtain ⟨y0, hy0⟩ := cauchySeq_tendsto_of_complete huy
  refine ⟨⟨x0, y0⟩, ?_⟩
  rw [Metric.tendsto_atTop] at hx0 hy0 ⊢
  intro ε hε
  obtain ⟨N1, hN1⟩ := hx0 (ε / 2) (half_pos hε)
  obtain ⟨N2, hN2⟩ := hy0 (ε / 2) (half_pos hε)
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have h1 : |(u n).x - x0| < ε / 2 := by
    simpa [Real.dist_eq] using hN1 n (le_trans (le_max_left _ _) hn)
  have h2 : |(u n).y - y0| < ε / 2 := by
    simpa [Real.dist_eq] using hN2 n (le_trans (le_max_right _ _) hn)
  rw [dist_eq_norm]
  have hnorm : ‖u n - ⟨x0, y0⟩‖ ≤ |(u n).x - x0| + |(u n).y - y0| :=
    norm_le_abs_add (u n - ⟨x0, y0⟩)
  linarith only [h1, h2, hnorm]

private lemma myVec_compact_closedBall (R : ℝ) :
    IsCompact (Metric.closedBall (0 : MyVec) R) := by
  let f : ℝ × ℝ → MyVec := fun p => ⟨p.1, p.2⟩
  have h_sub : Metric.closedBall (0 : MyVec) R ⊆ f '' (Metric.closedBall (0 : ℝ × ℝ) R) := by
    intro v hv
    refine ⟨(v.x, v.y), ?_, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    rw [Metric.mem_closedBall, dist_zero_right] at hv
    exact max_le ((abs_x_le_norm v).trans hv) ((abs_y_le_norm v).trans hv)
  have hcomp : IsCompact (f '' (Metric.closedBall (0 : ℝ × ℝ) R)) :=
    (isCompact_closedBall (0 : ℝ × ℝ) R).image continuous_of_prod
  exact hcomp.of_isClosed_subset Metric.isClosed_closedBall h_sub

private lemma F_midpoint_lt_one {u0 v0 : MyVec} (hu0 : ‖u0‖ = 1) (hv0 : ‖v0‖ = 1)
    (huv0_ne : u0 ≠ v0) : F ((2 : ℝ)⁻¹ • (u0 + v0)) < 1 := by
  have hFu0 : u0.x ^ 2 + phi u0.y = 1 := norm_eq_one_iff.mp hu0
  have hFv0 : v0.x ^ 2 + phi v0.y = 1 := norm_eq_one_iff.mp hv0
  have hsum_F : (2⁻¹ * u0.x ^ 2 + 2⁻¹ * v0.x ^ 2) + (2⁻¹ * phi u0.y + 2⁻¹ * phi v0.y) = 1 := by
    calc (2⁻¹ * u0.x ^ 2 + 2⁻¹ * v0.x ^ 2) + (2⁻¹ * phi u0.y + 2⁻¹ * phi v0.y)
        = 2⁻¹ * (u0.x ^ 2 + phi u0.y) + 2⁻¹ * (v0.x ^ 2 + phi v0.y) := by ring
      _ = 2⁻¹ * 1 + 2⁻¹ * 1 := by rw [hFu0, hFv0]
      _ = 1 := by norm_num
  have hu0_y : u0.y ∈ Set.Icc (-1 : ℝ) 1 :=
    abs_le.mp ((abs_y_le_norm u0).trans hu0.le)
  have hv0_y : v0.y ∈ Set.Icc (-1 : ℝ) 1 :=
    abs_le.mp ((abs_y_le_norm v0).trans hv0.le)
  have hx_le : ((2 : ℝ)⁻¹ * (u0.x + v0.x)) ^ 2 ≤ 2⁻¹ * u0.x ^ 2 + 2⁻¹ * v0.x ^ 2 := by
    nlinarith only [sq_nonneg (u0.x - v0.x)]
  have hy_le : phi ((2 : ℝ)⁻¹ * (u0.y + v0.y)) ≤ 2⁻¹ * phi u0.y + 2⁻¹ * phi v0.y := by
    have hconv := strictConvexOn_phi.convexOn.2 hu0_y hv0_y (by norm_num : (0 : ℝ) ≤ 2⁻¹)
      (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
    simpa [smul_eq_mul, mul_add] using hconv
  change ((2 : ℝ)⁻¹ * (u0.x + v0.x)) ^ 2 + phi ((2 : ℝ)⁻¹ * (u0.y + v0.y)) < 1
  by_cases hxy_eq : u0.x = v0.x
  · have hy_ne : u0.y ≠ v0.y := fun h => huv0_ne (myvec_ext hxy_eq h)
    have hy_lt : phi ((2 : ℝ)⁻¹ * (u0.y + v0.y)) < 2⁻¹ * phi u0.y + 2⁻¹ * phi v0.y := by
      have hsc := strictConvexOn_phi.2 hu0_y hv0_y hy_ne (by norm_num : (0 : ℝ) < 2⁻¹)
        (by norm_num : (0 : ℝ) < 2⁻¹) (by norm_num)
      simpa [smul_eq_mul, mul_add] using hsc
    exact (add_lt_add_of_le_of_lt hx_le hy_lt).trans_eq hsum_F
  · have hx_lt : ((2 : ℝ)⁻¹ * (u0.x + v0.x)) ^ 2 < 2⁻¹ * u0.x ^ 2 + 2⁻¹ * v0.x ^ 2 := by
      have hpos : 0 < (u0.x - v0.x) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hxy_eq)
      nlinarith only [hpos]
    exact (add_lt_add_of_lt_of_le hx_lt hy_le).trans_eq hsum_F

private lemma myVec_uniformConvexSpace : UniformConvexSpace MyVec := by
  refine ⟨fun ε hε => ?_⟩
  let S : Set (MyVec × MyVec) :=
    {p | ‖p.1‖ = 1 ∧ ‖p.2‖ = 1 ∧ ε ≤ ‖p.1 - p.2‖}
  have hS_sub : S ⊆ Metric.closedBall (0 : MyVec) 1 ×ˢ Metric.closedBall (0 : MyVec) 1 := by
    rintro ⟨u, v⟩ ⟨hu, hv, _⟩
    exact ⟨by rw [Metric.mem_closedBall, dist_zero_right]; exact le_of_eq hu,
      by rw [Metric.mem_closedBall, dist_zero_right]; exact le_of_eq hv⟩
  have hS_closed : IsClosed S := by
    have hc1 : IsClosed {p : MyVec × MyVec | ‖p.1‖ = 1} :=
      isClosed_eq (continuous_norm.comp continuous_fst) continuous_const
    have hc2 : IsClosed {p : MyVec × MyVec | ‖p.2‖ = 1} :=
      isClosed_eq (continuous_norm.comp continuous_snd) continuous_const
    have hc3 : IsClosed {p : MyVec × MyVec | ε ≤ ‖p.1 - p.2‖} :=
      isClosed_le continuous_const (continuous_norm.comp (continuous_fst.sub continuous_snd))
    have h_eq : S = ({p : MyVec × MyVec | ‖p.1‖ = 1} ∩ {p | ‖p.2‖ = 1}) ∩
        {p | ε ≤ ‖p.1 - p.2‖} := by
      ext p; simp [S, and_assoc]
    rw [h_eq]
    exact (hc1.inter hc2).inter hc3
  have hS_compact : IsCompact S :=
    ((myVec_compact_closedBall 1).prod (myVec_compact_closedBall 1)).of_isClosed_subset
      hS_closed hS_sub
  rcases S.eq_empty_or_nonempty with h_empty | h_ne
  · refine ⟨1, one_pos, fun x hx y hy hxy => ?_⟩
    exfalso
    have : (x, y) ∈ S := ⟨hx, hy, hxy⟩
    rw [h_empty] at this
    exact this
  · have hcont : Continuous (fun p : MyVec × MyVec => ‖p.1 + p.2‖) :=
      continuous_norm.comp (continuous_fst.add continuous_snd)
    obtain ⟨⟨u0, v0⟩, hmem, hmax⟩ := hS_compact.exists_isMaxOn h_ne hcont.continuousOn
    have hu0 : ‖u0‖ = 1 := hmem.1
    have hv0 : ‖v0‖ = 1 := hmem.2.1
    have huv0_ne : u0 ≠ v0 := by
      intro h
      subst h
      have hsub := hmem.2.2
      dsimp only at hsub
      rw [sub_self, norm_zero] at hsub
      linarith only [hε, hsub]
    have hnorm_mid : ‖(2 : ℝ)⁻¹ • (u0 + v0)‖ < 1 :=
      norm_lt_one_iff.mpr (F_midpoint_lt_one hu0 hv0 huv0_ne)
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)] at hnorm_mid
    have hsum_lt : ‖u0 + v0‖ < 2 := by linarith only [hnorm_mid]
    refine ⟨2 - ‖u0 + v0‖, by linarith only [hsum_lt], fun x hx y hy hxy => ?_⟩
    have hmem_xy : (x, y) ∈ S := ⟨hx, hy, hxy⟩
    have hle : ‖x + y‖ ≤ ‖u0 + v0‖ := hmax hmem_xy
    linarith only [hle]

private noncomputable def DF (u v : MyVec) : ℝ :=
  2 * u.x * v.x + deriv phi u.y * v.y

private lemma DF_neg_right (u v : MyVec) : DF u (-v) = -DF u v := by
  change 2 * u.x * (-v.x) + deriv phi u.y * (-v.y) = -(2 * u.x * v.x + deriv phi u.y * v.y)
  ring

private lemma myVec_isUniformlySmooth : OMA.S_mo_296883.IsUniformlySmooth MyVec := by
  intro ε hε
  obtain ⟨M, hM_nn, hM⟩ := phi_taylor_bound
  let Sph : Set MyVec := {u | ‖u‖ = 1}
  have hSph_sub : Sph ⊆ Metric.closedBall (0 : MyVec) 1 := fun u hu => by
    change ‖u‖ = 1 at hu
    rw [Metric.mem_closedBall, dist_zero_right]
    exact le_of_eq hu
  have hSph_closed : IsClosed Sph := isClosed_eq continuous_norm continuous_const
  have hSph_compact : IsCompact Sph := (myVec_compact_closedBall 1).of_isClosed_subset hSph_closed hSph_sub
  have hSph_ne : Sph.Nonempty := by
    refine ⟨⟨1, 0⟩, ?_⟩
    change ‖(⟨1, 0⟩ : MyVec)‖ = 1
    rw [norm_eq_one_iff]
    change (1 : ℝ) ^ 2 + phi 0 = 1
    simp [phi_zero]
  have hDF_cont : Continuous (fun u : MyVec => DF u u) := by
    have hd : Continuous (deriv phi) := (contDiff_infty_iff_deriv.mp phi_contDiff).2.continuous
    exact ((continuous_const.mul continuous_myVec_x).mul continuous_myVec_x).add
      ((hd.comp continuous_myVec_y).mul continuous_myVec_y)
  obtain ⟨u_min, hu_min, h_min⟩ := hSph_compact.exists_isMinOn hSph_ne hDF_cont.continuousOn
  have hc0_pos : 0 < DF u_min u_min := by
    have hF : F u_min = 1 := norm_eq_one_iff.mp hu_min
    by_cases hy0 : u_min.y = 0
    · have hx2 : u_min.x ^ 2 = 1 := by
        unfold F at hF
        rw [hy0, phi_zero, add_zero] at hF
        exact hF
      simp only [DF, hy0, deriv_phi_zero, mul_zero, add_zero]
      nlinarith only [hx2]
    · have h1 : 0 ≤ 2 * u_min.x ^ 2 := by positivity
      have h2 : 0 < deriv phi u_min.y * u_min.y := by
        rcases lt_or_gt_of_ne hy0 with hy_neg | hy_pos
        · have hneg : deriv phi (-u_min.y) = -deriv phi u_min.y := deriv_phi_neg u_min.y
          have hp := deriv_phi_pos_val (neg_pos.mpr hy_neg)
          nlinarith only [hy_neg, hneg, hp]
        · exact mul_pos (deriv_phi_pos_val hy_pos) hy_pos
      simp only [DF]
      nlinarith only [h1, h2]
  set c0 : ℝ := DF u_min u_min
  have h_DF_lower : ∀ u : MyVec, ‖u‖ = 1 → c0 ≤ DF u u := fun u hu => h_min hu
  have h_DF_abs_cont : Continuous (fun p : MyVec × MyVec => |DF p.1 p.2|) := by
    have hx1 : Continuous (fun p : MyVec × MyVec => p.1.x) := continuous_myVec_x.comp continuous_fst
    have hx2 : Continuous (fun p : MyVec × MyVec => p.2.x) := continuous_myVec_x.comp continuous_snd
    have hy1 : Continuous (fun p : MyVec × MyVec => p.1.y) := continuous_myVec_y.comp continuous_fst
    have hy2 : Continuous (fun p : MyVec × MyVec => p.2.y) := continuous_myVec_y.comp continuous_snd
    have hd : Continuous (deriv phi) := (contDiff_infty_iff_deriv.mp phi_contDiff).2.continuous
    exact (((continuous_const.mul hx1).mul hx2).add ((hd.comp hy1).mul hy2)).abs
  obtain ⟨p_max, _, h_max⟩ := (hSph_compact.prod hSph_compact).exists_isMaxOn
    (hSph_ne.prod hSph_ne) h_DF_abs_cont.continuousOn
  set D_max : ℝ := max (|DF p_max.1 p_max.2|) 0
  have hD_max : ∀ u v : MyVec, ‖u‖ = 1 → ‖v‖ = 1 → |DF u v| ≤ D_max := fun u v hu hv =>
    (h_max (⟨hu, hv⟩ : (u, v) ∈ Sph ×ˢ Sph)).trans (le_max_left _ _)
  set A : ℝ := D_max / c0
  have hA_nn : 0 ≤ A := div_nonneg (le_max_right _ _) hc0_pos.le
  set K1 : ℝ := 2 * A + 3
  have hK1_pos : 0 < K1 := by linarith only [hA_nn]
  set C : ℝ := 2 * ((1 + M) * K1 ^ 2) / c0 + 1
  have hC_pos : 0 < C := by positivity
  set δ0 : ℝ := min (1 / 2) (min ((2 * (A + 1))⁻¹) (min ((2 * C)⁻¹) (min (K1⁻¹) (ε / C))))
  have hδ0_pos : 0 < δ0 := by
    apply lt_min (by norm_num)
    apply lt_min (inv_pos.mpr (by linarith only [hA_nn]))
    apply lt_min (inv_pos.mpr (by linarith only [hC_pos]))
    apply lt_min (inv_pos.mpr hK1_pos) (div_pos hε hC_pos)
  refine ⟨δ0, hδ0_pos, fun t ht_pos ht_le u v hu hv => ?_⟩
  have hbound_dir : ∀ w : MyVec, ‖w‖ = 1 →
      ‖u + t • w‖ ≤ 1 + t * (DF u w / DF u u) + C * t ^ 2 := by
    intro w hw
    set a : ℝ := DF u w / DF u u
    set r : ℝ := 1 + t * a + C * t ^ 2
    have hDFu : c0 ≤ DF u u := h_DF_lower u hu
    have hDFuw : |DF u w| ≤ D_max := hD_max u w hu hw
    have ha_abs : |a| ≤ A := by
      rw [abs_div, abs_of_pos (hc0_pos.trans_le hDFu)]
      exact div_le_div₀ (le_max_right _ _) hDFuw hc0_pos hDFu
    have ht_A : t ≤ (2 * (A + 1))⁻¹ :=
      ht_le.trans ((min_le_right _ _).trans (min_le_left _ _))
    have ht_C : t ≤ (2 * C)⁻¹ :=
      ht_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have ht_K1 : t ≤ K1⁻¹ :=
      ht_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _))))
    have hta_abs : |t * a| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_pos ht_pos]
      have h1 : t * (A + 1) ≤ 1 / 2 := by
        calc t * (A + 1) ≤ (2 * (A + 1))⁻¹ * (A + 1) :=
              mul_le_mul_of_nonneg_right ht_A (by linarith only [hA_nn])
          _ = 1 / 2 := by field_simp
      nlinarith only [h1, ha_abs, ht_pos, abs_nonneg a]
    have hCt : C * t ≤ 1 / 2 := by
      calc C * t ≤ C * (2 * C)⁻¹ := mul_le_mul_of_nonneg_left ht_C hC_pos.le
        _ = 1 / 2 := by field_simp
    have hCt2 : C * t ^ 2 ≤ 1 / 2 := by
      nlinarith only [hCt, ht_le.trans (min_le_left _ _), ht_pos, hC_pos]
    have hr_lo : 1 / 2 ≤ r := by
      have hta1 := (abs_le.mp hta_abs).1
      have hCt2_nn : 0 ≤ C * t ^ 2 := by positivity
      linarith only [hta1, hCt2_nn]
    have hr_pos : 0 < r := by linarith only [hr_lo]
    have hr_hi : r ≤ 2 := by
      have hta2 := (abs_le.mp hta_abs).2
      linarith only [hta2, hCt2]
    set z : MyVec := r⁻¹ • (u + t • w)
    set kx : ℝ := z.x - u.x
    set ky : ℝ := z.y - u.y
    have hz_x_eq : kx = (r⁻¹ - 1) * u.x + r⁻¹ * t * w.x := by
      change r⁻¹ * (u.x + t * w.x) - u.x = (r⁻¹ - 1) * u.x + r⁻¹ * t * w.x
      ring
    have hz_y_eq : ky = (r⁻¹ - 1) * u.y + r⁻¹ * t * w.y := by
      change r⁻¹ * (u.y + t * w.y) - u.y = (r⁻¹ - 1) * u.y + r⁻¹ * t * w.y
      ring
    have h_abs_u_x : |u.x| ≤ 1 := (abs_x_le_norm u).trans hu.le
    have h_abs_u_y : |u.y| ≤ 1 := (abs_y_le_norm u).trans hu.le
    have h_abs_w_x : |w.x| ≤ 1 := (abs_x_le_norm w).trans hw.le
    have h_abs_w_y : |w.y| ≤ 1 := (abs_y_le_norm w).trans hw.le
    have h_r_sub_1 : |r⁻¹ - 1| ≤ 2 * (|t * a| + C * t ^ 2) := by
      have hr0 : r ≠ 0 := hr_pos.ne'
      have : r⁻¹ - 1 = -(t * a + C * t ^ 2) / r := by
        field_simp
        simp only [r]
        ring
      rw [this, abs_div, abs_neg, abs_of_pos hr_pos]
      calc |t * a + C * t ^ 2| / r ≤ |t * a + C * t ^ 2| / (1 / 2) :=
            div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) hr_lo
        _ = 2 * |t * a + C * t ^ 2| := by ring
        _ ≤ 2 * (|t * a| + |C * t ^ 2|) := by gcongr; exact abs_add_le _ _
        _ = 2 * (|t * a| + C * t ^ 2) := by
            rw [abs_of_nonneg (mul_nonneg hC_pos.le (sq_nonneg t))]
    have h_r_inv_le : r⁻¹ ≤ 2 := by
      rw [inv_le_iff_one_le_mul₀ hr_pos]
      linarith only [hr_lo]
    have hC_t2 : C * t ^ 2 ≤ (1 / 2) * t := by
      nlinarith only [hCt, ht_pos]
    have h_ta_le : |t * a| ≤ A * t := by
      rw [abs_mul, abs_of_pos ht_pos, mul_comm A t]
      exact mul_le_mul_of_nonneg_left ha_abs ht_pos.le
    have h_kx_bound : |kx| ≤ K1 * t := by
      rw [hz_x_eq]
      have h1 : |(r⁻¹ - 1) * u.x| ≤ 2 * (A * t + C * t ^ 2) := by
        rw [abs_mul]
        calc |r⁻¹ - 1| * |u.x| ≤ |r⁻¹ - 1| * 1 :=
              mul_le_mul_of_nonneg_left h_abs_u_x (abs_nonneg _)
          _ = |r⁻¹ - 1| := mul_one _
          _ ≤ 2 * (|t * a| + C * t ^ 2) := h_r_sub_1
          _ ≤ 2 * (A * t + C * t ^ 2) := by gcongr
      have h2 : |r⁻¹ * t * w.x| ≤ 2 * t := by
        rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hr_pos), abs_of_pos ht_pos]
        calc r⁻¹ * t * |w.x| ≤ r⁻¹ * t * 1 :=
              mul_le_mul_of_nonneg_left h_abs_w_x (by positivity)
          _ = r⁻¹ * t := mul_one _
          _ ≤ 2 * t := mul_le_mul_of_nonneg_right h_r_inv_le ht_pos.le
      have h3 : 2 * (A * t + C * t ^ 2) + 2 * t ≤ K1 * t := by
        have : K1 * t = (2 * A + 3) * t := rfl
        linarith only [hC_t2, this]
      exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans h3)
    have h_ky_bound : |ky| ≤ K1 * t := by
      rw [hz_y_eq]
      have h1 : |(r⁻¹ - 1) * u.y| ≤ 2 * (A * t + C * t ^ 2) := by
        rw [abs_mul]
        calc |r⁻¹ - 1| * |u.y| ≤ |r⁻¹ - 1| * 1 :=
              mul_le_mul_of_nonneg_left h_abs_u_y (abs_nonneg _)
          _ = |r⁻¹ - 1| := mul_one _
          _ ≤ 2 * (|t * a| + C * t ^ 2) := h_r_sub_1
          _ ≤ 2 * (A * t + C * t ^ 2) := by gcongr
      have h2 : |r⁻¹ * t * w.y| ≤ 2 * t := by
        rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hr_pos), abs_of_pos ht_pos]
        calc r⁻¹ * t * |w.y| ≤ r⁻¹ * t * 1 :=
              mul_le_mul_of_nonneg_left h_abs_w_y (by positivity)
          _ = r⁻¹ * t := mul_one _
          _ ≤ 2 * t := mul_le_mul_of_nonneg_right h_r_inv_le ht_pos.le
      have h3 : 2 * (A * t + C * t ^ 2) + 2 * t ≤ K1 * t := by
        have : K1 * t = (2 * A + 3) * t := rfl
        linarith only [hC_t2, this]
      exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans h3)
    have h_ky_le1 : |ky| ≤ 1 := by
      calc |ky| ≤ K1 * t := h_ky_bound
        _ ≤ K1 * K1⁻¹ := mul_le_mul_of_nonneg_left ht_K1 hK1_pos.le
        _ = 1 := mul_inv_cancel₀ hK1_pos.ne'
    have hphi_tay := hM u.y ky h_abs_u_y h_ky_le1
    have hzx_sq : z.x ^ 2 = u.x ^ 2 + 2 * u.x * kx + kx ^ 2 := by
      have : z.x = u.x + kx := by simp [kx]
      rw [this]
      ring
    have hzy_eq : z.y = u.y + ky := by simp [ky]
    have hFu : u.x ^ 2 + phi u.y = 1 := norm_eq_one_iff.mp hu
    have h_lin : 2 * u.x * kx + deriv phi u.y * ky = -(C * DF u u / r) * t ^ 2 := by
      have hr0 : r ≠ 0 := hr_pos.ne'
      have hDFu0 : DF u u ≠ 0 := (hc0_pos.trans_le hDFu).ne'
      have h_rx : r * kx = (1 - r) * u.x + t * w.x := by
        rw [hz_x_eq]
        field_simp
      have h_ry : r * ky = (1 - r) * u.y + t * w.y := by
        rw [hz_y_eq]
        field_simp
      have h_prod : r * (2 * u.x * kx + deriv phi u.y * ky) = (1 - r) * DF u u + t * DF u w := by
        calc r * (2 * u.x * kx + deriv phi u.y * ky)
            = 2 * u.x * (r * kx) + deriv phi u.y * (r * ky) := by ring
          _ = 2 * u.x * ((1 - r) * u.x + t * w.x) + deriv phi u.y * ((1 - r) * u.y + t * w.y) := by
              rw [h_rx, h_ry]
          _ = (1 - r) * (2 * u.x * u.x + deriv phi u.y * u.y) +
              t * (2 * u.x * w.x + deriv phi u.y * w.y) := by ring
          _ = (1 - r) * DF u u + t * DF u w := rfl
      have h_rhs : (1 - r) * DF u u + t * DF u w = -(C * DF u u) * t ^ 2 := by
        have : 1 - r = -(t * (DF u w / DF u u) + C * t ^ 2) := by simp [r, a]; ring
        rw [this]
        field_simp
        ring
      rw [h_rhs] at h_prod
      calc 2 * u.x * kx + deriv phi u.y * ky
          = (r * (2 * u.x * kx + deriv phi u.y * ky)) / r := by field_simp
        _ = (-(C * DF u u) * t ^ 2) / r := by rw [h_prod]
        _ = -(C * DF u u / r) * t ^ 2 := by ring
    have h_lin_le : 2 * u.x * kx + deriv phi u.y * ky ≤ -(C * c0 / 2) * t ^ 2 := by
      rw [h_lin]
      have h1 : C * c0 / 2 ≤ C * DF u u / r := by
        calc C * c0 / 2 ≤ C * c0 / r :=
              div_le_div_of_nonneg_left (mul_nonneg hC_pos.le hc0_pos.le) hr_pos hr_hi
          _ ≤ C * DF u u / r :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hDFu hC_pos.le) hr_pos.le
      nlinarith only [h1, sq_nonneg t]
    have h_rem_le : kx ^ 2 + M * ky ^ 2 ≤ (1 + M) * K1 ^ 2 * t ^ 2 := by
      have hkx2 : kx ^ 2 ≤ (K1 * t) ^ 2 :=
        sq_le_sq' (by linarith only [(abs_le.mp h_kx_bound).1]) (abs_le.mp h_kx_bound).2
      have hky2 : ky ^ 2 ≤ (K1 * t) ^ 2 :=
        sq_le_sq' (by linarith only [(abs_le.mp h_ky_bound).1]) (abs_le.mp h_ky_bound).2
      nlinarith only [hkx2, hky2, hM_nn]
    have h_C_cancel : (1 + M) * K1 ^ 2 ≤ C * c0 / 2 := by
      have : C * c0 / 2 = (1 + M) * K1 ^ 2 + c0 / 2 := by
        simp only [C]
        field_simp [hc0_pos.ne']
      linarith only [this, hc0_pos]
    have hFz : F z ≤ 1 := by
      have hFz_eq : F z = z.x ^ 2 + phi z.y := rfl
      have h_le1 : F z ≤ (u.x ^ 2 + phi u.y) + (2 * u.x * kx + deriv phi u.y * ky) +
          (kx ^ 2 + M * ky ^ 2) := by
        rw [hFz_eq, hzx_sq, hzy_eq]
        linarith only [hphi_tay]
      have h_le2 : -(C * c0 / 2) * t ^ 2 + (1 + M) * K1 ^ 2 * t ^ 2 ≤ 0 := by
        nlinarith only [h_C_cancel, sq_nonneg t]
      linarith only [h_le1, hFu, h_lin_le, h_rem_le, h_le2]
    have hnorm_z : ‖z‖ ≤ 1 := norm_le_one_iff.mpr hFz
    have hnorm_uw : ‖u + t • w‖ = r * ‖z‖ := by
      have h1 : u + t • w = r • z := by
        dsimp only [z]
        rw [smul_inv_smul₀ hr_pos.ne']
      rw [h1, norm_smul, Real.norm_of_nonneg hr_pos.le]
    nlinarith only [hnorm_z, hnorm_uw, hr_pos]
  have h1 := hbound_dir v hv
  have h2 := hbound_dir (-v) (by rw [norm_neg]; exact hv)
  rw [smul_neg, ← sub_eq_add_neg, DF_neg_right, neg_div] at h2
  have h_neg_mul : t * -(DF u v / DF u u) = -(t * (DF u v / DF u u)) := by ring
  rw [h_neg_mul] at h2
  have hCt_eps : C * t ≤ ε := by
    have ht_eps : t ≤ ε / C :=
      ht_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_right _ _))))
    calc C * t ≤ C * (ε / C) := mul_le_mul_of_nonneg_left ht_eps hC_pos.le
      _ = ε := mul_div_cancel₀ _ hC_pos.ne'
  have h_avg : (‖u + t • v‖ + ‖u - t • v‖) / 2 - 1 ≤ C * t ^ 2 := by
    linarith only [h1, h2]
  exact h_avg.trans (by nlinarith only [hCt_eps, ht_pos])

private lemma myVec_not_isConvexOfPowerType : ¬ OMA.S_mo_296883.IsConvexOfPowerType MyVec := by
  rintro ⟨C, p, hC, hp, hpow⟩
  set k : ℕ := Nat.ceil p + 1
  have hk_gt : p ≤ (k : ℝ) := (Nat.le_ceil p).trans (by norm_cast; omega)
  have hbound : ∀ n : ℕ, 2 ≤ n →
      C * ((n : ℝ) ^ k)⁻¹ ≤ Real.exp 4 * Real.exp (-4 * (n : ℝ) ^ 2) := by
    intro n hn
    have hn_pos : (0 : ℝ) < n := by positivity
    set ε : ℝ := (n : ℝ)⁻¹
    have hε_pos : 0 < ε := inv_pos.mpr hn_pos
    have hε_half : ε ≤ 1 / 2 := by
      rw [inv_le_iff_one_le_mul₀ hn_pos]
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hε_lt1 : ε < 1 := by linarith
    have hε_le2 : ε ≤ 2 := by linarith
    have hphi_lt1 : phi ε < 1 := phi_lt_one_iff.mpr (by rw [abs_of_pos hε_pos]; exact hε_lt1)
    set x : ℝ := Real.sqrt (1 - phi ε)
    have hx_sq : x ^ 2 = 1 - phi ε := Real.sq_sqrt (by linarith)
    set u : MyVec := ⟨x, ε⟩
    set v : MyVec := ⟨x, -ε⟩
    have hu : ‖u‖ = 1 := by
      rw [norm_eq_one_iff]
      change x ^ 2 + phi ε = 1
      linarith [hx_sq]
    have hv : ‖v‖ = 1 := by
      rw [norm_eq_one_iff]
      change x ^ 2 + phi (-ε) = 1
      rw [phi_neg]
      linarith [hx_sq]
    have huv_diff : ε ≤ ‖u - v‖ := by
      have hdiff_y : (u - v).y = 2 * ε := by
        change ε - (-ε) = 2 * ε
        ring
      have h1 := abs_y_le_norm (u - v)
      rw [hdiff_y, abs_of_pos (by linarith)] at h1
      linarith
    have hmid : 1 - ‖(2 : ℝ)⁻¹ • (u + v)‖ ≤ phi ε := by
      have h_eq : (2 : ℝ)⁻¹ • (u + v) = x • (⟨1, 0⟩ : MyVec) := by
        apply myvec_ext
        · change (2 : ℝ)⁻¹ * (x + x) = x * 1; ring
        · change (2 : ℝ)⁻¹ * (ε + -ε) = x * 0; ring
      have he1 : ‖(⟨1, 0⟩ : MyVec)‖ = 1 := by
        rw [norm_eq_one_iff]
        change (1 : ℝ) ^ 2 + phi 0 = 1
        simp [phi_zero]
      have hnorm : ‖(2 : ℝ)⁻¹ • (u + v)‖ = x := by
        rw [h_eq, norm_smul, he1, mul_one, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      have h_sqrt_ge : 1 - phi ε ≤ x := by
        apply Real.le_sqrt_of_sq_le
        have hphi_nn := phi_nonneg ε
        nlinarith
      rw [hnorm]
      linarith
    have hpow_n := hpow ε hε_pos hε_le2 u v hu hv huv_diff
    have hε_rpow : ((n : ℝ) ^ k)⁻¹ ≤ ε ^ p := by
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      have h1 : ε ^ (k : ℝ) ≤ ε ^ p := Real.rpow_le_rpow_of_exponent_ge hε_pos (by linarith) hk_gt
      have h2 : ε ^ (k : ℝ) = ((n : ℝ) ^ k)⁻¹ := by
        rw [Real.rpow_natCast, inv_pow]
      linarith
    have hphi_eq : phi ε = Real.exp 4 * Real.exp (-4 * (n : ℝ) ^ 2) := by
      rw [phi_eq_pos hε_pos.ne']
      congr 2
      simp only [ε, inv_pow, div_inv_eq_mul]
    calc C * ((n : ℝ) ^ k)⁻¹ ≤ C * ε ^ p := mul_le_mul_of_nonneg_left hε_rpow hC.le
      _ ≤ 1 - ‖(2 : ℝ)⁻¹ • (u + v)‖ := hpow_n
      _ ≤ phi ε := hmid
      _ = Real.exp 4 * Real.exp (-4 * (n : ℝ) ^ 2) := hphi_eq
  have hfact : ∀ n : ℕ, 2 ≤ n → C * (n : ℝ) ≤ Real.exp 4 * ((k + 1).factorial : ℝ) := by
    intro n hn
    have hn_pos : (0 : ℝ) < n := by positivity
    have h4n : (n : ℝ) ≤ 4 * (n : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      nlinarith
    have hexp1 : (n : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ) ≤ Real.exp (4 * (n : ℝ) ^ 2) := by
      calc (n : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ) ≤ Real.exp (n : ℝ) :=
            Real.pow_div_factorial_le_exp (n : ℝ) hn_pos.le (k + 1)
        _ ≤ Real.exp (4 * (n : ℝ) ^ 2) := Real.exp_le_exp.mpr h4n
    have hb := hbound n hn
    have hmul : C * ((n : ℝ) ^ k)⁻¹ * ((n : ℝ) ^ k * Real.exp (4 * (n : ℝ) ^ 2)) ≤
        Real.exp 4 * Real.exp (-4 * (n : ℝ) ^ 2) * ((n : ℝ) ^ k * Real.exp (4 * (n : ℝ) ^ 2)) :=
      mul_le_mul_of_nonneg_right hb (by positivity)
    have hlhs : C * ((n : ℝ) ^ k)⁻¹ * ((n : ℝ) ^ k * Real.exp (4 * (n : ℝ) ^ 2)) =
        C * Real.exp (4 * (n : ℝ) ^ 2) := by
      have : (n : ℝ) ^ k ≠ 0 := pow_ne_zero k hn_pos.ne'
      field_simp
    have hrhs : Real.exp 4 * Real.exp (-4 * (n : ℝ) ^ 2) * ((n : ℝ) ^ k * Real.exp (4 * (n : ℝ) ^ 2)) =
        Real.exp 4 * (n : ℝ) ^ k := by
      rw [mul_assoc (Real.exp 4), mul_comm (Real.exp (-4 * (n : ℝ) ^ 2)),
        mul_assoc ((n : ℝ) ^ k), ← Real.exp_add]
      ring_nf
      simp
    rw [hlhs, hrhs] at hmul
    have h2 : C * ((n : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ)) ≤ Real.exp 4 * (n : ℝ) ^ k :=
      (mul_le_mul_of_nonneg_left hexp1 hC.le).trans hmul
    have h3 : (n : ℝ) ^ (k + 1) = (n : ℝ) ^ k * (n : ℝ) := by ring
    have hfact_pos : (0 : ℝ) < ((k + 1).factorial : ℝ) := by positivity
    have hnk_pos : (0 : ℝ) < (n : ℝ) ^ k := pow_pos hn_pos k
    have h4 : C * (n : ℝ) ^ k * (n : ℝ) ≤ (Real.exp 4 * ((k + 1).factorial : ℝ)) * (n : ℝ) ^ k := by
      have : C * ((n : ℝ) ^ k * (n : ℝ) / ((k + 1).factorial : ℝ)) ≤ Real.exp 4 * (n : ℝ) ^ k := by
        rwa [h3] at h2
      have := mul_le_mul_of_nonneg_right this hfact_pos.le
      have hl : C * ((n : ℝ) ^ k * (n : ℝ) / ((k + 1).factorial : ℝ)) * ((k + 1).factorial : ℝ) =
          C * (n : ℝ) ^ k * (n : ℝ) := by field_simp
      rw [hl] at this
      linarith
    have h5 : (C * (n : ℝ)) * (n : ℝ) ^ k ≤ (Real.exp 4 * ((k + 1).factorial : ℝ)) * (n : ℝ) ^ k := by
      linarith
    exact le_of_mul_le_mul_right h5 hnk_pos
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp 4 * ((k + 1).factorial : ℝ) / C)
  have hN2 := hfact (max N 2) (le_max_right N 2)
  have hN_gt : Real.exp 4 * ((k + 1).factorial : ℝ) / C < (max N 2 : ℕ) :=
    hN.trans_le (by exact_mod_cast le_max_left N 2)
  have hmul := mul_lt_mul_of_pos_left hN_gt hC
  rw [mul_div_cancel₀ _ hC.ne'] at hmul
  linarith

end OMA.P_mo_296883

theorem OMA.solution : type_of% @OMA.S_mo_296883.main :=
  ⟨OMA.P_mo_296883.MyVec, inferInstance, inferInstance, OMA.P_mo_296883.myVec_completeSpace,
    OMA.P_mo_296883.myVec_uniformConvexSpace, OMA.P_mo_296883.myVec_isUniformlySmooth,
    OMA.P_mo_296883.myVec_not_isConvexOfPowerType⟩
