import OMAStatements.S_mo_206296
import Mathlib

namespace OMA.P_mo_206296

open scoped BigOperators
open Filter Topology

private abbrev R2 := Fin 2 → ℝ

private def Uset : Set R2 :=
  {p | p 0 ^ 2 + p 1 ^ 2 < 1 ∧ ¬ (0 ≤ p 0 ∧ p 1 = 0)}

private noncomputable def rFun (p : R2) : ℝ :=
  Real.sqrt (p 0 ^ 2 + p 1 ^ 2)

private noncomputable def hFun (p : R2) : ℝ :=
  Real.sqrt ((rFun p - p 0) / 2)

private def phiFun (p : R2) : ℝ :=
  (1 - p 0 ^ 2 - p 1 ^ 2) ^ 3

private noncomputable def uFun (p : R2) : ℝ :=
  phiFun p * hFun p

private noncomputable def LFun (p : R2) : ℝ :=
  6 * (1 - p 0 ^ 2 - p 1 ^ 2) * (7 * (p 0 ^ 2 + p 1 ^ 2) - 3) * hFun p

private noncomputable def uxFun (p : R2) : ℝ :=
  -6 * p 0 * (1 - p 0 ^ 2 - p 1 ^ 2) ^ 2 * hFun p +
    phiFun p * (-hFun p / (2 * rFun p))

private noncomputable def uyFun (p : R2) : ℝ :=
  -6 * p 1 * (1 - p 0 ^ 2 - p 1 ^ 2) ^ 2 * hFun p +
    phiFun p * (p 1 / (4 * rFun p * hFun p))

private lemma sq_pos_of_mem_U {p : R2} (hp : p ∈ Uset) : 0 < p 0 ^ 2 + p 1 ^ 2 := by
  by_contra h
  push Not at h
  have h0 : p 0 = 0 := by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
  have h1 : p 1 = 0 := by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
  exact hp.2 ⟨by linarith, h1⟩

private lemma rFun_pos_of_mem_U {p : R2} (hp : p ∈ Uset) : 0 < rFun p :=
  Real.sqrt_pos.mpr (sq_pos_of_mem_U hp)

private lemma rFun_sq (p : R2) : rFun p ^ 2 = p 0 ^ 2 + p 1 ^ 2 :=
  Real.sq_sqrt (by positivity)

private lemma r_sub_x_pos_of_mem_U {p : R2} (hp : p ∈ Uset) : 0 < rFun p - p 0 := by
  have hr : 0 < rFun p := rFun_pos_of_mem_U hp
  have hrsq : rFun p ^ 2 = p 0 ^ 2 + p 1 ^ 2 := rFun_sq p
  by_cases hy : p 1 = 0
  · have hx : p 0 < 0 := by
      by_contra hge
      push Not at hge
      exact hp.2 ⟨hge, hy⟩
    linarith
  · have hy2 : 0 < p 1 ^ 2 := sq_pos_of_ne_zero hy
    nlinarith

private lemma hFun_pos_of_mem_U {p : R2} (hp : p ∈ Uset) : 0 < hFun p :=
  Real.sqrt_pos.mpr (by linarith [r_sub_x_pos_of_mem_U hp])

private lemma hFun_sq_of_mem_U {p : R2} (hp : p ∈ Uset) :
    hFun p ^ 2 = (rFun p - p 0) / 2 :=
  Real.sq_sqrt (by linarith [r_sub_x_pos_of_mem_U hp])

private lemma isOpen_Uset : IsOpen Uset := by
  have h1 : IsOpen {p : R2 | p 0 ^ 2 + p 1 ^ 2 < 1} :=
    isOpen_lt (by fun_prop) continuous_const
  have h2 : IsClosed {p : R2 | 0 ≤ p 0 ∧ p 1 = 0} :=
    (isClosed_le continuous_const (continuous_apply 0)).inter
      (isClosed_eq (continuous_apply 1) continuous_const)
  exact h1.inter h2.isOpen_compl

private lemma isBounded_Uset : Bornology.IsBounded Uset := by
  refine (Metric.isBounded_ball (x := (0 : R2)) (r := 2)).subset ?_
  intro p hp
  rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff (by norm_num)]
  intro i
  fin_cases i
  · change |p 0| < 2
    rw [abs_lt]
    constructor <;> nlinarith [hp.1, sq_nonneg (p 1)]
  · change |p 1| < 2
    rw [abs_lt]
    constructor <;> nlinarith [hp.1, sq_nonneg (p 0)]

private lemma convex_disk : Convex ℝ {p : R2 | p 0 ^ 2 + p 1 ^ 2 < 1} := by
  intro p hp q hq a b ha hb hab
  simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hp hq ⊢
  have hid : (a * p 0 + b * q 0) ^ 2 + (a * p 1 + b * q 1) ^ 2 =
      a * (p 0 ^ 2 + p 1 ^ 2) + b * (q 0 ^ 2 + q 1 ^ 2) -
        a * b * ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) := by
    have hb' : b = 1 - a := by linarith
    subst hb'
    ring
  rw [hid]
  have h1 : a * (p 0 ^ 2 + p 1 ^ 2) + b * (q 0 ^ 2 + q 1 ^ 2) < 1 := by
    rcases eq_or_lt_of_le ha with rfl | ha'
    · simp at hab; subst hab; linarith
    · nlinarith
  have h2 : 0 ≤ a * b * ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) := by
    positivity
  linarith

private lemma isPreconnected_Uset : IsPreconnected Uset := by
  let U1 : Set R2 := {p | p 0 ^ 2 + p 1 ^ 2 < 1 ∧ p 0 < 0}
  let U2 : Set R2 := {p | p 0 ^ 2 + p 1 ^ 2 < 1 ∧ 0 < p 1}
  let U3 : Set R2 := {p | p 0 ^ 2 + p 1 ^ 2 < 1 ∧ p 1 < 0}
  have hEq : Uset = (U1 ∪ U2) ∪ U3 := by
    ext p
    simp only [Uset, U1, U2, U3, Set.mem_union, Set.mem_setOf_eq]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hx : p 0 < 0
      · exact Or.inl (Or.inl ⟨h1, hx⟩)
      · push Not at hx
        have hy : p 1 ≠ 0 := fun h => h2 ⟨hx, h⟩
        rcases lt_or_gt_of_ne hy with hlt | hgt
        · exact Or.inr ⟨h1, hlt⟩
        · exact Or.inl (Or.inr ⟨h1, hgt⟩)
    · rintro ((⟨h1, hx⟩ | ⟨h1, hy⟩) | ⟨h1, hy⟩)
      · exact ⟨h1, fun ⟨hge, _⟩ => by linarith⟩
      · exact ⟨h1, fun ⟨_, h0⟩ => by linarith⟩
      · exact ⟨h1, fun ⟨_, h0⟩ => by linarith⟩
  have hC1 : Convex ℝ U1 := by
    refine convex_disk.inter (t := {p : R2 | p 0 < 0}) ?_
    intro p hp q hq a b ha hb hab
    change a * p 0 + b * q 0 < 0
    change p 0 < 0 at hp
    change q 0 < 0 at hq
    rcases eq_or_lt_of_le ha with rfl | ha'
    · simp at hab; subst hab; linarith
    · nlinarith
  have hC2 : Convex ℝ U2 := by
    refine convex_disk.inter (t := {p : R2 | 0 < p 1}) ?_
    intro p hp q hq a b ha hb hab
    change 0 < a * p 1 + b * q 1
    change 0 < p 1 at hp
    change 0 < q 1 at hq
    rcases eq_or_lt_of_le ha with rfl | ha'
    · simp at hab; subst hab; linarith
    · nlinarith
  have hC3 : Convex ℝ U3 := by
    refine convex_disk.inter (t := {p : R2 | p 1 < 0}) ?_
    intro p hp q hq a b ha hb hab
    change a * p 1 + b * q 1 < 0
    change p 1 < 0 at hp
    change q 1 < 0 at hq
    rcases eq_or_lt_of_le ha with rfl | ha'
    · simp at hab; subst hab; linarith
    · nlinarith
  rw [hEq]
  have h12 : IsPreconnected (U1 ∪ U2) :=
    hC1.isPreconnected.union ![-1 / 4, 1 / 4]
      (by simp [U1]; norm_num) (by simp [U2]; norm_num) hC2.isPreconnected
  exact h12.union ![-1 / 4, -1 / 4]
    (Or.inl (by simp [U1]; norm_num)) (by simp [U3]; norm_num) hC3.isPreconnected

private lemma continuous_uFun : Continuous uFun := by
  unfold uFun phiFun hFun rFun
  fun_prop

private lemma continuous_LFun : Continuous LFun := by
  unfold LFun hFun rFun
  fun_prop

private lemma zero_on_frontier {p : R2} (hp : p ∈ frontier Uset) :
    uFun p = 0 ∧ LFun p = 0 := by
  have hcl : p 0 ^ 2 + p 1 ^ 2 ≤ 1 := by
    have hclosed : IsClosed {q : R2 | q 0 ^ 2 + q 1 ^ 2 ≤ 1} :=
      isClosed_le (by fun_prop) continuous_const
    have hsub : Uset ⊆ {q : R2 | q 0 ^ 2 + q 1 ^ 2 ≤ 1} := fun q hq => hq.1.le
    exact (hclosed.closure_subset_iff.mpr hsub) hp.1
  have hnotU : p ∉ Uset := by
    rw [frontier, isOpen_Uset.interior_eq] at hp
    exact hp.2
  by_cases hlt : p 0 ^ 2 + p 1 ^ 2 < 1
  · have hcond : 0 ≤ p 0 ∧ p 1 = 0 := by
      by_contra h
      exact hnotU ⟨hlt, h⟩
    obtain ⟨hx, hy⟩ := hcond
    have hh : hFun p = 0 := by
      simp only [hFun, rFun, hy, sq, mul_zero, add_zero, Real.sqrt_mul_self hx, sub_self,
        zero_div, Real.sqrt_zero]
    simp [uFun, LFun, hh]
  · have heq : p 0 ^ 2 + p 1 ^ 2 = 1 := le_antisymm hcl (not_lt.mp hlt)
    have h1 : 1 - p 0 ^ 2 - p 1 ^ 2 = 0 := by linarith
    simp [uFun, phiFun, LFun, h1]

private lemma contDiffOn_uFun : ContDiffOn ℝ 2 uFun Uset := by
  have hr : ContDiffOn ℝ 2 rFun Uset := by
    have hsq : ContDiffOn ℝ 2 (fun p : R2 => p 0 ^ 2 + p 1 ^ 2) Uset := by fun_prop
    exact hsq.sqrt (fun p hp => (sq_pos_of_mem_U hp).ne')
  have hh : ContDiffOn ℝ 2 hFun Uset := by
    have hsub : ContDiffOn ℝ 2 (fun p : R2 => (rFun p - p 0) / 2) Uset :=
      (hr.sub (contDiff_apply ℝ ℝ 0).contDiffOn).div_const 2
    exact hsub.sqrt (fun p hp => by linarith [r_sub_x_pos_of_mem_U hp])
  have hphi : ContDiffOn ℝ 2 phiFun Uset := by
    unfold phiFun; fun_prop
  exact hphi.mul hh

private lemma fderiv_single_eq_deriv {g : R2 → ℝ} {p : R2} (hg : DifferentiableAt ℝ g p)
    (i : Fin 2) {v : ℝ} (hv : HasDerivAt (fun s : ℝ => g (p + s • Pi.single i 1)) v 0) :
    (fderiv ℝ g p) (Pi.single i 1) = v := by
  have hline : HasDerivAt (fun s : ℝ => p + s • Pi.single i (1 : ℝ)) (Pi.single i 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i (1 : ℝ))).const_add p
  have hcomp : HasDerivAt (fun s : ℝ => g (p + s • Pi.single i 1))
      ((fderiv ℝ g p) (Pi.single i 1)) 0 := by
    have hfg : HasFDerivAt g (fderiv ℝ g p) (p + (0 : ℝ) • Pi.single i 1) := by
      simpa using hg.hasFDerivAt
    exact hfg.comp_hasDerivAt 0 hline
  exact hcomp.unique hv

private lemma hasDerivAt_hFun_x {p : R2} (hp : p ∈ Uset) :
    HasDerivAt (fun s : ℝ => hFun (p + s • Pi.single 0 1)) (-hFun p / (2 * rFun p)) 0 := by
  have hrp := rFun_pos_of_mem_U hp
  have hrsq := rFun_sq p
  have hhp := hFun_pos_of_mem_U hp
  have hhsq := hFun_sq_of_mem_U hp
  have hsq_d : HasDerivAt (fun s : ℝ => (p 0 + s) ^ 2 + p 1 ^ 2) (2 * p 0) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => p 0 + s) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (p 0)
    have h2 : HasDerivAt (fun s : ℝ => (p 0 + s) ^ 2) (2 * p 0) 0 := by
      simpa using h1.fun_pow 2
    simpa using h2.add_const (p 1 ^ 2)
  have hr_d : HasDerivAt (fun s : ℝ => Real.sqrt ((p 0 + s) ^ 2 + p 1 ^ 2)) (p 0 / rFun p) 0 := by
    have h := hsq_d.sqrt (by simpa using (sq_pos_of_mem_U hp).ne')
    refine h.congr_deriv ?_
    simp only [add_zero]
    simp only [rFun] at hrp ⊢
    field_simp [hrp.ne']
  have hsub_d : HasDerivAt (fun s : ℝ => (Real.sqrt ((p 0 + s) ^ 2 + p 1 ^ 2) - (p 0 + s)) / 2)
      ((p 0 / rFun p - 1) / 2) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => p 0 + s) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (p 0)
    exact (hr_d.fun_sub h1).div_const 2
  have hh_d := hsub_d.sqrt (by simpa [rFun] using (by linarith [r_sub_x_pos_of_mem_U hp] : (rFun p - p 0) / 2 ≠ 0))
  have hfun : (fun s : ℝ => hFun (p + s • Pi.single 0 1)) =
      fun s => Real.sqrt ((Real.sqrt ((p 0 + s) ^ 2 + p 1 ^ 2) - (p 0 + s)) / 2) := by
    ext s; simp [hFun, rFun]
  rw [hfun]
  refine hh_d.congr_deriv ?_
  simp only [add_zero]
  simp only [hFun, rFun] at hhp hhsq hrp ⊢
  field_simp [hrp.ne', hhp.ne']
  nlinarith [hhsq]

private lemma hasDerivAt_hFun_y {p : R2} (hp : p ∈ Uset) :
    HasDerivAt (fun s : ℝ => hFun (p + s • Pi.single 1 1)) (p 1 / (4 * rFun p * hFun p)) 0 := by
  have hrp := rFun_pos_of_mem_U hp
  have hhp := hFun_pos_of_mem_U hp
  have hsq_d : HasDerivAt (fun s : ℝ => p 0 ^ 2 + (p 1 + s) ^ 2) (2 * p 1) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => p 1 + s) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (p 1)
    have h2 : HasDerivAt (fun s : ℝ => (p 1 + s) ^ 2) (2 * p 1) 0 := by
      simpa using h1.fun_pow 2
    simpa using h2.const_add (p 0 ^ 2)
  have hr_d : HasDerivAt (fun s : ℝ => Real.sqrt (p 0 ^ 2 + (p 1 + s) ^ 2)) (p 1 / rFun p) 0 := by
    have h := hsq_d.sqrt (by simpa using (sq_pos_of_mem_U hp).ne')
    refine h.congr_deriv ?_
    simp only [add_zero]
    simp only [rFun] at hrp ⊢
    field_simp [hrp.ne']
  have hsub_d : HasDerivAt (fun s : ℝ => (Real.sqrt (p 0 ^ 2 + (p 1 + s) ^ 2) - p 0) / 2)
      ((p 1 / rFun p) / 2) 0 := by
    exact (hr_d.sub_const (p 0)).div_const 2
  have hh_d := hsub_d.sqrt (by simpa [rFun] using (by linarith [r_sub_x_pos_of_mem_U hp] : (rFun p - p 0) / 2 ≠ 0))
  have hfun : (fun s : ℝ => hFun (p + s • Pi.single 1 1)) =
      fun s => Real.sqrt ((Real.sqrt (p 0 ^ 2 + (p 1 + s) ^ 2) - p 0) / 2) := by
    ext s; simp [hFun, rFun]
  rw [hfun]
  refine hh_d.congr_deriv ?_
  simp only [add_zero]
  simp only [hFun, rFun] at hhp hrp ⊢
  field_simp [hrp.ne', hhp.ne']
  ring

private lemma fderiv_uFun_0 {p : R2} (hp : p ∈ Uset) :
    (fderiv ℝ uFun p) (Pi.single 0 1) = uxFun p := by
  have hdiff : DifferentiableAt ℝ uFun p :=
    (contDiffOn_uFun.differentiableOn (by norm_num)).differentiableAt (isOpen_Uset.mem_nhds hp)
  apply fderiv_single_eq_deriv hdiff 0
  have hphi_d : HasDerivAt (fun s : ℝ => phiFun (p + s • Pi.single 0 1))
      (-6 * p 0 * (1 - p 0 ^ 2 - p 1 ^ 2) ^ 2) 0 := by
    have hfun : (fun s : ℝ => phiFun (p + s • Pi.single 0 1)) =
        fun s => (1 - (p 0 + s) ^ 2 - p 1 ^ 2) ^ 3 := by
      ext s; simp [phiFun]
    rw [hfun]
    have h1 : HasDerivAt (fun s : ℝ => 1 - (p 0 + s) ^ 2 - p 1 ^ 2) (-2 * p 0) 0 := by
      have ha : HasDerivAt (fun s : ℝ => p 0 + s) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add (p 0)
      have hb : HasDerivAt (fun s : ℝ => (p 0 + s) ^ 2) (2 * p 0) 0 := by
        simpa using ha.fun_pow 2
      exact ((hb.const_sub 1).sub_const (p 1 ^ 2)).congr_deriv (by ring)
    exact (h1.fun_pow 3).congr_deriv (by ring)
  have hmul := hphi_d.fun_mul (hasDerivAt_hFun_x hp)
  simpa [uFun, uxFun] using hmul

private lemma fderiv_uFun_1 {p : R2} (hp : p ∈ Uset) :
    (fderiv ℝ uFun p) (Pi.single 1 1) = uyFun p := by
  have hdiff : DifferentiableAt ℝ uFun p :=
    (contDiffOn_uFun.differentiableOn (by norm_num)).differentiableAt (isOpen_Uset.mem_nhds hp)
  apply fderiv_single_eq_deriv hdiff 1
  have hphi_d : HasDerivAt (fun s : ℝ => phiFun (p + s • Pi.single 1 1))
      (-6 * p 1 * (1 - p 0 ^ 2 - p 1 ^ 2) ^ 2) 0 := by
    have hfun : (fun s : ℝ => phiFun (p + s • Pi.single 1 1)) =
        fun s => (1 - p 0 ^ 2 - (p 1 + s) ^ 2) ^ 3 := by
      ext s; simp [phiFun]
    rw [hfun]
    have h1 : HasDerivAt (fun s : ℝ => 1 - p 0 ^ 2 - (p 1 + s) ^ 2) (-2 * p 1) 0 := by
      have ha : HasDerivAt (fun s : ℝ => p 1 + s) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add (p 1)
      have hb : HasDerivAt (fun s : ℝ => (p 1 + s) ^ 2) (2 * p 1) 0 := by
        simpa using ha.fun_pow 2
      exact (hb.const_sub (1 - p 0 ^ 2)).congr_deriv (by ring)
    exact (h1.fun_pow 3).congr_deriv (by ring)
  have hmul := hphi_d.fun_mul (hasDerivAt_hFun_y hp)
  simpa [uFun, uyFun] using hmul

private lemma laplacian_eq_LFun {p : R2} (hp : p ∈ Uset) :
    LFun p = ∑ i : Fin 2,
      (fderiv ℝ (fun y : R2 => (fderiv ℝ uFun y) (Pi.single i (1 : ℝ))) p)
        (Pi.single i (1 : ℝ)) := by
  have hrp := rFun_pos_of_mem_U hp
  have hrsq := rFun_sq p
  have hhp := hFun_pos_of_mem_U hp
  have hhsq := hFun_sq_of_mem_U hp
  have hr_contDiff : ContDiffOn ℝ 2 rFun Uset :=
    (show ContDiffOn ℝ 2 (fun q : R2 => q 0 ^ 2 + q 1 ^ 2) Uset by fun_prop).sqrt
      (fun q hq => (sq_pos_of_mem_U hq).ne')
  have hh_contDiff : ContDiffOn ℝ 2 hFun Uset :=
    ((hr_contDiff.sub (contDiff_apply ℝ ℝ 0).contDiffOn).div_const 2).sqrt
      (fun q hq => by linarith [r_sub_x_pos_of_mem_U hq])
  have hux_diff : DifferentiableAt ℝ uxFun p := by
    have h1 : ContDiffOn ℝ 1 uxFun Uset := by
      unfold uxFun phiFun
      refine ContDiffOn.add ?_ ?_
      · exact (by fun_prop : ContDiffOn ℝ 1 (fun q : R2 => -6 * q 0 * (1 - q 0 ^ 2 - q 1 ^ 2) ^ 2) Uset).mul
          (hh_contDiff.of_le (by norm_num))
      · refine (by fun_prop : ContDiffOn ℝ 1 (fun q : R2 => (1 - q 0 ^ 2 - q 1 ^ 2) ^ 3) Uset).mul ?_
        exact (hh_contDiff.of_le (by norm_num)).neg.div
          ((contDiffOn_const (c := (2 : ℝ))).mul (hr_contDiff.of_le (by norm_num)))
          (fun q hq => by positivity [rFun_pos_of_mem_U hq])
    exact (h1.differentiableOn (by norm_num)).differentiableAt (isOpen_Uset.mem_nhds hp)
  have huy_diff : DifferentiableAt ℝ uyFun p := by
    have h1 : ContDiffOn ℝ 1 uyFun Uset := by
      unfold uyFun phiFun
      refine ContDiffOn.add ?_ ?_
      · exact (by fun_prop : ContDiffOn ℝ 1 (fun q : R2 => -6 * q 1 * (1 - q 0 ^ 2 - q 1 ^ 2) ^ 2) Uset).mul
          (hh_contDiff.of_le (by norm_num))
      · refine (by fun_prop : ContDiffOn ℝ 1 (fun q : R2 => (1 - q 0 ^ 2 - q 1 ^ 2) ^ 3) Uset).mul ?_
        exact (contDiff_apply ℝ ℝ 1).contDiffOn.div
          (((contDiffOn_const (c := (4 : ℝ))).mul (hr_contDiff.of_le (by norm_num))).mul
            (hh_contDiff.of_le (by norm_num)))
          (fun q hq => by positivity [rFun_pos_of_mem_U hq, hFun_pos_of_mem_U hq])
    exact (h1.differentiableOn (by norm_num)).differentiableAt (isOpen_Uset.mem_nhds hp)
  have heq0 : (fun y : R2 => (fderiv ℝ uFun y) (Pi.single 0 (1 : ℝ))) =ᶠ[nhds p] uxFun := by
    filter_upwards [isOpen_Uset.mem_nhds hp] with q hq
    exact fderiv_uFun_0 hq
  have heq1 : (fun y : R2 => (fderiv ℝ uFun y) (Pi.single 1 (1 : ℝ))) =ᶠ[nhds p] uyFun := by
    filter_upwards [isOpen_Uset.mem_nhds hp] with q hq
    exact fderiv_uFun_1 hq
  rw [Fin.sum_univ_two, heq0.fderiv_eq, heq1.fderiv_eq]
  -- Compute ∂_0 uxFun p
  have hrx : HasDerivAt (fun s : ℝ => rFun (p + s • Pi.single 0 1)) (p 0 / rFun p) 0 := by
    have hfun : (fun s : ℝ => rFun (p + s • Pi.single 0 1)) =
        fun s => Real.sqrt ((p 0 + s) ^ 2 + p 1 ^ 2) := by ext s; simp [rFun]
    rw [hfun]
    have hsq_d : HasDerivAt (fun s : ℝ => (p 0 + s) ^ 2 + p 1 ^ 2) (2 * p 0) 0 := by
      have h1 : HasDerivAt (fun s : ℝ => p 0 + s) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add (p 0)
      simpa using (h1.pow 2).add_const (p 1 ^ 2)
    have h := hsq_d.sqrt (by simpa using (sq_pos_of_mem_U hp).ne')
    convert h using 1
    simp only [rFun]; field_simp [hrp.ne']; ring
  have hry : HasDerivAt (fun s : ℝ => rFun (p + s • Pi.single 1 1)) (p 1 / rFun p) 0 := by
    have hfun : (fun s : ℝ => rFun (p + s • Pi.single 1 1)) =
        fun s => Real.sqrt (p 0 ^ 2 + (p 1 + s) ^ 2) := by ext s; simp [rFun]
    rw [hfun]
    have hsq_d : HasDerivAt (fun s : ℝ => p 0 ^ 2 + (p 1 + s) ^ 2) (2 * p 1) 0 := by
      have h1 : HasDerivAt (fun s : ℝ => p 1 + s) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add (p 1)
      simpa using (h1.pow 2).const_add (p 0 ^ 2)
    have h := hsq_d.sqrt (by simpa using (sq_pos_of_mem_U hp).ne')
    convert h using 1
    simp only [rFun]; field_simp [hrp.ne']; ring
  have hhhx := hasDerivAt_hFun_x hp
  have hhhy := hasDerivAt_hFun_y hp
  have hux_val : (fderiv ℝ uxFun p) (Pi.single 0 1) =
      ((-6 * (1 - p 0 ^ 2 - p 1 ^ 2) ^ 2 + 24 * p 0 ^ 2 * (1 - p 0 ^ 2 - p 1 ^ 2)) * hFun p +
        (-6 * p 0 * (1 - p 0 ^ 2 - p 1 ^ 2) ^ 2) * (-hFun p / (2 * rFun p))) +
      ((-6 * p 0 * (1 - p 0 ^ 2 - p 1 ^ 2) ^ 2) * (-hFun p / (2 * rFun p)) +
        phiFun p * (hFun p * (rFun p + 2 * p 0) / (4 * rFun p ^ 3))) := by
    apply fderiv_single_eq_deriv hux_diff 0
    have hx : HasDerivAt (fun s : ℝ => p 0 + s) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (p 0)
    have h2 : HasDerivAt (fun s : ℝ => 1 - (p 0 + s) ^ 2 - p 1 ^ 2) (-2 * p 0) 0 := by
      have hb : HasDerivAt (fun s : ℝ => (p 0 + s) ^ 2) (2 * p 0) 0 := by
        simpa using hx.fun_pow 2
      exact ((hb.const_sub 1).sub_const (p 1 ^ 2)).congr_deriv (by ring)
    have hA : HasDerivAt (fun s : ℝ => -6 * (p 0 + s) * (1 - (p 0 + s) ^ 2 - p 1 ^ 2) ^ 2)
        (-6 * (1 - p 0 ^ 2 - p 1 ^ 2) ^ 2 + 24 * p 0 ^ 2 * (1 - p 0 ^ 2 - p 1 ^ 2)) 0 := by
      have h1 : HasDerivAt (fun s : ℝ => -6 * (p 0 + s)) (-6) 0 := by
        simpa using hx.const_mul (-6)
      exact (h1.fun_mul (h2.fun_pow 2)).congr_deriv (by ring)
    have hphi_d : HasDerivAt (fun s : ℝ => phiFun (p + s • Pi.single 0 1))
        (-6 * p 0 * (1 - p 0 ^ 2 - p 1 ^ 2) ^ 2) 0 := by
      have hfun : (fun s : ℝ => phiFun (p + s • Pi.single 0 1)) =
          fun s => (1 - (p 0 + s) ^ 2 - p 1 ^ 2) ^ 3 := by ext s; simp [phiFun]
      rw [hfun]
      exact (h2.fun_pow 3).congr_deriv (by ring)
    have hq_d : HasDerivAt (fun s : ℝ => -hFun (p + s • Pi.single 0 1) / (2 * rFun (p + s • Pi.single 0 1)))
        (hFun p * (rFun p + 2 * p 0) / (4 * rFun p ^ 3)) 0 := by
      have hd := (hhhx.fun_neg).fun_div (hrx.const_mul 2) (by simp only [zero_smul, add_zero]; positivity)
      refine hd.congr_deriv ?_
      simp only [zero_smul, add_zero]
      field_simp [hrp.ne']
      ring
    have htot := (hA.fun_mul hhhx).fun_add (hphi_d.fun_mul hq_d)
    have hfun : (fun s : ℝ => uxFun (p + s • Pi.single 0 1)) =
        fun s => -6 * (p 0 + s) * (1 - (p 0 + s) ^ 2 - p 1 ^ 2) ^ 2 * hFun (p + s • Pi.single 0 1) +
          phiFun (p + s • Pi.single 0 1) * (-hFun (p + s • Pi.single 0 1) / (2 * rFun (p + s • Pi.single 0 1))) := by
      ext s; simp [uxFun]
    rw [hfun]
    refine htot.congr_deriv ?_
    simp only [zero_smul, add_zero]
  have huy_val : (fderiv ℝ uyFun p) (Pi.single 1 1) =
      ((-6 * (1 - p 0 ^ 2 - p 1 ^ 2) ^ 2 + 24 * p 1 ^ 2 * (1 - p 0 ^ 2 - p 1 ^ 2)) * hFun p +
        (-6 * p 1 * (1 - p 0 ^ 2 - p 1 ^ 2) ^ 2) * (p 1 / (4 * rFun p * hFun p))) +
      ((-6 * p 1 * (1 - p 0 ^ 2 - p 1 ^ 2) ^ 2) * (p 1 / (4 * rFun p * hFun p)) +
        phiFun p * (-hFun p * (rFun p + 2 * p 0) / (4 * rFun p ^ 3))) := by
    apply fderiv_single_eq_deriv huy_diff 1
    have hy : HasDerivAt (fun s : ℝ => p 1 + s) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (p 1)
    have h2 : HasDerivAt (fun s : ℝ => 1 - p 0 ^ 2 - (p 1 + s) ^ 2) (-2 * p 1) 0 := by
      have hb : HasDerivAt (fun s : ℝ => (p 1 + s) ^ 2) (2 * p 1) 0 := by
        simpa using hy.fun_pow 2
      exact (hb.const_sub (1 - p 0 ^ 2)).congr_deriv (by ring)
    have hA : HasDerivAt (fun s : ℝ => -6 * (p 1 + s) * (1 - p 0 ^ 2 - (p 1 + s) ^ 2) ^ 2)
        (-6 * (1 - p 0 ^ 2 - p 1 ^ 2) ^ 2 + 24 * p 1 ^ 2 * (1 - p 0 ^ 2 - p 1 ^ 2)) 0 := by
      have h1 : HasDerivAt (fun s : ℝ => -6 * (p 1 + s)) (-6) 0 := by
        simpa using hy.const_mul (-6)
      exact (h1.fun_mul (h2.fun_pow 2)).congr_deriv (by ring)
    have hphi_d : HasDerivAt (fun s : ℝ => phiFun (p + s • Pi.single 1 1))
        (-6 * p 1 * (1 - p 0 ^ 2 - p 1 ^ 2) ^ 2) 0 := by
      have hfun : (fun s : ℝ => phiFun (p + s • Pi.single 1 1)) =
          fun s => (1 - p 0 ^ 2 - (p 1 + s) ^ 2) ^ 3 := by ext s; simp [phiFun]
      rw [hfun]
      exact (h2.fun_pow 3).congr_deriv (by ring)
    have hq_d : HasDerivAt (fun s : ℝ => (p 1 + s) / (4 * rFun (p + s • Pi.single 1 1) * hFun (p + s • Pi.single 1 1)))
        (-hFun p * (rFun p + 2 * p 0) / (4 * rFun p ^ 3)) 0 := by
      have hden : HasDerivAt (fun s : ℝ => 4 * rFun (p + s • Pi.single 1 1) * hFun (p + s • Pi.single 1 1))
          (4 * (p 1 / rFun p) * hFun p + 4 * rFun p * (p 1 / (4 * rFun p * hFun p))) 0 := by
        simpa using (hry.const_mul 4).fun_mul hhhy
      have hd := hy.fun_div hden (by simp only [zero_smul, add_zero]; positivity)
      refine hd.congr_deriv ?_
      simp only [zero_smul, add_zero]
      field_simp [hrp.ne', hhp.ne']
      have hy2 : p 1 ^ 2 = rFun p ^ 2 - p 0 ^ 2 := by linarith [hrsq]
      have hh4 : hFun p ^ 4 = ((rFun p - p 0) / 2) ^ 2 := by
        rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hhsq]
      rw [hh4, hhsq, hy2]
      ring
    have htot := (hA.fun_mul hhhy).fun_add (hphi_d.fun_mul hq_d)
    have hfun : (fun s : ℝ => uyFun (p + s • Pi.single 1 1)) =
        fun s => -6 * (p 1 + s) * (1 - p 0 ^ 2 - (p 1 + s) ^ 2) ^ 2 * hFun (p + s • Pi.single 1 1) +
          phiFun (p + s • Pi.single 1 1) * ((p 1 + s) / (4 * rFun (p + s • Pi.single 1 1) * hFun (p + s • Pi.single 1 1))) := by
      ext s; simp [uyFun]
    rw [hfun]
    refine htot.congr_deriv ?_
    simp only [zero_smul, add_zero]
  rw [hux_val, huy_val]
  unfold LFun
  field_simp [hrp.ne', hhp.ne']
  have hy2 : p 1 ^ 2 = rFun p ^ 2 - p 0 ^ 2 := by linarith [hrsq]
  rw [hhsq, hy2]
  ring

end OMA.P_mo_206296

open Filter Topology OMA.P_mo_206296 in
theorem OMA.solution : type_of% @OMA.S_mo_206296.main := by
  intro hall
  obtain ⟨D, hD_cont, hD_eq⟩ :=
    hall 2 Uset uFun LFun isPreconnected_Uset isOpen_Uset isBounded_Uset
      continuous_uFun.continuousOn contDiffOn_uFun continuous_LFun.continuousOn
      (fun p hp => laplacian_eq_LFun hp) (fun p hp => zero_on_frontier hp)
  let seq : ℕ → Fin 2 → ℝ := fun k => ![-(1 / ((k : ℝ) + 2)), 0]
  have hseq_mem : ∀ k : ℕ, seq k ∈ Uset := by
    intro k
    have hk : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have ht : 0 < 1 / ((k : ℝ) + 2) := by positivity
    have ht1 : 1 / ((k : ℝ) + 2) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    refine ⟨?_, ?_⟩
    · simp only [seq, Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith
    · simp only [seq, Matrix.cons_val_zero, Matrix.cons_val_one, not_and]
      intro hle _
      linarith
  have hseq_tendsto : Tendsto seq atTop (𝓝 (0 : Fin 2 → ℝ)) := by
    rw [tendsto_pi_nhds]
    intro i
    fin_cases i
    · simp only [seq, Pi.zero_apply, Matrix.cons_val_zero]
      have h0 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) := by
        have hc := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
        refine hc.congr fun k => ?_
        simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
        ring
      simpa using h0.neg
    · simp [seq]
  have hzero_cl : (0 : Fin 2 → ℝ) ∈ closure Uset :=
    mem_closure_of_tendsto hseq_tendsto (Eventually.of_forall hseq_mem)
  have hD_tendsto : Tendsto (fun k : ℕ => (D (seq k)) (Pi.single 0 (1 : ℝ))) atTop
      (𝓝 ((D 0) (Pi.single 0 (1 : ℝ)))) := by
    have h1 : Tendsto (fun k : ℕ => D (seq k)) atTop (𝓝 (D 0)) :=
      (hD_cont 0 hzero_cl).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_tendsto
          (Eventually.of_forall fun k => subset_closure (hseq_mem k)))
    exact ((ContinuousLinearMap.apply ℝ ℝ (Pi.single 0 (1 : ℝ))).continuous.tendsto (D 0)).comp h1
  have hval : ∀ k : ℕ,
      (D (seq k)) (Pi.single 0 (1 : ℝ)) ≤ 3 - (27 / 128 : ℝ) * Real.sqrt ((k : ℝ) + 2) := by
    intro k
    rw [hD_eq (seq k) (hseq_mem k), fderiv_uFun_0 (hseq_mem k)]
    set t : ℝ := 1 / ((k : ℝ) + 2)
    have ht_pos : 0 < t := by positivity
    have ht_le : t ≤ 1 / 2 := by
      simp only [t]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hr : rFun (seq k) = t := by
      simp only [rFun, seq, Matrix.cons_val_zero, Matrix.cons_val_one,
        neg_sq, zero_pow (by norm_num : 2 ≠ 0), add_zero]
      exact Real.sqrt_sq ht_pos.le
    have hh : hFun (seq k) = Real.sqrt t := by
      simp only [hFun, hr, seq, Matrix.cons_val_zero]
      congr 1; ring
    have hrt_inv : Real.sqrt t / (2 * t) = Real.sqrt ((k : ℝ) + 2) / 2 := by
      have h1 : Real.sqrt t = 1 / Real.sqrt ((k : ℝ) + 2) := by
        simp only [t, Real.sqrt_div zero_le_one, Real.sqrt_one]
      have h2 : Real.sqrt ((k : ℝ) + 2) ^ 2 = (k : ℝ) + 2 := Real.sq_sqrt (by positivity)
      have hne : Real.sqrt ((k : ℝ) + 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      rw [h1]
      simp only [t]
      field_simp [hne]
      linarith [h2]
    have hux : uxFun (seq k) =
        6 * t * (1 - t ^ 2) ^ 2 * Real.sqrt t -
          (1 - t ^ 2) ^ 3 * (Real.sqrt ((k : ℝ) + 2) / 2) := by
      simp only [uxFun, phiFun, hr, hh, seq, Matrix.cons_val_zero, Matrix.cons_val_one,
        neg_sq, zero_pow (by norm_num : 2 ≠ 0), sub_zero]
      rw [← hrt_inv]
      ring
    rw [hux]
    have h1mt2 : 3 / 4 ≤ 1 - t ^ 2 := by nlinarith
    have h1mt2_le : 1 - t ^ 2 ≤ 1 := by nlinarith
    have hrt_le : Real.sqrt t ≤ 1 := by
      rw [Real.sqrt_le_one]; linarith
    have hterm1 : 6 * t * (1 - t ^ 2) ^ 2 * Real.sqrt t ≤ 3 := by
      have ha : 0 ≤ (1 - t ^ 2) ^ 2 := sq_nonneg _
      have hb : (1 - t ^ 2) ^ 2 ≤ 1 := by nlinarith
      have hc : 0 ≤ 6 * t * (1 - t ^ 2) ^ 2 := by positivity
      have hd : 6 * t * (1 - t ^ 2) ^ 2 ≤ 3 := by nlinarith
      nlinarith [Real.sqrt_nonneg t]
    have hterm2 : (27 / 64 : ℝ) ≤ (1 - t ^ 2) ^ 3 := by nlinarith
    have hrt_nn : 0 ≤ Real.sqrt ((k : ℝ) + 2) := Real.sqrt_nonneg _
    nlinarith
  have hbdd := hD_tendsto.isBoundedUnder_ge
  obtain ⟨M, hM⟩ := hbdd
  rw [Filter.eventually_map, Filter.eventually_atTop] at hM
  obtain ⟨N, hN⟩ := hM
  let K : ℕ := max N (Nat.ceil ((max (3 - M) 0 * (128 / 27 : ℝ)) ^ 2) + 1)
  have hK1 : M ≤ (D (seq K)) (Pi.single 0 (1 : ℝ)) := hN K (le_max_left _ _)
  have hK2 := hval K
  have hK_big : (max (3 - M) 0 * (128 / 27 : ℝ)) ^ 2 < (K : ℝ) + 2 := by
    have h1 : (Nat.ceil ((max (3 - M) 0 * (128 / 27 : ℝ)) ^ 2) : ℝ) + 1 ≤ (K : ℝ) := by
      exact_mod_cast le_max_right N _
    have h2 := Nat.le_ceil ((max (3 - M) 0 * (128 / 27 : ℝ)) ^ 2)
    linarith
  have hsqrt_big : max (3 - M) 0 * (128 / 27 : ℝ) < Real.sqrt ((K : ℝ) + 2) := by
    have hnn : 0 ≤ max (3 - M) 0 * (128 / 27 : ℝ) := by positivity
    rw [← Real.sqrt_sq hnn]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hK_big
  have hmax : 3 - M ≤ max (3 - M) 0 := le_max_left _ _
  nlinarith
