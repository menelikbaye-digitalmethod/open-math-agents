import OMAStatements.S_mo_14998
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Set Filter Topology
open scoped ComplexConjugate

namespace OMA.S_mo_14998

noncomputable section

private def angles (n : ℕ) : ℝ :=
  let q : ℝ := ((Encodable.decode (α := ℚ) n).getD 0 : ℚ)
  if -Real.pi < q ∧ q < Real.pi then q else 0

private lemma angles_mem (n : ℕ) : angles n ∈ Ioo (-Real.pi) Real.pi := by
  dsimp only [angles]
  split_ifs with h
  · exact h
  · exact ⟨by linarith [Real.pi_pos], Real.pi_pos⟩

private def root (n : ℕ) : ℂ := Complex.exp ((angles n : ℂ) * Complex.I)

private lemma norm_root (n : ℕ) : ‖root n‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private lemma root_ne (n : ℕ) : root n ≠ -1 := by
  intro h
  have h' : Complex.exp ((angles n : ℂ) * Complex.I) =
      Complex.exp ((Real.pi : ℂ) * Complex.I) := by simpa [root, Complex.exp_pi_mul_I] using h
  have e := Complex.exp_inj_of_neg_pi_lt_of_le_pi (x := (angles n : ℂ) * Complex.I)
    (y := (Real.pi : ℂ) * Complex.I)
    (by simpa using (angles_mem n).1) (by simpa using (angles_mem n).2.le)
    (by simpa using (show -Real.pi < Real.pi by linarith [Real.pi_pos])) (by simp) h'
  exact (ne_of_lt (angles_mem n).2) (by simpa using congrArg Complex.im e)

private lemma root_in_open {U : Set ℂ} (hU : IsOpen U) {z : ℂ} (hz : z ∈ U)
    (hn : ‖z‖ = 1) : ∃ n, root n ∈ U := by
  let f : ℝ → ℂ := fun t => Complex.exp ((t : ℂ) * Complex.I)
  have hf : Continuous f := by fun_prop
  have ha : Complex.arg z ∈ closure (Ioo (-Real.pi) Real.pi) := by
    rw [closure_Ioo (ne_of_lt (by linarith [Real.pi_pos] : -Real.pi < Real.pi))]
    exact ⟨(Complex.neg_pi_lt_arg z).le, Complex.arg_le_pi z⟩
  have he : f (Complex.arg z) = z := by
    simpa [f, hn] using Complex.norm_mul_exp_arg_mul_I z
  obtain ⟨t, htU, htI⟩ := (mem_closure_iff.mp ha) (f ⁻¹' U) (hU.preimage hf)
    (show f (Complex.arg z) ∈ U by rwa [he])
  have hd : Dense (range ((↑) : ℚ → ℝ)) := Rat.denseRange_cast
  obtain ⟨_, ⟨hqU, hqI⟩, ⟨q, rfl⟩⟩ := hd.inter_open_nonempty
    (f ⁻¹' U ∩ Ioo (-Real.pi) Real.pi) ((hU.preimage hf).inter isOpen_Ioo)
    ⟨t, htU, htI⟩
  use Encodable.encode q
  simpa [root, angles, Encodable.encodek, (show -(Real.pi) < (q : ℝ) ∧ (q : ℝ) < Real.pi from hqI), f] using hqU

private def weight (n : ℕ) : ℝ := (1 / 2) ^ n

private lemma weight_pos (n : ℕ) : 0 < weight n := by
  unfold weight
  positivity

private lemma summable_weight : Summable weight := summable_geometric_of_lt_one (by norm_num)
  (by norm_num)

private def denominator (n : ℕ) (z : ℂ) : ℂ := 1 - conj (root n) * z

private lemma re_denominator_pos (n : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    0 < (denominator n z).re := by
  have h := Complex.re_le_norm (conj (root n) * z)
  rw [norm_mul, Complex.norm_conj, norm_root, one_mul] at h
  simp only [denominator, Complex.sub_re, Complex.one_re]
  linarith

private lemma denominator_ne (n : ℕ) {z : ℂ} (hz : ‖z‖ < 1) : denominator n z ≠ 0 := by
  intro h
  simpa [h] using re_denominator_pos n hz

private def term (n : ℕ) (z : ℂ) : ℂ := (weight n : ℂ) / denominator n z

private lemma norm_term_le (n : ℕ) {r : ℝ} (hr : r < 1) {z : ℂ} (hz : ‖z‖ ≤ r) :
    ‖term n z‖ ≤ weight n / (1-r) := by
  have h := norm_sub_norm_le (1 : ℂ) (conj (root n) * z)
  rw [norm_one, norm_mul, Complex.norm_conj, norm_root, one_mul] at h
  rw [term, norm_div, Complex.norm_real, Real.norm_of_nonneg (weight_pos n).le]
  exact div_le_div_of_nonneg_left (weight_pos n).le (by linarith) (by simpa [denominator] using
    (show 1-r ≤ ‖1 - conj (root n) * z‖ by linarith))

private lemma re_term_pos (n : ℕ) {z : ℂ} (hz : ‖z‖ < 1) : 0 < (term n z).re := by
  rw [term, div_eq_mul_inv, Complex.re_ofReal_mul, Complex.inv_re]
  exact mul_pos (weight_pos n) (div_pos (re_denominator_pos n hz)
    (Complex.normSq_pos.mpr (denominator_ne n hz)))

/-- A holomorphic series with positive real parts and dense boundary singularities. -/
private def boundarySeries (z : ℂ) : ℂ := ∑' n, term n z

private lemma re_term_le_series (n : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    (term n z).re ≤ (boundarySeries z).re := by
  have hs : Summable (fun n => term n z) :=
    (summable_weight.div_const (1 - ‖z‖)).of_norm_bounded fun n => norm_term_le n hz le_rfl
  have hr := Complex.hasSum_re hs.hasSum
  change (term n z).re ≤ (∑' i, term i z).re
  rw [← hr.tsum_eq]
  exact hr.summable.le_tsum n fun i _ => (re_term_pos i hz).le

private lemma analytic_series {z : ℂ} (hz : ‖z‖ < 1) : AnalyticAt ℂ boundarySeries z := by
  obtain ⟨r, hzr, hr⟩ := exists_between hz
  let D := Metric.ball (0 : ℂ) r
  have hd : DifferentiableOn ℂ boundarySeries D := by
    apply Complex.differentiableOn_tsum_of_summable_norm (summable_weight.div_const (1-r))
    · intro n w hw
      have hwr : ‖w‖ < r := by simpa [D, Metric.mem_ball, dist_zero_right] using hw
      have hn := denominator_ne n (hwr.trans hr)
      unfold term denominator at *
      have hd₁ : DifferentiableAt ℂ (fun _ : ℂ => (weight n : ℂ)) w := by fun_prop
      exact (hd₁.div (by fun_prop) hn).differentiableWithinAt
    · exact Metric.isOpen_ball
    · intro n w hw
      have hwr : ‖w‖ < r := by simpa [D, Metric.mem_ball, dist_zero_right] using hw
      exact norm_term_le n hr hwr.le
  exact hd.analyticOnNhd Metric.isOpen_ball z
    (show z ∈ D by simpa [D, Metric.mem_ball, dist_zero_right] using hzr)

private def affine (a b z : ℂ) : ℂ := a * z + b

private lemma continuous_affine (a b : ℂ) : Continuous (affine a b) := by
  unfold affine
  fun_prop

private lemma analytic_affine (a b z : ℂ) : AnalyticAt ℂ (affine a b) z := by
  unfold affine
  fun_prop

private lemma affine_combo (a b x y : ℂ) (s t : ℝ) (hst : s + t = 1) :
    affine a b (s • x + t • y) = s • affine a b x + t • affine a b y := by
  simp only [affine, Complex.real_smul]
  have hcast : (s : ℂ) + (t : ℂ) = 1 := by exact_mod_cast hst
  linear_combination -b * hcast

private def affineDisk (a b : ℂ) : Set ℂ := {z | ‖affine a b z‖ < 1}

private lemma isOpen_affineDisk (a b : ℂ) : IsOpen (affineDisk a b) :=
  isOpen_lt (continuous_affine a b).norm continuous_const

private lemma convex_affineDisk (a b : ℂ) : Convex ℝ (affineDisk a b) := by
  intro x hx y hy s t hs ht hst
  change ‖affine a b (s • x + t • y)‖ < 1
  rw [affine_combo a b x y s t hst]
  have H := (convex_ball (0 : ℂ) 1)
    (show affine a b x ∈ Metric.ball 0 1 by simpa [affineDisk, Metric.mem_ball, dist_zero_right] using hx)
    (show affine a b y ∈ Metric.ball 0 1 by simpa [affineDisk, Metric.mem_ball, dist_zero_right] using hy)
    (a := s) (b := t) hs ht hst
  simpa [Metric.mem_ball, dist_zero_right] using H

private def exponentialRelation {E : Type*} (P L f : E → ℂ) (x : E) : Prop :=
  Complex.exp (f x - boundarySeries (P x)) = L x

private lemma affine_ball_image_open {a b : ℂ} (ha : a ≠ 0) {B : Set ℂ} (hB : IsOpen B) :
    IsOpen (affine a b '' B) := by
  have he : affine a b '' B = (fun w : ℂ => (w - b) / a) ⁻¹' B := by
    ext t
    simp only [mem_image, mem_preimage]
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa [affine, mul_comm a x, ha] using hx
    · intro ht
      use (t - b) / a, ht
      unfold affine
      field_simp [ha]
      ring
  rw [he]
  exact hB.preimage (by fun_prop)

private lemma denominator_on_radius (n : ℕ) (z : ℂ) (s : ℝ) :
    denominator n ((1 - s) • root n + s • z) = (s : ℂ) * denominator n z := by
  have h : conj (root n) * root n = 1 := by
    rw [mul_comm, Complex.mul_conj, ← Complex.sq_norm, norm_root]
    norm_num
  simp only [denominator, Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]
  linear_combination ((s : ℂ) - 1) * h

private lemma obstruction {a b : ℂ} {B : Set ℂ} (hB : Convex ℝ B)
    {f L : ℂ → ℂ} {x y : ℂ} (hx : x ∈ B) (hy : y ∈ B)
    (hxD : x ∈ affineDisk a b) {n : ℕ} (hyP : affine a b y = root n)
    (hf : ContinuousAt f y) (hL : ContinuousAt L y) (hLy : L y ≠ 0)
    (heq : ∀ z ∈ B ∩ affineDisk a b, exponentialRelation (affine a b) L f z) : False := by
  let path : ℝ → ℂ := fun s => (1 - s) • y + s • x
  have hpath : Continuous path := by unfold path; fun_prop
  have hpath0 : path 0 = y := by simp [path]
  have ht : Tendsto path (𝓝[>] (0 : ℝ)) (𝓝 y) := by
    rw [← hpath0]
    exact (hpath.continuousAt (x := (0 : ℝ))).mono_left nhdsWithin_le_nhds
  have htval : Tendsto (fun s => s * ((f (path s)).re - Real.log ‖L (path s)‖))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h1 : Tendsto (fun s => (f (path s)).re) (𝓝[>] (0 : ℝ)) (𝓝 (f y).re) :=
      Complex.continuous_re.continuousAt.tendsto.comp (hf.tendsto.comp ht)
    have h2 : Tendsto (fun s => Real.log ‖L (path s)‖) (𝓝[>] (0 : ℝ))
        (𝓝 (Real.log ‖L y‖)) :=
      (Real.continuousAt_log (norm_ne_zero_iff.mpr hLy)).tendsto.comp (hL.norm.tendsto.comp ht)
    have hid : Tendsto (fun s : ℝ => s) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [zero_mul] using hid.mul (h1.sub h2)
  have hle : ∀ᶠ s in 𝓝[>] (0 : ℝ), (term n (affine a b x)).re ≤
      s * ((f (path s)).re - Real.log ‖L (path s)‖) := by
    have hsmall : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), s ∈ Ioo 0 1 := by
      exact Ioo_mem_nhdsGT (by norm_num)
    filter_upwards [hsmall] with s hs
    have hpB : path s ∈ B := hB hy hx (a := 1-s) (b := s) (by linarith [hs.2]) hs.1.le (by ring)
    have hpA : affine a b (path s) = (1-s) • root n + s • affine a b x := by
      unfold path
      rw [affine_combo a b y x (1-s) s (by ring), hyP]
    have hpD : path s ∈ affineDisk a b := by
      change ‖affine a b (path s)‖ < 1
      rw [hpA]
      refine (norm_add_le _ _).trans_lt ?_
      rw [norm_smul, norm_smul, norm_root, Real.norm_of_nonneg (by linarith [hs.2]),
        Real.norm_of_nonneg hs.1.le, mul_one]
      exact (show 1 - s + s * ‖affine a b x‖ < 1 by
        have h := mul_lt_mul_of_pos_left hxD hs.1
        linarith)
    have hpDen : denominator n (affine a b (path s)) = (s : ℂ) * denominator n (affine a b x) := by
      rw [hpA, denominator_on_radius]
    have hsC : (s : ℂ) ≠ 0 := by exact_mod_cast hs.1.ne'
    have hterm : (s : ℂ) * term n (affine a b (path s)) = term n (affine a b x) := by
      simp only [term, hpDen]
      field_simp [hsC, denominator_ne n hxD]
    have htermR : s * (term n (affine a b (path s))).re = (term n (affine a b x)).re := by
      simpa only [Complex.re_ofReal_mul] using congrArg Complex.re hterm
    have he : ‖Complex.exp (f (path s) - boundarySeries (affine a b (path s)))‖ =
        ‖L (path s)‖ := congrArg norm (heq _ ⟨hpB, hpD⟩)
    simp only [Complex.norm_exp, Complex.sub_re] at he
    have hlog := congrArg Real.log he
    rw [Real.log_exp] at hlog
    have hrewrite : (boundarySeries (affine a b (path s))).re =
        (f (path s)).re - Real.log ‖L (path s)‖ := by linarith
    rw [← hrewrite, ← htermR]
    exact mul_le_mul_of_nonneg_left (re_term_le_series n hpD) hs.1.le
  exact (re_term_pos n hxD).not_ge (le_of_tendsto_of_tendsto tendsto_const_nhds htval hle)

private lemma affine_disk_contains_ball {a b : ℂ} (ha : a ≠ 0) {f L : ℂ → ℂ}
    (hL : ∀ z, AnalyticAt ℂ L z) (hLroot : ∀ n z, affine a b z = root n → L z ≠ 0)
    {c x : ℂ} {r : ℝ} (hx : x ∈ Metric.ball c r) (hxD : x ∈ affineDisk a b)
    (hf : AnalyticOnNhd ℂ f (Metric.ball c r))
    (hexp : ∀ᶠ z in 𝓝 x, exponentialRelation (affine a b) L f z) :
    Metric.ball c r ⊆ affineDisk a b := by
  let B := Metric.ball c r
  have hBc : Convex ℝ B := convex_ball _ _
  intro z hz
  by_contra! hzD
  have hxlt : ‖affine a b x‖ < 1 := hxD
  have hzle : 1 ≤ ‖affine a b z‖ := le_of_not_gt hzD
  have hy : (1 : ℝ) ∈ (fun z => ‖affine a b z‖) '' B := by
    exact hBc.isPreconnected.intermediate_value hx hz
      (continuous_affine a b).norm.continuousOn ⟨hxlt.le, hzle⟩
  obtain ⟨q, hq, hqone⟩ := hy
  obtain ⟨n, y, hyB, hyP⟩ := root_in_open (affine_ball_image_open ha Metric.isOpen_ball)
    ⟨q, hq, rfl⟩ hqone
  apply obstruction hBc hx hyB hxD hyP (hf y hyB).continuousAt (hL y).continuousAt
    (hLroot n y hyP)
  have hpre := (hBc.inter (convex_affineDisk a b)).isPreconnected
  have hA : AnalyticOnNhd ℂ
      (fun z => Complex.exp (f z - boundarySeries (affine a b z))) (B ∩ affineDisk a b) := by
    intro z hz
    exact ((hf z hz.1).sub ((analytic_series hz.2).comp (analytic_affine a b z))).cexp
  exact hA.eqOn_of_preconnected_of_eventuallyEq (fun z _ => hL z) hpre ⟨hx, hxD⟩ hexp

private lemma exp_germ_unique {E : Type*} [TopologicalSpace E] {f g S L : E → ℂ} {x : E}
    (hf : ContinuousAt f x) (hg : ContinuousAt g x) (hx : f x = g x)
    (hfe : ∀ᶠ y in 𝓝 x, Complex.exp (f y - S y) = L y)
    (hge : ∀ᶠ y in 𝓝 x, Complex.exp (g y - S y) = L y) : f =ᶠ[𝓝 x] g := by
  have hcont : ContinuousAt (fun y => (f y - g y).im) x :=
    Complex.continuous_im.continuousAt.comp (hf.sub hg)
  have hnear : ∀ᶠ y in 𝓝 x, (f y - g y).im ∈ Ioo (-Real.pi) Real.pi :=
    hcont.eventually_mem (isOpen_Ioo.mem_nhds (by simpa [hx] using
      (show (0 : ℝ) ∈ Ioo (-Real.pi) Real.pi from ⟨by linarith [Real.pi_pos], Real.pi_pos⟩)))
  filter_upwards [hfe, hge, hnear] with y hyf hyg hyπ
  have h : Complex.exp (f y - g y) = 1 := by
    have hne : L y ≠ 0 := by rw [← hyg]; exact Complex.exp_ne_zero _
    rw [show f y - g y = (f y - S y) - (g y - S y) by ring, Complex.exp_sub, hyf, hyg,
      div_self hne]
  apply sub_eq_zero.mp
  rw [← Complex.log_exp hyπ.1 hyπ.2.le, h, Complex.log_one]

private abbrev Plane := Fin 2 → ℂ

private def coord (i : Fin 2) (p : Plane) : ℂ := p i

private lemma analytic_coord (i : Fin 2) (p : Plane) : AnalyticAt ℂ (coord i) p :=
  (ContinuousLinearMap.proj i : Plane →L[ℂ] ℂ).analyticAt _

private def productOffset (p : Plane) : ℂ := p 0 * p 1 - 1

private lemma analytic_productOffset (p : Plane) : AnalyticAt ℂ productOffset p :=
  ((analytic_coord 0 p).mul (analytic_coord 1 p)).sub analyticAt_const

private def domain : Set Plane := {p | ‖productOffset p‖ < 1}

private lemma open_domain : IsOpen domain := by
  apply isOpen_lt _ continuous_const
  unfold productOffset
  fun_prop

private lemma nonzero_coord {p : Plane} (hp : p ∈ domain) (i : Fin 2) : p i ≠ 0 := by
  fin_cases i
  · change p 0 ≠ 0
    intro hz
    norm_num [domain, productOffset, hz] at hp
  · change p 1 ≠ 0
    intro hz
    norm_num [domain, productOffset, hz] at hp

private def line (p : Plane) (i : Fin 2) (z : ℂ) : Plane := Function.update p i z

private lemma line_origin (p : Plane) (i : Fin 2) : line p i (p i) = p := by
  simp [line]

private lemma analytic_line (p : Plane) (i : Fin 2) (z : ℂ) : AnalyticAt ℂ (line p i) z := by
  change AnalyticAt ℂ (fun x j => line p i x j) z
  apply AnalyticAt.pi
  intro j
  by_cases h : j = i
  · subst j
    simp only [line, Function.update_self]
    exact (ContinuousLinearMap.id ℂ ℂ).analyticAt z
  · simpa [line, Function.update_of_ne h] using
      (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => p j) z)

private def slope (p : Plane) (i : Fin 2) : ℂ := if i = 0 then p 1 else p 0

private lemma slope_ne {p : Plane} (hp : p ∈ domain) (i : Fin 2) : slope p i ≠ 0 := by
  fin_cases i <;> simp [slope, nonzero_coord hp]

private lemma productOffset_line (p : Plane) (i : Fin 2) (z : ℂ) :
    productOffset (line p i z) = affine (slope p i) (-1) z := by
  fin_cases i <;> simp [productOffset, line, slope, affine, mul_comm, sub_eq_add_neg,
    Function.update_of_ne]

private def lineCoord (p : Plane) (i : Fin 2) (z : ℂ) : ℂ := coord 0 (line p i z)

private lemma analytic_lineCoord (p : Plane) (i : Fin 2) (z : ℂ) :
    AnalyticAt ℂ (lineCoord p i) z :=
  (analytic_coord 0 (line p i z)).comp (analytic_line p i z)

private lemma lineCoord_ne_at_root (p : Plane) (i : Fin 2)
    (n : ℕ) (z : ℂ) (hz : affine (slope p i) (-1) z = root n) : lineCoord p i z ≠ 0 := by
  intro he
  have h := (productOffset_line p i z).trans hz
  have ht : productOffset (line p i z) = -1 := by
    change (line p i z) 0 = 0 at he
    simp [productOffset, he]
  exact root_ne n (h.symm.trans ht)

private lemma line_ball {p c : Plane} {r : ℝ} (hp : p ∈ Metric.ball c r) (i : Fin 2) (z : ℂ) :
    line p i z ∈ Metric.ball c r ↔ z ∈ Metric.ball (c i) r := by
  have hr := (dist_nonneg.trans_lt hp : 0 < r)
  simp only [Metric.mem_ball, dist_pi_lt_iff hr] at hp ⊢
  constructor
  · intro h
    simpa [line] using h i
  · intro h j
    by_cases hji : j = i
    · subst j
      simpa [line] using h
    · simpa [line, Function.update_of_ne hji] using hp j

private lemma joint_exp_analytic {B : Set Plane} {f : Plane → ℂ}
    (hf : AnalyticOnNhd ℂ f B) {x : Plane} (hxB : x ∈ B) (hxD : x ∈ domain) :
    AnalyticAt ℂ (fun y => Complex.exp (f y - boundarySeries (productOffset y))) x :=
  ((hf x hxB).sub ((analytic_series hxD).comp (analytic_productOffset x))).cexp

/-- A continuation chart cannot leave the domain along a coordinate disk. -/
private lemma along_line {c p : Plane} {f : Plane → ℂ} {r : ℝ}
    (hp : p ∈ Metric.ball c r) (hpD : p ∈ domain) (hf : AnalyticOnNhd ℂ f (Metric.ball c r))
    (he : ∀ᶠ q in 𝓝 p, exponentialRelation productOffset (coord 0) f q)
    (i : Fin 2) {z : ℂ} (hz : z ∈ Metric.ball (c i) r) :
    line p i z ∈ domain ∧
    ∀ᶠ q in 𝓝 (line p i z), exponentialRelation productOffset (coord 0) f q := by
  have hseed : p i ∈ affineDisk (slope p i) (-1) := by
    have h := productOffset_line p i (p i)
    rw [line_origin] at h
    simpa [affineDisk, ← h, domain] using hpD
  have hB : Metric.ball (c i) r ⊆ affineDisk (slope p i) (-1) := by
    apply affine_disk_contains_ball (L := lineCoord p i) (f := f ∘ line p i)
      (slope_ne hpD i) (analytic_lineCoord p i) (lineCoord_ne_at_root p i)
      ((line_ball hp i _).mp (by rwa [line_origin])) hseed
    · intro w hw
      exact (hf _ ((line_ball hp i w).mpr hw)).comp (analytic_line p i w)
    · have ht := (analytic_line p i (p i)).continuousAt.tendsto
      rw [line_origin] at ht
      filter_upwards [ht.eventually he] with w hw
      simpa [exponentialRelation, productOffset_line, lineCoord] using hw
  have hsubset : line p i '' Metric.ball (c i) r ⊆ Metric.ball c r ∩ domain := by
    rintro q ⟨w, hw, rfl⟩
    exact ⟨(line_ball hp i w).mpr hw, by simpa [affineDisk, domain, productOffset_line] using hB hw⟩
  let C := connectedComponentIn (Metric.ball c r ∩ domain) p
  have hCp : p ∈ C := mem_connectedComponentIn ⟨hp, hpD⟩
  have hCopen : IsOpen C := (Metric.isOpen_ball.inter open_domain).connectedComponentIn
  have hpimage : p ∈ line p i '' Metric.ball (c i) r :=
    ⟨p i, (line_ball hp i _).mp (by rwa [line_origin]), line_origin p i⟩
  have hi : IsPreconnected (line p i '' Metric.ball (c i) r) := by
    apply (convex_ball (c i) r).isPreconnected.image
    exact (continuous_iff_continuousAt.mpr fun w => (analytic_line p i w).continuousAt).continuousOn
  have hzC : line p i z ∈ C :=
    hi.subset_connectedComponentIn hpimage hsubset ⟨z, hz, rfl⟩
  have hCsub : C ⊆ Metric.ball c r ∩ domain := connectedComponentIn_subset _ _
  have hF : AnalyticOnNhd ℂ
      (fun y => Complex.exp (f y - boundarySeries (productOffset y))) C :=
    fun y hy => joint_exp_analytic hf (hCsub hy).1 (hCsub hy).2
  have heq := hF.eqOn_of_preconnected_of_eventuallyEq (fun y _ => analytic_coord 0 y)
    isPreconnected_connectedComponentIn hCp he
  refine ⟨(hCsub hzC).2, ?_⟩
  filter_upwards [hCopen.eventually_mem hzC] with y hy
  exact heq hy

private def good (g : AnalyticElement Plane) : Prop :=
  g.point ∈ domain ∧ ∀ᶠ q in 𝓝 g.point, exponentialRelation productOffset (coord 0) g.value q

private lemma step_good {g h : AnalyticElement Plane} (hg : good g)
    (hstep : ContinuationStep g h) : good h := by
  obtain ⟨c, r, f, hgB, hhB, hf, heqg, heqh⟩ := hstep
  have hfg : ∀ᶠ q in 𝓝 g.point, exponentialRelation productOffset (coord 0) f q := by
    filter_upwards [hg.2, heqg] with q hq he
    simpa [exponentialRelation, he] using hq
  have h1 := along_line hgB hg.1 hf hfg 0 ((line_ball hhB 0 _).mp (by rwa [line_origin]))
  have hpB : line g.point 0 (h.point 0) ∈ Metric.ball c r := (line_ball hgB 0 _).mpr
    ((line_ball hhB 0 _).mp (by rwa [line_origin]))
  have h2 := along_line hpB h1.1 hf h1.2 1 ((line_ball hhB 1 _).mp (by rwa [line_origin]))
  have hp : line (line g.point 0 (h.point 0)) 1 (h.point 1) = h.point := by
    funext i
    fin_cases i <;> simp [line, Function.update_of_ne]
  rw [hp] at h2
  refine ⟨h2.1, ?_⟩
  filter_upwards [h2.2, heqh] with q hq he
  simpa [exponentialRelation, he] using hq

private lemma continues_good {g h : AnalyticElement Plane} (hg : good g)
    (hchain : ContinuesTo g h) : good h := by
  change Relation.ReflTransGen ContinuationStep g h at hchain
  induction hchain with
  | refl => exact hg
  | tail _ hstep ih => exact step_good ih hstep

private lemma finite_of_single_branch {a b : ℂ} (ha : a ≠ 0) {L ref : ℂ → ℂ}
    (hL : ∀ z, AnalyticAt ℂ L z) (hLroot : ∀ n z, affine a b z = root n → L z ≠ 0)
    (href : AnalyticOnNhd ℂ ref (affineDisk a b))
    (hrefexp : ∀ z ∈ affineDisk a b, exponentialRelation (affine a b) L ref z)
    {g : AnalyticElement ℂ} (hgD : g.point ∈ affineDisk a b)
    (hg : g.value =ᶠ[𝓝 g.point] ref) : FinitelyValued g := by
  have invariant : ∀ h : AnalyticElement ℂ, ContinuesTo g h →
      h.point ∈ affineDisk a b ∧ h.value =ᶠ[𝓝 h.point] ref := by
    intro h hchain
    change Relation.ReflTransGen ContinuationStep g h at hchain
    induction hchain with
    | refl => exact ⟨hgD, hg⟩
    | @tail k h _ hstep ih =>
      obtain ⟨c, r, f, hkB, hhB, hf, hfk, hfh⟩ := hstep
      have hfe := hfk.trans ih.2
      have he : ∀ᶠ z in 𝓝 k.point, exponentialRelation (affine a b) L f z := by
        filter_upwards [hfe, (isOpen_affineDisk a b).eventually_mem ih.1] with z hz he
        simpa [exponentialRelation, hz] using hrefexp z he
      have hB := affine_disk_contains_ball ha hL hLroot hkB ih.1 hf he
      have heq := hf.eqOn_of_preconnected_of_eventuallyEq (href.mono hB)
        (convex_ball c r).isPreconnected hkB hfe
      refine ⟨hB hhB, hfh.symm.trans ?_⟩
      filter_upwards [Metric.isOpen_ball.eventually_mem hhB] with z hz
      exact heq hz
  refine ⟨1, fun x => ?_⟩
  have hsub : BranchValues g x ⊆ {ref x} := by
    rintro v ⟨h, hh, rfl, rfl⟩
    exact (invariant h hh).2.eq_of_nhds
  simpa using Set.encard_le_encard hsub

private lemma one_add_slitPlane {z : ℂ} (hz : ‖z‖ < 1) : 1 + z ∈ Complex.slitPlane := by
  apply Complex.mem_slitPlane_iff.mpr
  left
  have h : -z.re ≤ ‖z‖ := by simpa using Complex.re_le_norm (-z)
  simp only [Complex.add_re, Complex.one_re]
  linarith

private def sliceLog (p : Plane) (i : Fin 2) (z : ℂ) : ℂ :=
  if i = 0 then Complex.log (1 + affine (slope p i) (-1) z) else 0

private lemma analytic_sliceLog (p : Plane) (i : Fin 2) {z : ℂ}
    (hz : z ∈ affineDisk (slope p i) (-1)) : AnalyticAt ℂ (sliceLog p i) z := by
  unfold sliceLog
  split_ifs
  · exact (analyticAt_const.add (analytic_affine _ _ _)).clog (one_add_slitPlane hz)
  · exact analyticAt_const

private lemma exp_sliceLog {p : Plane} (hp : p ∈ domain) (i : Fin 2) {z : ℂ}
    (hz : z ∈ affineDisk (slope p i) (-1)) :
    Complex.exp (sliceLog p i z) = (if i = 0 then p 1 else (p 0)⁻¹) * lineCoord p i z := by
  fin_cases i
  · have hs : p 1 * z ≠ 0 := by
      simpa [slope, affine] using Complex.slitPlane_ne_zero (one_add_slitPlane hz)
    simp [sliceLog, Complex.exp_log hs, slope, affine, lineCoord, coord, line]
  · have hn := nonzero_coord hp 0
    simp [sliceLog, lineCoord, coord, line, Function.update_of_ne, hn]

private lemma separate_at_good {b : AnalyticElement Plane} (hb : good b) (i : Fin 2)
    (g : AnalyticElement ℂ) (hx : g.point = b.point i)
    (hg : g.value =ᶠ[𝓝 g.point] (fun z => b.value (line b.point i z))) : FinitelyValued g := by
  let a := slope b.point i
  let P := affine a (-1)
  let L := lineCoord b.point i
  let S := fun z => boundarySeries (P z)
  let logSlice := sliceLog b.point i
  have hline : line b.point i g.point = b.point := by rw [hx, line_origin]
  have hgD : g.point ∈ affineDisk a (-1) := by
    change ‖P g.point‖ < 1
    rw [show P g.point = productOffset b.point by
      dsimp [P, a]; rw [← productOffset_line, hline]]
    exact hb.1
  have hge : ∀ᶠ z in 𝓝 g.point, exponentialRelation P L g.value z := by
    have ht := (analytic_line b.point i g.point).continuousAt.tendsto
    rw [hline] at ht
    filter_upwards [ht.eventually hb.2, hg] with z hz hgz
    simpa [exponentialRelation, productOffset_line, P, a, L, lineCoord, hgz] using hz
  let k := g.value g.point - S g.point - logSlice g.point
  let ref := fun z => S z + (logSlice z + k)
  have hval : ref g.point = g.value g.point := by dsimp [ref, k]; ring
  have href : AnalyticOnNhd ℂ ref (affineDisk a (-1)) := by
    intro z hz
    exact ((analytic_series hz).comp (analytic_affine a (-1) z)).add
      ((analytic_sliceLog b.point i hz).add analyticAt_const)
  have hexp : ∀ z ∈ affineDisk a (-1), exponentialRelation P L ref z := by
    intro z hz
    let C := if i = 0 then b.point 1 else (b.point 0)⁻¹
    have hC : C ≠ 0 := by unfold C; split_ifs <;> simp [nonzero_coord hb.1]
    have hxexp := hge.self_of_nhds
    change Complex.exp (g.value g.point - S g.point) = L g.point at hxexp
    have hxL : L g.point ≠ 0 := by rw [← hxexp]; exact Complex.exp_ne_zero _
    have hk : Complex.exp k = C⁻¹ := by
      change Complex.exp (g.value g.point - S g.point - logSlice g.point) = C⁻¹
      rw [Complex.exp_sub, hxexp, exp_sliceLog hb.1 i hgD]
      change L g.point / (C * L g.point) = C⁻¹
      field_simp [hC, hxL]
    change Complex.exp (ref z - S z) = L z
    rw [show ref z - S z = logSlice z + k by dsimp [ref]; ring, Complex.exp_add,
      exp_sliceLog hb.1 i hz, hk]
    change (C * L z) * C⁻¹ = L z
    field_simp [hC]
  have hgr : g.value =ᶠ[𝓝 g.point] ref :=
    exp_germ_unique g.analytic.continuousAt (href _ hgD).continuousAt hval.symm hge
      ((isOpen_affineDisk a (-1)).eventually_mem hgD |>.mono fun z hz => hexp z hz)
  exact finite_of_single_branch (slope_ne hb.1 i) (analytic_lineCoord b.point i)
    (lineCoord_ne_at_root b.point i) href hexp hgD hgr

/-- Varying the logarithm parameter keeps the product of the coordinates equal to one. -/
private def liftPoint (u : ℂ) : Plane := ![Complex.exp u, Complex.exp (-u)]

private lemma continuous_liftPoint : Continuous liftPoint := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [liftPoint] <;> fun_prop

private lemma productOffset_liftPoint (u : ℂ) : productOffset (liftPoint u) = 0 := by
  change Complex.exp u * Complex.exp (-u) - 1 = 0
  rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero, sub_self]

private lemma liftPoint_domain (u : ℂ) : liftPoint u ∈ domain := by
  simp [domain, productOffset_liftPoint]

private def liftValue (u : ℂ) (p : Plane) : ℂ :=
  boundarySeries (productOffset p) + (Complex.log (p 0 / Complex.exp u) + u)

private lemma liftValue_exp (u : ℂ) {p : Plane} (hp : p ∈ domain) :
    exponentialRelation productOffset (coord 0) (liftValue u) p := by
  have he := Complex.exp_ne_zero u
  have hl : p 0 / Complex.exp u ≠ 0 := div_ne_zero (nonzero_coord hp 0) he
  change Complex.exp (liftValue u p - boundarySeries (productOffset p)) = p 0
  rw [show liftValue u p - boundarySeries (productOffset p) =
    Complex.log (p 0 / Complex.exp u) + u by unfold liftValue; ring,
    Complex.exp_add, Complex.exp_log hl, div_mul_cancel₀ _ he]

private lemma analytic_liftValue (u : ℂ) : AnalyticAt ℂ (liftValue u) (liftPoint u) := by
  have hSlit : (liftPoint u 0 / Complex.exp u) ∈ Complex.slitPlane := by
    simp [liftPoint, Complex.exp_ne_zero, Complex.one_mem_slitPlane]
  exact ((analytic_series (by simp [productOffset_liftPoint])).comp
      (analytic_productOffset (liftPoint u))).add
    ((((analytic_coord 0 (liftPoint u)).div analyticAt_const (Complex.exp_ne_zero u)).clog
      hSlit).add analyticAt_const)

private def liftElement (u : ℂ) : AnalyticElement Plane :=
  ⟨liftPoint u, liftValue u, analytic_liftValue u⟩

private lemma good_liftElement (u : ℂ) : good (liftElement u) :=
  ⟨liftPoint_domain u, (open_domain.eventually_mem (liftPoint_domain u)).mono
    fun _ hp => liftValue_exp u hp⟩

private lemma liftValue_on_lift (u v : ℂ) (hv : (v-u).im ∈ Ioo (-Real.pi) Real.pi) :
    liftValue u (liftPoint v) = boundarySeries 0 + v := by
  rw [liftValue, productOffset_liftPoint]
  change boundarySeries 0 + (Complex.log (Complex.exp v / Complex.exp u) + u) = _
  rw [← Complex.exp_sub, Complex.log_exp hv.1 hv.2.le, sub_add_cancel]

private lemma nearby_steps (u : ℂ) : ∀ᶠ v in 𝓝 u,
    ContinuationStep (liftElement u) (liftElement v) := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp
    (analytic_liftValue u).eventually_analyticAt
  have hu : liftPoint u ∈ Metric.ball (liftPoint u) r := Metric.mem_ball_self hr
  have hnear₁ := continuous_liftPoint.continuousAt (x := u) |>.eventually_mem
    (Metric.isOpen_ball.mem_nhds hu)
  have hcont : Continuous (fun v : ℂ => (v-u).im) := by fun_prop
  have huπ : (u-u).im ∈ Ioo (-Real.pi) Real.pi := by
    simp [show -Real.pi < 0 by linarith [Real.pi_pos], Real.pi_pos]
  have hnear₂ := hcont.continuousAt (x := u) |>.eventually_mem (isOpen_Ioo.mem_nhds huπ)
  filter_upwards [hnear₁, hnear₂] with v hv hvπ
  refine ⟨liftPoint u, r, liftValue u, hu, hv, fun p hp => hball p hp, EventuallyEq.rfl, ?_⟩
  have hzero : (v-v).im ∈ Ioo (-Real.pi) Real.pi := by
    simp [show -Real.pi < 0 by linarith [Real.pi_pos], Real.pi_pos]
  refine exp_germ_unique (S := boundarySeries ∘ productOffset) (L := coord 0)
    (hball _ hv).continuousAt (analytic_liftValue v).continuousAt
    ((liftValue_on_lift u v hvπ).trans (liftValue_on_lift v v hzero).symm) ?_ ?_
  · exact (open_domain.eventually_mem (liftPoint_domain v)).mono fun _ hp => liftValue_exp u hp
  · exact (open_domain.eventually_mem (liftPoint_domain v)).mono fun _ hp => liftValue_exp v hp

private lemma step_symm {g h : AnalyticElement Plane} (hs : ContinuationStep g h) :
    ContinuationStep h g := by
  obtain ⟨c, r, f, hg, hh, hf, he, he'⟩ := hs
  exact ⟨c, r, f, hh, hg, hf, he', he⟩

private lemma all_lifts_reachable (u : ℂ) : ContinuesTo (liftElement 0) (liftElement u) := by
  let A : Set ℂ := {v | ContinuesTo (liftElement 0) (liftElement v)}
  have hAo : IsOpen A := by
    rw [isOpen_iff_mem_nhds]
    intro v hv
    exact (nearby_steps v).mono fun w hw => Relation.ReflTransGen.tail hv hw
  have hAc : IsOpen Aᶜ := by
    rw [isOpen_iff_mem_nhds]
    intro v hv
    exact (nearby_steps v).mono fun w hw hwa => hv (Relation.ReflTransGen.tail hwa (step_symm hw))
  have hA : A = univ := (show IsClopen A from ⟨⟨hAc⟩, hAo⟩).eq_univ
    ⟨0, Relation.ReflTransGen.refl⟩
  exact (show u ∈ A by rw [hA]; exact mem_univ u)

private def period (n : ℕ) : ℂ := (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)

private lemma exp_period (n : ℕ) : Complex.exp (period n) = 1 := by
  exact Complex.exp_nat_mul_two_pi_mul_I n

private lemma liftPoint_period (n : ℕ) : liftPoint (period n) = liftPoint 0 := by
  simp [liftPoint, Complex.exp_neg, exp_period]

private lemma infinitely_many_branches : ¬ FinitelyValued (liftElement 0) := by
  rintro ⟨N, hN⟩
  let f := fun n : ℕ => boundarySeries 0 + period n
  have hinj : Function.Injective f := by
    intro n m h
    have hnm : period n = period m := add_left_cancel h
    unfold period at hnm
    have hne : (2 : ℂ) * (Real.pi : ℂ) * Complex.I ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_pos.ne')) Complex.I_ne_zero
    exact_mod_cast (mul_right_cancel₀ hne hnm)
  have hsub : Set.range f ⊆ BranchValues (liftElement 0) (liftPoint 0) := by
    rintro _ ⟨n, rfl⟩
    refine ⟨liftElement (period n), all_lifts_reachable _, liftPoint_period n, ?_⟩
    change liftValue (period n) (liftPoint 0) = f n
    rw [liftValue, productOffset_liftPoint]
    change boundarySeries 0 + (Complex.log (Complex.exp 0 / Complex.exp (period n)) + period n) = _
    simp [f, exp_period]
  have hi := (Set.infinite_range_of_injective hinj).encard_eq
  have hb := (Set.encard_le_encard hsub).trans (hN (liftPoint 0))
  rw [hi] at hb
  simp at hb

end
end OMA.S_mo_14998

open OMA.S_mo_14998 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_14998.main) := by
  intro h
  apply infinitely_many_branches
  apply h 2 (liftElement 0)
  intro b hb i g hx hg
  exact separate_at_good (continues_good (good_liftElement 0) hb) i g hx hg
