import OMAStatements.S_mo_116713
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Measure.Prokhorov

open MeasureTheory Set Filter
open scoped ContDiff Manifold MeasureTheory ENNReal Topology

namespace OMA.S_mo_116713

noncomputable section

universe u

/-- Angle coordinates near the identity, translated to each point of the circle. -/
private abbrev angleChart :=
  isLocalHomeomorph_circleExp.localInverseAt (0 : ℝ)

private def centeredChart (z : Circle) : OpenPartialHomeomorph Circle ℝ :=
  (Homeomorph.mulLeft z⁻¹).toOpenPartialHomeomorph.trans angleChart

private theorem centeredChart_target (z : Circle) :
    (centeredChart z).target = angleChart.target := by
  simp [centeredChart]

private theorem zero_mem_angle : 0 ∈ angleChart.target :=
  isLocalHomeomorph_circleExp.self_mem_localInverseAt_target

private theorem centeredChart_symm (z : Circle) (t : ℝ) :
    (centeredChart z).symm t = z * Circle.exp t := by
  simp [centeredChart, Homeomorph.mulLeft_symm, Homeomorph.coe_mulLeft]

private theorem centeredChart_center (z : Circle) : centeredChart z z = 0 := by
  have h := isLocalHomeomorph_circleExp.localInverseAt_apply_self (x := (0 : ℝ))
  simpa [centeredChart, OpenPartialHomeomorph.trans_apply] using h

private theorem centeredChart_mem (z : Circle) : z ∈ (centeredChart z).source := by
  have h := (centeredChart z).map_target (show 0 ∈ (centeredChart z).target by
    rw [centeredChart_target]; exact zero_mem_angle)
  simpa [centeredChart_symm] using h

private theorem centeredChart_of_mul {z x : Circle} {t : ℝ}
    (ht : t ∈ angleChart.target) (h : z * Circle.exp t = x) : centeredChart z x = t := by
  rw [← h, ← centeredChart_symm]
  exact (centeredChart z).right_inv ((centeredChart_target z).symm ▸ ht)

private instance : ChartedSpace ℝ Circle where
  atlas := Set.range centeredChart
  chartAt := centeredChart
  mem_chart_source := centeredChart_mem
  chart_mem_atlas z := ⟨z, rfl⟩

private instance : IsManifold 𝓘(ℝ, ℝ) ∞ Circle := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩ t ht
  let c := centeredChart b ((centeredChart a).symm t)
  have ht' : t ∈ (centeredChart a).target ∧
      (centeredChart a).symm t ∈ (centeredChart b).source := ht.1
  have hc : c ∈ angleChart.target :=
    centeredChart_target b ▸ (centeredChart b).map_source ht'.2
  have heq : b * Circle.exp c = a * Circle.exp t := by
    rw [← centeredChart_symm, ← centeredChart_symm]
    exact (centeredChart b).left_inv ht'.2
  have hcont : Continuous (fun s : ℝ ↦ c + (s - t)) :=
    continuous_const.add (continuous_id.sub continuous_const)
  have he : (fun s ↦ centeredChart b ((centeredChart a).symm s)) =ᶠ[𝓝 t]
      (fun s ↦ c + (s - t)) := by
    have hn : angleChart.target ∈ 𝓝 (c + (t - t)) :=
      angleChart.open_target.mem_nhds (by simpa using hc)
    filter_upwards [(hcont.tendsto t).eventually hn] with s hs
    apply centeredChart_of_mul hs
    rw [centeredChart_symm, Circle.exp_add, ← mul_assoc, heq, sub_eq_add_neg,
      Circle.exp_add, Circle.exp_neg]
    simp [mul_assoc, mul_comm, mul_left_comm]
  have hd : ContDiff ℝ ∞ (fun s : ℝ ↦ c + (s - t)) :=
    contDiff_const.add (contDiff_id.sub contDiff_const)
  exact (hd.contDiffAt.congr_of_eventuallyEq he).contDiffWithinAt

private theorem circle_smooth_mul :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun p : Circle × Circle ↦ p.1 * p.2) := by
  rintro ⟨x, y⟩
  rw [contMDiffAt_iff, extChartAt_prod]
  refine ⟨continuous_mul.continuousAt, ?_⟩
  change ContDiffWithinAt ℝ ∞
    (fun q : ℝ × ℝ ↦ centeredChart (x * y)
      ((centeredChart x).symm q.1 * (centeredChart y).symm q.2))
    _ (centeredChart x x, centeredChart y y)
  rw [centeredChart_center, centeredChart_center]
  have he : (fun q : ℝ × ℝ ↦ centeredChart (x * y)
      ((centeredChart x).symm q.1 * (centeredChart y).symm q.2))
      =ᶠ[𝓝 ((0 : ℝ), (0 : ℝ))] (fun q ↦ q.1 + q.2) := by
    have hn : angleChart.target ∈ 𝓝 ((0 : ℝ) + 0) :=
      angleChart.open_target.mem_nhds (by simpa only [add_zero] using zero_mem_angle)
    filter_upwards [(continuous_add.tendsto ((0 : ℝ), (0 : ℝ))).eventually hn]
      with q hq
    apply centeredChart_of_mul hq
    simp only [centeredChart_symm, Circle.exp_add]
    ac_rfl
  exact (contDiff_fst.add contDiff_snd).contDiffAt.congr_of_eventuallyEq he |>.contDiffWithinAt

private theorem circle_smooth_inv :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun x : Circle ↦ x⁻¹) := by
  intro x
  rw [contMDiffAt_iff]
  refine ⟨continuous_inv.continuousAt, ?_⟩
  change ContDiffWithinAt ℝ ∞
    (fun t : ℝ ↦ centeredChart x⁻¹ ((centeredChart x).symm t)⁻¹)
    _ (centeredChart x x)
  rw [centeredChart_center]
  have he : (fun t : ℝ ↦ centeredChart x⁻¹ ((centeredChart x).symm t)⁻¹)
      =ᶠ[𝓝 (0 : ℝ)] (fun t ↦ -t) := by
    have hn : angleChart.target ∈ 𝓝 (-(0 : ℝ)) :=
      angleChart.open_target.mem_nhds (by simpa only [neg_zero] using zero_mem_angle)
    filter_upwards [(continuous_neg.tendsto (0 : ℝ)).eventually hn] with t ht
    apply centeredChart_of_mul ht
    simp [centeredChart_symm, mul_comm]
  exact contDiff_id.neg.contDiffAt.congr_of_eventuallyEq he |>.contDiffWithinAt

private abbrev Orientation := ULift.{u} Bool

/-- The isometry group of the circle. The second coordinate records orientation reversal. -/
private abbrev Dihedral := Circle × Orientation.{u}

private def dihedralMul (x y : Dihedral.{u}) : Dihedral.{u} :=
  (x.1 * (if x.2.down then y.1⁻¹ else y.1), ⟨x.2.down.xor y.2.down⟩)

private instance : Group Dihedral.{u} where
  one := (1, ⟨false⟩)
  mul := dihedralMul
  inv x := ((if x.2.down then x.1 else x.1⁻¹), x.2)
  mul_assoc x y z := by
    change dihedralMul (dihedralMul x y) z = dihedralMul x (dihedralMul y z)
    rcases x with ⟨x, ⟨a⟩⟩
    rcases y with ⟨y, ⟨b⟩⟩
    rcases z with ⟨z, ⟨c⟩⟩
    cases a <;> cases b <;> cases c <;>
      simp [dihedralMul, mul_assoc, mul_comm, mul_left_comm]
  one_mul x := by
    rcases x with ⟨x, ⟨b⟩⟩
    change dihedralMul (1, ⟨false⟩) (x, ⟨b⟩) = (x, ⟨b⟩)
    cases b <;> simp [dihedralMul]
  mul_one x := by
    rcases x with ⟨x, ⟨b⟩⟩
    change dihedralMul (x, ⟨b⟩) (1, ⟨false⟩) = (x, ⟨b⟩)
    cases b <;> simp [dihedralMul]
  inv_mul_cancel x := by
    rcases x with ⟨x, ⟨b⟩⟩
    change dihedralMul ((if b then x else x⁻¹), ⟨b⟩) (x, ⟨b⟩) = (1, ⟨false⟩)
    cases b <;> simp [dihedralMul]

private instance : SecondCountableTopology Orientation.{u} :=
  (Homeomorph.ulift.{u, 0} (X := Bool)).secondCountableTopology

private instance : MeasurableSpace Dihedral.{u} := borel Dihedral.{u}
private instance : BorelSpace Dihedral.{u} := ⟨rfl⟩

private abbrev E₁ := ℝ
private abbrev E₀ := ULift.{u} PUnit.{1}
private abbrev I₁ := 𝓘(ℝ, E₁)
private abbrev I₀ := 𝓘(ℝ, E₀.{u})
private abbrev ID := I₁.prod I₀.{u}

private instance : ChartedSpace E₀.{u} Orientation.{u} := ChartedSpace.ofDiscreteTopology
private instance : IsManifold I₀.{u} ∞ Orientation.{u} := IsManifold.of_discreteTopology ∞

private theorem smooth_flip :
    ContMDiff (I₀.prod I₁) I₁ ∞
      (fun p : Orientation.{u} × Circle ↦ if p.1.down then p.2⁻¹ else p.2) := by
  intro p
  have he : (fun q : Orientation.{u} × Circle ↦ q.1) =ᶠ[𝓝 p] fun _ ↦ p.1 :=
    (continuous_fst.tendsto p).eventually (isOpen_discrete ({p.1} : Set Orientation.{u}) |>.mem_nhds (by simp))
  have h : ContMDiff (I₀.prod I₁) I₁ ∞
      (fun q : Orientation.{u} × Circle ↦ if p.1.down then q.2⁻¹ else q.2) := by
    cases p.1.down <;> simp only [Bool.false_eq_true, if_false, if_true]
    · exact contMDiff_snd
    · exact circle_smooth_inv.comp contMDiff_snd
  exact h.contMDiffAt.congr_of_eventuallyEq (he.mono fun q hq ↦ by simp [hq])

private theorem smooth_xor : ContMDiff (I₀.prod I₀) I₀ ∞ (fun p : Orientation.{u} × Orientation.{u} ↦ (⟨p.1.down.xor p.2.down⟩ : Orientation.{u})) :=
  contMDiff_of_discreteTopology

private theorem dihedral_smooth_mul :
    ContMDiff (ID.{u}.prod ID.{u}) ID.{u} ∞
      (fun p : Dihedral.{u} × Dihedral.{u} ↦ p.1 * p.2) := by
  change ContMDiff (ID.prod ID) ID ∞
    (fun p : Dihedral.{u} × Dihedral.{u} ↦
      (p.1.1 * (if p.1.2.down then p.2.1⁻¹ else p.2.1),
        (⟨p.1.2.down.xor p.2.2.down⟩ : Orientation.{u})))
  exact (circle_smooth_mul.comp (contMDiff_fst.fst.prodMk
    (smooth_flip.comp (contMDiff_fst.snd.prodMk contMDiff_snd.fst)))).prodMk
    (smooth_xor.comp (contMDiff_fst.snd.prodMk contMDiff_snd.snd))

private theorem dihedral_smooth_inv :
    ContMDiff ID.{u} ID.{u} ∞ (fun p : Dihedral.{u} ↦ p⁻¹) := by
  change ContMDiff ID ID ∞
    (fun p : Dihedral.{u} ↦ ((if p.2.down then p.1 else p.1⁻¹), p.2))
  have h := smooth_flip.comp (contMDiff_snd.prodMk
    (circle_smooth_inv.comp (contMDiff_fst : ContMDiff ID I₁ ∞ (fun p : Dihedral.{u} ↦ p.1))))
  simpa only [Function.comp_def, inv_inv] using h.prodMk contMDiff_snd

private instance : IsTopologicalGroup Dihedral.{u} where
  continuous_mul := dihedral_smooth_mul.continuous
  continuous_inv := dihedral_smooth_inv.continuous

private def rotation (t : ℝ) : Dihedral := (Circle.exp t, ⟨false⟩)
private def reflection : Dihedral := (1, ⟨true⟩)

private theorem rotation_zero : rotation 0 = 1 := by
  simp [rotation]
  rfl

private theorem rotation_add (s t : ℝ) : rotation.{u} (s + t) = rotation s * rotation t := by
  change (Circle.exp (s + t), (⟨false⟩ : Orientation.{u})) = (Circle.exp s * Circle.exp t, ⟨false⟩)
  rw [Circle.exp_add]

private theorem rotation_pow (t : ℝ) (k : ℕ) : rotation t ^ k = rotation (k * t) := by
  induction k with
  | zero => simp [rotation_zero]
  | succ k ih => rw [pow_succ, ih, ← rotation_add, Nat.cast_succ, add_mul, one_mul]

private def reversing : Set Dihedral := {x | x.2.down = true}

private theorem reversing_closed : IsClosed reversing :=
  isClosed_singleton.preimage (continuous_uliftDown.comp (continuous_snd : Continuous fun x : Dihedral ↦ x.2))

private theorem reversing_square {x : Dihedral.{u}} (hx : x ∈ reversing) : x * x = 1 := by
  rcases x with ⟨z, ⟨b⟩⟩
  change b = true at hx
  subst b
  change (z * z⁻¹, (⟨false⟩ : Orientation.{u})) = (1, ⟨false⟩)
  simp

private def band (r : ℝ) : Set Dihedral :=
  (fun x : Dihedral ↦ x.1) ⁻¹' (Circle.exp '' Icc (-r) r)

private theorem band_closed (r : ℝ) : IsClosed (band r) :=
  (isCompact_Icc.image Circle.exp.continuous).isClosed.preimage
    (continuous_fst : Continuous fun x : Dihedral ↦ x.1)

private theorem band_mul {r s : ℝ} {x y : Dihedral}
    (hx : x ∈ band r) (hy : y ∈ band s) : x * y ∈ band (r + s) := by
  obtain ⟨u, hu, hxu⟩ := hx
  obtain ⟨v, hv, hyv⟩ := hy
  rcases x with ⟨z, ⟨b⟩⟩
  rcases y with ⟨w, c⟩
  change Circle.exp u = z at hxu
  change Circle.exp v = w at hyv
  subst z
  subst w
  rcases hu with ⟨hul, huu⟩
  rcases hv with ⟨hvl, hvu⟩
  cases b
  · exact ⟨u + v, ⟨by simpa only [neg_add] using add_le_add hul hvl, add_le_add huu hvu⟩,
      Circle.exp_add u v⟩
  · refine ⟨u - v, ⟨?_, ?_⟩, ?_⟩
    · simpa only [neg_add, sub_eq_add_neg] using add_le_add hul (neg_le_neg hvu)
    · simpa only [neg_neg, sub_eq_add_neg] using add_le_add huu (neg_le_neg hvl)
    change Circle.exp (u - v) = Circle.exp u * (Circle.exp v)⁻¹
    rw [sub_eq_add_neg, Circle.exp_add, Circle.exp_neg]

private theorem rotation_mem_band {t r : ℝ} (h : t ∈ Icc (-r) r) :
    rotation t ∈ band r := ⟨t, h, rfl⟩

private theorem reflection_mem_band {r : ℝ} (h : 0 ≤ r) : reflection ∈ band r :=
  ⟨0, ⟨neg_nonpos.mpr h, h⟩, Circle.exp_zero⟩

private theorem rotation_two_not_mem : rotation 2 ∉ band 1 := by
  rintro ⟨t, ⟨htl, htu⟩, h⟩
  change Circle.exp t = Circle.exp 2 at h
  have hπ := Real.two_le_pi
  have hcos : Real.cos t = Real.cos 2 := by
    simpa only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re] using
      congrArg (fun z : Circle ↦ (z : ℂ).re) h
  have ht : |t| ≤ 1 := abs_le.mpr ⟨htl, htu⟩
  have hlt := Real.strictAntiOn_cos
    (show |t| ∈ Icc (0 : ℝ) Real.pi from ⟨abs_nonneg _, ht.trans (one_le_two.trans hπ)⟩)
    (show (2 : ℝ) ∈ Icc 0 Real.pi from ⟨zero_le_two, hπ⟩)
    (ht.trans_lt one_lt_two)
  rw [Real.cos_abs] at hlt
  exact hlt.ne hcos.symm

local instance : Monoid (ProbabilityMeasure Dihedral) where
  one := ⟨Measure.dirac 1, inferInstance⟩
  mul p q := ⟨(p : Measure Dihedral) ∗ₘ (q : Measure Dihedral), inferInstance⟩
  mul_assoc p q r := Subtype.ext (Measure.mconv_assoc (p : Measure Dihedral) q r)
  one_mul p := Subtype.ext (Measure.dirac_one_mconv (p : Measure Dihedral))
  mul_one p := Subtype.ext (Measure.mconv_dirac_one (p : Measure Dihedral))
  npow n p := convolutionPower p n
  npow_zero _ := rfl
  npow_succ _ _ := rfl

private theorem coe_mul (p q : ProbabilityMeasure Dihedral) :
    ((p * q : ProbabilityMeasure Dihedral) : Measure Dihedral) =
      (p : Measure Dihedral) ∗ₘ (q : Measure Dihedral) := rfl

private theorem coe_one :
    ((1 : ProbabilityMeasure Dihedral) : Measure Dihedral) = Measure.dirac 1 := rfl

private theorem probMul_continuous :
    Continuous (fun p : ProbabilityMeasure Dihedral × ProbabilityMeasure Dihedral ↦ p.1 * p.2) := by
  let f : Dihedral × Dihedral → Dihedral := fun p ↦ p.1 * p.2
  exact (ProbabilityMeasure.continuous_map (f := f) continuous_mul).comp
    ProbabilityMeasure.continuous_prod

local instance : ContinuousMul (ProbabilityMeasure Dihedral) := ⟨probMul_continuous⟩

private theorem coe_mul_apply_band_compl (p q : ProbabilityMeasure Dihedral) {r s : ℝ}
    (hp : (p : Measure Dihedral) (band r)ᶜ = 0)
    (hq : (q : Measure Dihedral) (band s)ᶜ = 0) :
    ((p * q : ProbabilityMeasure Dihedral) : Measure Dihedral) (band (r + s))ᶜ = 0 := by
  rw [coe_mul, Measure.mconv, Measure.map_apply measurable_mul (band_closed _).measurableSet.compl]
  apply Measure.measure_prod_null_of_ae_null
    ((band_closed _).measurableSet.compl.preimage measurable_mul)
  filter_upwards [show band r ∈ ae (p : Measure Dihedral) from hp] with x hx
  apply measure_mono_null _ hq
  intro y hy hy'
  exact hy (band_mul hx hy')

private theorem mul_mem_support {p q : ProbabilityMeasure Dihedral} {x y : Dihedral}
    (hx : x ∈ (p : Measure Dihedral).support) (hy : y ∈ (q : Measure Dihedral).support) :
    x * y ∈ ((p * q : ProbabilityMeasure Dihedral) : Measure Dihedral).support := by
  rw [Measure.support_eq_forall_isOpen]
  intro U hxy hU
  have hpre := hU.preimage (continuous_mul : Continuous (fun z : Dihedral × Dihedral ↦ z.1 * z.2))
  obtain ⟨V, hV, W, hW, hVW⟩ := mem_nhds_prod_iff.mp (hpre.mem_nhds hxy)
  rw [coe_mul, Measure.mconv, Measure.map_apply measurable_mul hU.measurableSet]
  have hprod : 0 < ((p : Measure Dihedral).prod (q : Measure Dihedral)) (V ×ˢ W) := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_pos_iff.2 ⟨(Measure.mem_support_iff_forall _).mp hx _ hV,
      (Measure.mem_support_iff_forall _).mp hy _ hW⟩
  exact hprod.trans_le (measure_mono hVW)

private def step (t : ℝ) (a b : ℝ≥0∞) (hab : a + b = 1) : ProbabilityMeasure Dihedral :=
  ⟨a • Measure.dirac (rotation t) + b • Measure.dirac reflection,
    ⟨by simp [hab]⟩⟩

private theorem step_band (t : ℝ) (ht : 0 ≤ t) {a b : ℝ≥0∞} (hab : a + b = 1) :
    (step t a b hab : Measure Dihedral.{u}) (band t)ᶜ = 0 := by
  have hrot : rotation.{u} t ∈ band t := rotation_mem_band ⟨(neg_nonpos.mpr ht).trans ht, le_rfl⟩
  have hrefl : reflection.{u} ∈ band t := reflection_mem_band ht
  simp [step, Measure.dirac_apply' _ (band_closed t).measurableSet.compl, hrot, hrefl]

private theorem step_pow_band {t : ℝ} (ht : 0 ≤ t) {a b : ℝ≥0∞} (hab : a + b = 1)
    (k : ℕ) :
    ((step t a b hab ^ k : ProbabilityMeasure Dihedral) : Measure Dihedral)
      (band (k * t))ᶜ = 0 := by
  induction k with
  | zero =>
    have h := rotation_mem_band (t := 0) (r := 0) (by simp)
    simp [coe_one, Measure.dirac_apply' _ (band_closed 0).measurableSet.compl,
      rotation_zero] at h ⊢
    exact h
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact coe_mul_apply_band_compl _ _ ih (step_band t ht hab)

private theorem singleton_mul_mass (p q : ProbabilityMeasure Dihedral) (x y : Dihedral) :
    (p : Measure Dihedral) {x} * (q : Measure Dihedral) {y} ≤
      ((p * q : ProbabilityMeasure Dihedral) : Measure Dihedral) {x * y} := by
  rw [coe_mul, Measure.mconv, Measure.map_apply measurable_mul (measurableSet_singleton _),
    ← Measure.prod_prod]
  apply measure_mono
  rintro ⟨z, w⟩ ⟨hz, hw⟩
  have hz' : z = x := hz
  have hw' : w = y := hw
  simp [hz', hw']

private theorem step_pow_atom {t : ℝ} {a b : ℝ≥0∞} (hab : a + b = 1) (k : ℕ) :
    a ^ k ≤ ((step t a b hab ^ k : ProbabilityMeasure Dihedral) : Measure Dihedral)
      {rotation t ^ k} := by
  induction k with
  | zero => simp [coe_one, Measure.dirac_apply' _ (measurableSet_singleton _)]
  | succ k ih =>
    rw [pow_succ, pow_succ, pow_succ]
    exact (mul_le_mul' ih (by
      simp [step, Measure.dirac_apply' _ (measurableSet_singleton _)])).trans
      (singleton_mul_mass _ _ _ _)

/-- A single reflection switches the orientation. The bound counts walks with one reflection. -/
private theorem step_pow_reversing {t : ℝ} {a b : ℝ≥0∞} (hab : a + b = 1) (k : ℕ) :
    k * b * a^k ≤
      ((step t a b hab ^ k : ProbabilityMeasure Dihedral.{u}) : Measure Dihedral.{u}) reversing := by
  have ha : a ≤ 1 := hab ▸ le_add_right le_rfl
  induction k with
  | zero => simp
  | succ k ih =>
    let p := ((step t a b hab ^ k : ProbabilityMeasure Dihedral.{u}) : Measure Dihedral.{u})
    have hb : b ≤ 1 := hab ▸ le_add_left le_rfl
    have : IsFiniteMeasure (a • Measure.dirac (rotation t : Dihedral.{u})) :=
      ⟨by simpa using ha.trans_lt ENNReal.one_lt_top⟩
    have : IsFiniteMeasure (b • Measure.dirac (reflection : Dihedral.{u})) :=
      ⟨by simpa using hb.trans_lt ENNReal.one_lt_top⟩
    have update :
        ((step t a b hab ^ (k + 1) : ProbabilityMeasure Dihedral.{u}) : Measure Dihedral.{u})
          reversing = a * p reversing + b * p reversingᶜ := by
      rw [pow_succ', coe_mul]
      change ((a • Measure.dirac (rotation t) + b • Measure.dirac reflection) ∗ₘ p) reversing = _
      have hrt : Measurable (fun x : Dihedral.{u} ↦ rotation t * x) := measurable_const.mul measurable_id
      have hrf : Measurable (fun x : Dihedral.{u} ↦ reflection * x) := measurable_const.mul measurable_id
      rw [Measure.add_mconv, Measure.mconv_smul_left, Measure.mconv_smul_left,
        Measure.add_apply, Measure.smul_apply, Measure.smul_apply, Measure.dirac_mconv,
        Measure.dirac_mconv, Measure.map_apply hrt reversing_closed.measurableSet,
        Measure.map_apply hrf reversing_closed.measurableSet]
      · have hr : (fun x : Dihedral.{u} ↦ rotation t * x) ⁻¹' reversing = reversing := by
          ext x
          change (false.xor x.2.down = true) ↔ x.2.down = true
          cases x.2.down <;> decide
        have hf : (fun x : Dihedral.{u} ↦ reflection * x) ⁻¹' reversing = reversingᶜ := by
          ext x
          change (true.xor x.2.down = true) ↔ ¬ x.2.down = true
          cases x.2.down <;> decide
        rw [hr, hf]
        rfl
    have hatom : a ^ k ≤ p reversingᶜ := by
      refine (step_pow_atom (t := t) hab k).trans (measure_mono ?_)
      rw [singleton_subset_iff, rotation_pow]
      simp [rotation, reversing]
    rw [update, Nat.cast_succ, pow_succ]
    calc
      (↑k + 1) * b * (a ^ k * a) =
        a * (↑k * b * a ^ k) + b * a ^ k * a := by
          rw [add_mul, add_mul, one_mul]
          congr 1 <;> ac_rfl
      _ ≤ a * p reversing + b * p reversingᶜ :=
        add_le_add (mul_le_mul' le_rfl ih)
          ((mul_le_of_le_one_right' ha).trans (mul_le_mul' le_rfl hatom))

private def jumpWeight (m : ℕ) : ℝ := (2 * (m : ℝ))⁻¹

private theorem jumpWeight_mul {m : ℕ} (hm : 0 < m) :
    (m : ℝ) * jumpWeight m = 1 / 2 := by
  have h : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  calc
    (m : ℝ) * jumpWeight m = (m * 1) / (m * 2) := by
      rw [jumpWeight, div_eq_mul_inv, mul_one, mul_comm (m : ℝ) 2]
    _ = 1 / 2 := mul_div_mul_left _ _ h

private theorem jumpWeight_nonneg (m : ℕ) : 0 ≤ jumpWeight m :=
  inv_nonneg.mpr (mul_nonneg zero_le_two (Nat.cast_nonneg _))

private theorem jumpWeight_le_half {m : ℕ} (hm : 0 < m) : jumpWeight m ≤ 1 / 2 := by
  have h : (1 : ℝ) ≤ m := by
    simpa only [Nat.cast_one] using (Nat.cast_le (α := ℝ)).mpr (show 1 ≤ m from hm)
  calc
    jumpWeight m = 1 * jumpWeight m := (one_mul _).symm
    _ ≤ (m : ℝ) * jumpWeight m := mul_le_mul_of_nonneg_right h (jumpWeight_nonneg _)
    _ = 1 / 2 := jumpWeight_mul hm

private theorem half_le_one : (1 / 2 : ℝ) ≤ 1 := div_le_one_of_le₀ one_le_two zero_le_two

private theorem driftWeight_nonneg {m : ℕ} (hm : 0 < m) : 0 ≤ 1 - jumpWeight m :=
  sub_nonneg.mpr ((jumpWeight_le_half hm).trans half_le_one)

private theorem weightSum {m : ℕ} (hm : 0 < m) :
    ENNReal.ofReal (1 - jumpWeight m) + ENNReal.ofReal (jumpWeight m) = 1 := by
  rw [← ENNReal.ofReal_add (driftWeight_nonneg hm) (jumpWeight_nonneg m), sub_add_cancel,
    ENNReal.ofReal_one]

private theorem driftWeight_pow_lower {m : ℕ} (hm : 0 < m) :
    ENNReal.ofReal (1 / 2) ≤ ENNReal.ofReal (1 - jumpWeight m) ^ m := by
  rw [← ENNReal.ofReal_pow (driftWeight_nonneg hm)]
  apply ENNReal.ofReal_le_ofReal
  have hj := (jumpWeight_le_half hm).trans (half_le_one.trans one_le_two)
  have hb := one_add_mul_le_pow (a := -jumpWeight m) (neg_le_neg hj) m
  have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := sub_eq_iff_eq_add.mpr (add_halves _).symm
  rwa [mul_neg, jumpWeight_mul hm, ← sub_eq_add_neg, ← sub_eq_add_neg, hhalf] at hb

private theorem cast_mul_jumpWeight {m : ℕ} (hm : 0 < m) :
    (m : ℝ≥0∞) * ENNReal.ofReal (jumpWeight m) = ENNReal.ofReal (1 / 2) := by
  rw [← ENNReal.ofReal_natCast m, ← ENNReal.ofReal_mul (Nat.cast_nonneg m), jumpWeight_mul hm]

/-- A walk of length `m` with drift and reflection probability both scaled by `m⁻¹`. -/
private def walk (m : ℕ) (hm : 0 < m) : ProbabilityMeasure Dihedral :=
  step (jumpWeight m) (ENNReal.ofReal (1 - jumpWeight m))
    (ENNReal.ofReal (jumpWeight m)) (weightSum hm) ^ m

private theorem walk_band {m : ℕ} (hm : 0 < m) :
    (walk m hm : Measure Dihedral) (band (1 / 2)) = 1 := by
  have h := step_pow_band (jumpWeight_nonneg m) (weightSum hm) m
  rw [jumpWeight_mul hm] at h
  have heq := measure_add_measure_compl (μ := (walk m hm : Measure Dihedral))
    (band_closed (1 / 2)).measurableSet
  change (walk m hm : Measure Dihedral) (band (1 / 2))ᶜ = 0 at h
  rw [h, add_zero, measure_univ] at heq
  exact heq

private theorem walk_atom {m : ℕ} (hm : 0 < m) :
    ENNReal.ofReal (1 / 2) ≤ (walk m hm : Measure Dihedral) {rotation (1 / 2)} := by
  refine (driftWeight_pow_lower hm).trans ?_
  have h := step_pow_atom (t := jumpWeight m) (weightSum hm) m
  rw [rotation_pow, jumpWeight_mul hm] at h
  exact h

private theorem walk_reversing {m : ℕ} (hm : 0 < m) :
    ENNReal.ofReal (1 / 2) * ENNReal.ofReal (1 / 2) ≤
      (walk m hm : Measure Dihedral) reversing := by
  have h := step_pow_reversing (t := jumpWeight m) (weightSum hm) m
  rw [cast_mul_jumpWeight hm] at h
  exact (mul_le_mul' le_rfl (driftWeight_pow_lower hm)).trans h

private def walkingSequence (k : ℕ) : ProbabilityMeasure Dihedral :=
  walk ((k + 1).factorial) (Nat.factorial_pos _)

private theorem closed_mass_lower {ι : Type*} {L : Filter ι} [NeBot L]
    {f : ι → ProbabilityMeasure Dihedral} {p : ProbabilityMeasure Dihedral}
    (hp : Tendsto f L (𝓝 p)) {S : Set Dihedral} (hS : IsClosed S)
    {c : ℝ≥0∞} (hc : ∀ᶠ i in L, c ≤ (f i : Measure Dihedral) S) :
    c ≤ (p : Measure Dihedral) S := by
  refine le_trans ?_ (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hp hS)
  refine le_limsup_of_le (by isBoundedDefault) fun d hd ↦ ?_
  obtain ⟨i, hi, hi'⟩ := (hc.and hd).exists
  exact hi.trans hi'

/-- Factorial lengths make every fixed root order available along the tail of the sequence. -/
private theorem exists_counterexample :
    ∃ μ : ProbabilityMeasure Dihedral,
      (∀ n : ℕ, 0 < n → ∃ ν : ProbabilityMeasure Dihedral, convolutionPower ν n = μ) ∧
      1 ∈ (μ : Measure Dihedral).support ∧
      ¬ ∃ H : Subgroup Dihedral, (H : Set Dihedral) = (μ : Measure Dihedral).support := by
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  let L : Filter ℕ := U
  have hL : L ≤ atTop := Ultrafilter.of_le _
  let ν := (U.map walkingSequence).lim
  have hν : Tendsto walkingSequence L (𝓝 ν) := (U.map walkingSequence).le_nhds_lim
  have hdiv (n : ℕ) (hn : 0 < n) : ∃ p : ProbabilityMeasure Dihedral, p ^ n = ν := by
    have hp := (isCompact_range (continuous_pow (M := ProbabilityMeasure Dihedral) n)).isClosed
    apply hp.mem_of_tendsto hν
    apply hL
    filter_upwards [eventually_ge_atTop n] with k hk
    have hnk : n ≤ k + 1 := Nat.le_succ_of_le hk
    obtain ⟨d, hd⟩ := Nat.dvd_factorial hn hnk
    let s := step (jumpWeight ((k + 1).factorial))
      (ENNReal.ofReal (1 - jumpWeight ((k + 1).factorial)))
      (ENNReal.ofReal (jumpWeight ((k + 1).factorial))) (weightSum (Nat.factorial_pos _))
    refine ⟨s ^ d, ?_⟩
    change (s ^ d) ^ n = s ^ (k + 1).factorial
    rw [← pow_mul, Nat.mul_comm d n, ← hd]
  have hband := closed_mass_lower hν (band_closed (1 / 2))
    (Eventually.of_forall fun k ↦ (walk_band (Nat.factorial_pos (k + 1))).ge)
  have hband' : (ν : Measure Dihedral) (band (1 / 2))ᶜ = 0 := by
    rw [measure_compl (band_closed (1 / 2)).measurableSet (measure_ne_top _ _), measure_univ]
    exact tsub_eq_zero_of_le hband
  have hrotMass := closed_mass_lower hν (isClosed_singleton (x := rotation (1 / 2)))
    (Eventually.of_forall fun k ↦ walk_atom (Nat.factorial_pos (k + 1)))
  have hhalf : 0 < ENNReal.ofReal (1 / 2) := ENNReal.ofReal_pos.mpr (div_pos one_pos zero_lt_two)
  have hrot : rotation (1 / 2) ∈ (ν : Measure Dihedral).support := by
    apply (Measure.mem_support_iff_forall _).2
    intro V hV
    exact hhalf.trans_le
      (hrotMass.trans (measure_mono (singleton_subset_iff.mpr (mem_of_mem_nhds hV))))
  have hrefMass := closed_mass_lower hν reversing_closed
    (Eventually.of_forall fun k ↦ walk_reversing (Nat.factorial_pos (k + 1)))
  obtain ⟨x, hx, hx'⟩ := Measure.nonempty_inter_support_of_pos
    ((ENNReal.mul_pos_iff.mpr ⟨hhalf, hhalf⟩).trans_le hrefMass)
  -- A reflection squares to the identity. Squaring also doubles the rotation in the support.
  let μ := ν ^ 2
  have hμ : μ = ν * ν := pow_two _
  refine ⟨μ, ?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨p, hp⟩ := hdiv n hn
    refine ⟨p ^ 2, ?_⟩
    change (p ^ 2) ^ n = ν ^ 2
    rw [← hp, ← pow_mul, ← pow_mul, Nat.mul_comm 2 n]
  · rw [hμ, ← reversing_square hx]
    exact mul_mem_support hx' hx'
  · intro ⟨H, hH⟩
    have hr : rotation 1 ∈ (μ : Measure Dihedral).support := by
      rw [hμ, (add_halves (1 : ℝ)).symm, rotation_add]
      exact mul_mem_support hrot hrot
    have hr' : rotation 2 ∈ (μ : Measure Dihedral).support := by
      rw [← hH, (one_add_one_eq_two : (1 : ℝ) + 1 = 2).symm, rotation_add]
      have : rotation 1 ∈ H := by
        change rotation 1 ∈ (H : Set Dihedral)
        rwa [hH]
      exact H.mul_mem this this
    have hc : (μ : Measure Dihedral) (band 1)ᶜ = 0 := by
      rw [hμ, (add_halves (1 : ℝ)).symm]
      exact coe_mul_apply_band_compl _ _ hband' hband'
    exact rotation_two_not_mem
      (Measure.support_subset_of_isClosed (band_closed 1) (show band 1 ∈ ae (μ : Measure Dihedral) from hc) hr')

end

end OMA.S_mo_116713

open OMA.S_mo_116713 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_116713.main) := by
  intro h
  obtain ⟨μ, hdiv, he, hnot⟩ := exists_counterexample
  exact hnot (h (E₁ × E₀) (ModelProd E₁ E₀) Dihedral ID
    dihedral_smooth_mul dihedral_smooth_inv μ hdiv he)
