import OMAStatements.S_mo_324016

noncomputable section

namespace SphereBounds

open OMA.S_mo_324016 MeasureTheory Metric Set Real
open scoped RealInnerProductSpace NNReal ENNReal

abbrev Pair (m n : ℕ) := (Sphere m × Sphere n) × (Sphere m × Sphere n)

def dot {m : ℕ} (w : Sphere m × Sphere m) : ℝ :=
  inner ℝ (w.1 : Ambient m) (w.2 : Ambient m)

lemma norm_one {m : ℕ} (x : Sphere m) : ‖(x : Ambient m)‖ = 1 :=
  mem_sphere_zero_iff_norm.mp x.property

lemma dot_cont {m : ℕ} : Continuous (@dot m) :=
  (continuous_subtype_val.comp continuous_fst).inner (continuous_subtype_val.comp continuous_snd)

lemma dot_bound {m : ℕ} (w : Sphere m × Sphere m) : |dot w| ≤ 1 := by
  simpa [dot,norm_one] using abs_real_inner_le_norm (w.1 : Ambient m) (w.2 : Ambient m)

lemma pull_integral {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {ν : Measure B} {f : A → B} (h : MeasurePreserving f μ ν)
    {g : B → ℝ} (hg : AEStronglyMeasurable g ν) :
    (∫ x, g (f x) ∂μ) = ∫ y, g y ∂ν := by
  rw [← h.map_eq] at hg ⊢
  exact (integral_map h.measurable.aemeasurable hg).symm

lemma sphere_moment {m : ℕ} {μ : Measure (Sphere m)} (hμ : Uniform μ) (x : Sphere m) :
    (∫ y : Sphere m, (dot (x,y))^2 ∂μ) = 1/((m:ℝ)+1) := by
  letI := hμ.1
  let b := EuclideanSpace.basisFun (Fin (m+1)) ℝ
  let v (i : Fin (m+1)) : Sphere m := ⟨b i,mem_sphere_zero_iff_norm.mpr (b.orthonormal.norm_eq_one i)⟩
  have same (i : Fin (m+1)) :
      (∫ y : Sphere m, (dot (v i,y))^2 ∂μ) = ∫ y : Sphere m, (dot (x,y))^2 ∂μ := by
    let U := (ℝ ∙ ((x:Ambient m)-(v i:Ambient m)))ᗮ.reflection
    have hx : U x = (v i:Ambient m) := Submodule.reflection_sub (by rw [norm_one,norm_one])
    have hcont : Continuous (fun y : Sphere m => dot (v i,y)^2) :=
      (dot_cont.comp (continuous_const.prodMk continuous_id)).pow _
    rw [← pull_integral (hμ.2 U) hcont.aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards with y
    change (inner ℝ (v i:Ambient m) (U (y:Ambient m)))^2 = _
    rw [← hx,U.inner_map_map]
    rfl
  have trace (y : Sphere m) : (∑ i, dot (v i,y)^2) = 1 := by
    simpa [v,dot,Real.norm_eq_abs,sq_abs,norm_one] using b.sum_sq_norm_inner_right (y:Ambient m)
  have sum := integral_finsetSum (μ := μ) (f := fun i (y : Sphere m) => dot (v i,y)^2)
    Finset.univ (fun i _ => ((dot_cont.comp (continuous_const.prodMk continuous_id)).pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  simp_rw [trace,same] at sum
  simp at sum
  apply (eq_div_iff (by positivity : (m:ℝ)+1 ≠ 0)).mpr
  linarith

lemma pair_moment {m : ℕ} {μ : Measure (Sphere m)} (hμ : Uniform μ) :
    (∫ w, (dot w)^2 ∂μ.prod μ) = 1/((m:ℝ)+1) := by
  letI := hμ.1
  rw [integral_prod (fun w : Sphere m × Sphere m => dot w^2) ((dot_cont.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  simp_rw [sphere_moment hμ]
  simp

lemma norm_mono_exp {A : Type*} [MeasurableSpace A] {μ : Measure A} [IsProbabilityMeasure μ]
    {f : A → ℝ} {p q : ℝ≥0∞} (hf : MemLp f q μ) (hp : p ≤ q) :
    lpNorm f p μ ≤ lpNorm f q μ := by
  rw [← toReal_eLpNorm hf.aestronglyMeasurable,← toReal_eLpNorm hf.aestronglyMeasurable]
  exact ENNReal.toReal_mono hf.eLpNorm_ne_top (eLpNorm_le_eLpNorm_of_exponent_le hp hf.aestronglyMeasurable)

lemma centered_bound {m : ℕ} (w : Sphere m × Sphere m) :
    |angle w.1 w.2 - π/2| ≤ π/2 * |dot w| := by
  have hv := abs_le.mp (dot_bound w)
  have ha := Real.mul_abs_le_abs_sin (abs_le.mpr ⟨Real.neg_pi_div_two_le_arcsin _,Real.arcsin_le_pi_div_two _⟩)
    (x := Real.arcsin (dot w))
  rw [Real.sin_arcsin hv.1 hv.2] at ha
  change |Real.arccos (dot w)-π/2| ≤ _
  rw [Real.arccos,sub_sub_cancel_left,abs_neg]
  field_simp [Real.pi_pos.ne'] at ha
  linarith

lemma cint {A : Type*} [TopologicalSpace A] [CompactSpace A] [MeasurableSpace A]
    [OpensMeasurableSpace A] {μ : Measure A} [IsFiniteMeasure μ] {f : A → ℝ} (hf : Continuous f) :
    Integrable f μ := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma clp {A : Type*} [TopologicalSpace A] [CompactSpace A] [MeasurableSpace A]
    [OpensMeasurableSpace A] {μ : Measure A} [IsFiniteMeasure μ] {f : A → ℝ} (hf : Continuous f)
    (p : ℝ≥0∞) : MemLp f p μ := hf.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma first_moment {A : Type*} [TopologicalSpace A] [CompactSpace A] [MeasurableSpace A]
    [OpensMeasurableSpace A] {μ : Measure A} [IsProbabilityMeasure μ] {f : A → ℝ} (hf : Continuous f) :
    (∫ x, |f x| ∂μ) ≤ √(∫ x, f x^2 ∂μ) := by
  have H := norm_mono_exp (clp (μ := μ) hf 2) (by norm_num : (1:ℝ≥0∞) ≤ 2)
  rw [lpNorm_one_eq_integral_norm hf.aestronglyMeasurable,
    lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hf.aestronglyMeasurable] at H
  simpa [Real.norm_eq_abs,Real.sqrt_eq_rpow,Real.rpow_two] using H

lemma cost_bounds {m n : ℕ} {μ : Measure (Sphere m)} {ν : Measure (Sphere n)}
    (hμ : Uniform μ) (hν : Uniform ν) {γ : Measure (Sphere m × Sphere n)}
    (hγ : Coupling μ ν γ) (p : ℝ≥0) (hp : 1 ≤ p) :
    |1/((m:ℝ)+1)-1/((n:ℝ)+1)|/2 ≤ distortion p γ ∧
    distortion p γ ≤ π * ((√(1/((m:ℝ)+1))+√(1/((n:ℝ)+1)))/2)^((p:ℝ)⁻¹) := by
  letI := hμ.1
  letI := hν.1
  letI := hγ.1
  let ρ := γ.prod γ
  let X := fun w : Pair m n => dot (w.1.1,w.2.1)
  let Y := fun w : Pair m n => dot (w.1.2,w.2.2)
  let A := fun w : Pair m n => arccos (X w)
  let B := fun w : Pair m n => arccos (Y w)
  let e := fun w : Pair m n => |A w-B w|/π
  have cX : Continuous X := dot_cont.comp ((continuous_fst.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd))
  have cY : Continuous Y := dot_cont.comp ((continuous_snd.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd))
  have cA : Continuous A := continuous_arccos.comp cX
  have cB : Continuous B := continuous_arccos.comp cY
  have ce : Continuous e := (cA.sub cB).abs.div_const π
  have pos (w) : 0 ≤ e w := div_nonneg (abs_nonneg _) pi_pos.le
  have small (w) : e w ≤ 1 := by
    apply (div_le_iff₀ pi_pos).mpr
    rw [one_mul,abs_le]
    constructor <;> linarith [arccos_nonneg (X w),arccos_le_pi (X w),arccos_nonneg (Y w),arccos_le_pi (Y w)]
  have MX : (∫ w, X w^2 ∂ρ) = 1/((m:ℝ)+1) :=
    (pull_integral (hγ.2.1.prod hγ.2.1) (dot_cont.pow 2).aestronglyMeasurable).trans (pair_moment hμ)
  have MY : (∫ w, Y w^2 ∂ρ) = 1/((n:ℝ)+1) :=
    (pull_integral (hγ.2.2.prod hγ.2.2) (dot_cont.pow 2).aestronglyMeasurable).trans (pair_moment hν)
  have lower (w) : |X w^2-Y w^2| ≤ 2*π*e w := by
    have hx := abs_le.mp (dot_bound (w.1.1,w.2.1))
    have hy := abs_le.mp (dot_bound (w.1.2,w.2.2))
    change -1 ≤ X w ∧ X w ≤ 1 at hx
    change -1 ≤ Y w ∧ Y w ≤ 1 at hy
    have H := Real.abs_cos_sub_cos_le (A w) (B w)
    change |cos (arccos (X w))-cos (arccos (Y w))| ≤ _ at H
    rw [cos_arccos hx.1 hx.2,cos_arccos hy.1 hy.2] at H
    have addb : |X w+Y w| ≤ 2 := abs_le.mpr ⟨by linarith [hx.1,hy.1],by linarith [hx.2,hy.2]⟩
    rw [sq_sub_sq,abs_mul]
    dsimp only [e]
    calc _ ≤ 2 * |A w-B w| := by nlinarith [mul_le_mul H addb (abs_nonneg _) (abs_nonneg _)]
         _ = _ := by field_simp
  have upper (w) : e w ≤ (|X w|+|Y w|)/2 := by
    have x := centered_bound (w.1.1,w.2.1)
    have y := centered_bound (w.1.2,w.2.2)
    change |A w-π/2| ≤ _ at x
    change |B w-π/2| ≤ _ at y
    have ab := abs_sub_le (A w) (π/2) (B w)
    rw [abs_sub_comm (π/2) (B w)] at ab
    apply (div_le_iff₀ pi_pos).mpr
    dsimp only [X,Y] at *
    linarith
  have pp : (p:ℝ) ≠ 0 := by have : (1:ℝ) ≤ p := hp; linarith
  have pp' : p ≠ 0 := by exact_mod_cast pp
  have info : (∫ w, e w ∂ρ) ≤ lpNorm e p ρ := by
    have H := norm_mono_exp (clp (μ := ρ) ce p) (by exact_mod_cast hp : (1:ℝ≥0∞) ≤ p)
    simpa [lpNorm_one_eq_integral_norm ce.aestronglyMeasurable,Real.norm_eq_abs,abs_of_nonneg (pos _)] using H
  have formula : distortion p γ = π * lpNorm e p ρ := by
    have normEq : (fun w : Pair m n => |A w-B w|) = π • e := by
      funext w
      dsimp [e]
      field_simp
    have cf : Continuous (fun w : Pair m n => |A w-B w|) := (cA.sub cB).abs
    have sc := lpNorm_const_smul π e ρ (p := (p:ℝ≥0∞))
    change lpNorm (π • e) p ρ = ‖π‖ * lpNorm e p ρ at sc
    rw [Real.norm_eq_abs,abs_of_pos pi_pos] at sc
    rw [← sc,← normEq,lpNorm_nnreal_eq_integral_norm_rpow (f := fun w => |A w-B w|) pp' cf.aestronglyMeasurable]
    simp [distortion,ρ,A,B,X,Y,angle,dot,Real.norm_eq_abs]
  rw [formula]
  constructor
  · have a := abs_integral_le_integral_abs (μ := ρ) (f := fun w => X w^2-Y w^2)
    rw [integral_sub (f := fun w => X w^2) (g := fun w => Y w^2) (cint (cX.pow 2)) (cint (cY.pow 2)),MX,MY] at a
    have u := integral_mono (μ := ρ) (cint ((cX.pow 2).sub (cY.pow 2)).abs) (cint (continuous_const.mul ce)) lower
    change (∫ w, |X w^2-Y w^2| ∂ρ) ≤ ∫ w, (2*π)*e w ∂ρ at u
    rw [integral_const_mul (2*π) e] at u
    nlinarith [mul_le_mul_of_nonneg_left info pi_pos.le]
  · apply mul_le_mul_of_nonneg_left _ pi_pos.le
    rw [lpNorm_nnreal_eq_integral_norm_rpow pp' ce.aestronglyMeasurable]
    apply Real.rpow_le_rpow (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) _ (by positivity)
    have u := integral_mono (μ := ρ) (f := fun w => ‖e w‖^(p:ℝ)) (g := e)
      (cint (ce.norm.rpow_const (fun _ => Or.inr p.coe_nonneg)))
      (cint ce) (fun w => by simpa [Real.norm_eq_abs,abs_of_nonneg (pos w)] using Real.rpow_le_self_of_le_one (pos w) (small w) (show (1:ℝ) ≤ p from hp))
    have v := integral_mono (μ := ρ) (cint ce) (cint ((cX.abs.add cY.abs).div_const 2)) upper
    change (∫ w, e w ∂ρ) ≤ ∫ w, (|X w|+|Y w|)/2 ∂ρ at v
    rw [integral_div 2 (fun w => |X w|+|Y w|),
      integral_add (f := fun w => |X w|) (g := fun w => |Y w|) (cint cX.abs) (cint cY.abs)] at v
    have hx := first_moment (μ := ρ) cX
    have hy := first_moment (μ := ρ) cY
    rw [MX] at hx
    rw [MY] at hy
    linarith

lemma bounds {m n : ℕ} {μ : Measure (Sphere m)} {ν : Measure (Sphere n)}
    (hμ : Uniform μ) (hν : Uniform ν) (p : ℝ≥0) (hp : 1 ≤ p) :
    |1/((m:ℝ)+1)-1/((n:ℝ)+1)|/4 ≤ gw p μ ν ∧
    gw p μ ν ≤ π/2 * ((√(1/((m:ℝ)+1))+√(1/((n:ℝ)+1)))/2)^((p:ℝ)⁻¹) := by
  letI := hμ.1
  letI := hν.1
  have hg : Coupling μ ν (μ.prod ν) :=
    ⟨inferInstance,measurePreserving_fst,measurePreserving_snd⟩
  let s := {v : ℝ | ∃ γ, Coupling μ ν γ ∧ v = distortion p γ / 2}
  have mem : distortion p (μ.prod ν)/2 ∈ s := ⟨_,hg,rfl⟩
  have lb : ∀ v ∈ s, |1/((m:ℝ)+1)-1/((n:ℝ)+1)|/4 ≤ v := by
    rintro _ ⟨γ,hγ,rfl⟩
    linarith [(cost_bounds hμ hν hγ p hp).1]
  refine ⟨le_csInf ⟨_,mem⟩ lb,?_⟩
  have up := csInf_le (show BddBelow s from ⟨_,lb⟩) mem
  change sInf s ≤ _
  linarith [(cost_bounds hμ hν hg p hp).2]

end SphereBounds

end

theorem OMA.solution : type_of% @OMA.S_mo_324016.main := by
  intro m n μ ν hm hn p hp
  exact SphereBounds.bounds hm hn p hp
