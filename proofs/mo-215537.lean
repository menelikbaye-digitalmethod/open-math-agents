import OMAStatements.S_mo_215537

namespace MO215537Proof

open OMA.S_mo_215537 MeasureTheory Filter
open scoped Topology BigOperators

universe u

/-! ### Section 1: Elementary real inequalities -/

private lemma one_sub_exp_neg_nonneg {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ 1 - Real.exp (-u) := by
  have h : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  linarith

private lemma one_sub_exp_neg_le_self {u : ℝ} :
    1 - Real.exp (-u) ≤ u := by
  have h : -u + 1 ≤ Real.exp (-u) := Real.add_one_le_exp (-u)
  linarith

private lemma one_sub_exp_neg_le_one {u : ℝ} :
    1 - Real.exp (-u) ≤ 1 := by
  have h : 0 < Real.exp (-u) := Real.exp_pos (-u)
  linarith

private lemma one_sub_exp_neg_sq_le {u : ℝ} (hu : 0 ≤ u) :
    (1 - Real.exp (-u)) ^ 2 ≤ u := by
  have h0 := one_sub_exp_neg_nonneg hu
  have h1 := one_sub_exp_neg_le_self (u := u)
  have h2 := one_sub_exp_neg_le_one (u := u)
  nlinarith

private lemma abs_diff_quot_exp_le {t a : ℝ} (ht : 0 < t) (ha : 0 ≤ a) :
    |t⁻¹ * (1 - Real.exp (-t * a)) - a| ≤ a := by
  have h0 : 0 ≤ 1 - Real.exp (-t * a) := by
    have : -t * a = -(t * a) := by ring
    rw [this]
    exact one_sub_exp_neg_nonneg (mul_nonneg ht.le ha)
  have h1 : 1 - Real.exp (-t * a) ≤ t * a := by
    have : -t * a = -(t * a) := by ring
    rw [this]
    exact one_sub_exp_neg_le_self
  have hlo : 0 ≤ t⁻¹ * (1 - Real.exp (-t * a)) :=
    mul_nonneg (inv_nonneg.mpr ht.le) h0
  have hhi : t⁻¹ * (1 - Real.exp (-t * a)) ≤ a := by
    calc t⁻¹ * (1 - Real.exp (-t * a))
        ≤ t⁻¹ * (t * a) := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr ht.le)
      _ = a := by field_simp [ht.ne']
  rw [abs_le]
  constructor <;> linarith

private lemma tendsto_diff_quot_exp (a : ℝ) :
    Tendsto (fun t : ℝ => t⁻¹ * (1 - Real.exp (-t * a)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds a) := by
  have hderiv : HasDerivAt (fun t : ℝ => Real.exp (-t * a)) (-a) 0 := by
    have hlin : HasDerivAt (fun t : ℝ => -t * a) (-a) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).neg.mul_const a)
    simpa using hlin.exp
  have hslope := (hasDerivAt_iff_tendsto_slope_zero.mp hderiv).mono_left
    (nhdsWithin_mono (0 : ℝ) (fun t (ht : 0 < t) => ne_of_gt ht))
  have hneg := hslope.neg
  have heq : (fun t : ℝ => -(t⁻¹ • (Real.exp (-(0 + t) * a) - Real.exp (-0 * a)))) =
      (fun t : ℝ => t⁻¹ * (1 - Real.exp (-t * a))) := by
    ext t
    simp only [zero_add, smul_eq_mul, neg_zero, zero_mul, Real.exp_zero]
    ring
  rw [heq, neg_neg] at hneg
  exact hneg

/-! ### Section 2: General `L²` and `mulLp` helpers -/

private lemma lp_inner_eq_integral {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    (x y : Lp ℝ 2 μ) :
    inner ℝ x y = ∫ ω, x ω * y ω ∂μ := by
  rw [L2.inner_def]
  congr 1
  ext ω
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

private lemma lp_norm_sq_eq_integral {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    (x : Lp ℝ 2 μ) :
    ‖x‖ ^ 2 = ∫ ω, (x ω) ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, lp_inner_eq_integral]
  congr 1
  ext ω
  ring

private lemma lp_eq_of_ae {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {x y : Lp ℝ 2 μ} (h : ∀ᵐ ω ∂μ, x ω = y ω) : x = y :=
  Lp.ext h

private lemma memLp_mul_of_bound {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {φ : Ω → ℝ} {C : ℝ} (hφm : Measurable φ) (hφb : ∀ ω, |φ ω| ≤ C) (x : Lp ℝ 2 μ) :
    MemLp (fun ω => φ ω * x ω) 2 μ := by
  have hmeas : AEStronglyMeasurable (fun ω => φ ω * x ω) μ :=
    hφm.aestronglyMeasurable.mul (Lp.aestronglyMeasurable x)
  have hg : MemLp (fun ω => max C 0 * x ω) 2 μ := (Lp.memLp x).const_mul (max C 0)
  refine hg.mono hmeas (Filter.Eventually.of_forall fun ω => ?_)
  simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_max_right C 0)]
  exact mul_le_mul_of_nonneg_right ((hφb ω).trans (le_max_left C 0)) (abs_nonneg _)

private lemma mulLp_coeFn {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {φ : Ω → ℝ} {x : Lp ℝ 2 μ} (h : MemLp (fun ω => φ ω * x ω) 2 μ) :
    (mulLp μ φ x : Ω → ℝ) =ᵐ[μ] fun ω => φ ω * x ω := by
  classical
  unfold mulLp
  rw [dif_pos h]
  exact h.coeFn_toLp

private lemma opA_coeFn {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {a : Ω → ℝ} {x : Lp ℝ 2 μ} (hx : x ∈ domA μ a) :
    (opA μ a x : Ω → ℝ) =ᵐ[μ] fun ω => a ω * x ω :=
  mulLp_coeFn hx

private lemma formUnitary_coeFn {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {a : Ω → ℝ} {x : Lp ℝ 2 μ} (hx : x ∈ formDom μ a) :
    (formUnitary μ a x : Ω → ℝ) =ᵐ[μ] fun ω => Real.sqrt (1 + a ω) * x ω :=
  mulLp_coeFn hx

private lemma mulLp_eq_of_ae {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {φ : Ω → ℝ} {x y : Lp ℝ 2 μ} (h : MemLp (fun ω => φ ω * x ω) 2 μ)
    (hxy : ∀ᵐ ω ∂μ, φ ω * x ω = y ω) :
    mulLp μ φ x = y :=
  lp_eq_of_ae ((mulLp_coeFn h).trans hxy)

private lemma mulLp_add {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {φ : Ω → ℝ} {x y : Lp ℝ 2 μ}
    (hx : MemLp (fun ω => φ ω * x ω) 2 μ) (hy : MemLp (fun ω => φ ω * y ω) 2 μ) :
    MemLp (fun ω => φ ω * (x + y : Lp ℝ 2 μ) ω) 2 μ ∧
    mulLp μ φ (x + y) = mulLp μ φ x + mulLp μ φ y := by
  have hxy_ae : (fun ω => φ ω * x ω + φ ω * y ω) =ᵐ[μ]
      fun ω => φ ω * (x + y : Lp ℝ 2 μ) ω := by
    filter_upwards [Lp.coeFn_add x y] with ω hω
    simp only [Pi.add_apply] at hω
    rw [hω, mul_add]
  have hmem : MemLp (fun ω => φ ω * (x + y : Lp ℝ 2 μ) ω) 2 μ :=
    (hx.add hy).ae_eq hxy_ae
  refine ⟨hmem, lp_eq_of_ae ?_⟩
  filter_upwards [mulLp_coeFn hmem, mulLp_coeFn hx, mulLp_coeFn hy,
    Lp.coeFn_add x y, Lp.coeFn_add (mulLp μ φ x) (mulLp μ φ y)] with ω h1 h2 h3 h4 h5
  simp only [Pi.add_apply] at h4 h5
  rw [h1, h4, h5, h2, h3, mul_add]

private lemma mulLp_sub {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {φ : Ω → ℝ} {x y : Lp ℝ 2 μ}
    (hx : MemLp (fun ω => φ ω * x ω) 2 μ) (hy : MemLp (fun ω => φ ω * y ω) 2 μ) :
    MemLp (fun ω => φ ω * (x - y : Lp ℝ 2 μ) ω) 2 μ ∧
    mulLp μ φ (x - y) = mulLp μ φ x - mulLp μ φ y := by
  have hxy_ae : (fun ω => φ ω * x ω - φ ω * y ω) =ᵐ[μ]
      fun ω => φ ω * (x - y : Lp ℝ 2 μ) ω := by
    filter_upwards [Lp.coeFn_sub x y] with ω hω
    simp only [Pi.sub_apply] at hω
    rw [hω, mul_sub]
  have hmem : MemLp (fun ω => φ ω * (x - y : Lp ℝ 2 μ) ω) 2 μ :=
    (hx.sub hy).ae_eq hxy_ae
  refine ⟨hmem, lp_eq_of_ae ?_⟩
  filter_upwards [mulLp_coeFn hmem, mulLp_coeFn hx, mulLp_coeFn hy,
    Lp.coeFn_sub x y, Lp.coeFn_sub (mulLp μ φ x) (mulLp μ φ y)] with ω h1 h2 h3 h4 h5
  simp only [Pi.sub_apply] at h4 h5
  rw [h1, h4, h5, h2, h3, mul_sub]

private lemma mulLp_smul {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {φ : Ω → ℝ} {x : Lp ℝ 2 μ} (c : ℝ)
    (hx : MemLp (fun ω => φ ω * x ω) 2 μ) :
    MemLp (fun ω => φ ω * (c • x : Lp ℝ 2 μ) ω) 2 μ ∧
    mulLp μ φ (c • x) = c • mulLp μ φ x := by
  have hcx_ae : (fun ω => c * (φ ω * x ω)) =ᵐ[μ]
      fun ω => φ ω * (c • x : Lp ℝ 2 μ) ω := by
    filter_upwards [Lp.coeFn_smul c x] with ω hω
    simp only [Pi.smul_apply, smul_eq_mul] at hω
    rw [hω]; ring
  have hmem : MemLp (fun ω => φ ω * (c • x : Lp ℝ 2 μ) ω) 2 μ :=
    (hx.const_mul c).ae_eq hcx_ae
  refine ⟨hmem, lp_eq_of_ae ?_⟩
  filter_upwards [mulLp_coeFn hmem, mulLp_coeFn hx,
    Lp.coeFn_smul c x, Lp.coeFn_smul c (mulLp μ φ x)] with ω h1 h2 h3 h4
  simp only [Pi.smul_apply, smul_eq_mul] at h3 h4
  rw [h1, h3, h4, h2]; ring

private lemma formUnitary_sub {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {a : Ω → ℝ} {x y : Lp ℝ 2 μ} (hx : x ∈ formDom μ a) (hy : y ∈ formDom μ a) :
    x - y ∈ formDom μ a ∧ formUnitary μ a (x - y) = formUnitary μ a x - formUnitary μ a y :=
  mulLp_sub hx hy

private lemma formUnitary_smul {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {a : Ω → ℝ} {x : Lp ℝ 2 μ} (c : ℝ) (hx : x ∈ formDom μ a) :
    c • x ∈ formDom μ a ∧ formUnitary μ a (c • x) = c • formUnitary μ a x :=
  mulLp_smul c hx

private lemma mulLp_comp {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {φ ψ : Ω → ℝ} {x : Lp ℝ 2 μ}
    (hψ : MemLp (fun ω => ψ ω * x ω) 2 μ)
    (hφψ : MemLp (fun ω => (φ ω * ψ ω) * x ω) 2 μ) :
    MemLp (fun ω => φ ω * mulLp μ ψ x ω) 2 μ ∧
    mulLp μ φ (mulLp μ ψ x) = mulLp μ (fun ω => φ ω * ψ ω) x := by
  have h_ae : (fun ω => (φ ω * ψ ω) * x ω) =ᵐ[μ] fun ω => φ ω * mulLp μ ψ x ω := by
    filter_upwards [mulLp_coeFn hψ] with ω hω
    rw [hω, mul_assoc]
  have hmem : MemLp (fun ω => φ ω * mulLp μ ψ x ω) 2 μ := hφψ.ae_eq h_ae
  refine ⟨hmem, lp_eq_of_ae ?_⟩
  filter_upwards [mulLp_coeFn hmem, mulLp_coeFn hψ, mulLp_coeFn hφψ] with ω h1 h2 h3
  rw [h1, h2, h3, mul_assoc]

private lemma mulLp_norm_le_of_bound {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {φ : Ω → ℝ} {C : ℝ} (hC : 0 ≤ C) (hφm : Measurable φ) (hφb : ∀ ω, |φ ω| ≤ C)
    (x : Lp ℝ 2 μ) :
    ‖mulLp μ φ x‖ ≤ C * ‖x‖ := by
  have hmem := memLp_mul_of_bound hφm hφb x
  have hsq : ‖mulLp μ φ x‖ ^ 2 ≤ (C * ‖x‖) ^ 2 := by
    rw [lp_norm_sq_eq_integral, mul_pow, lp_norm_sq_eq_integral, ← integral_const_mul]
    have h1 : Integrable (fun ω => (mulLp μ φ x ω) ^ 2) μ := (Lp.memLp _).integrable_sq
    have h2 : Integrable (fun ω => C ^ 2 * (x ω) ^ 2) μ :=
      ((Lp.memLp x).integrable_sq).const_mul (C ^ 2)
    refine integral_mono_ae h1 h2 ?_
    filter_upwards [mulLp_coeFn hmem] with ω hω
    rw [hω, mul_pow]
    have hab : (φ ω) ^ 2 ≤ C ^ 2 := by
      rw [← sq_abs (φ ω)]
      exact sq_le_sq' (by linarith [abs_nonneg (φ ω)]) (hφb ω)
    exact mul_le_mul_of_nonneg_right hab (sq_nonneg _)
  have hnn : 0 ≤ C * ‖x‖ := mul_nonneg hC (norm_nonneg x)
  nlinarith [norm_nonneg (mulLp μ φ x)]

/-! ### Section 3: Spectral semigroup and form domain basics -/

private lemma semigroup_memLp {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {a : Ω → ℝ} (ha_m : Measurable a) (ha_nn : ∀ ω, 0 ≤ a ω)
    {t : ℝ} (ht : 0 ≤ t) (x : Lp ℝ 2 μ) :
    MemLp (fun ω => Real.exp (-t * a ω) * x ω) 2 μ := by
  refine memLp_mul_of_bound (C := 1) ((ha_m.const_mul (-t)).exp) (fun ω => ?_) x
  rw [abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (by nlinarith [ha_nn ω])

private lemma semigroup_coeFn {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {a : Ω → ℝ} (ha_m : Measurable a) (ha_nn : ∀ ω, 0 ≤ a ω)
    {t : ℝ} (ht : 0 ≤ t) (x : Lp ℝ 2 μ) :
    (semigroup μ a t x : Ω → ℝ) =ᵐ[μ] fun ω => Real.exp (-t * a ω) * x ω :=
  mulLp_coeFn (semigroup_memLp ha_m ha_nn ht x)

private lemma semigroup_zero {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {a : Ω → ℝ} (ha_m : Measurable a) (ha_nn : ∀ ω, 0 ≤ a ω) (x : Lp ℝ 2 μ) :
    semigroup μ a 0 x = x := by
  refine lp_eq_of_ae ?_
  filter_upwards [semigroup_coeFn ha_m ha_nn le_rfl x] with ω hω
  simp [hω]

private lemma semigroup_add_time {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {a : Ω → ℝ} (ha_m : Measurable a) (ha_nn : ∀ ω, 0 ≤ a ω)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (x : Lp ℝ 2 μ) :
    semigroup μ a (s + t) x = semigroup μ a s (semigroup μ a t x) := by
  refine lp_eq_of_ae ?_
  filter_upwards [semigroup_coeFn ha_m ha_nn (add_nonneg hs ht) x,
    semigroup_coeFn ha_m ha_nn hs (semigroup μ a t x),
    semigroup_coeFn ha_m ha_nn ht x] with ω hst hs' ht'
  rw [hst, hs', ht', ← mul_assoc, ← Real.exp_add]
  congr 2
  ring

private lemma semigroup_map_add {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {a : Ω → ℝ} (ha_m : Measurable a) (ha_nn : ∀ ω, 0 ≤ a ω)
    {t : ℝ} (ht : 0 ≤ t) (x y : Lp ℝ 2 μ) :
    semigroup μ a t (x + y) = semigroup μ a t x + semigroup μ a t y :=
  (mulLp_add (semigroup_memLp ha_m ha_nn ht x) (semigroup_memLp ha_m ha_nn ht y)).2

private lemma semigroup_map_smul {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {a : Ω → ℝ} (ha_m : Measurable a) (ha_nn : ∀ ω, 0 ≤ a ω)
    {t : ℝ} (ht : 0 ≤ t) (c : ℝ) (x : Lp ℝ 2 μ) :
    semigroup μ a t (c • x) = c • semigroup μ a t x :=
  (mulLp_smul c (semigroup_memLp ha_m ha_nn ht x)).2

private lemma semigroup_norm_le {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {a : Ω → ℝ} (ha_m : Measurable a) (ha_nn : ∀ ω, 0 ≤ a ω)
    {t : ℝ} (ht : 0 ≤ t) (x : Lp ℝ 2 μ) :
    ‖semigroup μ a t x‖ ≤ ‖x‖ := by
  have h := mulLp_norm_le_of_bound (C := 1) zero_le_one
    ((ha_m.const_mul (-t)).exp) (fun ω => by
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (by nlinarith [ha_nn ω])) x
  simpa [semigroup] using h

private lemma semigroup_sub_norm_sq {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {a : Ω → ℝ} (ha_m : Measurable a) (ha_nn : ∀ ω, 0 ≤ a ω)
    {t : ℝ} (ht : 0 ≤ t) (x : Lp ℝ 2 μ) :
    ‖semigroup μ a t x - x‖ ^ 2 = ∫ ω, ((1 - Real.exp (-t * a ω)) * x ω) ^ 2 ∂μ := by
  rw [lp_norm_sq_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (semigroup μ a t x) x,
    semigroup_coeFn ha_m ha_nn ht x] with ω hsub hsem
  simp only [Pi.sub_apply] at hsub
  rw [hsub, hsem]
  ring

private lemma semigroup_tendsto_zero {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {a : Ω → ℝ} (ha_m : Measurable a) (ha_nn : ∀ ω, 0 ≤ a ω) (x : Lp ℝ 2 μ) :
    Tendsto (fun t => ‖semigroup μ a t x - x‖) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hsq : Tendsto (fun t => ∫ ω, ((1 - Real.exp (-t * a ω)) * x ω) ^ 2 ∂μ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (∫ _ : Ω, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun ω => (x ω) ^ 2) ?_ ?_ ((Lp.memLp x).integrable_sq) ?_
    · refine eventually_nhdsWithin_of_forall fun t _ => ?_
      have h1 : AEStronglyMeasurable (fun ω => (1 - Real.exp (-t * a ω)) * x ω) μ :=
        (measurable_const.sub ((ha_m.const_mul (-t)).exp)).aestronglyMeasurable.mul
          (Lp.aestronglyMeasurable x)
      exact h1.pow 2
    · refine eventually_nhdsWithin_of_forall fun t ht => Filter.Eventually.of_forall fun ω => ?_
      have h0 : 0 ≤ 1 - Real.exp (-t * a ω) := by
        have : -t * a ω = -(t * a ω) := by ring
        rw [this]
        exact one_sub_exp_neg_nonneg (mul_nonneg (le_of_lt ht) (ha_nn ω))
      have h1 : 1 - Real.exp (-t * a ω) ≤ 1 := by
        have : -t * a ω = -(t * a ω) := by ring
        rw [this]
        exact one_sub_exp_neg_le_one
      have hsq1 : (1 - Real.exp (-t * a ω)) ^ 2 ≤ 1 := by nlinarith
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg (x ω)) hsq1
    · refine Filter.Eventually.of_forall fun ω => ?_
      have hcont : Continuous (fun t : ℝ => ((1 - Real.exp (-t * a ω)) * x ω) ^ 2) := by
        fun_prop
      have htend : Tendsto (fun t : ℝ => ((1 - Real.exp (-t * a ω)) * x ω) ^ 2)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (((1 - Real.exp (-0 * a ω)) * x ω) ^ 2)) :=
        (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
      simpa using htend
  simp only [integral_zero] at hsq
  have hnorm_sq : Tendsto (fun t => ‖semigroup μ a t x - x‖ ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    refine hsq.congr' ?_
    refine eventually_nhdsWithin_of_forall fun t ht => ?_
    exact (semigroup_sub_norm_sq ha_m ha_nn (le_of_lt ht) x).symm
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hnorm_sq
  rw [Real.sqrt_zero] at hsqrt
  refine hsqrt.congr (fun t => ?_)
  exact Real.sqrt_sq (norm_nonneg _)

/-! ### Section 4: Part 1 — Form domain unitary isomorphism and semigroup restriction -/

private lemma formDom_zero {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} (a : Ω → ℝ) :
    (0 : Lp ℝ 2 μ) ∈ formDom μ a := by
  change MemLp (fun ω => Real.sqrt (1 + a ω) * (0 : Lp ℝ 2 μ) ω) 2 μ
  refine (MemLp.zero (p := 2) (μ := μ)).ae_eq ?_
  filter_upwards [Lp.coeFn_zero ℝ 2 μ] with ω hω
  simp only [Pi.zero_apply] at hω ⊢
  rw [hω, mul_zero]

private lemma formUnitary_inner {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {a : Ω → ℝ} (ha_nn : ∀ ω, 0 ≤ a ω)
    {x y : Lp ℝ 2 μ} (hx : x ∈ formDom μ a) (hy : y ∈ formDom μ a) :
    formInner μ a x y = inner ℝ (formUnitary μ a x) (formUnitary μ a y) := by
  rw [formInner, lp_inner_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [formUnitary_coeFn hx, formUnitary_coeFn hy] with ω hωx hωy
  rw [hωx, hωy]
  have h1 : 0 ≤ 1 + a ω := by linarith [ha_nn ω]
  have hsq : Real.sqrt (1 + a ω) * Real.sqrt (1 + a ω) = 1 + a ω := Real.mul_self_sqrt h1
  calc (1 + a ω) * x ω * y ω
      = (Real.sqrt (1 + a ω) * Real.sqrt (1 + a ω)) * x ω * y ω := by rw [hsq]
    _ = (Real.sqrt (1 + a ω) * x ω) * (Real.sqrt (1 + a ω) * y ω) := by ring

private lemma formNorm_eq_unitary {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {a : Ω → ℝ} (ha_nn : ∀ ω, 0 ≤ a ω)
    {x : Lp ℝ 2 μ} (hx : x ∈ formDom μ a) :
    formNorm μ a x = ‖formUnitary μ a x‖ := by
  rw [formNorm, formUnitary_inner ha_nn hx hx, real_inner_self_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg _)]

private lemma formInner_eq_inner_opA {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {a : Ω → ℝ} {x y : Lp ℝ 2 μ} (hy : y ∈ domA μ a) :
    formInner μ a x y = inner ℝ x (opA μ a y) + inner ℝ x y := by
  rw [formInner, lp_inner_eq_integral, lp_inner_eq_integral]
  have h1 : Integrable (fun ω => x ω * opA μ a y ω) μ :=
    (Lp.memLp x).integrable_mul (Lp.memLp (opA μ a y))
  have h2 : Integrable (fun ω => x ω * y ω) μ :=
    (Lp.memLp x).integrable_mul (Lp.memLp y)
  rw [← integral_add h1 h2]
  refine integral_congr_ae ?_
  filter_upwards [opA_coeFn hy] with ω hω
  rw [hω]
  ring

private lemma formUnitary_inv_memLp {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {a : Ω → ℝ} (ha_m : Measurable a) (ha_nn : ∀ ω, 0 ≤ a ω) (y : Lp ℝ 2 μ) :
    MemLp (fun ω => (Real.sqrt (1 + a ω))⁻¹ * y ω) 2 μ := by
  have hmeas : Measurable (fun ω => (Real.sqrt (1 + a ω))⁻¹) :=
    ((measurable_const.add ha_m).sqrt).inv
  refine memLp_mul_of_bound (C := 1) hmeas (fun ω => ?_) y
  have h1 : 1 ≤ Real.sqrt (1 + a ω) :=
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + a ω) := Real.sqrt_le_sqrt (by linarith [ha_nn ω])
  have hpos : 0 < Real.sqrt (1 + a ω) := lt_of_lt_of_le zero_lt_one h1
  rw [abs_of_pos (inv_pos.mpr hpos)]
  exact inv_le_one_of_one_le₀ h1

private lemma formUnitary_bijOn {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {a : Ω → ℝ} (ha_m : Measurable a) (ha_nn : ∀ ω, 0 ≤ a ω) :
    Set.BijOn (formUnitary μ a) (formDom μ a) Set.univ := by
  refine ⟨fun _ _ => Set.mem_univ _, ?_, ?_⟩
  · intro x hx y hy hxy
    refine lp_eq_of_ae ?_
    have hae : (formUnitary μ a x : Ω → ℝ) =ᵐ[μ] formUnitary μ a y := by
      rw [hxy]
    filter_upwards [formUnitary_coeFn hx, formUnitary_coeFn hy, hae] with ω hωx hωy heq
    have hpos : 0 < Real.sqrt (1 + a ω) := Real.sqrt_pos.mpr (by linarith [ha_nn ω])
    have : Real.sqrt (1 + a ω) * x ω = Real.sqrt (1 + a ω) * y ω := by
      rw [← hωx, ← hωy, heq]
    exact mul_left_cancel₀ hpos.ne' this
  · intro y _
    let x := mulLp μ (fun ω => (Real.sqrt (1 + a ω))⁻¹) y
    have hinv := formUnitary_inv_memLp ha_m ha_nn y
    have hprod_ae : (fun ω => (Real.sqrt (1 + a ω) * (Real.sqrt (1 + a ω))⁻¹) * y ω) =ᵐ[μ] y := by
      refine Filter.Eventually.of_forall fun ω => ?_
      dsimp only
      have hpos : Real.sqrt (1 + a ω) ≠ 0 :=
        (Real.sqrt_pos.mpr (by linarith [ha_nn ω])).ne'
      rw [mul_inv_cancel₀ hpos, one_mul]
    have hprod : MemLp (fun ω => (Real.sqrt (1 + a ω) * (Real.sqrt (1 + a ω))⁻¹) * y ω) 2 μ :=
      (Lp.memLp y).ae_eq hprod_ae.symm
    have hcomp := mulLp_comp hinv hprod
    refine ⟨x, hcomp.1, ?_⟩
    change mulLp μ (fun ω => Real.sqrt (1 + a ω)) x = y
    rw [hcomp.2]
    exact mulLp_eq_of_ae hprod hprod_ae

private lemma formDom_complete {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {a : Ω → ℝ} (ha_m : Measurable a) (ha_nn : ∀ ω, 0 ≤ a ω)
    (u : ℕ → Lp ℝ 2 μ) (hu : ∀ n, u n ∈ formDom μ a)
    (hcauchy : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, formNorm μ a (u m - u n) < ε) :
    ∃ x ∈ formDom μ a, Tendsto (fun n => formNorm μ a (u n - x)) atTop (nhds 0) := by
  have hvc : CauchySeq (fun n => formUnitary μ a (u n)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hcauchy ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    have hsub := formUnitary_sub (hu m) (hu n)
    rw [← hsub.2, ← formNorm_eq_unitary ha_nn hsub.1]
    exact hN m hm n hn
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hvc
  obtain ⟨x, hx, hUx⟩ := (formUnitary_bijOn ha_m ha_nn).surjOn (Set.mem_univ y)
  refine ⟨x, hx, ?_⟩
  have hnorm : Tendsto (fun n => ‖formUnitary μ a (u n) - y‖) atTop (nhds 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hy
  refine hnorm.congr (fun n => ?_)
  have hsub := formUnitary_sub (hu n) hx
  rw [← hUx, ← hsub.2, ← formNorm_eq_unitary ha_nn hsub.1]

private lemma semigroup_formDom_comm {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {a : Ω → ℝ} (ha_m : Measurable a) (ha_nn : ∀ ω, 0 ≤ a ω)
    {t : ℝ} (ht : 0 ≤ t) {x : Lp ℝ 2 μ} (hx : x ∈ formDom μ a) :
    semigroup μ a t x ∈ formDom μ a ∧
    formUnitary μ a (semigroup μ a t x) = semigroup μ a t (formUnitary μ a x) := by
  have hsem := semigroup_memLp ha_m ha_nn ht x
  have hsemU := semigroup_memLp ha_m ha_nn ht (formUnitary μ a x)
  have hprod_ae : (fun ω => Real.exp (-t * a ω) * formUnitary μ a x ω) =ᵐ[μ]
      fun ω => (Real.sqrt (1 + a ω) * Real.exp (-t * a ω)) * x ω := by
    filter_upwards [formUnitary_coeFn hx] with ω hω
    rw [hω]; ring
  have hprod : MemLp (fun ω => (Real.sqrt (1 + a ω) * Real.exp (-t * a ω)) * x ω) 2 μ :=
    hsemU.ae_eq hprod_ae
  have hcomp := mulLp_comp hsem hprod
  refine ⟨hcomp.1, ?_⟩
  change mulLp μ (fun ω => Real.sqrt (1 + a ω)) (mulLp μ (fun ω => Real.exp (-t * a ω)) x) =
    semigroup μ a t (formUnitary μ a x)
  rw [hcomp.2]
  exact mulLp_eq_of_ae hprod
    (hprod_ae.symm.trans (semigroup_coeFn ha_m ha_nn ht (formUnitary μ a x)).symm)

private lemma semigroup_formNorm_le {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {a : Ω → ℝ} (ha_m : Measurable a) (ha_nn : ∀ ω, 0 ≤ a ω)
    {t : ℝ} (ht : 0 ≤ t) {x : Lp ℝ 2 μ} (hx : x ∈ formDom μ a) :
    formNorm μ a (semigroup μ a t x) ≤ formNorm μ a x := by
  obtain ⟨hmem, hcomm⟩ := semigroup_formDom_comm ha_m ha_nn ht hx
  rw [formNorm_eq_unitary ha_nn hmem, formNorm_eq_unitary ha_nn hx, hcomm]
  exact semigroup_norm_le ha_m ha_nn ht (formUnitary μ a x)

private lemma semigroup_formNorm_tendsto_zero {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {a : Ω → ℝ} (ha_m : Measurable a) (ha_nn : ∀ ω, 0 ≤ a ω)
    {x : Lp ℝ 2 μ} (hx : x ∈ formDom μ a) :
    Tendsto (fun t => formNorm μ a (semigroup μ a t x - x))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have h := semigroup_tendsto_zero ha_m ha_nn (formUnitary μ a x)
  refine h.congr' ?_
  refine eventually_nhdsWithin_of_forall fun t ht => ?_
  dsimp only
  obtain ⟨hmem, hcomm⟩ := semigroup_formDom_comm ha_m ha_nn (le_of_lt ht) hx
  have hsub := formUnitary_sub hmem hx
  rw [formNorm_eq_unitary ha_nn hsub.1, hsub.2, hcomm]

/-! ### Section 5: Part 2 — Restricted generator `A₁` and self-adjointness -/

private lemma domA1_iff_unitary {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {a : Ω → ℝ} (ha_m : Measurable a) (ha_nn : ∀ ω, 0 ≤ a ω) (x : Lp ℝ 2 μ) :
    x ∈ domA1 μ a ↔ x ∈ formDom μ a ∧ formUnitary μ a x ∈ domA μ a := by
  constructor
  · rintro ⟨hxA, hAxQ⟩
    have hprod : MemLp (fun ω => a ω * (Real.sqrt (1 + a ω) * x ω)) 2 μ := by
      refine hAxQ.ae_eq ?_
      filter_upwards [opA_coeFn hxA] with ω hω
      rw [hω]; ring
    have hxQ : x ∈ formDom μ a := by
      have hmeas : AEStronglyMeasurable (fun ω => Real.sqrt (1 + a ω) * x ω) μ :=
        (measurable_const.add ha_m).sqrt.aestronglyMeasurable.mul (Lp.aestronglyMeasurable x)
      have hdom : MemLp (fun ω => (2 : ℝ) * ‖x ω‖ + ‖a ω * (Real.sqrt (1 + a ω) * x ω)‖) 2 μ :=
        (((Lp.memLp x).norm).const_mul 2).add hprod.norm
      refine hdom.mono hmeas (Filter.Eventually.of_forall fun ω => ?_)
      have ha0 := ha_nn ω
      have hs0 : 0 ≤ Real.sqrt (1 + a ω) := Real.sqrt_nonneg _
      simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hs0, abs_of_nonneg ha0]
      have hdom_nn : 0 ≤ 2 * |x ω| + a ω * (Real.sqrt (1 + a ω) * |x ω|) := by positivity
      rw [abs_of_nonneg hdom_nn]
      by_cases hle : a ω ≤ 1
      · have hsq : Real.sqrt (1 + a ω) ≤ 2 := by
          rw [Real.sqrt_le_left (by norm_num)]
          linarith
        have h1 : Real.sqrt (1 + a ω) * |x ω| ≤ 2 * |x ω| :=
          mul_le_mul_of_nonneg_right hsq (abs_nonneg _)
        have h2 : 0 ≤ a ω * (Real.sqrt (1 + a ω) * |x ω|) := by positivity
        linarith
      · push Not at hle
        have h1 : Real.sqrt (1 + a ω) * |x ω| ≤ a ω * (Real.sqrt (1 + a ω) * |x ω|) := by
          nlinarith [mul_nonneg hs0 (abs_nonneg (x ω))]
        linarith [abs_nonneg (x ω)]
    refine ⟨hxQ, ?_⟩
    change MemLp (fun ω => a ω * formUnitary μ a x ω) 2 μ
    refine hprod.ae_eq ?_
    filter_upwards [formUnitary_coeFn hxQ] with ω hω
    rw [hω]
  · rintro ⟨hxQ, hUxA⟩
    have hprod : MemLp (fun ω => Real.sqrt (1 + a ω) * (a ω * x ω)) 2 μ := by
      refine hUxA.ae_eq ?_
      filter_upwards [formUnitary_coeFn hxQ] with ω hω
      rw [hω]; ring
    have hxA : x ∈ domA μ a := by
      have hmeas : AEStronglyMeasurable (fun ω => a ω * x ω) μ :=
        ha_m.aestronglyMeasurable.mul (Lp.aestronglyMeasurable x)
      refine hprod.mono hmeas (Filter.Eventually.of_forall fun ω => ?_)
      have h1 : 1 ≤ Real.sqrt (1 + a ω) :=
        calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ ≤ Real.sqrt (1 + a ω) := Real.sqrt_le_sqrt (by linarith [ha_nn ω])
      simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by linarith : 0 ≤ Real.sqrt (1 + a ω))]
      exact le_mul_of_one_le_left (by positivity) h1
    refine ⟨hxA, ?_⟩
    change MemLp (fun ω => Real.sqrt (1 + a ω) * opA μ a x ω) 2 μ
    refine hprod.ae_eq ?_
    filter_upwards [opA_coeFn hxA] with ω hω
    rw [hω]

private lemma domA1_iff_three_halves {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {a : Ω → ℝ} (ha_m : Measurable a) (ha_nn : ∀ ω, 0 ≤ a ω) (x : Lp ℝ 2 μ) :
    x ∈ domA1 μ a ↔
      MemLp (fun ω => (1 + a ω) * Real.sqrt (1 + a ω) * x ω) 2 μ := by
  rw [domA1_iff_unitary ha_m ha_nn]
  constructor
  · rintro ⟨hxQ, hUxA⟩
    have h1 : MemLp (fun ω => a ω * (Real.sqrt (1 + a ω) * x ω)) 2 μ := by
      refine hUxA.ae_eq ?_
      filter_upwards [formUnitary_coeFn hxQ] with ω hω
      rw [hω]
    refine (hxQ.add h1).ae_eq (Filter.Eventually.of_forall fun ω => ?_)
    dsimp only [Pi.add_apply]
    ring
  · intro h32
    have hmeasQ : AEStronglyMeasurable (fun ω => Real.sqrt (1 + a ω) * x ω) μ :=
      (measurable_const.add ha_m).sqrt.aestronglyMeasurable.mul (Lp.aestronglyMeasurable x)
    have hxQ : x ∈ formDom μ a := by
      refine h32.mono hmeasQ (Filter.Eventually.of_forall fun ω => ?_)
      have ha0 := ha_nn ω
      have hs0 := Real.sqrt_nonneg (1 + a ω)
      simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 + a ω),
        abs_of_nonneg hs0]
      nlinarith [mul_nonneg hs0 (abs_nonneg (x ω))]
    refine ⟨hxQ, ?_⟩
    have hmeasA : AEStronglyMeasurable (fun ω => a ω * formUnitary μ a x ω) μ :=
      ha_m.aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)
    refine h32.mono hmeasA ?_
    filter_upwards [formUnitary_coeFn hxQ] with ω hω
    have ha0 := ha_nn ω
    have hs0 := Real.sqrt_nonneg (1 + a ω)
    rw [hω]
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg ha0,
      abs_of_nonneg (by linarith : 0 ≤ 1 + a ω), abs_of_nonneg hs0]
    nlinarith [mul_nonneg hs0 (abs_nonneg (x ω))]

private lemma formUnitary_opA {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {a : Ω → ℝ} (ha_m : Measurable a) (ha_nn : ∀ ω, 0 ≤ a ω)
    {x : Lp ℝ 2 μ} (hx : x ∈ domA1 μ a) :
    formUnitary μ a (opA μ a x) = opA μ a (formUnitary μ a x) := by
  obtain ⟨hxQ, hUxA⟩ := (domA1_iff_unitary ha_m ha_nn x).mp hx
  refine lp_eq_of_ae ?_
  filter_upwards [formUnitary_coeFn hx.2, opA_coeFn hx.1, opA_coeFn hUxA, formUnitary_coeFn hxQ]
    with ω h1 h2 h3 h4
  rw [h1, h2, h3, h4]
  ring

private lemma opA_generator_forward {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {a : Ω → ℝ} (ha_m : Measurable a) (ha_nn : ∀ ω, 0 ≤ a ω)
    {u : Lp ℝ 2 μ} (hu : u ∈ domA μ a) :
    Tendsto (fun t : ℝ => ‖t⁻¹ • (u - semigroup μ a t u) - opA μ a u‖)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hsq : Tendsto
      (fun t : ℝ => ∫ ω, ((t⁻¹ * (1 - Real.exp (-t * a ω)) - a ω) * u ω) ^ 2 ∂μ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (∫ _ : Ω, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun ω => (a ω * u ω) ^ 2) ?_ ?_ (hu.integrable_sq) ?_
    · refine eventually_nhdsWithin_of_forall fun t _ => ?_
      have h1 : AEStronglyMeasurable
          (fun ω => (t⁻¹ * (1 - Real.exp (-t * a ω)) - a ω) * u ω) μ :=
        (((measurable_const.mul (measurable_const.sub ((ha_m.const_mul (-t)).exp))).sub
          ha_m).aestronglyMeasurable).mul (Lp.aestronglyMeasurable u)
      exact h1.pow 2
    · refine eventually_nhdsWithin_of_forall fun t ht => Filter.Eventually.of_forall fun ω => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_pow, mul_pow]
      have hab := abs_diff_quot_exp_le ht (ha_nn ω)
      have hsq_le : (t⁻¹ * (1 - Real.exp (-t * a ω)) - a ω) ^ 2 ≤ (a ω) ^ 2 := by
        rw [← sq_abs (t⁻¹ * (1 - Real.exp (-t * a ω)) - a ω)]
        exact sq_le_sq' (by linarith [abs_nonneg (t⁻¹ * (1 - Real.exp (-t * a ω)) - a ω)]) hab
      exact mul_le_mul_of_nonneg_right hsq_le (sq_nonneg _)
    · refine Filter.Eventually.of_forall fun ω => ?_
      have ht1 : Tendsto (fun t : ℝ => (t⁻¹ * (1 - Real.exp (-t * a ω)) - a ω) * u ω)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        simpa [sub_self, zero_mul] using
          ((tendsto_diff_quot_exp (a ω)).sub_const (a ω)).mul_const (u ω)
      have ht2 : Tendsto (fun r : ℝ => r ^ 2) (nhds 0) (nhds 0) := by
        simpa using (continuous_pow 2).tendsto (0 : ℝ)
      exact ht2.comp ht1
  simp only [integral_zero] at hsq
  have hnorm_sq : Tendsto (fun t : ℝ => ‖t⁻¹ • (u - semigroup μ a t u) - opA μ a u‖ ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    refine hsq.congr' ?_
    refine eventually_nhdsWithin_of_forall fun t ht => ?_
    dsimp only
    rw [lp_norm_sq_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (t⁻¹ • (u - semigroup μ a t u)) (opA μ a u),
      Lp.coeFn_smul t⁻¹ (u - semigroup μ a t u),
      Lp.coeFn_sub u (semigroup μ a t u),
      semigroup_coeFn ha_m ha_nn (le_of_lt ht) u,
      opA_coeFn hu] with ω h1 h2 h3 h4 h5
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 h3
    rw [h1, h2, h3, h4, h5]
    ring
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hnorm_sq
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun t => Real.sqrt_sq (norm_nonneg _)

private lemma opA_generator_converse {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {a : Ω → ℝ} (ha_m : Measurable a) (ha_nn : ∀ ω, 0 ≤ a ω)
    {u v : Lp ℝ 2 μ}
    (htend : Tendsto (fun t : ℝ => ‖t⁻¹ • (u - semigroup μ a t u) - v‖)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) :
    u ∈ domA μ a ∧ opA μ a u = v := by
  have : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  have hae_all : ∀ N : ℕ, ∀ᵐ ω ∂μ, a ω ≤ (N : ℝ) → a ω * u ω = v ω := by
    intro N
    let χ : Ω → ℝ := fun ω => if a ω ≤ (N : ℝ) then 1 else 0
    have hχm : Measurable χ :=
      Measurable.ite (measurableSet_le ha_m measurable_const) measurable_const measurable_const
    have hχb : ∀ ω, |χ ω| ≤ 1 := by
      intro ω
      dsimp only [χ]
      split_ifs <;> norm_num
    let uN := mulLp μ χ u
    let vN := mulLp μ χ v
    have huN_mem := memLp_mul_of_bound hχm hχb u
    have hvN_mem := memLp_mul_of_bound hχm hχb v
    have huN_dom : uN ∈ domA μ a := by
      have haχm : Measurable (fun ω => a ω * χ ω) := ha_m.mul hχm
      have haχb : ∀ ω, |a ω * χ ω| ≤ (N : ℝ) := by
        intro ω
        dsimp only [χ]
        split_ifs with h
        · rw [mul_one, abs_of_nonneg (ha_nn ω)]; exact h
        · simp
      have hprod := memLp_mul_of_bound haχm haχb u
      refine hprod.ae_eq ?_
      filter_upwards [mulLp_coeFn huN_mem] with ω hω
      rw [hω, mul_assoc]
    have h1 : Tendsto (fun t : ℝ => t⁻¹ • (uN - semigroup μ a t uN))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (opA μ a uN)) :=
      tendsto_iff_norm_sub_tendsto_zero.mpr (opA_generator_forward ha_m ha_nn huN_dom)
    have h2 : Tendsto (fun t : ℝ => t⁻¹ • (uN - semigroup μ a t uN))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds vN) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero'
        (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ htend
      refine eventually_nhdsWithin_of_forall fun t ht => ?_
      have heq : t⁻¹ • (uN - semigroup μ a t uN) - vN =
          mulLp μ χ (t⁻¹ • (u - semigroup μ a t u) - v) := by
        refine lp_eq_of_ae ?_
        have hmem_rhs := memLp_mul_of_bound hχm hχb (t⁻¹ • (u - semigroup μ a t u) - v)
        filter_upwards [Lp.coeFn_sub (t⁻¹ • (uN - semigroup μ a t uN)) vN,
          Lp.coeFn_smul t⁻¹ (uN - semigroup μ a t uN),
          Lp.coeFn_sub uN (semigroup μ a t uN),
          semigroup_coeFn ha_m ha_nn (le_of_lt ht) uN,
          mulLp_coeFn huN_mem, mulLp_coeFn hvN_mem,
          mulLp_coeFn hmem_rhs,
          Lp.coeFn_sub (t⁻¹ • (u - semigroup μ a t u)) v,
          Lp.coeFn_smul t⁻¹ (u - semigroup μ a t u),
          Lp.coeFn_sub u (semigroup μ a t u),
          semigroup_coeFn ha_m ha_nn (le_of_lt ht) u]
          with ω h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 h3 h8 h9 h10
        rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
        ring
      rw [heq]
      simpa using mulLp_norm_le_of_bound zero_le_one hχm hχb (t⁻¹ • (u - semigroup μ a t u) - v)
    have hEq : opA μ a uN = vN := tendsto_nhds_unique h1 h2
    have haeEq : (opA μ a uN : Ω → ℝ) =ᵐ[μ] vN := by rw [hEq]
    filter_upwards [opA_coeFn huN_dom, mulLp_coeFn huN_mem, mulLp_coeFn hvN_mem, haeEq]
      with ω hA hU hV hE
    intro hle
    have hχ1 : χ ω = 1 := if_pos hle
    have : a ω * (χ ω * u ω) = χ ω * v ω := by
      rw [← hU, ← hA, hE, hV]
    simpa [hχ1] using this
  have hae : (fun ω => a ω * u ω) =ᵐ[μ] v := by
    filter_upwards [ae_all_iff.mpr hae_all] with ω hω
    obtain ⟨N, hN⟩ := exists_nat_ge (a ω)
    exact hω N hN
  have huA : u ∈ domA μ a := (Lp.memLp v).ae_eq hae.symm
  exact ⟨huA, mulLp_eq_of_ae huA hae⟩

private lemma generator_iff {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {a : Ω → ℝ} (ha_m : Measurable a) (ha_nn : ∀ ω, 0 ≤ a ω)
    {x y : Lp ℝ 2 μ} (hx : x ∈ formDom μ a) (hy : y ∈ formDom μ a) :
    Tendsto (fun t : ℝ => formNorm μ a (t⁻¹ • (x - semigroup μ a t x) - y))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ↔
    x ∈ domA1 μ a ∧ opA μ a x = y := by
  have heq : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      formNorm μ a (t⁻¹ • (x - semigroup μ a t x) - y) =
      ‖t⁻¹ • (formUnitary μ a x - semigroup μ a t (formUnitary μ a x)) - formUnitary μ a y‖ := by
    refine eventually_nhdsWithin_of_forall fun t ht => ?_
    obtain ⟨hTxQ, hcomm⟩ := semigroup_formDom_comm ha_m ha_nn (le_of_lt ht) hx
    have hsub1 := formUnitary_sub hx hTxQ
    have hsmul := formUnitary_smul t⁻¹ hsub1.1
    have hsub2 := formUnitary_sub hsmul.1 hy
    rw [formNorm_eq_unitary ha_nn hsub2.1, hsub2.2, hsmul.2, hsub1.2, hcomm]
  rw [tendsto_congr' heq]
  constructor
  · intro htend
    obtain ⟨hUxA, hEq⟩ := opA_generator_converse ha_m ha_nn htend
    have hx1 : x ∈ domA1 μ a := (domA1_iff_unitary ha_m ha_nn x).mpr ⟨hx, hUxA⟩
    refine ⟨hx1, ?_⟩
    have hUeq : formUnitary μ a (opA μ a x) = formUnitary μ a y := by
      rw [formUnitary_opA ha_m ha_nn hx1, hEq]
    exact (formUnitary_bijOn ha_m ha_nn).injOn hx1.2 hy hUeq
  · rintro ⟨hx1, rfl⟩
    have hUxA := ((domA1_iff_unitary ha_m ha_nn x).mp hx1).2
    rw [formUnitary_opA ha_m ha_nn hx1]
    exact opA_generator_forward ha_m ha_nn hUxA

private lemma opA1_symm {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {a : Ω → ℝ} (ha_m : Measurable a) (ha_nn : ∀ ω, 0 ≤ a ω)
    {x y : Lp ℝ 2 μ} (hx : x ∈ domA1 μ a) (hy : y ∈ domA1 μ a) :
    formInner μ a (opA μ a x) y = formInner μ a x (opA μ a y) := by
  have hxQ := ((domA1_iff_unitary ha_m ha_nn x).mp hx).1
  have hyQ := ((domA1_iff_unitary ha_m ha_nn y).mp hy).1
  have hUxA := ((domA1_iff_unitary ha_m ha_nn x).mp hx).2
  have hUyA := ((domA1_iff_unitary ha_m ha_nn y).mp hy).2
  rw [formUnitary_inner ha_nn hx.2 hyQ, formUnitary_inner ha_nn hxQ hy.2,
    formUnitary_opA ha_m ha_nn hx, formUnitary_opA ha_m ha_nn hy,
    lp_inner_eq_integral, lp_inner_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [opA_coeFn hUxA, opA_coeFn hUyA] with ω h1 h2
  rw [h1, h2]; ring

private lemma opA1_nonneg {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {a : Ω → ℝ} (ha_m : Measurable a) (ha_nn : ∀ ω, 0 ≤ a ω)
    {x : Lp ℝ 2 μ} (hx : x ∈ domA1 μ a) :
    0 ≤ formInner μ a (opA μ a x) x := by
  have hxQ := ((domA1_iff_unitary ha_m ha_nn x).mp hx).1
  have hUxA := ((domA1_iff_unitary ha_m ha_nn x).mp hx).2
  rw [formUnitary_inner ha_nn hx.2 hxQ, formUnitary_opA ha_m ha_nn hx, lp_inner_eq_integral]
  have hnn : ∀ᵐ ω ∂μ, 0 ≤ opA μ a (formUnitary μ a x) ω * formUnitary μ a x ω := by
    filter_upwards [opA_coeFn hUxA] with ω hω
    rw [hω, mul_assoc]
    exact mul_nonneg (ha_nn ω) (mul_self_nonneg _)
  exact integral_nonneg_of_ae hnn

private lemma opA1_selfAdjoint {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {a : Ω → ℝ} (ha_m : Measurable a) (ha_nn : ∀ ω, 0 ≤ a ω)
    {y z : Lp ℝ 2 μ} (hy : y ∈ formDom μ a) (hz : z ∈ formDom μ a) :
    (∀ x ∈ domA1 μ a, formInner μ a (opA μ a x) y = formInner μ a x z) ↔
    (y ∈ domA1 μ a ∧ opA μ a y = z) := by
  constructor
  · intro hadj
    let u := formUnitary μ a y
    let v := formUnitary μ a z
    have htest : ∀ w ∈ domA μ a, inner ℝ (opA μ a w) u = inner ℝ w v := by
      intro w hw
      obtain ⟨x, hxQ, hUx⟩ := (formUnitary_bijOn ha_m ha_nn).surjOn (Set.mem_univ w)
      have hx1 : x ∈ domA1 μ a := (domA1_iff_unitary ha_m ha_nn x).mpr ⟨hxQ, by rwa [hUx]⟩
      have h := hadj x hx1
      rw [formUnitary_inner ha_nn hx1.2 hy, formUnitary_inner ha_nn hxQ hz,
        formUnitary_opA ha_m ha_nn hx1, hUx] at h
      exact h
    have hae_all : ∀ N : ℕ, ∀ᵐ ω ∂μ, a ω ≤ (N : ℝ) → a ω * u ω = v ω := by
      intro N
      let χ : Ω → ℝ := fun ω => if a ω ≤ (N : ℝ) then 1 else 0
      have hχm : Measurable χ :=
        Measurable.ite (measurableSet_le ha_m measurable_const) measurable_const measurable_const
      have hχb : ∀ ω, |χ ω| ≤ 1 := by
        intro ω; dsimp only [χ]; split_ifs <;> norm_num
      have haχm : Measurable (fun ω => χ ω * a ω) := hχm.mul ha_m
      have haχb : ∀ ω, |χ ω * a ω| ≤ (N : ℝ) := by
        intro ω; dsimp only [χ]; split_ifs with h
        · rw [one_mul, abs_of_nonneg (ha_nn ω)]; exact h
        · simp
      have ha2χm : Measurable (fun ω => a ω * (χ ω * a ω)) := ha_m.mul haχm
      have ha2χb : ∀ ω, |a ω * (χ ω * a ω)| ≤ (N : ℝ) ^ 2 := by
        intro ω; dsimp only [χ]; split_ifs with h
        · rw [one_mul, abs_mul, abs_of_nonneg (ha_nn ω)]
          nlinarith [ha_nn ω]
        · simp
      let w1 := mulLp μ (fun ω => χ ω * a ω) u
      let w2 := mulLp μ χ v
      let w := w1 - w2
      have hw1_mem := memLp_mul_of_bound haχm haχb u
      have hw2_mem := memLp_mul_of_bound hχm hχb v
      have hw_ae : (w : Ω → ℝ) =ᵐ[μ] fun ω => χ ω * (a ω * u ω - v ω) := by
        filter_upwards [Lp.coeFn_sub w1 w2, mulLp_coeFn hw1_mem, mulLp_coeFn hw2_mem]
          with ω h1 h2 h3
        simp only [Pi.sub_apply] at h1
        rw [h1, h2, h3]; ring
      have hw_dom : w ∈ domA μ a := by
        have h1 := memLp_mul_of_bound ha2χm ha2χb u
        have h2 := memLp_mul_of_bound haχm haχb v
        refine (h1.sub h2).ae_eq ?_
        filter_upwards [hw_ae] with ω hω
        dsimp only [Pi.sub_apply]
        rw [hω]; ring
      have h0 := htest w hw_dom
      rw [lp_inner_eq_integral, lp_inner_eq_integral] at h0
      have hint1 : Integrable (fun ω => opA μ a w ω * u ω) μ :=
        (Lp.memLp _).integrable_mul (Lp.memLp u)
      have hint2 : Integrable (fun ω => w ω * v ω) μ :=
        (Lp.memLp _).integrable_mul (Lp.memLp v)
      have hzero : ∫ ω, (opA μ a w ω * u ω - w ω * v ω) ∂μ = 0 := by
        rw [integral_sub hint1 hint2, h0, sub_self]
      have hsq_ae : (fun ω => opA μ a w ω * u ω - w ω * v ω) =ᵐ[μ]
          fun ω => χ ω * (a ω * u ω - v ω) ^ 2 := by
        filter_upwards [opA_coeFn hw_dom, hw_ae] with ω hA hW
        rw [hA, hW]
        ring
      have hint_sq : Integrable (fun ω => χ ω * (a ω * u ω - v ω) ^ 2) μ :=
        (hint1.sub hint2).congr hsq_ae
      have hzero_sq : ∫ ω, χ ω * (a ω * u ω - v ω) ^ 2 ∂μ = 0 := by
        rw [← integral_congr_ae hsq_ae]; exact hzero
      have hnn_sq : 0 ≤ᵐ[μ] fun ω => χ ω * (a ω * u ω - v ω) ^ 2 := by
        refine Filter.Eventually.of_forall fun ω => ?_
        have hχ0 : 0 ≤ χ ω := by dsimp only [χ]; split_ifs <;> norm_num
        exact mul_nonneg hχ0 (sq_nonneg _)
      have hae0 := (integral_eq_zero_iff_of_nonneg_ae hnn_sq hint_sq).mp hzero_sq
      filter_upwards [hae0] with ω hω
      intro hle
      have hχ1 : χ ω = 1 := if_pos hle
      simp only [Pi.zero_apply, hχ1, one_mul, sq_eq_zero_iff, sub_eq_zero] at hω
      exact hω
    have hae : (fun ω => a ω * u ω) =ᵐ[μ] v := by
      filter_upwards [ae_all_iff.mpr hae_all] with ω hω
      obtain ⟨N, hN⟩ := exists_nat_ge (a ω)
      exact hω N hN
    have huA : u ∈ domA μ a := (Lp.memLp v).ae_eq hae.symm
    have hy1 : y ∈ domA1 μ a := (domA1_iff_unitary ha_m ha_nn y).mpr ⟨hy, huA⟩
    refine ⟨hy1, ?_⟩
    have hUeq : formUnitary μ a (opA μ a y) = formUnitary μ a z := by
      rw [formUnitary_opA ha_m ha_nn hy1]
      exact mulLp_eq_of_ae huA hae
    exact (formUnitary_bijOn ha_m ha_nn).injOn hy1.2 hz hUeq
  · rintro ⟨hy1, rfl⟩ x hx1
    exact opA1_symm ha_m ha_nn hx1 hy1

private lemma opA1_add_id_bijOn {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {a : Ω → ℝ} (ha_m : Measurable a) (ha_nn : ∀ ω, 0 ≤ a ω) :
    Set.BijOn (fun x => opA μ a x + x) (domA1 μ a) (formDom μ a) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx1
    have hxQ := ((domA1_iff_unitary ha_m ha_nn x).mp hx1).1
    exact (mulLp_add hx1.2 hxQ).1
  · intro x hx1 y hy1 hxy
    dsimp only at hxy
    have hae : (opA μ a x + x : Lp ℝ 2 μ) =ᵐ[μ] (opA μ a y + y : Lp ℝ 2 μ) := by rw [hxy]
    refine lp_eq_of_ae ?_
    filter_upwards [hae, Lp.coeFn_add (opA μ a x) x, Lp.coeFn_add (opA μ a y) y,
      opA_coeFn hx1.1, opA_coeFn hy1.1] with ω h1 h2 h3 h4 h5
    simp only [Pi.add_apply] at h2 h3
    have hpos : (1 + a ω) ≠ 0 := by linarith [ha_nn ω]
    have : (1 + a ω) * x ω = (1 + a ω) * y ω := by
      have : opA μ a x ω + x ω = opA μ a y ω + y ω := by rw [← h2, ← h3, h1]
      rw [h4, h5] at this
      linarith
    exact mul_left_cancel₀ hpos this
  · intro z hzQ
    have hinv_m : Measurable (fun ω => (1 + a ω)⁻¹) := (measurable_const.add ha_m).inv
    have hinv_b : ∀ ω, |(1 + a ω)⁻¹| ≤ 1 := by
      intro ω
      have h1 : 1 ≤ 1 + a ω := by linarith [ha_nn ω]
      rw [abs_of_pos (inv_pos.mpr (by linarith))]
      exact inv_le_one_of_one_le₀ h1
    let x := mulLp μ (fun ω => (1 + a ω)⁻¹) z
    have hx_mem := memLp_mul_of_bound hinv_m hinv_b z
    have hrat_m : Measurable (fun ω => a ω * (1 + a ω)⁻¹) := ha_m.mul hinv_m
    have hrat_b : ∀ ω, |a ω * (1 + a ω)⁻¹| ≤ 1 := by
      intro ω
      have ha0 := ha_nn ω
      have h1 : 0 < 1 + a ω := by linarith
      rw [abs_of_nonneg (mul_nonneg ha0 (inv_nonneg.mpr h1.le))]
      calc a ω * (1 + a ω)⁻¹ ≤ (1 + a ω) * (1 + a ω)⁻¹ :=
            mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr h1.le)
        _ = 1 := mul_inv_cancel₀ h1.ne'
    have hxQ : x ∈ formDom μ a := by
      have hprod := memLp_mul_of_bound hinv_m hinv_b (formUnitary μ a z)
      refine hprod.ae_eq ?_
      filter_upwards [formUnitary_coeFn hzQ, mulLp_coeFn hx_mem] with ω h1 h2
      rw [h1, h2]; ring
    have hUxA : formUnitary μ a x ∈ domA μ a := by
      have hprod := memLp_mul_of_bound hrat_m hrat_b (formUnitary μ a z)
      refine hprod.ae_eq ?_
      filter_upwards [formUnitary_coeFn hzQ, formUnitary_coeFn hxQ, mulLp_coeFn hx_mem]
        with ω h1 h2 h3
      rw [h1, h2, h3]; ring
    have hx1 : x ∈ domA1 μ a := (domA1_iff_unitary ha_m ha_nn x).mpr ⟨hxQ, hUxA⟩
    refine ⟨x, hx1, lp_eq_of_ae ?_⟩
    filter_upwards [Lp.coeFn_add (opA μ a x) x, opA_coeFn hx1.1, mulLp_coeFn hx_mem]
      with ω h1 h2 h3
    simp only [Pi.add_apply] at h1
    rw [h1, h2, h3]
    have hpos : (1 + a ω) ≠ 0 := by linarith [ha_nn ω]
    calc a ω * ((1 + a ω)⁻¹ * z ω) + (1 + a ω)⁻¹ * z ω
        = ((1 + a ω) * (1 + a ω)⁻¹) * z ω := by ring
      _ = z ω := by rw [mul_inv_cancel₀ hpos, one_mul]

/-! ### Section 6: Part 3 — Exact inclusion `Q(A) ⊆ F_{1/2}` with sharp constant -/

private lemma formDom_semigroup_bound {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {a : Ω → ℝ} (ha_m : Measurable a) (ha_nn : ∀ ω, 0 ≤ a ω)
    {x : Lp ℝ 2 μ} (hx : x ∈ formDom μ a) {t : ℝ} (ht : 0 < t) :
    ‖semigroup μ a t x - x‖ ^ 2 ≤ t * ∫ ω, a ω * (x ω) ^ 2 ∂μ ∧
    ‖semigroup μ a t x - x‖ ≤ Real.sqrt t * formNorm μ a x := by
  have hform_int : Integrable (fun ω => (1 + a ω) * (x ω) ^ 2) μ := by
    refine (hx.integrable_sq).congr (Filter.Eventually.of_forall fun ω => ?_)
    dsimp only
    rw [mul_pow, Real.sq_sqrt (by linarith [ha_nn ω])]
  have hxsq_int : Integrable (fun ω => (x ω) ^ 2) μ := (Lp.memLp x).integrable_sq
  have haxsq_int : Integrable (fun ω => a ω * (x ω) ^ 2) μ := by
    refine (hform_int.sub hxsq_int).congr (Filter.Eventually.of_forall fun ω => ?_)
    simp only [Pi.sub_apply]
    ring
  have hfirst : ‖semigroup μ a t x - x‖ ^ 2 ≤ t * ∫ ω, a ω * (x ω) ^ 2 ∂μ := by
    rw [semigroup_sub_norm_sq ha_m ha_nn ht.le x, ← integral_const_mul]
    have h1 : Integrable (fun ω => ((1 - Real.exp (-t * a ω)) * x ω) ^ 2) μ := by
      refine ((Lp.memLp (semigroup μ a t x - x)).integrable_sq).congr ?_
      filter_upwards [Lp.coeFn_sub (semigroup μ a t x) x,
        semigroup_coeFn ha_m ha_nn ht.le x] with ω hsub hsem
      simp only [Pi.sub_apply] at hsub
      rw [hsub, hsem]; ring
    refine integral_mono h1 (haxsq_int.const_mul t) (fun ω => ?_)
    rw [mul_pow]
    have hle : (1 - Real.exp (-t * a ω)) ^ 2 ≤ t * a ω := by
      have : -t * a ω = -(t * a ω) := by ring
      rw [this]
      exact one_sub_exp_neg_sq_le (mul_nonneg ht.le (ha_nn ω))
    calc (1 - Real.exp (-t * a ω)) ^ 2 * (x ω) ^ 2
        ≤ (t * a ω) * (x ω) ^ 2 := mul_le_mul_of_nonneg_right hle (sq_nonneg _)
      _ = t * (a ω * (x ω) ^ 2) := by ring
  have hsecond : ‖semigroup μ a t x - x‖ ≤ Real.sqrt t * formNorm μ a x := by
    have hax_le_form : ∫ ω, a ω * (x ω) ^ 2 ∂μ ≤ formInner μ a x x := by
      rw [formInner]
      have hform_int' : Integrable (fun ω => (1 + a ω) * x ω * x ω) μ := by
        refine hform_int.congr (Filter.Eventually.of_forall fun ω => ?_)
        ring
      refine integral_mono haxsq_int hform_int' (fun ω => ?_)
      nlinarith [sq_nonneg (x ω)]
    have hfn_nn : 0 ≤ formNorm μ a x := Real.sqrt_nonneg _
    have hfi_nn : 0 ≤ formInner μ a x x := by
      rw [formUnitary_inner ha_nn hx hx, real_inner_self_eq_norm_sq]
      exact sq_nonneg _
    have hsq : ‖semigroup μ a t x - x‖ ^ 2 ≤ (Real.sqrt t * formNorm μ a x) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt ht.le, formNorm, Real.sq_sqrt hfi_nn]
      exact hfirst.trans (mul_le_mul_of_nonneg_left hax_le_form ht.le)
    nlinarith [norm_nonneg (semigroup μ a t x - x), mul_nonneg (Real.sqrt_nonneg t) hfn_nn]
  exact ⟨hfirst, hsecond⟩

private lemma formDom_subset_favardHalf {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {a : Ω → ℝ} (ha_m : Measurable a) (ha_nn : ∀ ω, 0 ≤ a ω) :
    formDom μ a ⊆ favardHalf μ a := by
  intro x hx
  refine ⟨formNorm μ a x, fun t ht _ => ?_⟩
  rw [mul_comm]
  exact (formDom_semigroup_bound ha_m ha_nn hx ht).2

/-! ### Section 7: Part 5 — Bounded-operator collapse -/

private lemma bounded_collapse {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {a : Ω → ℝ} (ha_m : Measurable a) (ha_nn : ∀ ω, 0 ≤ a ω)
    (hbdd : ∃ M : ℝ, ∀ ω, a ω ≤ M) :
    formDom μ a = Set.univ ∧ favardHalf μ a = Set.univ := by
  obtain ⟨M, hM⟩ := hbdd
  have hform : formDom μ a = Set.univ := by
    ext x
    simp only [Set.mem_univ, iff_true]
    have hmeas : Measurable (fun ω => Real.sqrt (1 + a ω)) :=
      (measurable_const.add ha_m).sqrt
    refine memLp_mul_of_bound (C := Real.sqrt (1 + max M 0)) hmeas (fun ω => ?_) x
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (by linarith [hM ω, le_max_left M 0])
  have hfav : favardHalf μ a = Set.univ := by
    refine Set.eq_univ_of_subset (formDom_subset_favardHalf ha_m ha_nn) ?_
    rw [hform]
  exact ⟨hform, hfav⟩

/-! ### Section 8: Part 4 — Strict inclusion `Q(A) ⊊ F_{1/2}` on `ℓ²(ℕ)` -/

private lemma ae_count_nat_iff {P : ℕ → Prop} :
    (∀ᵐ n ∂(Measure.count : Measure ℕ), P n) ↔ ∀ n : ℕ, P n := by
  rw [ae_iff]
  constructor
  · intro h n
    by_contra hP
    have hmem : n ∈ {k : ℕ | ¬ P k} := hP
    have hle : (Measure.count : Measure ℕ) {n} ≤ Measure.count {k : ℕ | ¬ P k} :=
      measure_mono (Set.singleton_subset_iff.mpr hmem)
    rw [h, Measure.count_singleton] at hle
    exact one_ne_zero (le_antisymm hle bot_le)
  · intro h
    have : {k : ℕ | ¬ P k} = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun n hn => hn (h n)
    rw [this, measure_empty]

private lemma integral_count_nat_eq_tsum {f : ℕ → ℝ} (hf_nn : ∀ n, 0 ≤ f n) (hf : Summable f) :
    ∫ n, f n ∂(Measure.count : Measure ℕ) = ∑' n : ℕ, f n := by
  have hint : Integrable f (Measure.count : Measure ℕ) := by
    rw [integrable_count_iff]
    refine hf.congr fun n => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hf_nn n)]
  rw [integral_countable hint]
  simp only [Measure.real, Measure.count_singleton, ENNReal.toReal_one, one_smul]

private lemma counterexample_tsum_le {t : ℝ} (ht : 0 < t) :
    Summable (fun n : ℕ => (1 - Real.exp (-t * counterA n)) ^ 2 * ((1 : ℝ) / 2) ^ n) ∧
    ∑' n : ℕ, (1 - Real.exp (-t * counterA n)) ^ 2 * ((1 : ℝ) / 2) ^ n ≤ 4 * t := by
  have hgeom_sum : Summable (fun n : ℕ => ((1 : ℝ) / 2) ^ n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hgeom_val : ∑' n : ℕ, ((1 : ℝ) / 2) ^ n = 2 := by
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  have hg_nn : ∀ n : ℕ, 0 ≤ (1 - Real.exp (-t * counterA n)) ^ 2 * ((1 : ℝ) / 2) ^ n :=
    fun n => mul_nonneg (sq_nonneg _) (pow_nonneg (by norm_num) n)
  have hg_le_geom : ∀ n : ℕ,
      (1 - Real.exp (-t * counterA n)) ^ 2 * ((1 : ℝ) / 2) ^ n ≤ ((1 : ℝ) / 2) ^ n := by
    intro n
    have ha0 : 0 ≤ counterA n := by unfold counterA; positivity
    have h0 : 0 ≤ 1 - Real.exp (-t * counterA n) := by
      have : -t * counterA n = -(t * counterA n) := by ring
      rw [this]
      exact one_sub_exp_neg_nonneg (mul_nonneg ht.le ha0)
    have h1 : 1 - Real.exp (-t * counterA n) ≤ 1 := by
      have : -t * counterA n = -(t * counterA n) := by ring
      rw [this]
      exact one_sub_exp_neg_le_one
    have hsq1 : (1 - Real.exp (-t * counterA n)) ^ 2 ≤ 1 := by
      rw [sq_le_one_iff_abs_le_one, abs_of_nonneg h0]
      exact h1
    exact mul_le_of_le_one_left (pow_nonneg (by norm_num) n) hsq1
  have hg_sum : Summable (fun n : ℕ => (1 - Real.exp (-t * counterA n)) ^ 2 * ((1 : ℝ) / 2) ^ n) :=
    Summable.of_nonneg_of_le hg_nn hg_le_geom hgeom_sum
  refine ⟨hg_sum, ?_⟩
  by_cases ht1 : 1 < t
  · calc ∑' n : ℕ, (1 - Real.exp (-t * counterA n)) ^ 2 * ((1 : ℝ) / 2) ^ n
        ≤ ∑' n : ℕ, ((1 : ℝ) / 2) ^ n := hg_sum.tsum_le_tsum hg_le_geom hgeom_sum
      _ = 2 := hgeom_val
      _ ≤ 4 * t := by linarith
  · push Not at ht1
    have hinv_ge : (1 : ℝ) ≤ t⁻¹ := (one_le_inv₀ ht).mpr ht1
    set m : ℕ := ⌊t⁻¹⌋₊
    have hm_pos : 0 < m := Nat.floor_pos.mpr hinv_ge
    set N : ℕ := Nat.log 2 m
    have h2N_le_m : (2 : ℕ) ^ N ≤ m := Nat.pow_log_le_self 2 hm_pos.ne'
    have hm_lt_2N1 : m < (2 : ℕ) ^ (N + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
    have h2N_le_inv : (2 : ℝ) ^ N ≤ t⁻¹ := by
      have h1 : ((2 : ℕ) ^ N : ℝ) ≤ (m : ℝ) := by exact_mod_cast h2N_le_m
      have h2 : (m : ℝ) ≤ t⁻¹ := Nat.floor_le (inv_nonneg.mpr ht.le)
      simpa using h1.trans h2
    have hinv_lt_2N1 : t⁻¹ < (2 : ℝ) ^ (N + 1) := by
      have h1 : t⁻¹ < (m : ℝ) + 1 := Nat.lt_floor_add_one t⁻¹
      have h2 : (m : ℝ) + 1 ≤ ((2 : ℕ) ^ (N + 1) : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt hm_lt_2N1
      simpa using h1.trans_le h2
    rw [← hg_sum.sum_add_tsum_nat_add (N + 1)]
    have hhead :
        ∑ n ∈ Finset.range (N + 1),
          (1 - Real.exp (-t * counterA n)) ^ 2 * ((1 : ℝ) / 2) ^ n ≤ 2 * t := by
      have hterm : ∀ n ∈ Finset.range (N + 1),
          (1 - Real.exp (-t * counterA n)) ^ 2 * ((1 : ℝ) / 2) ^ n ≤ t ^ 2 * (2 : ℝ) ^ n := by
        intro n _
        unfold counterA
        have h0 : 0 ≤ 1 - Real.exp (-t * (2 : ℝ) ^ n) := by
          have : -t * (2 : ℝ) ^ n = -(t * (2 : ℝ) ^ n) := by ring
          rw [this]
          exact one_sub_exp_neg_nonneg (by positivity)
        have h1 : 1 - Real.exp (-t * (2 : ℝ) ^ n) ≤ t * (2 : ℝ) ^ n := by
          have : -t * (2 : ℝ) ^ n = -(t * (2 : ℝ) ^ n) := by ring
          rw [this]
          exact one_sub_exp_neg_le_self
        have hsq : (1 - Real.exp (-t * (2 : ℝ) ^ n)) ^ 2 ≤ (t * (2 : ℝ) ^ n) ^ 2 :=
          pow_le_pow_left₀ h0 h1 2
        have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
        calc (1 - Real.exp (-t * (2 : ℝ) ^ n)) ^ 2 * ((1 : ℝ) / 2) ^ n
            ≤ (t * (2 : ℝ) ^ n) ^ 2 * ((1 : ℝ) / 2) ^ n :=
              mul_le_mul_of_nonneg_right hsq (by positivity)
          _ = t ^ 2 * (2 : ℝ) ^ n := by
              rw [one_div, inv_pow, mul_pow, mul_assoc]
              field_simp [hpos.ne']
      have hgeom_fin : ∑ n ∈ Finset.range (N + 1), (2 : ℝ) ^ n = (2 : ℝ) ^ (N + 1) - 1 := by
        rw [geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]
        norm_num
      calc ∑ n ∈ Finset.range (N + 1),
            (1 - Real.exp (-t * counterA n)) ^ 2 * ((1 : ℝ) / 2) ^ n
          ≤ ∑ n ∈ Finset.range (N + 1), (t ^ 2 * (2 : ℝ) ^ n) := Finset.sum_le_sum hterm
        _ = t ^ 2 * ∑ n ∈ Finset.range (N + 1), (2 : ℝ) ^ n := by rw [← Finset.mul_sum]
        _ = t ^ 2 * ((2 : ℝ) ^ (N + 1) - 1) := by rw [hgeom_fin]
        _ ≤ t ^ 2 * (2 : ℝ) ^ (N + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg t)
        _ = 2 * t ^ 2 * (2 : ℝ) ^ N := by rw [pow_succ]; ring
        _ ≤ 2 * t ^ 2 * t⁻¹ := mul_le_mul_of_nonneg_left h2N_le_inv (by positivity)
        _ = 2 * t := by field_simp [ht.ne']
    have htail :
        ∑' k : ℕ,
          (1 - Real.exp (-t * counterA (k + (N + 1)))) ^ 2 * ((1 : ℝ) / 2) ^ (k + (N + 1)) ≤
          2 * t := by
      have hterm : ∀ k : ℕ,
          (1 - Real.exp (-t * counterA (k + (N + 1)))) ^ 2 * ((1 : ℝ) / 2) ^ (k + (N + 1)) ≤
          ((1 : ℝ) / 2) ^ (N + 1) * ((1 : ℝ) / 2) ^ k := by
        intro k
        calc (1 - Real.exp (-t * counterA (k + (N + 1)))) ^ 2 * ((1 : ℝ) / 2) ^ (k + (N + 1))
            ≤ ((1 : ℝ) / 2) ^ (k + (N + 1)) := hg_le_geom (k + (N + 1))
          _ = ((1 : ℝ) / 2) ^ (N + 1) * ((1 : ℝ) / 2) ^ k := by
              rw [pow_add, mul_comm]
      have hsum_shift :
          Summable (fun k : ℕ =>
            (1 - Real.exp (-t * counterA (k + (N + 1)))) ^ 2 * ((1 : ℝ) / 2) ^ (k + (N + 1))) :=
        (summable_nat_add_iff (f := fun n : ℕ =>
          (1 - Real.exp (-t * counterA n)) ^ 2 * ((1 : ℝ) / 2) ^ n) (N + 1)).mpr hg_sum
      have hsum_rhs : Summable (fun k : ℕ => ((1 : ℝ) / 2) ^ (N + 1) * ((1 : ℝ) / 2) ^ k) :=
        hgeom_sum.mul_left _
      have hinv2 : ((1 : ℝ) / 2) ^ (N + 1) ≤ t := by
        rw [one_div, inv_pow]
        have hpos : (0 : ℝ) < (2 : ℝ) ^ (N + 1) := by positivity
        have hlt : ((2 : ℝ) ^ (N + 1))⁻¹ < t := by
          rw [inv_lt_comm₀ hpos ht]
          exact hinv_lt_2N1
        exact hlt.le
      calc ∑' k : ℕ,
            (1 - Real.exp (-t * counterA (k + (N + 1)))) ^ 2 * ((1 : ℝ) / 2) ^ (k + (N + 1))
          ≤ ∑' k : ℕ, ((1 : ℝ) / 2) ^ (N + 1) * ((1 : ℝ) / 2) ^ k :=
            hsum_shift.tsum_le_tsum hterm hsum_rhs
        _ = ((1 : ℝ) / 2) ^ (N + 1) * ∑' k : ℕ, ((1 : ℝ) / 2) ^ k := tsum_mul_left
        _ = ((1 : ℝ) / 2) ^ (N + 1) * 2 := by rw [hgeom_val]
        _ ≤ t * 2 := mul_le_mul_of_nonneg_right hinv2 (by norm_num)
        _ = 2 * t := by ring
    linarith

private lemma counterexample_strict_subset :
    formDom Measure.count counterA ⊂ favardHalf Measure.count counterA ∧
    ∃ x : Lp ℝ 2 (Measure.count : Measure ℕ),
      x ∉ formDom Measure.count counterA ∧
      x ∈ favardHalf Measure.count counterA ∧
      ∀ t : ℝ, 0 < t →
        ‖semigroup Measure.count counterA t x - x‖ ≤ 2 * Real.sqrt t := by
  have ha_m : Measurable counterA := measurable_of_countable _
  have ha_nn : ∀ n : ℕ, 0 ≤ counterA n := fun n => by unfold counterA; positivity
  let f0 : ℕ → ℝ := fun n => (Real.sqrt ((2 : ℝ) ^ n))⁻¹
  have hgeom_sum : Summable (fun n : ℕ => ((1 : ℝ) / 2) ^ n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hf0_sq : ∀ n : ℕ, (f0 n) ^ 2 = ((1 : ℝ) / 2) ^ n := by
    intro n
    dsimp only [f0]
    rw [inv_pow, Real.sq_sqrt (by positivity), one_div, inv_pow]
  have hf0_mem : MemLp f0 2 (Measure.count : Measure ℕ) := by
    rw [memLp_two_iff_integrable_sq (measurable_of_countable f0).aestronglyMeasurable]
    rw [integrable_count_iff]
    refine hgeom_sum.congr fun n => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hf0_sq n]
  let x : Lp ℝ 2 (Measure.count : Measure ℕ) := hf0_mem.toLp f0
  have hx_eq : ∀ n : ℕ, x n = f0 n := ae_count_nat_iff.mp hf0_mem.coeFn_toLp
  have hx_not_form : x ∉ formDom Measure.count counterA := by
    intro hxQ
    have hint : Integrable (fun n : ℕ => (Real.sqrt (1 + counterA n) * x n) ^ 2) Measure.count :=
      hxQ.integrable_sq
    have hsum : Summable (fun n : ℕ => (Real.sqrt (1 + counterA n) * x n) ^ 2) := by
      have h := integrable_count_iff.mp hint
      refine h.congr fun n => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have htend : Tendsto (fun n : ℕ => (Real.sqrt (1 + counterA n) * x n) ^ 2) atTop (nhds 0) :=
      hsum.tendsto_atTop_zero
    have hge1 : ∀ n : ℕ, 1 ≤ (Real.sqrt (1 + counterA n) * x n) ^ 2 := by
      intro n
      rw [hx_eq n, mul_pow, Real.sq_sqrt (by linarith [ha_nn n]), hf0_sq n, counterA]
      have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      rw [one_div, inv_pow]
      calc (1 : ℝ) = (2 : ℝ) ^ n * ((2 : ℝ) ^ n)⁻¹ := (mul_inv_cancel₀ hpos.ne').symm
        _ ≤ (1 + (2 : ℝ) ^ n) * ((2 : ℝ) ^ n)⁻¹ :=
          mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hpos.le)
    have h0ge1 : (1 : ℝ) ≤ 0 := ge_of_tendsto' htend hge1
    linarith
  have hx_bound : ∀ t : ℝ, 0 < t →
      ‖semigroup Measure.count counterA t x - x‖ ≤ 2 * Real.sqrt t := by
    intro t ht
    obtain ⟨hg_sum, htsum_le⟩ := counterexample_tsum_le ht
    have hnorm_sq :
        ‖semigroup Measure.count counterA t x - x‖ ^ 2 =
        ∑' n : ℕ, (1 - Real.exp (-t * counterA n)) ^ 2 * ((1 : ℝ) / 2) ^ n := by
      rw [semigroup_sub_norm_sq ha_m ha_nn ht.le x]
      have hcongr :
          (fun n : ℕ => ((1 - Real.exp (-t * counterA n)) * x n) ^ 2) =
          (fun n : ℕ => (1 - Real.exp (-t * counterA n)) ^ 2 * ((1 : ℝ) / 2) ^ n) := by
        ext n
        rw [mul_pow, hx_eq n, hf0_sq n]
      rw [hcongr]
      exact integral_count_nat_eq_tsum
        (fun n => mul_nonneg (sq_nonneg _) (pow_nonneg (by norm_num) n)) hg_sum
    have hsq_le : ‖semigroup Measure.count counterA t x - x‖ ^ 2 ≤ (2 * Real.sqrt t) ^ 2 := by
      rw [hnorm_sq, mul_pow, Real.sq_sqrt ht.le]
      linarith
    have hnn : 0 ≤ 2 * Real.sqrt t := by positivity
    nlinarith [norm_nonneg (semigroup Measure.count counterA t x - x)]
  have hx_fav : x ∈ favardHalf Measure.count counterA :=
    ⟨2, fun t ht _ => hx_bound t ht⟩
  have hstrict : formDom Measure.count counterA ⊂ favardHalf Measure.count counterA := by
    refine Set.ssubset_iff_subset_ne.mpr ⟨formDom_subset_favardHalf ha_m ha_nn, ?_⟩
    intro heq
    exact hx_not_form (heq ▸ hx_fav)
  exact ⟨hstrict, x, hx_not_form, hx_fav, hx_bound⟩

/-! ### Section 9: Assembly of the main theorem -/

theorem main :
    (∀ {Ω : Type u} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) (a : Ω → ℝ),
      Measurable a → (∀ ω, 0 ≤ a ω) →
      ((0 ∈ formDom μ a ∧
        (∀ x ∈ formDom μ a, ∀ y ∈ formDom μ a, x + y ∈ formDom μ a) ∧
        (∀ (c : ℝ), ∀ x ∈ formDom μ a, c • x ∈ formDom μ a) ∧
        (∀ x ∈ formDom μ a, ∀ y ∈ formDom μ a,
          formUnitary μ a (x + y) = formUnitary μ a x + formUnitary μ a y) ∧
        (∀ (c : ℝ), ∀ x ∈ formDom μ a,
          formUnitary μ a (c • x) = c • formUnitary μ a x) ∧
        (∀ x ∈ formDom μ a, ∀ y ∈ formDom μ a,
          formInner μ a x y = inner ℝ (formUnitary μ a x) (formUnitary μ a y)) ∧
        (∀ x ∈ formDom μ a, formNorm μ a x = ‖formUnitary μ a x‖) ∧
        (∀ x ∈ formDom μ a, ∀ y ∈ domA μ a,
          formInner μ a x y = inner ℝ x (opA μ a y) + inner ℝ x y) ∧
        Set.BijOn (formUnitary μ a) (formDom μ a) Set.univ ∧
        (∀ u : ℕ → MeasureTheory.Lp ℝ 2 μ, (∀ n, u n ∈ formDom μ a) →
          (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, formNorm μ a (u m - u n) < ε) →
          ∃ x ∈ formDom μ a,
            Filter.Tendsto (fun n => formNorm μ a (u n - x)) Filter.atTop (nhds 0))) ∧
      ((∀ t : ℝ, 0 ≤ t → ∀ x ∈ formDom μ a,
          semigroup μ a t x ∈ formDom μ a ∧
          formUnitary μ a (semigroup μ a t x) = semigroup μ a t (formUnitary μ a x)) ∧
        (∀ x, semigroup μ a 0 x = x) ∧
        (∀ s : ℝ, 0 ≤ s → ∀ t : ℝ, 0 ≤ t → ∀ x,
          semigroup μ a (s + t) x = semigroup μ a s (semigroup μ a t x)) ∧
        (∀ t : ℝ, 0 ≤ t → ∀ x y,
          semigroup μ a t (x + y) = semigroup μ a t x + semigroup μ a t y) ∧
        (∀ t : ℝ, 0 ≤ t → ∀ (c : ℝ) x,
          semigroup μ a t (c • x) = c • semigroup μ a t x) ∧
        (∀ t : ℝ, 0 ≤ t → ∀ x, ‖semigroup μ a t x‖ ≤ ‖x‖) ∧
        (∀ t : ℝ, 0 ≤ t → ∀ x ∈ formDom μ a,
          formNorm μ a (semigroup μ a t x) ≤ formNorm μ a x) ∧
        (∀ x, Filter.Tendsto (fun t => ‖semigroup μ a t x - x‖)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) ∧
        (∀ x ∈ formDom μ a, Filter.Tendsto (fun t => formNorm μ a (semigroup μ a t x - x))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)))) ∧
      ((∀ x, x ∈ domA1 μ a ↔ x ∈ formDom μ a ∧ formUnitary μ a x ∈ domA μ a) ∧
        (∀ x, x ∈ domA1 μ a ↔
          MeasureTheory.MemLp (fun ω => (1 + a ω) * Real.sqrt (1 + a ω) * x ω) 2 μ) ∧
        (∀ x ∈ formDom μ a, ∀ y ∈ formDom μ a,
          Filter.Tendsto
            (fun t => formNorm μ a (t⁻¹ • (x - semigroup μ a t x) - y))
            (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ↔
          x ∈ domA1 μ a ∧ opA μ a x = y) ∧
        (∀ x ∈ domA1 μ a, ∀ y ∈ domA1 μ a,
          formInner μ a (opA μ a x) y = formInner μ a x (opA μ a y)) ∧
        (∀ x ∈ domA1 μ a, 0 ≤ formInner μ a (opA μ a x) x) ∧
        (∀ y ∈ formDom μ a, ∀ z ∈ formDom μ a,
          (∀ x ∈ domA1 μ a, formInner μ a (opA μ a x) y = formInner μ a x z) ↔
          (y ∈ domA1 μ a ∧ opA μ a y = z)) ∧
        Set.BijOn (fun x => opA μ a x + x) (domA1 μ a) (formDom μ a)) ∧
      ((∀ x ∈ formDom μ a, ∀ t : ℝ, 0 < t →
          ‖semigroup μ a t x - x‖ ^ 2 ≤ t * ∫ ω, a ω * (x ω) ^ 2 ∂μ ∧
          ‖semigroup μ a t x - x‖ ≤ Real.sqrt t * formNorm μ a x) ∧
        formDom μ a ⊆ favardHalf μ a) ∧
      ((∃ M : ℝ, ∀ ω, a ω ≤ M) →
        formDom μ a = Set.univ ∧ favardHalf μ a = Set.univ)) ∧
    (formDom MeasureTheory.Measure.count counterA ⊂
        favardHalf MeasureTheory.Measure.count counterA ∧
      ∃ x : MeasureTheory.Lp ℝ 2 MeasureTheory.Measure.count,
        x ∉ formDom MeasureTheory.Measure.count counterA ∧
        x ∈ favardHalf MeasureTheory.Measure.count counterA ∧
        ∀ t : ℝ, 0 < t →
          ‖semigroup MeasureTheory.Measure.count counterA t x - x‖ ≤ 2 * Real.sqrt t) := by
  refine ⟨?_, counterexample_strict_subset⟩
  intro Ω _ μ a ha_m ha_nn
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · refine ⟨formDom_zero a,
      fun x hx y hy => (mulLp_add hx hy).1,
      fun c x hx => (mulLp_smul c hx).1,
      fun x hx y hy => (mulLp_add hx hy).2,
      fun c x hx => (mulLp_smul c hx).2,
      fun x hx y hy => formUnitary_inner ha_nn hx hy,
      fun x hx => formNorm_eq_unitary ha_nn hx,
      fun x _ y hy => formInner_eq_inner_opA hy,
      formUnitary_bijOn ha_m ha_nn,
      formDom_complete ha_m ha_nn⟩
  · refine ⟨fun t ht x hx => semigroup_formDom_comm ha_m ha_nn ht hx,
      fun x => semigroup_zero ha_m ha_nn x,
      fun s hs t ht x => semigroup_add_time ha_m ha_nn hs ht x,
      fun t ht x y => semigroup_map_add ha_m ha_nn ht x y,
      fun t ht c x => semigroup_map_smul ha_m ha_nn ht c x,
      fun t ht x => semigroup_norm_le ha_m ha_nn ht x,
      fun t ht x hx => semigroup_formNorm_le ha_m ha_nn ht hx,
      fun x => semigroup_tendsto_zero ha_m ha_nn x,
      fun x hx => semigroup_formNorm_tendsto_zero ha_m ha_nn hx⟩
  · refine ⟨fun x => domA1_iff_unitary ha_m ha_nn x,
      fun x => domA1_iff_three_halves ha_m ha_nn x,
      fun x hx y hy => generator_iff ha_m ha_nn hx hy,
      fun x hx y hy => opA1_symm ha_m ha_nn hx hy,
      fun x hx => opA1_nonneg ha_m ha_nn hx,
      fun y hy z hz => opA1_selfAdjoint ha_m ha_nn hy hz,
      opA1_add_id_bijOn ha_m ha_nn⟩
  · refine ⟨fun x hx t ht => formDom_semigroup_bound ha_m ha_nn hx ht,
      formDom_subset_favardHalf ha_m ha_nn⟩
  · exact bounded_collapse ha_m ha_nn

end MO215537Proof

theorem OMA.solution : type_of% @OMA.S_mo_215537.main := @MO215537Proof.main
