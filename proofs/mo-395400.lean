import OMAStatements.S_mo_395400

open OMA.S_mo_395400 MeasureTheory Set Filter
open scoped Topology

namespace ExpectationDualityProof

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private theorem box_integrable {Q : Ω → ℝ} (hQ : Box μ Q) : Integrable Q μ :=
  (integrable_const (1 : ℝ)).mono_nonneg hQ.1.aestronglyMeasurable
    (hQ.2.mono fun _ h => h.1) (hQ.2.mono fun _ h => h.2)

omit [IsProbabilityMeasure μ] in
private theorem moment_integrable {X Q : Ω → ℝ}
    (hXm : Measurable X) (hX : Integrable X μ) (hQ : Box μ Q) :
    Integrable (fun ω => X ω * Q ω) μ := by
  refine hX.norm.mono' (hXm.mul hQ.1).aestronglyMeasurable ?_
  filter_upwards [hQ.2] with ω hω
  rw [norm_mul, Real.norm_of_nonneg hω.1]
  exact mul_le_of_le_one_right (norm_nonneg _) hω.2

private theorem measurable_gain {X : Ω → ℝ} (hX : Measurable X) (ℓ : ℝ) :
    Measurable (fun ω => 1 + ℓ * X ω) :=
  measurable_const.add (measurable_const.mul hX)

private theorem measurable_hinge {X : Ω → ℝ} (hX : Measurable X) (ℓ : ℝ) :
    Measurable (hinge X ℓ) :=
  measurable_const.max (measurable_gain hX ℓ)

private theorem integrable_hinge {X : Ω → ℝ} (hXm : Measurable X) (hX : Integrable X μ)
    (ℓ : ℝ) : Integrable (hinge X ℓ) μ := by
  have hgain : Integrable (fun ω => (1 : ℝ) + ℓ * X ω) μ :=
    (integrable_const 1).add (hX.const_mul ℓ)
  refine hgain.norm.mono' (measurable_hinge hXm ℓ).aestronglyMeasurable (ae_of_all μ fun ω => ?_)
  change ‖max 0 (1 + ℓ * X ω)‖ ≤ ‖1 + ℓ * X ω‖
  rw [Real.norm_of_nonneg (le_max_left _ _), Real.norm_eq_abs]
  exact max_le (abs_nonneg _) (le_abs_self _)

omit [IsProbabilityMeasure μ] in
private theorem indicator_in_box {s : Set Ω} (hs : MeasurableSet s) :
    Box μ (s.indicator (fun _ => (1 : ℝ))) := by
  refine ⟨measurable_const.indicator hs, ae_of_all μ fun ω => ?_⟩
  by_cases hω : ω ∈ s <;> simp [Set.indicator, hω]

private theorem objective_le_one {Q : Ω → ℝ} (hQ : Box μ Q) : objective μ Q ≤ 1 := by
  have h := integral_mono_ae (box_integrable hQ) (integrable_const (1 : ℝ))
    (hQ.2.mono fun _ h => h.2)
  simpa [objective] using h

private theorem primal_bdd (X : Ω → ℝ) : BddAbove (primalValues μ X) :=
  ⟨1, by rintro y ⟨Q, hQ, _, rfl⟩; exact objective_le_one hQ⟩

omit [IsProbabilityMeasure μ] in
private theorem primal_nonempty (X : Ω → ℝ) : (primalValues μ X).Nonempty := by
  refine ⟨0, fun _ => 0, ⟨measurable_const, ae_of_all μ fun _ => by simp⟩, ?_, ?_⟩ <;>
    simp [moment, objective]

private theorem objective_le_primal {X Q : Ω → ℝ} (hQ : Box μ Q)
    (h : 0 ≤ moment μ X Q) : objective μ Q ≤ primalValue μ X :=
  le_csSup (primal_bdd X) ⟨Q, hQ, h, rfl⟩

private theorem gain_integral {X Q : Ω → ℝ}
    (hXm : Measurable X) (hX : Integrable X μ) (hQ : Box μ Q) (ℓ : ℝ) :
    (∫ ω, (1 + ℓ * X ω) * Q ω ∂μ) = objective μ Q + ℓ * moment μ X Q := by
  calc
    _ = ∫ ω, Q ω + ℓ * (X ω * Q ω) ∂μ :=
      integral_congr_ae (ae_of_all μ fun ω => by ring)
    _ = _ := by
      unfold objective moment
      rw [integral_add (box_integrable hQ) ((moment_integrable hXm hX hQ).const_mul ℓ),
        integral_const_mul]

private theorem box_lagrange_le_dual {X Q : Ω → ℝ}
    (hXm : Measurable X) (hX : Integrable X μ) (hQ : Box μ Q) (ℓ : ℝ) :
    objective μ Q + ℓ * moment μ X Q ≤ scalarDual μ X ℓ := by
  have hg : Integrable (fun ω => (1 + ℓ * X ω) * Q ω) μ := by
    apply ((box_integrable hQ).add ((moment_integrable hXm hX hQ).const_mul ℓ)).congr
    exact ae_of_all μ fun ω => by
      change Q ω + ℓ * (X ω * Q ω) = (1 + ℓ * X ω) * Q ω
      ring
  rw [← gain_integral hXm hX hQ]
  refine integral_mono_ae hg (integrable_hinge hXm hX ℓ) ?_
  filter_upwards [hQ.2] with ω hω
  change (1 + ℓ * X ω) * Q ω ≤ max 0 (1 + ℓ * X ω)
  by_cases hgain : 0 ≤ 1 + ℓ * X ω
  · rw [max_eq_right hgain]
    exact mul_le_of_le_one_right hgain hω.2
  · rw [max_eq_left (le_of_not_ge hgain)]
    exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hgain) hω.1

private theorem selector_reaches_dual {X : Ω → ℝ}
    (hXm : Measurable X) (hX : Integrable X μ) (ℓ : ℝ) :
    ∃ Q : Ω → ℝ, Box μ Q ∧ objective μ Q + ℓ * moment μ X Q = scalarDual μ X ℓ := by
  let s := {ω : Ω | 0 < 1 + ℓ * X ω}
  let Q := s.indicator (fun _ => (1 : ℝ))
  have hQ : Box μ Q := indicator_in_box (measurableSet_lt measurable_const (measurable_gain hXm ℓ))
  refine ⟨Q, hQ, ?_⟩
  rw [← gain_integral hXm hX hQ]
  apply integral_congr_ae
  refine ae_of_all μ fun ω => ?_
  change (1 + ℓ * X ω) * s.indicator (fun _ => 1) ω = max 0 (1 + ℓ * X ω)
  by_cases hpos : 0 < 1 + ℓ * X ω
  · simp [s, Set.indicator, hpos, max_eq_right hpos.le]
  · simp [s, Set.indicator, hpos, max_eq_left (le_of_not_gt hpos)]

private theorem weak_duality {X : Ω → ℝ}
    (hXm : Measurable X) (hX : Integrable X μ) (ℓ : ℝ) (hℓ : 0 ≤ ℓ) :
    primalValue μ X ≤ scalarDual μ X ℓ := by
  apply csSup_le (primal_nonempty X)
  rintro z ⟨Q, hQ, hfeas, rfl⟩
  exact (le_add_of_nonneg_right (mul_nonneg hℓ hfeas)).trans (box_lagrange_le_dual hXm hX hQ ℓ)

omit [IsProbabilityMeasure μ] in
private theorem mix_box {Q R : Ω → ℝ} (hQ : Box μ Q) (hR : Box μ R)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    Box μ (fun ω => a * Q ω + b * R ω) := by
  refine ⟨(measurable_const.mul hQ.1).add (measurable_const.mul hR.1), ?_⟩
  filter_upwards [hQ.2, hR.2] with ω hQω hRω
  refine ⟨add_nonneg (mul_nonneg ha hQω.1) (mul_nonneg hb hRω.1), ?_⟩
  linarith only [mul_le_of_le_one_right ha hQω.2, mul_le_of_le_one_right hb hRω.2, hab]

private theorem mix_objective {Q R : Ω → ℝ}
    (hQ : Box μ Q) (hR : Box μ R) (a b : ℝ) :
    objective μ (fun ω => a * Q ω + b * R ω) =
      a * objective μ Q + b * objective μ R := by
  unfold objective
  rw [integral_add ((box_integrable hQ).const_mul a) ((box_integrable hR).const_mul b)]
  simp only [integral_const_mul]

omit [IsProbabilityMeasure μ] in
private theorem mix_moment {X Q R : Ω → ℝ}
    (hXm : Measurable X) (hX : Integrable X μ)
    (hQ : Box μ Q) (hR : Box μ R) (a b : ℝ) :
    moment μ X (fun ω => a * Q ω + b * R ω) =
      a * moment μ X Q + b * moment μ X R := by
  unfold moment
  calc
    _ = ∫ ω, a * (X ω * Q ω) + b * (X ω * R ω) ∂μ :=
      integral_congr_ae (ae_of_all μ fun ω => by ring)
    _ = _ := by
      rw [integral_add ((moment_integrable hXm hX hQ).const_mul a)
        ((moment_integrable hXm hX hR).const_mul b)]
      simp only [integral_const_mul]


private theorem opposite_slope_bound {X Q R : Ω → ℝ}
    (hXm : Measurable X) (hX : Integrable X μ)
    (hQ : Box μ Q) (hR : Box μ R)
    (hneg : moment μ X Q < 0) (hpos : 0 < moment μ X R) :
    (objective μ Q - primalValue μ X) / (-moment μ X Q) ≤
      (primalValue μ X - objective μ R) / moment μ X R := by
  let q := moment μ X Q
  let r := moment μ X R
  let d := r - q
  have hd : 0 < d := by dsimp [d, q, r]; linarith only [hneg, hpos]
  let a := r / d
  let b := -q / d
  have hab : a + b = 1 := by
    dsimp only [a, b]
    rw [← add_div]
    exact (div_eq_one_iff_eq hd.ne').mpr (by dsimp only [d]; ring)
  let T := fun ω => a * Q ω + b * R ω
  have hT : Box μ T := mix_box hQ hR (div_nonneg hpos.le hd.le)
    (div_nonneg (neg_nonneg.mpr hneg.le) hd.le) hab
  have hT0 : moment μ X T = 0 := by
    change moment μ X (fun ω => a * Q ω + b * R ω) = 0
    rw [mix_moment hXm hX hQ hR]
    change (r / d) * q + (-q / d) * r = 0
    field_simp [hd.ne']
    ring
  have ht := objective_le_primal hT hT0.ge
  change objective μ (fun ω => a * Q ω + b * R ω) ≤ primalValue μ X at ht
  rw [mix_objective hQ hR] at ht
  change (r / d) * objective μ Q + (-q / d) * objective μ R ≤ primalValue μ X at ht
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div] at ht
  have hnum := (div_le_iff₀ hd).mp ht
  change (objective μ Q - primalValue μ X) / (-q) ≤
    (primalValue μ X - objective μ R) / r
  apply (div_le_div_iff₀ (neg_pos.mpr hneg) hpos).mpr
  dsimp only [d] at hnum
  nlinarith only [hnum]

private theorem strict_optimizer {X : Ω → ℝ} (hXm : Measurable X) (hX : Integrable X μ)
    (hstrict : ∃ Q : Ω → ℝ, Box μ Q ∧ 0 < moment μ X Q) :
    ∃ ℓ : ℝ, 0 ≤ ℓ ∧ scalarDual μ X ℓ = primalValue μ X := by
  let S : Set ℝ := insert 0 {x | ∃ Q : Ω → ℝ, Box μ Q ∧ moment μ X Q < 0 ∧
    x = (objective μ Q - primalValue μ X) / (-moment μ X Q)}
  have bound_from_positive {R : Ω → ℝ} (hR : Box μ R) (hr : 0 < moment μ X R) :
      ∀ x ∈ S, x ≤ (primalValue μ X - objective μ R) / moment μ X R := by
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | ⟨Q, hQ, hq, rfl⟩
    · exact div_nonneg (sub_nonneg.mpr (objective_le_primal hR hr.le)) hr.le
    · exact opposite_slope_bound hXm hX hQ hR hq hr
  obtain ⟨R, hR, hr⟩ := hstrict
  have hSbdd : BddAbove S := ⟨_, bound_from_positive hR hr⟩
  have hSzero : (0 : ℝ) ∈ S := Set.mem_insert _ _
  let ℓ := sSup S
  have hℓ : 0 ≤ ℓ := le_csSup hSbdd hSzero
  have supported (Q : Ω → ℝ) (hQ : Box μ Q) :
      objective μ Q + ℓ * moment μ X Q ≤ primalValue μ X := by
    rcases lt_trichotomy (moment μ X Q) 0 with hneg | hzero | hpos
    · have hx : (objective μ Q - primalValue μ X) / (-moment μ X Q) ∈ S :=
        Set.mem_insert_of_mem _ ⟨Q, hQ, hneg, rfl⟩
      have h := (div_le_iff₀ (neg_pos.mpr hneg)).mp (le_csSup hSbdd hx)
      linarith only [h]
    · simpa [hzero] using objective_le_primal hQ hzero.ge
    · have hbound : ℓ ≤ (primalValue μ X - objective μ Q) / moment μ X Q :=
        csSup_le ⟨0, hSzero⟩ (bound_from_positive hQ hpos)
      have h := (le_div_iff₀ hpos).mp hbound
      linarith only [h]
  refine ⟨ℓ, hℓ, le_antisymm ?_ (weak_duality hXm hX ℓ hℓ)⟩
  obtain ⟨Q, hQ, heq⟩ := selector_reaches_dual hXm hX ℓ
  rw [← heq]
  exact supported Q hQ

omit [IsProbabilityMeasure μ] in
private theorem nonpositive_of_no_strict {X : Ω → ℝ} (hXm : Measurable X)
    (hX : Integrable X μ) (hstrict : ¬ ∃ Q : Ω → ℝ, Box μ Q ∧ 0 < moment μ X Q) :
    X ≤ᵐ[μ] 0 := by
  let s := {ω : Ω | 0 < X ω}
  let Q := s.indicator (fun _ => (1 : ℝ))
  have hQ : Box μ Q := indicator_in_box (measurableSet_lt measurable_const hXm)
  have hterm : ∀ ω, 0 ≤ X ω * Q ω := by
    intro ω
    by_cases h : 0 < X ω
    · simp [Q, s, h, h.le]
    · simp [Q, s, h]
  have hm : moment μ X Q = 0 := le_antisymm
    (le_of_not_gt (fun hm => hstrict ⟨Q, hQ, hm⟩)) (integral_nonneg hterm)
  have hzero := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all μ hterm)
    (moment_integrable hXm hX hQ)).mp hm
  filter_upwards [hzero] with ω hω
  change X ω ≤ 0
  change X ω * Q ω = 0 at hω
  by_contra! h
  have hQone : Q ω = 1 := by simp [Q, s, h]
  rw [hQone, mul_one] at hω
  exact h.ne' hω

private theorem nonpositive_boundary {X : Ω → ℝ} (hXm : Measurable X)
    (hX : Integrable X μ) (hnonpos : X ≤ᵐ[μ] 0) :
    let Q := {ω : Ω | X ω = 0}.indicator (fun _ => (1 : ℝ))
    primalValue μ X = objective μ Q ∧
      Tendsto (fun n : ℕ => scalarDual μ X (n : ℝ)) atTop (𝓝 (objective μ Q)) := by
  let s := {ω : Ω | X ω = 0}
  let Q := s.indicator (fun _ => (1 : ℝ))
  have hQ : Box μ Q := indicator_in_box (measurableSet_eq_fun hXm measurable_const)
  have hQmoment : moment μ X Q = 0 := by
    unfold moment
    rw [integral_congr_ae (show (fun ω => X ω * Q ω) =ᵐ[μ] (fun _ => (0 : ℝ)) from
      ae_of_all μ fun ω => by by_cases h : X ω = 0 <;> simp [Q, s, h])]
    simp
  have hprimal : primalValue μ X = objective μ Q := by
    refine le_antisymm ?_ (objective_le_primal hQ hQmoment.ge)
    apply csSup_le (primal_nonempty X)
    rintro z ⟨R, hR, hRm, rfl⟩
    apply integral_mono_ae (box_integrable hR) (box_integrable hQ)
    have hnonneg : ∀ᵐ ω ∂μ, 0 ≤ -(X ω * R ω) := by
      filter_upwards [hnonpos, hR.2] with ω hXω hRω
      exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg hXω hRω.1)
    have hzeromean : (∫ ω, -(X ω * R ω) ∂μ) = 0 := by
      refine le_antisymm ?_ (integral_nonneg_of_ae hnonneg)
      rw [integral_neg]
      exact neg_nonpos.mpr hRm
    have hzero := (integral_eq_zero_iff_of_nonneg_ae hnonneg
      (moment_integrable hXm hX hR).neg).mp hzeromean
    filter_upwards [hzero, hR.2] with ω hω hRω
    have hmul : X ω * R ω = 0 := neg_eq_zero.mp hω
    by_cases hXω : X ω = 0
    · simpa [Q, s, Set.indicator, hXω] using hRω.2
    · have hRzero := (mul_eq_zero.mp hmul).resolve_left hXω
      simp [Q, s, hXω, hRzero]
  refine ⟨hprimal, ?_⟩
  apply tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    (fun n => (measurable_hinge hXm (n : ℝ)).aestronglyMeasurable) (integrable_const 1)
  · intro n
    filter_upwards [hnonpos] with ω hXω
    change ‖max 0 (1 + (n : ℝ) * X ω)‖ ≤ 1
    rw [Real.norm_of_nonneg (le_max_left _ _)]
    have hnonpos' := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) hXω
    exact max_le zero_le_one (by linarith only [hnonpos'])
  · filter_upwards [hnonpos] with ω hXω
    change Tendsto (fun n : ℕ => hinge X (n : ℝ) ω) atTop (𝓝 (Q ω))
    by_cases hz : X ω = 0
    · simp [hinge, Q, s, hz]
    · have hneg : 0 < -X ω := neg_pos.mpr (lt_of_le_of_ne hXω hz)
      have hQ0 : Q ω = 0 := by simp [Q, s, hz]
      rw [hQ0]
      apply tendsto_const_nhds.congr'
      obtain ⟨N, hN⟩ := exists_nat_ge (1 / (-X ω))
      filter_upwards [eventually_ge_atTop N] with n hn
      have hlarge : 1 / (-X ω) ≤ (n : ℝ) := hN.trans (Nat.cast_le.mpr hn)
      have hn' := (div_le_iff₀ hneg).mp hlarge
      have hgain : 1 + (n : ℝ) * X ω ≤ 0 := by linarith only [hn']
      change (0 : ℝ) = max 0 (1 + (n : ℝ) * X ω)
      rw [max_eq_left hgain]

private theorem scalar_glb {X : Ω → ℝ} (hXm : Measurable X) (hX : Integrable X μ) :
    IsGLB (scalarDualValues μ X) (primalValue μ X) := by
  constructor
  · rintro z ⟨ℓ, hℓ, rfl⟩
    exact weak_duality hXm hX ℓ hℓ
  · intro z hz
    by_cases hstrict : ∃ Q : Ω → ℝ, Box μ Q ∧ 0 < moment μ X Q
    · obtain ⟨ℓ, hℓ, heq⟩ := strict_optimizer hXm hX hstrict
      exact hz ⟨ℓ, hℓ, heq⟩
    · have ⟨heq, hlim⟩ :=
        nonpositive_boundary hXm hX (nonpositive_of_no_strict hXm hX hstrict)
      rw [heq]
      have hall (n : ℕ) : z ≤ scalarDual μ X (n : ℝ) :=
        hz (show scalarDual μ X (n : ℝ) ∈ scalarDualValues μ X from
          ⟨(n : ℝ), Nat.cast_nonneg n, rfl⟩)
      exact le_of_tendsto_of_tendsto tendsto_const_nhds hlim (Eventually.of_forall hall)

private theorem pointwise_glb {X : Ω → ℝ} (hXm : Measurable X) (hX : Integrable X μ) :
    IsGLB (pointwiseDualValues μ X) (primalValue μ X) := by
  constructor
  · rintro z ⟨ℓ, Λ, hℓ, _, hΛ, hdom, rfl⟩
    refine (weak_duality hXm hX ℓ hℓ).trans (integral_mono_ae (integrable_hinge hXm hX ℓ) hΛ ?_)
    exact hdom.mono fun _ h => max_le h.1 h.2
  · intro z hz
    apply (scalar_glb hXm hX).2
    rintro t ⟨ℓ, hℓ, rfl⟩
    exact hz ⟨ℓ, hinge X ℓ, hℓ, measurable_hinge hXm ℓ, integrable_hinge hXm hX ℓ,
      ae_of_all μ fun _ => ⟨le_max_left _ _, le_max_right _ _⟩, rfl⟩

private theorem boundary_attainment {X : Ω → ℝ} (hXm : Measurable X)
    (hX : Integrable X μ) (hnonpos : X ≤ᵐ[μ] 0) (ℓ : ℝ) :
    scalarDual μ X ℓ = primalValue μ X ↔
      ∀ᵐ ω ∂μ, X ω = 0 ∨ 1 + ℓ * X ω ≤ 0 := by
  let s := {ω : Ω | X ω = 0}
  let Q := s.indicator (fun _ => (1 : ℝ))
  have hQ : Box μ Q := indicator_in_box (measurableSet_eq_fun hXm measurable_const)
  have heq : primalValue μ X = objective μ Q := (nonpositive_boundary hXm hX hnonpos).1
  rw [heq]
  have hInt := integrable_hinge hXm hX ℓ
  have hdiff : Integrable (fun ω => hinge X ℓ ω - Q ω) μ := hInt.sub (box_integrable hQ)
  have hdiff_nonneg : ∀ᵐ ω ∂μ, 0 ≤ hinge X ℓ ω - Q ω := ae_of_all μ fun ω => by
    by_cases h : X ω = 0
    · simp [hinge, Q, s, h]
    · simp [hinge, Q, s, h]
  constructor
  · intro hval
    have hmean : (∫ ω, hinge X ℓ ω - Q ω ∂μ) = 0 := by
      rw [integral_sub hInt (box_integrable hQ)]
      exact sub_eq_zero.mpr hval
    have hpoint := (integral_eq_zero_iff_of_nonneg_ae hdiff_nonneg hdiff).mp hmean
    filter_upwards [hpoint] with ω hω
    by_cases h : X ω = 0
    · exact Or.inl h
    · have hmax : max 0 (1 + ℓ * X ω) = 0 := by simpa [hinge, Q, s, h] using hω
      exact Or.inr ((le_max_right _ _).trans_eq hmax)
  · intro hpoint
    apply integral_congr_ae
    filter_upwards [hpoint] with ω hω
    rcases hω with h | h
    · simp [hinge, Q, s, h]
    · have hne : X ω ≠ 0 := by
        intro he
        exact (not_le_of_gt zero_lt_one) (by simpa only [he, mul_zero, add_zero] using h)
      simp [hinge, Q, s, hne, max_eq_left h]

end ExpectationDualityProof

theorem OMA.solution : type_of% @OMA.S_mo_395400.main := by
  intro Ω _ μ _ X hXm hX
  exact ⟨isLUB_csSup (ExpectationDualityProof.primal_nonempty X) (ExpectationDualityProof.primal_bdd X),
    ExpectationDualityProof.scalar_glb hXm hX, ExpectationDualityProof.pointwise_glb hXm hX,
    ExpectationDualityProof.strict_optimizer hXm hX, ExpectationDualityProof.boundary_attainment hXm hX⟩
