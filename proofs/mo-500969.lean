import OMAStatements.S_mo_500969

open MeasureTheory Filter Set Topology TopologicalSpace

namespace OMA.MO500969

variable {H : Type} [NormedAddCommGroup H]

abbrev BCF (H : Type) [TopologicalSpace H] := BoundedContinuousFunction H ℝ

noncomputable def radius : BCF H :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x : H => Real.arctan ‖x‖) (Real.continuous_arctan.comp continuous_norm)
    (Real.pi / 2) (fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.arctan_nonneg.mpr (norm_nonneg x))]
      exact (Real.arctan_lt_pi_div_two _).le)

noncomputable def runningSup (v : ℕ → BCF H) : ℕ → BCF H
  | 0 => v 0
  | n + 1 => runningSup v n ⊔ v (n + 1)

theorem runningSup_apply_le (v : ℕ → BCF H) (x : H) (a : ℝ) (n : ℕ)
    (h : ∀ i ≤ n, v i x ≤ a) : runningSup v n x ≤ a := by
  induction n with
  | zero => exact h 0 le_rfl
  | succ n ih =>
    exact max_le (ih fun i hi => h i (hi.trans (Nat.le_succ _))) (h _ le_rfl)

theorem le_runningSup_apply (v : ℕ → BCF H) (x : H) {i n : ℕ} (hi : i ≤ n) :
    v i x ≤ runningSup v n x := by
  induction n with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero hi
    exact le_rfl
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hi with h | h
    · subst i
      exact le_max_right _ _
    · exact (ih (Nat.le_of_lt_succ h)).trans (le_max_left _ _)

theorem positive_mono (J : BCF H →ₗ[ℝ] ℝ) (hJ : ∀ g : BCF H, (∀ x, 0 ≤ g x) → 0 ≤ J g)
    {v w : BCF H} (h : ∀ x, v x ≤ w x) : J v ≤ J w := by
  have hn := hJ (w - v) (fun x => sub_nonneg.mpr (h x))
  rwa [map_sub, sub_nonneg] at hn

theorem positive_error (J : BCF H →ₗ[ℝ] ℝ) (hJ : ∀ g : BCF H, (∀ x, 0 ≤ g x) → 0 ≤ J g)
    {v w d : BCF H} (h : ∀ x, |v x - w x| ≤ d x) : |J v - J w| ≤ J d := by
  have h₁ := positive_mono J hJ (v := v - w) (w := d) (fun x => (abs_le.mp (h x)).2)
  have h₂ := positive_mono J hJ (v := -d) (w := v - w) (fun x => (abs_le.mp (h x)).1)
  simpa only [map_neg, map_sub, abs_le] using And.intro h₂ h₁

section Integral

variable [MeasurableSpace H] [BorelSpace H]

noncomputable def integralLinear (μ : Measure H) [IsFiniteMeasure μ] : BCF H →ₗ[ℝ] ℝ where
  toFun g := ∫ x, g x ∂μ
  map_add' g h := integral_add (g.integrable μ) (h.integrable μ)
  map_smul' c g := integral_smul c (⇑g)

theorem integralLinear_nonneg (μ : Measure H) [IsFiniteMeasure μ] (g : BCF H)
    (hg : ∀ x, 0 ≤ g x) : 0 ≤ integralLinear μ g :=
  integral_nonneg hg

theorem integral_radius_tendsto (μ : Measure H) [IsFiniteMeasure μ]
    {A : ℕ → BCF H} (hb : ∀ n x, 0 ≤ A n x ∧ A n x ≤ (radius : BCF H) x)
    (ht : ∀ x, Tendsto (fun n => A n x) atTop (𝓝 ((radius : BCF H) x))) :
    Tendsto (fun n => integralLinear μ (A n)) atTop (𝓝 (integralLinear μ radius)) := by
  apply tendsto_integral_of_dominated_convergence (fun _ => ‖(radius : BCF H)‖)
  · exact fun n => ((A n).integrable μ).aestronglyMeasurable
  · exact integrable_const _
  · intro n
    exact Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hb n x).1]
      exact (hb n x).2.trans (BoundedContinuousFunction.apply_le_norm _ _)
  · exact Eventually.of_forall ht

end Integral

variable [InnerProductSpace ℝ H]

abbrev weakTopology : TopologicalSpace H :=
  ⨅ ℓ : H →L[ℝ] ℝ, TopologicalSpace.induced ℓ inferInstance

def Weak (h : H → ℝ) : Prop :=
  @Continuous H ℝ weakTopology inferInstance h

theorem weak_linear (l : H →L[ℝ] ℝ) : Weak l :=
  continuous_iInf_dom (i := l) continuous_induced_dom

noncomputable def directional (y : Metric.closedBall (0 : H) 1) : BCF H :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => Real.arctan |inner ℝ (y : H) x|)
    (Real.continuous_arctan.comp ((innerSL ℝ (y : H)).continuous.abs))
    (Real.pi / 2) (fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.arctan_nonneg.mpr (abs_nonneg _))]
      exact (Real.arctan_lt_pi_div_two _).le)

theorem weak_directional (y : Metric.closedBall (0 : H) 1) : Weak (directional y) := by
  have h : Weak (fun x : H => inner ℝ (y : H) x) := weak_linear (innerSL ℝ (y : H))
  unfold Weak at h ⊢
  let _ : TopologicalSpace H := weakTopology
  exact Real.continuous_arctan.comp h.abs

theorem directional_nonneg (y : Metric.closedBall (0 : H) 1) (x : H) :
    0 ≤ directional y x := Real.arctan_nonneg.mpr (abs_nonneg _)

theorem directional_le (y : Metric.closedBall (0 : H) 1) (x : H) :
    directional y x ≤ radius x := by
  change Real.arctan |inner ℝ (y : H) x| ≤ Real.arctan ‖x‖
  apply Real.arctan_strictMono.monotone
  have hy : ‖(y : H)‖ ≤ 1 := by
    have hh := Metric.mem_closedBall.mp y.2
    rwa [dist_zero_right] at hh
  calc
    _ ≤ ‖(y : H)‖ * ‖x‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖x‖ := by simpa using mul_le_mul_of_nonneg_right hy (norm_nonneg x)

theorem weak_runningSup (v : ℕ → BCF H) (h : ∀ n, Weak (v n)) (n : ℕ) :
    Weak (runningSup v n) := by
  induction n with
  | zero => exact h 0
  | succ n ih =>
    have hj := h (n + 1)
    change Weak (fun x => max (runningSup v n x) (v (n + 1) x))
    unfold Weak at ih hj ⊢
    let _ : TopologicalSpace H := weakTopology
    exact ih.max hj

theorem norm_attained (x : H) :
    ∃ y : Metric.closedBall (0 : H) 1, directional y x = radius x := by
  by_cases hx : x = 0
  · subst x
    refine ⟨⟨0, by simp⟩, ?_⟩
    change Real.arctan |inner ℝ (0 : H) 0| = _
    simp [radius]
  have hx' : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  let y : H := ‖x‖⁻¹ • x
  have hy : ‖y‖ = 1 := by
    simp [y, norm_smul, hx']
  refine ⟨⟨y, by simp [Metric.mem_closedBall, hy]⟩, ?_⟩
  change Real.arctan |inner ℝ y x| = Real.arctan ‖x‖
  have hinner : inner ℝ y x = ‖x‖ := by
    rw [show y = ‖x‖⁻¹ • x from rfl, real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp
  rw [hinner, abs_of_nonneg (norm_nonneg x)]

-- A dense sequence in the unit ball gives finite weak tests converging from below.
theorem radius_approximants [SeparableSpace H] :
    ∃ A : ℕ → BCF H, (∀ n, Weak (A n)) ∧
      (∀ n x, 0 ≤ A n x ∧ A n x ≤ (radius : BCF H) x) ∧
      ∀ x, Tendsto (fun n => A n x) atTop (𝓝 ((radius : BCF H) x)) := by
  let _ : Nonempty (Metric.closedBall (0 : H) 1) := ⟨⟨0, by simp⟩⟩
  let y := denseSeq (Metric.closedBall (0 : H) 1)
  let v : ℕ → BCF H := fun n => directional (y n)
  refine ⟨runningSup v, weak_runningSup v (fun n => weak_directional (y n)), ?_, ?_⟩
  · intro n x
    exact ⟨(directional_nonneg (y 0) x).trans (le_runningSup_apply v x (Nat.zero_le n)),
      runningSup_apply_le v x _ n (fun i _ => directional_le (y i) x)⟩
  · intro x
    apply tendsto_order.mpr
    refine ⟨?_, fun b hb => Eventually.of_forall fun n =>
      (runningSup_apply_le v x _ n (fun i _ => directional_le (y i) x)).trans_lt hb⟩
    intro b hb
    obtain ⟨z, hz⟩ := norm_attained x
    have hcont : Continuous (fun z : Metric.closedBall (0 : H) 1 => directional z x) := by
      change Continuous (fun z : Metric.closedBall (0 : H) 1 => Real.arctan |inner ℝ (z : H) x|)
      exact Real.continuous_arctan.comp ((continuous_subtype_val.inner continuous_const).abs)
    have hopen : IsOpen {z : Metric.closedBall (0 : H) 1 | b < directional z x} :=
      isOpen_lt continuous_const hcont
    obtain ⟨_, hi, ⟨i, rfl⟩⟩ := (denseRange_denseSeq _).inter_open_nonempty _ hopen
      ⟨z, by simpa [hz] using hb⟩
    filter_upwards [eventually_ge_atTop i] with n hn
    exact (show b < v i x from hi).trans_le (le_runningSup_apply v x hn)

section Approximation

variable {F : BCF H} {A : ℕ → BCF H}

-- The same multiple of the radius gap controls the error for every index.
def Approx (F : BCF H) (A : ℕ → BCF H) (g : BCF H) : Prop :=
  ∃ c : ℝ, 0 ≤ c ∧ ∀ n, ∃ v : BCF H, Weak v ∧
    ∀ x, |v x - g x| ≤ c * (F x - A n x)

theorem approx_of_weak {v : BCF H} (hv : Weak v) : Approx F A v :=
  ⟨0, le_rfl, fun _ => ⟨v, hv, by simp⟩⟩

theorem approx_radius (hA : ∀ n, Weak (A n)) (hle : ∀ n x, A n x ≤ F x) :
    Approx F A F :=
  ⟨1, zero_le_one, fun n => ⟨A n, hA n, fun x => by
    rw [abs_of_nonpos (sub_nonpos.mpr (hle n x)), one_mul, neg_sub]⟩⟩

theorem approx_const (a : ℝ) : Approx F A (BoundedContinuousFunction.const H a) :=
  approx_of_weak (v := BoundedContinuousFunction.const H a) (by
    change @Continuous H ℝ weakTopology _ (fun _ => a)
    exact @continuous_const H ℝ weakTopology _ a)

theorem approx_affine {v : BCF H} (h : Approx F A v) (a b : ℝ) :
    Approx F A (a • v + BoundedContinuousFunction.const H b) := by
  obtain ⟨c, hc, ha⟩ := h
  refine ⟨|a| * c, mul_nonneg (abs_nonneg _) hc, fun n => ?_⟩
  obtain ⟨w, hw, hu⟩ := ha n
  refine ⟨a • w + BoundedContinuousFunction.const H b, ?_, fun x => ?_⟩
  · change Weak (fun x => a * w x + b)
    unfold Weak at hw ⊢
    let _ : TopologicalSpace H := weakTopology
    exact (hw.const_mul a).add continuous_const
  · change |a * w x + b - (a * v x + b)| ≤ |a| * c * (F x - A n x)
    rw [show a * w x + b - (a * v x + b) = a * (w x - v x) by ring, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hu x) (abs_nonneg _)

theorem approx_sup {v w : BCF H} (hle : ∀ n x, A n x ≤ F x)
    (hv : Approx F A v) (hw : Approx F A w) : Approx F A (v ⊔ w) := by
  obtain ⟨c, hc, hv⟩ := hv
  obtain ⟨d, hd, hw⟩ := hw
  refine ⟨c + d, add_nonneg hc hd, fun n => ?_⟩
  obtain ⟨v', hv', hvb⟩ := hv n
  obtain ⟨w', hw', hwb⟩ := hw n
  refine ⟨v' ⊔ w', ?_, fun x => ?_⟩
  · change Weak (fun x => max (v' x) (w' x))
    unfold Weak at hv' hw' ⊢
    let _ : TopologicalSpace H := weakTopology
    exact hv'.max hw'
  · let e := (c + d) * (F x - A n x)
    have he : 0 ≤ F x - A n x := sub_nonneg.mpr (hle n x)
    have hcv : |v' x - v x| ≤ e :=
      (hvb x).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hd) he)
    have hdw : |w' x - w x| ≤ e :=
      (hwb x).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hc) he)
    change |max (v' x) (w' x) - max (v x) (w x)| ≤ e
    have h₁ : max (v' x) (w' x) ≤ max (v x) (w x) + e := by
      apply max_le
      · linarith [(abs_le.mp hcv).2, le_max_left (v x) (w x)]
      · linarith [(abs_le.mp hdw).2, le_max_right (v x) (w x)]
    have h₂ : max (v x) (w x) ≤ max (v' x) (w' x) + e := by
      apply max_le
      · linarith [(abs_le.mp hcv).1, le_max_left (v' x) (w' x)]
      · linarith [(abs_le.mp hdw).1, le_max_right (v' x) (w' x)]
    exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem approx_neg {v : BCF H} (hv : Approx F A v) : Approx F A (-v) := by
  convert approx_affine hv (-1) 0 using 1
  ext x
  simp

theorem approx_inf {v w : BCF H} (hle : ∀ n x, A n x ≤ F x)
    (hv : Approx F A v) (hw : Approx F A w) : Approx F A (v ⊓ w) := by
  convert approx_neg (approx_sup hle (approx_neg hv) (approx_neg hw)) using 1
  ext x
  change min (v x) (w x) = -max (-v x) (-w x)
  rw [max_neg_neg, neg_neg]

theorem approx_runningSup {v : ℕ → BCF H} (hle : ∀ n x, A n x ≤ F x)
    (hv : ∀ n, Approx F A (v n)) (n : ℕ) : Approx F A (runningSup v n) := by
  induction n with
  | zero => exact hv 0
  | succ n ih => exact approx_sup hle ih (hv (n + 1))

end Approximation

theorem approx_agrees {F g : BCF H} {A : ℕ → BCF H} (L I : BCF H →ₗ[ℝ] ℝ)
    (hL : ∀ v : BCF H, (∀ x, 0 ≤ v x) → 0 ≤ L v)
    (hI : ∀ v : BCF H, (∀ x, 0 ≤ v x) → 0 ≤ I v)
    (hw : ∀ v : BCF H, Weak v → L v = I v) (hF : L F = I F)
    (hA : ∀ n, Weak (A n)) (ht : Tendsto (fun n => I (A n)) atTop (𝓝 (I F)))
    (hg : Approx F A g) : L g = I g := by
  obtain ⟨c, _, hg⟩ := hg
  have ht' : Tendsto (fun n => 2 * (c * (I F - I (A n)))) atTop (𝓝 0) := by
    have hconst : Tendsto (fun _ : ℕ => I F) atTop (𝓝 (I F)) := tendsto_const_nhds
    simpa using ((hconst.sub ht).const_mul c).const_mul (2 : ℝ)
  have he : |L g - I g| ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds ht'
    (Eventually.of_forall fun n => by
      obtain ⟨v, hv, hb⟩ := hg n
      have h₁ := positive_error L hL (d := c • (F - A n)) hb
      have h₂ := positive_error I hI (d := c • (F - A n)) hb
      simp only [map_smul, smul_eq_mul, map_sub, hF, hw _ (hA n), hw v hv] at h₁ h₂
      have htri := abs_sub_le (L g) (I v) (I g)
      rw [abs_sub_comm (L g) (I v)] at htri
      linarith)
  exact sub_eq_zero.mp (abs_nonpos_iff.mp he)

section LocalTests

noncomputable def coordinate (y : H) : BCF H :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => Real.arctan (inner ℝ y x))
    (Real.continuous_arctan.comp (innerSL ℝ y).continuous)
    (Real.pi / 2) (fun x => by
      rw [Real.norm_eq_abs]
      exact abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩)

theorem weak_coordinate (y : H) : Weak (coordinate y) := by
  have h : Weak (fun x : H => inner ℝ y x) := weak_linear (innerSL ℝ y)
  unfold Weak at h ⊢
  let _ : TopologicalSpace H := weakTopology
  exact Real.continuous_arctan.comp h

theorem local_test {A : ℕ → BCF H}
    (hA : ∀ n, Weak (A n)) (hle : ∀ n x, A n x ≤ (radius : BCF H) x)
    (g : BCF H) (y : H) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : BCF H, Approx radius A v ∧
      (∀ x, -‖g‖ ≤ v x ∧ v x ≤ g x) ∧ g y - ε < v y := by
  have hg : ContinuousAt (⇑g) y := g.continuous.continuousAt
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.mp hg (ε / 2) (by positivity)
  let base : ℝ := -‖g‖
  let height := max base (g y - ε / 2)
  let r := Real.sqrt (‖y‖ ^ 2 + δ ^ 2 / 2)
  let a := ‖y‖ ^ 2 - δ ^ 2 / 4
  let R := Real.arctan r
  let B := Real.arctan a
  have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
  have hr_sq : r ^ 2 = ‖y‖ ^ 2 + δ ^ 2 / 2 := Real.sq_sqrt (by positivity)
  have hr : ‖y‖ < r := by nlinarith [norm_nonneg y, sq_pos_of_pos hδ]
  have hR : (radius : BCF H) y < R := Real.arctan_strictMono hr
  have hB : B < coordinate y y := by
    change Real.arctan a < Real.arctan (inner ℝ y y)
    apply Real.arctan_strictMono
    rw [real_inner_self_eq_norm_sq]
    dsimp [a]
    nlinarith [sq_pos_of_pos hδ]
  let s := (height - base) / (R - (radius : BCF H) y)
  let t := (height - base) / (coordinate y y - B)
  have hbase : base ≤ height := le_max_left _ _
  have hs : 0 ≤ s := div_nonneg (sub_nonneg.mpr hbase) (sub_nonneg.mpr hR.le)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hbase) (sub_nonneg.mpr hB.le)
  let K : ℝ → BCF H := BoundedContinuousFunction.const H
  let p : BCF H := (-s) • radius + K (base + s * R)
  let q : BCF H := t • coordinate y + K (base - t * B)
  let v : BCF H := K base ⊔ (K height ⊓ (p ⊓ q))
  have hp (x : H) : p x = base + s * (R - radius x) := by
    change -s * radius x + (base + s * R) = _
    ring
  have hq (x : H) : q x = base + t * (coordinate y x - B) := by
    change t * coordinate y x + (base - t * B) = _
    ring
  have hv (x : H) : v x = max base (min height (min (p x) (q x))) := rfl
  refine ⟨v, ?_, ?_, ?_⟩
  · exact approx_sup hle (approx_const base)
      (approx_inf hle (approx_const height)
        (approx_inf hle (approx_affine (approx_radius hA hle) _ _)
          (approx_affine (approx_of_weak (weak_coordinate y)) _ _)))
  · intro x
    rw [hv]
    refine ⟨le_max_left _ _, max_le (g.neg_norm_le_apply x) ?_⟩
    by_cases hn : r ≤ ‖x‖
    · have hpx : p x ≤ base := by
        rw [hp]
        have hmono : R ≤ (radius : BCF H) x := Real.arctan_strictMono.monotone hn
        linarith [mul_nonpos_of_nonneg_of_nonpos hs (sub_nonpos.mpr hmono)]
      exact ((min_le_right _ _).trans ((min_le_left _ _).trans hpx)).trans (g.neg_norm_le_apply x)
    by_cases hi : inner ℝ y x ≤ a
    · have hqx : q x ≤ base := by
        rw [hq]
        have hmono : coordinate y x ≤ B := Real.arctan_strictMono.monotone hi
        linarith [mul_nonpos_of_nonneg_of_nonpos ht (sub_nonpos.mpr hmono)]
      exact ((min_le_right _ _).trans ((min_le_right _ _).trans hqx)).trans (g.neg_norm_le_apply x)
    -- The two thresholds imply the squared-distance estimate.
    have hdist : dist x y < δ := by
      rw [dist_eq_norm]
      have hn' := (sq_lt_sq₀ (norm_nonneg x) hr_nonneg).mpr (lt_of_not_ge hn)
      have hi' : a < inner ℝ x y := by
        rw [real_inner_comm]
        exact lt_of_not_ge hi
      have hsq := norm_sub_sq_real x y
      dsimp [a] at hi'
      exact (sq_lt_sq₀ (norm_nonneg _) hδ.le).mp (by nlinarith)
    have he := hcont hdist
    rw [Real.dist_eq] at he
    have hh : height ≤ g x := max_le (g.neg_norm_le_apply x) (by linarith [(abs_lt.mp he).1])
    exact (min_le_left _ _).trans hh
  · have hpy : p y = height := by
      rw [hp]
      dsimp only [s]
      rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hR.ne')]
      ring
    have hqy : q y = height := by
      rw [hq]
      dsimp only [t]
      rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hB.ne')]
      ring
    rw [hv, hpy, hqy, min_self, min_self, max_eq_right hbase]
    exact (show g y - ε < g y - ε / 2 by linarith).trans_le (le_max_right _ _)

end LocalTests

section Uniqueness

variable [SeparableSpace H] [MeasurableSpace H] [BorelSpace H]

theorem integral_le_of_local_tests (μ : Measure H) [IsProbabilityMeasure μ]
    (L : BCF H →ₗ[ℝ] ℝ) (hL : ∀ v : BCF H, (∀ x, 0 ≤ v x) → 0 ≤ L v)
    {A : ℕ → BCF H} (hA : ∀ n, Weak (A n))
    (hle : ∀ n x, A n x ≤ (radius : BCF H) x)
    (hagree : ∀ v : BCF H, Approx radius A v → L v = integralLinear μ v)
    (g : BCF H) :
    (∫ x, g x ∂μ) ≤ L g := by
  classical
  apply le_of_forall_pos_le_add
  intro ε hε
  choose v hgood hbound hnear using fun y => local_test hA hle g y hε
  let U (y : H) := {x : H | g x - ε < v y x}
  have ho (y : H) : IsOpen (U y) :=
    isOpen_lt (g.continuous.sub continuous_const) (v y).continuous
  have hU : (⋃ y, U y) = univ := by
    apply eq_univ_of_forall
    intro x
    exact mem_iUnion.mpr ⟨x, hnear x⟩
  obtain ⟨S, hS, hcover⟩ := isOpen_iUnion_countable U ho
  rw [hU] at hcover
  have hpoint (x : H) : ∃ y ∈ S, x ∈ U y := by
    obtain ⟨y, hy, hx⟩ := mem_iUnion₂.mp (show x ∈ ⋃ y ∈ S, U y by rw [hcover]; trivial)
    exact ⟨y, hy, hx⟩
  obtain ⟨k, hk⟩ := hS.exists_eq_range (by obtain ⟨y, hy, _⟩ := hpoint 0; exact ⟨y, hy⟩)
  let p := runningSup (v ∘ k)
  have hlow (n : ℕ) (x : H) : -‖g‖ ≤ p n x :=
    ((hbound (k 0) x).1).trans (le_runningSup_apply (v ∘ k) x (Nat.zero_le n))
  have hupp (n : ℕ) (x : H) : p n x ≤ g x :=
    runningSup_apply_le (v ∘ k) x _ n (fun i _ => (hbound (k i) x).2)
  -- At each point, a finite maximum eventually reaches the shifted target.
  let gε := g - BoundedContinuousFunction.const H ε
  let ψ (n : ℕ) := gε ⊓ p n
  have hlim (x : H) : Tendsto (fun n => ψ n x) atTop (𝓝 (gε x)) := by
    obtain ⟨y, hy, hxy⟩ := hpoint x
    rw [hk] at hy
    obtain ⟨i, rfl⟩ := hy
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop i] with n hn
    have hx : gε x ≤ p n x :=
      (show gε x < (v ∘ k) i x from hxy).le.trans (le_runningSup_apply (v ∘ k) x hn)
    exact (min_eq_left hx).symm
  have hInt : Tendsto (fun n => ∫ x, ψ n x ∂μ) atTop (𝓝 (∫ x, gε x ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => ‖g‖ + ε)
    · exact fun n => ((ψ n).integrable μ).aestronglyMeasurable
    · exact integrable_const _
    · intro n
      exact Eventually.of_forall fun x => by
        change |min (g x - ε) (p n x)| ≤ ‖g‖ + ε
        apply abs_le.mpr
        exact ⟨le_min (by linarith [g.neg_norm_le_apply x]) (by linarith [hlow n x]),
          (min_le_left _ _).trans (by linarith [g.apply_le_norm x])⟩
    · exact Eventually.of_forall hlim
  have hInt_le : (∫ x, gε x ∂μ) ≤ L g :=
    le_of_tendsto_of_tendsto hInt tendsto_const_nhds (Eventually.of_forall fun n => by
      calc
        (∫ x, ψ n x ∂μ) ≤ ∫ x, p n x ∂μ :=
          integral_mono ((ψ n).integrable μ) ((p n).integrable μ) (fun x => min_le_right _ _)
        _ = L (p n) := (hagree _ (approx_runningSup hle (fun n => hgood (k n)) n)).symm
        _ ≤ L g := positive_mono L hL (hupp n))
  have hsub : (∫ x, gε x ∂μ) = (∫ x, g x ∂μ) - ε := by
    change (∫ x, (g x - ε) ∂μ) = _
    rw [integral_sub (g.integrable μ) (integrable_const ε)]
    simp
  rw [hsub] at hInt_le
  linarith

end Uniqueness

end OMA.MO500969

-- Problem: mo-500969 (statement written in this run, statements/mo-500969.lean)
-- Credit: @julianibarz

open OMA.MO500969 in
theorem OMA.solution : type_of% @OMA.S_mo_500969.main := by
  intro H _ _ _ _ _ _ _ L μ _ hL hweak hF g
  obtain ⟨A, hA, hb, ht⟩ := radius_approximants (H := H)
  have hle (n : ℕ) (x : H) : A n x ≤ (radius : BCF H) x := (hb n x).2
  have hagree (v : BCF H) (hv : Approx radius A v) : L v = integralLinear μ v :=
    approx_agrees L.toLinearMap (integralLinear μ) hL (integralLinear_nonneg μ) hweak
      (hF radius (fun _ => rfl)) hA (integral_radius_tendsto μ hb ht) hv
  have lower (v : BCF H) : (∫ x, v x ∂μ) ≤ L v :=
    integral_le_of_local_tests μ L.toLinearMap hL hA hle hagree v
  have hneg := lower (-g)
  simp only [map_neg, BoundedContinuousFunction.coe_neg, Pi.neg_apply, integral_neg] at hneg
  exact (le_of_neg_le_neg hneg).antisymm (lower g)
