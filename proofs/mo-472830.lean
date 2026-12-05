import OMAStatements.S_mo_472830

open MeasureTheory Complex OMA.S_mo_472830

namespace OMA.P_mo_472830

noncomputable section

lemma ball_measure_pos {n : ℕ} (hn : 0 < n) :
    0 < (volume : Measure (EuclideanSpace ℂ (Fin n))) (Metric.ball 0 1) ∧
    (volume : Measure (EuclideanSpace ℂ (Fin n))) (Metric.ball 0 1) ≠ ⊤ := by
  have hne : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hnt : Nontrivial (EuclideanSpace ℂ (Fin n)) := inferInstance
  constructor
  · exact Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self zero_lt_one⟩
  · exact measure_ball_lt_top.ne

lemma normVol_isProbabilityMeasure {n : ℕ} (hn : 0 < n) :
    IsProbabilityMeasure (normVol n) := by
  obtain ⟨hpos, hlt⟩ := ball_measure_pos hn
  unfold normVol ProbabilityTheory.cond
  refine ⟨?_⟩
  rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ, ENNReal.inv_mul_cancel hpos.ne' hlt]

lemma linearIsometryEquiv_measurePreserving_normVol {n : ℕ}
    (U : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin n)) :
    MeasurePreserving U (normVol n) (normVol n) := by
  have hmp : MeasurePreserving U (volume : Measure (EuclideanSpace ℂ (Fin n))) volume :=
    U.measurePreserving
  have hball : U ⁻¹' Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1 = Metric.ball 0 1 := by
    ext x
    simp [Metric.mem_ball, dist_zero_right]
  refine ⟨U.continuous.measurable, ?_⟩
  unfold normVol ProbabilityTheory.cond
  rw [Measure.map_smul]
  congr 1
  ext s hs
  rw [Measure.map_apply U.continuous.measurable hs,
    Measure.restrict_apply (U.continuous.measurable hs),
    Measure.restrict_apply hs]
  conv_lhs => rw [← hball, ← Set.preimage_inter]
  exact hmp.measure_preimage (hs.inter Metric.isOpen_ball.measurableSet).nullMeasurableSet

def smulIsometry {n : ℕ} (c : ℂ) (hc : ‖c‖ = 1) :
    EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin n) where
  toLinearEquiv :=
    { toFun := fun x => c • x
      invFun := fun x => c⁻¹ • x
      map_add' := fun x y => smul_add c x y
      map_smul' := fun r x => smul_comm c r x
      left_inv := fun x => by
        have hc0 : c ≠ 0 := norm_ne_zero_iff.mp (by rw [hc]; exact one_ne_zero)
        simp [smul_smul, inv_mul_cancel₀ hc0]
      right_inv := fun x => by
        have hc0 : c ≠ 0 := norm_ne_zero_iff.mp (by rw [hc]; exact one_ne_zero)
        simp [smul_smul, mul_inv_cancel₀ hc0] }
  norm_map' := fun x => by simp [norm_smul, hc]

lemma integral_inner_pow_eq_zero {n : ℕ} (a b : EuclideanSpace ℂ (Fin n))
    {k l : ℕ} (hkl : 1 ≤ k + l) :
    ∫ w, (inner ℂ w a) ^ k * (inner ℂ w b) ^ l ∂(normVol n) = 0 := by
  let c : ℂ := Complex.exp (Real.pi * Complex.I / (k + l : ℕ))
  have hc : ‖c‖ = 1 := by
    dsimp only [c]
    rw [show (Real.pi * Complex.I / (k + l : ℕ)) = ((Real.pi / (k + l : ℕ) : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hcpow : c ^ (k + l) = -1 := by
    dsimp only [c]
    rw [← Complex.exp_nat_mul]
    have hne : ((k + l : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [mul_div_cancel₀ _ hne, Complex.exp_pi_mul_I]
  have hmp := linearIsometryEquiv_measurePreserving_normVol (smulIsometry (n := n) c hc)
  have hrot : (∫ w, (inner ℂ w a) ^ k * (inner ℂ w b) ^ l ∂(normVol n)) =
      c⁻¹ ^ (k + l) * ∫ w, (inner ℂ w a) ^ k * (inner ℂ w b) ^ l ∂(normVol n) := by
    conv_lhs => rw [← hmp.integral_comp (smulIsometry (n := n) c hc).toHomeomorph.measurableEmbedding]
    have hfn : ∀ w : EuclideanSpace ℂ (Fin n),
        (inner ℂ (smulIsometry (n := n) c hc w) a) ^ k *
          (inner ℂ (smulIsometry (n := n) c hc w) b) ^ l =
        c⁻¹ ^ (k + l) * ((inner ℂ w a) ^ k * (inner ℂ w b) ^ l) := by
      intro w
      have hstar : (starRingEnd ℂ) c = c⁻¹ := by
        rw [← Complex.star_def, Complex.star_def, Complex.inv_def, Complex.normSq_eq_norm_sq, hc]
        simp
      have hcoe : (smulIsometry (n := n) c hc) w = c • w := rfl
      rw [hcoe, inner_smul_left, inner_smul_left, hstar, mul_pow, mul_pow, pow_add]
      ring
    simp_rw [hfn, integral_const_mul]
  have hcm : c⁻¹ ^ (k + l) = -1 := by
    rw [inv_pow, hcpow, inv_neg, inv_one]
  rw [hcm] at hrot
  have h2 : (2 : ℂ) * ∫ w, (inner ℂ w a) ^ k * (inner ℂ w b) ^ l ∂(normVol n) = 0 := by
    calc (2 : ℂ) * ∫ w, (inner ℂ w a) ^ k * (inner ℂ w b) ^ l ∂(normVol n)
        = (∫ w, (inner ℂ w a) ^ k * (inner ℂ w b) ^ l ∂(normVol n)) -
          ((-1 : ℂ) * ∫ w, (inner ℂ w a) ^ k * (inner ℂ w b) ^ l ∂(normVol n)) := by ring
      _ = 0 := sub_eq_zero.mpr hrot
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

lemma exists_geom_pow_coeffs (m : ℕ) :
    ∃ c : ℕ → ℝ, c 0 = 1 ∧ (∀ k, 0 ≤ c k) ∧
      (∀ (r : ℝ), 0 ≤ r → r < 1 → Summable (fun k => c k * r ^ k)) ∧
      (∀ (u : ℂ), ‖u‖ < 1 →
        HasSum (fun k => (c k : ℂ) * u ^ k) ((1 - u)⁻¹ ^ m) ∧
        Summable (fun k => ‖(c k : ℂ) * u ^ k‖)) := by
  induction m with
  | zero =>
    refine ⟨fun k => if k = 0 then 1 else 0, rfl, fun k => by dsimp only; split_ifs <;> norm_num, ?_, ?_⟩
    · intro r _ _
      exact summable_of_ne_finset_zero (s := {0}) fun k hk => by simp_all
    · intro u _
      have hs : HasSum (fun k => ((if k = 0 then (1 : ℝ) else 0 : ℝ) : ℂ) * u ^ k) 1 := by
        have h : (fun k => ((if k = 0 then (1 : ℝ) else 0 : ℝ) : ℂ) * u ^ k) =
            fun k => if k = 0 then (1 : ℂ) else 0 := by
          ext k; split_ifs with hk <;> simp [hk]
        rw [h]
        exact hasSum_ite_eq 0 (1 : ℂ)
      rw [pow_zero]
      exact ⟨hs, hs.summable.norm⟩
  | succ m ih =>
    obtain ⟨c, hc0, hcnn, hcsum_r, hchas⟩ := ih
    let c' : ℕ → ℝ := fun k => ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal k, c kl.1
    refine ⟨c', ?_, ?_, ?_, ?_⟩
    · simp [c', hc0]
    · intro k
      exact Finset.sum_nonneg fun kl _ => hcnn kl.1
    · intro r hr0 hr1
      have hprod_sum : Summable (fun p : ℕ × ℕ => (c p.1 * r ^ p.1) * r ^ p.2) :=
        (hcsum_r r hr0 hr1).mul_of_nonneg (summable_geometric_of_lt_one hr0 hr1)
          (fun k => mul_nonneg (hcnn k) (pow_nonneg hr0 k)) (fun k => pow_nonneg hr0 k)
      have hanti := summable_sum_mul_antidiagonal_of_summable_mul
        (f := fun k => c k * r ^ k) (g := fun k => r ^ k) hprod_sum
      refine hanti.congr fun k => ?_
      dsimp only [c']
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun kl hkl => ?_
      have hk : kl.1 + kl.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hkl
      rw [← hk, pow_add]
      ring
    · intro u hu
      obtain ⟨h_has, h_sum⟩ := hchas u hu
      have h1_sum : Summable (fun k : ℕ => ‖u ^ k‖) := by
        simp_rw [norm_pow]
        exact summable_geometric_of_lt_one (norm_nonneg _) hu
      have h1_has := hasSum_geometric_of_norm_lt_one hu
      have h_tsum := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm h_sum h1_sum
      have h_summable := summable_sum_mul_antidiagonal_of_summable_norm' h_sum h_has.summable h1_sum h1_has.summable
      have h_norm_sum := summable_norm_sum_mul_antidiagonal_of_summable_norm h_sum h1_sum
      have heq_fn : (fun k => ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal k, ((c kl.1 : ℂ) * u ^ kl.1) * u ^ kl.2) =
          fun k => (c' k : ℂ) * u ^ k := by
        ext k
        dsimp only [c']
        push_cast
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun kl hkl => ?_
        have hk : kl.1 + kl.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hkl
        rw [← hk, pow_add]
        ring
      rw [h_has.tsum_eq, h1_has.tsum_eq, ← pow_succ] at h_tsum
      rw [heq_fn] at h_tsum h_summable
      have h_norm_sum' : Summable (fun k => ‖(c' k : ℂ) * u ^ k‖) :=
        h_norm_sum.congr fun k => by rw [← congrFun heq_fn k]
      exact ⟨h_tsum ▸ h_summable.hasSum, h_norm_sum'⟩

lemma bergmanKernel_repro_const {n : ℕ} (hn : 0 < n) {ζ z : EuclideanSpace ℂ (Fin n)}
    (hζ : ‖ζ‖ < 1) (hz : ‖z‖ < 1) :
    ∫ w, bergmanKernel n ζ w * bergmanKernel n z w ∂(normVol n) = 1 := by
  have hprob := normVol_isProbabilityMeasure hn
  obtain ⟨c, hc0, hcnn, hcsum_r, hchas⟩ := exists_geom_pow_coeffs (n + 1)
  let F : ℕ × ℕ → EuclideanSpace ℂ (Fin n) → ℂ := fun p w =>
    ((c p.1 : ℂ) * (c p.2 : ℂ)) * ((inner ℂ w ζ) ^ p.1 * (inner ℂ w z) ^ p.2)
  have hnormVol_ae : ∀ᵐ w ∂(normVol n), ‖w‖ < 1 := by
    rw [ae_iff]
    unfold normVol ProbabilityTheory.cond
    rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply' Metric.isOpen_ball.measurableSet]
    have : {a : EuclideanSpace ℂ (Fin n) | ¬‖a‖ < 1} ∩ Metric.ball 0 1 = ∅ := by
      ext a; simp [Metric.mem_ball, dist_zero_right]
    rw [this, measure_empty, mul_zero]
  have hsum_ae : ∀ᵐ w ∂(normVol n),
      HasSum (fun p : ℕ × ℕ => F p w) (bergmanKernel n ζ w * bergmanKernel n z w) := by
    filter_upwards [hnormVol_ae] with w hw
    have hwζ : ‖inner ℂ w ζ‖ < 1 :=
      (norm_inner_le_norm w ζ).trans_lt (by nlinarith [norm_nonneg w, norm_nonneg ζ])
    have hwz : ‖inner ℂ w z‖ < 1 :=
      (norm_inner_le_norm w z).trans_lt (by nlinarith [norm_nonneg w, norm_nonneg z])
    obtain ⟨h1, hs1⟩ := hchas (inner ℂ w ζ) hwζ
    obtain ⟨h2, hs2⟩ := hchas (inner ℂ w z) hwz
    have hsmul : Summable (fun p : ℕ × ℕ => F p w) := by
      refine (summable_mul_of_summable_norm hs1 hs2).congr fun p => ?_
      dsimp only [F]; ring
    have hts := tsum_mul_tsum_of_summable_norm hs1 hs2
    rw [h1.tsum_eq, h2.tsum_eq] at hts
    have hbk : (1 - inner ℂ w ζ)⁻¹ ^ (n + 1) * (1 - inner ℂ w z)⁻¹ ^ (n + 1) =
        bergmanKernel n ζ w * bergmanKernel n z w := by
      unfold bergmanKernel
      congr 1 <;> rw [show (-(n + 1 : ℤ)) = -((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast, inv_pow]
    have hts2 : (∑' p : ℕ × ℕ, F p w) = bergmanKernel n ζ w * bergmanKernel n z w := by
      rw [← hbk, hts]
      refine tsum_congr fun p => ?_
      dsimp only [F]; ring
    exact hts2 ▸ hsmul.hasSum
  let r : ℝ := max ‖ζ‖ ‖z‖
  have hr0 : 0 ≤ r := le_max_of_le_left (norm_nonneg _)
  have hr1 : r < 1 := max_lt hζ hz
  have hF_meas : ∀ p : ℕ × ℕ, AEStronglyMeasurable (F p) (normVol n) := fun p =>
    (by fun_prop : Continuous (F p)).aestronglyMeasurable
  have hbound : ∀ p : ℕ × ℕ, ∀ᵐ w ∂(normVol n), ‖F p w‖ ≤ (c p.1 * r ^ p.1) * (c p.2 * r ^ p.2) := by
    intro p
    filter_upwards [hnormVol_ae] with w hw
    have h1 : ‖inner ℂ w ζ‖ ≤ r :=
      (norm_inner_le_norm w ζ).trans (by nlinarith [norm_nonneg w, norm_nonneg ζ, le_max_left ‖ζ‖ ‖z‖])
    have h2 : ‖inner ℂ w z‖ ≤ r :=
      (norm_inner_le_norm w z).trans (by nlinarith [norm_nonneg w, norm_nonneg z, le_max_right ‖ζ‖ ‖z‖])
    dsimp only [F]
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (hcnn p.1), Real.norm_of_nonneg (hcnn p.2),
      norm_mul, norm_pow, norm_pow]
    calc c p.1 * c p.2 * (‖inner ℂ w ζ‖ ^ p.1 * ‖inner ℂ w z‖ ^ p.2)
        ≤ c p.1 * c p.2 * (r ^ p.1 * r ^ p.2) := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hcnn p.1) (hcnn p.2))
          exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h1 _)
            (pow_le_pow_left₀ (norm_nonneg _) h2 _) (by positivity) (by positivity)
      _ = (c p.1 * r ^ p.1) * (c p.2 * r ^ p.2) := by ring
  have hF_int : ∀ p : ℕ × ℕ, Integrable (F p) (normVol n) := fun p =>
    Integrable.of_bound (hF_meas p) ((c p.1 * r ^ p.1) * (c p.2 * r ^ p.2)) (hbound p)
  have hsum_bound : Summable (fun p : ℕ × ℕ => ∫ w, ‖F p w‖ ∂(normVol n)) := by
    have hs : Summable (fun p : ℕ × ℕ => (c p.1 * r ^ p.1) * (c p.2 * r ^ p.2)) :=
      (hcsum_r r hr0 hr1).mul_of_nonneg (hcsum_r r hr0 hr1)
        (fun k => mul_nonneg (hcnn k) (pow_nonneg hr0 k))
        (fun k => mul_nonneg (hcnn k) (pow_nonneg hr0 k))
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun p => ?_) hs
    calc ∫ w, ‖F p w‖ ∂(normVol n)
        ≤ ∫ _w, (c p.1 * r ^ p.1) * (c p.2 * r ^ p.2) ∂(normVol n) :=
          integral_mono_ae (hF_int p).norm (integrable_const _) (hbound p)
      _ = (c p.1 * r ^ p.1) * (c p.2 * r ^ p.2) := by simp
  have hsum_enorm : (∑' p : ℕ × ℕ, ∫⁻ w, ‖F p w‖ₑ ∂(normVol n)) ≠ ⊤ := by
    have h_eq : (fun p : ℕ × ℕ => ∫⁻ w, ‖F p w‖ₑ ∂(normVol n)) =
        fun p => ENNReal.ofReal (∫ w, ‖F p w‖ ∂(normVol n)) := funext fun p => by
      rw [← ofReal_integral_norm_eq_lintegral_enorm (hF_int p)]
    rw [h_eq, ← ENNReal.ofReal_tsum_of_nonneg (fun _ => integral_nonneg fun _ => norm_nonneg _) hsum_bound]
    exact ENNReal.ofReal_ne_top
  have hint_tsum := MeasureTheory.integral_tsum hF_meas hsum_enorm
  have htsum_ae : (∫ w, bergmanKernel n ζ w * bergmanKernel n z w ∂(normVol n)) =
      ∫ w, ∑' p : ℕ × ℕ, F p w ∂(normVol n) := by
    refine integral_congr_ae ?_
    filter_upwards [hsum_ae] with w hw
    exact hw.tsum_eq.symm
  rw [htsum_ae, hint_tsum]
  have hterm : ∀ p : ℕ × ℕ, ∫ w, F p w ∂(normVol n) = if p = (0, 0) then 1 else 0 := by
    intro p
    dsimp only [F]
    rw [integral_const_mul]
    by_cases hp : p = (0, 0)
    · subst hp; simp [hc0]
    · have hkl : 1 ≤ p.1 + p.2 := by
        by_contra h0
        apply hp
        ext <;> omega
      rw [integral_inner_pow_eq_zero ζ z hkl, mul_zero, if_neg hp]
  simp_rw [hterm]
  exact tsum_ite_eq (0, 0) (fun _ => (1 : ℂ))

lemma exists_unitary_single {n : ℕ} (hn : 0 < n) (v : EuclideanSpace ℂ (Fin n)) (hv : ‖v‖ = 1) :
    ∃ U : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n),
      U (EuclideanSpace.single ⟨0, hn⟩ (1 : ℂ)) = v := by
  let e0 : EuclideanSpace ℂ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ (1 : ℂ)
  have he0 : ‖e0‖ = 1 := by simp [e0]
  let S : Submodule ℂ (EuclideanSpace ℂ (Fin n)) := Submodule.span ℂ {e0}
  let L : ↥S →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n) :=
    { toFun := fun s => (inner ℂ e0 s.1) • v
      map_add' := fun s₁ s₂ => by simp [add_smul]
      map_smul' := fun c s => by simp [mul_smul]
      norm_map' := fun s => by
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp s.2
        have h1 : inner ℂ e0 s.1 = c := by
          rw [← hc, inner_smul_right, inner_self_eq_norm_sq_to_K, he0]
          simp
        change ‖(inner ℂ e0 s.1) • v‖ = ‖(s : EuclideanSpace ℂ (Fin n))‖
        rw [h1, norm_smul, hv, mul_one, ← hc, norm_smul, he0, mul_one] }
  let U : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n) :=
    L.extend.toLinearIsometryEquiv rfl
  refine ⟨U, ?_⟩
  have hmem : e0 ∈ S := Submodule.subset_span rfl
  change (L.extend e0) = v
  rw [L.extend_apply ⟨e0, hmem⟩]
  change (inner ℂ e0 e0) • v = v
  rw [inner_self_eq_norm_sq_to_K, he0]
  simp

lemma norm_sub_mul_polar_sq_ge {r ρ θ : ℝ} (hr : 1 / 2 < r) (hρ : 1 / 2 < ρ)
    (hθ1 : -Real.pi < θ) (hθ2 : θ < Real.pi) :
    (1 - r * ρ) ^ 2 + (θ / Real.pi) ^ 2 ≤
      ‖1 - (r : ℂ) * ((ρ : ℂ) * (↑(Real.cos θ) + ↑(Real.sin θ) * Complex.I))‖ ^ 2 := by
  have hnorm : ‖1 - (r : ℂ) * ((ρ : ℂ) * (↑(Real.cos θ) + ↑(Real.sin θ) * Complex.I))‖ ^ 2 =
      (1 - r * ρ * Real.cos θ) ^ 2 + (r * ρ * Real.sin θ) ^ 2 := by
    have hz : (1 - (r : ℂ) * ((ρ : ℂ) * (↑(Real.cos θ) + ↑(Real.sin θ) * Complex.I))) =
        ((1 - r * ρ * Real.cos θ : ℝ) : ℂ) + ((- (r * ρ * Real.sin θ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hz, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
    ring
  rw [hnorm]
  have htrig : (1 - r * ρ * Real.cos θ) ^ 2 + (r * ρ * Real.sin θ) ^ 2 =
      (1 - r * ρ) ^ 2 + 4 * r * ρ * (Real.sin (θ / 2)) ^ 2 := by
    have hcos : Real.cos θ = 1 - 2 * (Real.sin (θ / 2)) ^ 2 := by
      have := Real.cos_two_mul (θ / 2)
      rw [mul_div_cancel₀ _ two_ne_zero] at this
      linarith [Real.sin_sq_add_cos_sq (θ / 2)]
    have hsin : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
      have := Real.sin_two_mul (θ / 2)
      rw [mul_div_cancel₀ _ two_ne_zero] at this
      exact this
    rw [hcos, hsin]
    have hsc := Real.sin_sq_add_cos_sq (θ / 2)
    linear_combination 4 * r ^ 2 * ρ ^ 2 * (Real.sin (θ / 2)) ^ 2 * hsc
  rw [htrig]
  have hsin_lb : |θ / Real.pi| ≤ |Real.sin (θ / 2)| := by
    have h0 : 0 ≤ |θ / 2| := abs_nonneg _
    have hle : |θ / 2| ≤ Real.pi / 2 := by
      rw [abs_le]
      constructor <;> linarith
    have h1 := Real.mul_le_sin h0 hle
    have h2 : |Real.sin (θ / 2)| = Real.sin |θ / 2| := by
      rcases le_total 0 (θ / 2) with h | h
      · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h (by linarith))]
      · rw [abs_of_nonpos h, Real.sin_neg,
          abs_of_nonpos (Real.sin_nonpos_of_nonpos_of_neg_pi_le h (by linarith))]
    rw [h2]
    calc |θ / Real.pi| = 2 / Real.pi * |θ / 2| := by
          rw [abs_div, abs_div, abs_of_pos Real.pi_pos, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          ring
      _ ≤ Real.sin |θ / 2| := h1
  have hsq : (θ / Real.pi) ^ 2 ≤ (Real.sin (θ / 2)) ^ 2 := by
    rw [← sq_abs (θ / Real.pi), ← sq_abs (Real.sin (θ / 2))]
    exact pow_le_pow_left₀ (abs_nonneg _) hsin_lb 2
  have h4rp : 1 ≤ 4 * r * ρ := by nlinarith
  nlinarith [sq_nonneg (Real.sin (θ / 2))]

lemma theta_inv_sq_integral_le {a : ℝ} (ha : 0 < a) :
    ∫ θ in (-Real.pi)..Real.pi, (a ^ 2 + (θ / Real.pi) ^ 2)⁻¹ ≤ Real.pi ^ 2 / a := by
  have hrew2 : (fun θ : ℝ => (a ^ 2 + (θ / Real.pi) ^ 2)⁻¹) =
      fun θ => (a ^ 2)⁻¹ * (1 + ((a * Real.pi)⁻¹ * θ) ^ 2)⁻¹ := by
    ext θ
    have ha0 : a ≠ 0 := ha.ne'
    have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
  rw [hrew2, intervalIntegral.integral_const_mul]
  have hmul := intervalIntegral.integral_comp_mul_left (fun x : ℝ => (1 + x ^ 2)⁻¹)
    (a := -Real.pi) (b := Real.pi) (c := (a * Real.pi)⁻¹) (inv_ne_zero (mul_ne_zero ha.ne' Real.pi_ne_zero))
  rw [hmul, integral_inv_one_add_sq]
  have harc : Real.arctan ((a * Real.pi)⁻¹ * Real.pi) - Real.arctan ((a * Real.pi)⁻¹ * (-Real.pi)) ≤ Real.pi := by
    linarith [Real.arctan_lt_pi_div_two ((a * Real.pi)⁻¹ * Real.pi),
      Real.neg_pi_div_two_lt_arctan ((a * Real.pi)⁻¹ * (-Real.pi))]
  rw [smul_eq_mul, inv_inv]
  calc (a ^ 2)⁻¹ * (a * Real.pi * (Real.arctan ((a * Real.pi)⁻¹ * Real.pi) -
        Real.arctan ((a * Real.pi)⁻¹ * (-Real.pi))))
      ≤ (a ^ 2)⁻¹ * (a * Real.pi * Real.pi) := by
        gcongr
    _ = Real.pi ^ 2 / a := by
        have ha0 : a ≠ 0 := ha.ne'
        field_simp

lemma norm_cos_add_sin_I (θ : ℝ) :
    ‖(Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I‖ = 1 := by
  have hsq : ‖(Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
    exact Real.cos_sq_add_sin_sq θ
  nlinarith [norm_nonneg ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I)]

lemma disk_inv_sq_integral_le (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∫ z in Metric.ball (0 : ℂ) 1, ‖1 - (r : ℂ) * z‖ ^ (-2 : ℤ) ≤
      (4 * (volume : Measure ℂ).real (Metric.ball 0 1) + 8 * Real.pi + Real.pi ^ 2) *
        (1 - r) ^ (-1 / 2 : ℝ) := by
  have hr_ge1 : 1 ≤ (1 - r) ^ (-1 / 2 : ℝ) := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num,
      Real.rpow_neg (by linarith), one_le_inv₀ (Real.rpow_pos_of_pos (by linarith) _)]
    exact Real.rpow_le_one (by linarith) (by linarith) (by norm_num)
  by_cases hr_half : r ≤ 1 / 2
  · have hbd : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖1 - (r : ℂ) * z‖ ^ (-2 : ℤ) ≤ 4 := by
      intro z hz
      rw [Metric.mem_ball, dist_zero_right] at hz
      have h1 : 1 / 2 ≤ ‖1 - (r : ℂ) * z‖ := by
        have htri := norm_sub_norm_le (1 : ℂ) ((r : ℂ) * z)
        rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0] at htri
        nlinarith [norm_nonneg z]
      rw [show (-2 : ℤ) = -(2 : ℕ) by rfl, zpow_neg, zpow_natCast,
        inv_le_comm₀ (by positivity) (by norm_num)]
      nlinarith
    have hint : IntegrableOn (fun z : ℂ => ‖1 - (r : ℂ) * z‖ ^ (-2 : ℤ)) (Metric.ball 0 1) volume := by
      refine IntegrableOn.of_bound measure_ball_lt_top (Measurable.aestronglyMeasurable (by fun_prop)) 4 ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
      rw [Real.norm_of_nonneg (by positivity)]
      exact hbd z hz
    calc ∫ z in Metric.ball (0 : ℂ) 1, ‖1 - (r : ℂ) * z‖ ^ (-2 : ℤ)
        ≤ ∫ _z in Metric.ball (0 : ℂ) 1, (4 : ℝ) :=
          setIntegral_mono_on hint (integrableOn_const (hs := measure_ball_lt_top.ne)) measurableSet_ball hbd
      _ = 4 * (volume : Measure ℂ).real (Metric.ball 0 1) := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ (4 * (volume : Measure ℂ).real (Metric.ball 0 1) + 8 * Real.pi + Real.pi ^ 2) *
            (1 - r) ^ (-1 / 2 : ℝ) := by
          have h0 : 0 ≤ 4 * (volume : Measure ℂ).real (Metric.ball 0 1) := by positivity
          have h1 : 4 * (volume : Measure ℂ).real (Metric.ball 0 1) ≤
              4 * (volume : Measure ℂ).real (Metric.ball 0 1) + 8 * Real.pi + Real.pi ^ 2 := by
            linarith [Real.pi_pos, sq_nonneg Real.pi]
          nlinarith
  · push Not at hr_half
    let g : ℂ → ℝ := Set.indicator (Metric.ball 0 1) (fun z => ‖1 - (r : ℂ) * z‖ ^ (-2 : ℤ))
    have hnorm_symm : ∀ p : ℝ × ℝ, 0 < p.1 → ‖(Complex.polarCoord.symm p : ℂ)‖ = p.1 := by
      intro p hp
      rw [Complex.polarCoord_symm_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg hp.le,
        norm_cos_add_sin_I, mul_one]
    have hpol := (Complex.integral_comp_polarCoord_symm g).symm
    rw [integral_indicator measurableSet_ball] at hpol
    change (∫ z in Metric.ball (0 : ℂ) 1, ‖1 - (r : ℂ) * z‖ ^ (-2 : ℤ)) =
      ∫ p in Complex.polarCoord.target, p.1 • g (Complex.polarCoord.symm p) at hpol
    let U : Set (ℝ × ℝ) := Set.Ioo 0 1 ×ˢ Set.Ioo (-Real.pi) Real.pi
    let U2 : Set (ℝ × ℝ) := Set.Ioo (1 / 2) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi
    have hU_meas : MeasurableSet U := measurableSet_Ioo.prod measurableSet_Ioo
    have hU2_meas : MeasurableSet U2 := measurableSet_Ioo.prod measurableSet_Ioo
    have hU_fin : (volume : Measure (ℝ × ℝ)) U < ⊤ := by
      rw [Measure.volume_eq_prod, Measure.prod_prod]
      exact ENNReal.mul_lt_top measure_Ioo_lt_top measure_Ioo_lt_top
    have hU2_fin : (volume : Measure (ℝ × ℝ)) U2 < ⊤ :=
      (measure_mono (Set.prod_mono (Set.Ioo_subset_Ioo_left (by norm_num)) Set.Subset.rfl)).trans_lt hU_fin
    have hU_sub : U ⊆ Complex.polarCoord.target := by
      rw [Complex.polarCoord_target]
      exact Set.prod_mono Set.Ioo_subset_Ioi_self Set.Subset.rfl
    have hU2_sub : U2 ⊆ U := Set.prod_mono (Set.Ioo_subset_Ioo_left (by norm_num)) Set.Subset.rfl
    have hpol2 : ∫ z in Metric.ball (0 : ℂ) 1, ‖1 - (r : ℂ) * z‖ ^ (-2 : ℤ) =
        ∫ p in U, p.1 * ‖1 - (r : ℂ) * (Complex.polarCoord.symm p)‖ ^ (-2 : ℤ) := by
      rw [hpol, ← integral_indicator (Complex.polarCoord_target ▸ measurableSet_Ioi.prod measurableSet_Ioo),
        ← integral_indicator hU_meas]
      have heq_ind : Set.indicator Complex.polarCoord.target (fun p : ℝ × ℝ => p.1 • g (Complex.polarCoord.symm p)) =
          Set.indicator U (fun p : ℝ × ℝ => p.1 * ‖1 - (r : ℂ) * (Complex.polarCoord.symm p)‖ ^ (-2 : ℤ)) := by
        ext p
        by_cases hpU : p ∈ U
        · have hpT : p ∈ Complex.polarCoord.target := hU_sub hpU
          have hball : (Complex.polarCoord.symm p : ℂ) ∈ Metric.ball 0 1 := by
            rw [Metric.mem_ball, dist_zero_right, hnorm_symm p hpU.1.1]
            exact hpU.1.2
          rw [Set.indicator_of_mem hpT, Set.indicator_of_mem hpU, smul_eq_mul]
          dsimp only [g]
          rw [Set.indicator_of_mem hball]
        · rw [Set.indicator_of_notMem hpU]
          by_cases hpT : p ∈ Complex.polarCoord.target
          · have hpT' := hpT
            rw [Complex.polarCoord_target] at hpT'
            have hnb : (Complex.polarCoord.symm p : ℂ) ∉ Metric.ball 0 1 := by
              rw [Metric.mem_ball, dist_zero_right, hnorm_symm p hpT'.1]
              intro hlt
              exact hpU ⟨⟨hpT'.1, hlt⟩, hpT'.2⟩
            rw [Set.indicator_of_mem hpT]
            dsimp only [g]
            rw [Set.indicator_of_notMem hnb, smul_zero]
          · rw [Set.indicator_of_notMem hpT]
      rw [heq_ind]
    have hpol_int : IntegrableOn (fun p : ℝ × ℝ =>
        p.1 * ‖1 - (r : ℂ) * (Complex.polarCoord.symm p)‖ ^ (-2 : ℤ)) U volume := by
      have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ =>
          p.1 * ‖1 - (r : ℂ) * (Complex.polarCoord.symm p)‖ ^ (-2 : ℤ)) (volume.restrict U) := by
        refine Measurable.aestronglyMeasurable ?_
        simp_rw [Complex.polarCoord_symm_apply]
        fun_prop
      refine IntegrableOn.of_bound hU_fin hmeas ((1 - r) ^ (-2 : ℤ)) ?_
      filter_upwards [ae_restrict_mem hU_meas] with p hp
      have h1 : 1 - r ≤ ‖1 - (r : ℂ) * (Complex.polarCoord.symm p)‖ := by
        have htri := norm_sub_norm_le (1 : ℂ) ((r : ℂ) * (Complex.polarCoord.symm p))
        rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
          hnorm_symm p hp.1.1] at htri
        nlinarith [hp.1.1, hp.1.2]
      have hpos_norm : 0 < ‖1 - (r : ℂ) * (Complex.polarCoord.symm p)‖ := by linarith
      rw [Real.norm_of_nonneg (mul_nonneg hp.1.1.le (by positivity)),
        show (-2 : ℤ) = -(2 : ℕ) by rfl, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
      have hinv : (‖1 - (r : ℂ) * (Complex.polarCoord.symm p)‖ ^ 2)⁻¹ ≤ ((1 - r) ^ 2)⁻¹ := by
        rw [inv_le_inv₀ (pow_pos hpos_norm 2) (by positivity)]
        exact pow_le_pow_left₀ (by linarith) h1 2
      calc p.1 * (‖1 - (r : ℂ) * (Complex.polarCoord.symm p)‖ ^ 2)⁻¹
          ≤ 1 * ((1 - r) ^ 2)⁻¹ := mul_le_mul hp.1.2.le hinv (by positivity) zero_le_one
        _ = ((1 - r) ^ 2)⁻¹ := one_mul _
    let hMaj : ℝ × ℝ → ℝ := fun p => ((1 - r * p.1) ^ 2 + (p.2 / Real.pi) ^ 2)⁻¹
    have hhMaj_int : IntegrableOn hMaj U2 volume := by
      have hmeas : AEStronglyMeasurable hMaj (volume.restrict U2) :=
        Measurable.aestronglyMeasurable (by fun_prop)
      refine IntegrableOn.of_bound hU2_fin hmeas ((1 - r) ^ (-2 : ℤ)) ?_
      filter_upwards [ae_restrict_mem hU2_meas] with p hp
      have h1 : 1 - r ≤ 1 - r * p.1 := by nlinarith [hp.1.2]
      have hpos : 0 < (1 - r * p.1) ^ 2 + (p.2 / Real.pi) ^ 2 := by
        have : 0 < 1 - r * p.1 := by linarith
        positivity
      rw [Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), show (-2 : ℤ) = -(2 : ℕ) by rfl,
        zpow_neg, zpow_natCast, inv_le_inv₀ hpos (by positivity)]
      calc (1 - r) ^ 2 ≤ (1 - r * p.1) ^ 2 := pow_le_pow_left₀ (by linarith) h1 2
        _ ≤ (1 - r * p.1) ^ 2 + (p.2 / Real.pi) ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
    have hmaj_pt : ∀ p ∈ U,
        p.1 * ‖1 - (r : ℂ) * (Complex.polarCoord.symm p)‖ ^ (-2 : ℤ) ≤
          (4 : ℝ) + Set.indicator U2 hMaj p := by
      intro p hp
      by_cases hp2 : p ∈ U2
      · rw [Set.indicator_of_mem hp2]
        have hsq := norm_sub_mul_polar_sq_ge hr_half hp2.1.1 hp2.2.1 hp2.2.2
        rw [← Complex.polarCoord_symm_apply] at hsq
        have hpos : 0 < (1 - r * p.1) ^ 2 + (p.2 / Real.pi) ^ 2 := by
          have : 0 < 1 - r * p.1 := by nlinarith [hp2.1.2]
          positivity
        rw [show (-2 : ℤ) = -(2 : ℕ) by rfl, zpow_neg, zpow_natCast]
        have hinv : (‖1 - (r : ℂ) * (Complex.polarCoord.symm p)‖ ^ 2)⁻¹ ≤ hMaj p := by
          dsimp only [hMaj]
          rw [inv_le_inv₀ (hpos.trans_le hsq) hpos]
          exact hsq
        calc p.1 * (‖1 - (r : ℂ) * (Complex.polarCoord.symm p)‖ ^ 2)⁻¹
            ≤ 1 * hMaj p := mul_le_mul hp.1.2.le hinv (by positivity) zero_le_one
          _ ≤ 4 + hMaj p := by linarith
      · rw [Set.indicator_of_notMem hp2, add_zero]
        have hp1_le : p.1 ≤ 1 / 2 := by
          by_contra hgt
          push Not at hgt
          exact hp2 ⟨⟨hgt, hp.1.2⟩, hp.2⟩
        have h1 : 1 / 2 ≤ ‖1 - (r : ℂ) * (Complex.polarCoord.symm p)‖ := by
          have htri := norm_sub_norm_le (1 : ℂ) ((r : ℂ) * (Complex.polarCoord.symm p))
          rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
            hnorm_symm p hp.1.1] at htri
          nlinarith
        rw [show (-2 : ℤ) = -(2 : ℕ) by rfl, zpow_neg, zpow_natCast]
        have hinv : (‖1 - (r : ℂ) * (Complex.polarCoord.symm p)‖ ^ 2)⁻¹ ≤ 4 := by
          rw [inv_le_comm₀ (by positivity) (by norm_num)]
          nlinarith
        calc p.1 * (‖1 - (r : ℂ) * (Complex.polarCoord.symm p)‖ ^ 2)⁻¹
            ≤ 1 * 4 := mul_le_mul hp.1.2.le hinv (by positivity) zero_le_one
          _ = 4 := one_mul 4
    have hRHS_int : IntegrableOn (fun p : ℝ × ℝ => (4 : ℝ) + Set.indicator U2 hMaj p) U volume :=
      (integrableOn_const (hs := hU_fin.ne)).add (hhMaj_int.integrable_indicator hU2_meas).integrableOn
    have hstep1 : ∫ z in Metric.ball (0 : ℂ) 1, ‖1 - (r : ℂ) * z‖ ^ (-2 : ℤ) ≤
        8 * Real.pi + ∫ p in U2, hMaj p := by
      rw [hpol2]
      calc ∫ p in U, p.1 * ‖1 - (r : ℂ) * (Complex.polarCoord.symm p)‖ ^ (-2 : ℤ)
          ≤ ∫ p in U, (4 : ℝ) + Set.indicator U2 hMaj p :=
            setIntegral_mono_on hpol_int hRHS_int hU_meas hmaj_pt
        _ = (∫ _p in U, (4 : ℝ)) + ∫ p in U, Set.indicator U2 hMaj p :=
            integral_add (integrableOn_const (hs := hU_fin.ne))
              (hhMaj_int.integrable_indicator hU2_meas).integrableOn
        _ = 8 * Real.pi + ∫ p in U2, hMaj p := by
            congr 1
            · rw [setIntegral_const, smul_eq_mul, MeasureTheory.measureReal_def, Measure.volume_eq_prod,
                Measure.prod_prod, ENNReal.toReal_mul, ← MeasureTheory.measureReal_def,
                ← MeasureTheory.measureReal_def, Real.volume_real_Ioo, Real.volume_real_Ioo,
                sub_zero, max_eq_left zero_le_one, sub_neg_eq_add,
                max_eq_left (by linarith [Real.pi_pos])]
              ring
            · rw [setIntegral_indicator hU2_meas, Set.inter_eq_right.mpr hU2_sub]
    have hU2_eq : ∫ p in U2, hMaj p =
        ∫ ρ in Set.Ioo (1 / 2) 1, ∫ θ in Set.Ioo (-Real.pi) Real.pi, hMaj (ρ, θ) := by
      have hh : Integrable hMaj ((volume.restrict (Set.Ioo (1 / 2 : ℝ) 1)).prod
          (volume.restrict (Set.Ioo (-Real.pi) Real.pi))) := by
        rwa [Measure.prod_restrict, ← Measure.volume_eq_prod]
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
      exact integral_prod hMaj hh
    have hinner : ∀ ρ ∈ Set.Ioo (1 / 2 : ℝ) 1,
        ∫ θ in Set.Ioo (-Real.pi) Real.pi, hMaj (ρ, θ) ≤
          (Real.pi ^ 2 / Real.sqrt 2) * (1 - r) ^ (-1 / 2 : ℝ) * (1 - ρ) ^ (-1 / 2 : ℝ) := by
      intro ρ hρ
      have ha : 0 < 1 - r * ρ := by nlinarith [hρ.1, hρ.2]
      rw [← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
      have h1 := theta_inv_sq_integral_le ha
      have h2 : Real.pi ^ 2 / (1 - r * ρ) ≤
          (Real.pi ^ 2 / Real.sqrt 2) * (1 - r) ^ (-1 / 2 : ℝ) * (1 - ρ) ^ (-1 / 2 : ℝ) := by
        have hsqrt : Real.sqrt 2 * Real.sqrt (1 - r) * Real.sqrt (1 - ρ) ≤ 1 - r * ρ := by
          have ham := sq_nonneg (Real.sqrt (1 - r) - Real.sqrt ((1 - ρ) / 2))
          have hsq1 : Real.sqrt (1 - r) ^ 2 = 1 - r := Real.sq_sqrt (by linarith)
          have hsq2 : Real.sqrt ((1 - ρ) / 2) ^ 2 = (1 - ρ) / 2 := Real.sq_sqrt (by linarith [hρ.2])
          have hmul : Real.sqrt 2 * Real.sqrt (1 - ρ) = 2 * Real.sqrt ((1 - ρ) / 2) := by
            rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
              show (2 : ℝ) * (1 - ρ) = 4 * ((1 - ρ) / 2) by ring,
              Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by norm_num]
          have hle1 : 2 * Real.sqrt (1 - r) * Real.sqrt ((1 - ρ) / 2) ≤ (1 - r) + (1 - ρ) / 2 := by
            nlinarith
          have hle2 : (1 - r) + (1 - ρ) / 2 ≤ 1 - r * ρ := by nlinarith [hρ.2]
          nlinarith [hmul, hle1, hle2, Real.sqrt_nonneg (1 - r)]
        have hpos_rhs : 0 < Real.sqrt 2 * Real.sqrt (1 - r) * Real.sqrt (1 - ρ) := by
          have : 0 < 1 - r := by linarith
          have : 0 < 1 - ρ := by linarith [hρ.2]
          positivity
        rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg (by linarith),
          Real.rpow_neg (by linarith [hρ.2]), ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
        have hinv : (1 - r * ρ)⁻¹ ≤ (Real.sqrt 2 * Real.sqrt (1 - r) * Real.sqrt (1 - ρ))⁻¹ :=
          inv_anti₀ hpos_rhs hsqrt
        calc Real.pi ^ 2 / (1 - r * ρ) = Real.pi ^ 2 * (1 - r * ρ)⁻¹ := by ring
          _ ≤ Real.pi ^ 2 * (Real.sqrt 2 * Real.sqrt (1 - r) * Real.sqrt (1 - ρ))⁻¹ := by
            gcongr
          _ = (Real.pi ^ 2 / Real.sqrt 2) * (Real.sqrt (1 - r))⁻¹ * (Real.sqrt (1 - ρ))⁻¹ := by
            ring
      exact h1.trans h2
    have houter_int : IntegrableOn (fun ρ : ℝ =>
        (Real.pi ^ 2 / Real.sqrt 2) * (1 - r) ^ (-1 / 2 : ℝ) * (1 - ρ) ^ (-1 / 2 : ℝ))
        (Set.Ioo (1 / 2) 1) volume := by
      have hi : IntervalIntegrable (fun ρ : ℝ => (1 - ρ) ^ (-1 / 2 : ℝ)) volume (1 / 2) 1 := by
        have h0 := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1 / 2)
          (r := -1 / 2) (by norm_num)).comp_sub_left 1
        rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, show (1 : ℝ) - 0 = 1 by norm_num] at h0
        exact h0.symm
      exact (hi.1.mono_set Set.Ioo_subset_Ioc_self).const_mul _
    have houter_eval : ∫ ρ in Set.Ioo (1 / 2 : ℝ) 1,
        (Real.pi ^ 2 / Real.sqrt 2) * (1 - r) ^ (-1 / 2 : ℝ) * (1 - ρ) ^ (-1 / 2 : ℝ) =
        Real.pi ^ 2 * (1 - r) ^ (-1 / 2 : ℝ) := by
      rw [← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1),
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_sub_left (fun x => x ^ (-1 / 2 : ℝ)) 1,
        show (1 : ℝ) - 1 = 0 by norm_num, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
        integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -1 / 2))]
      have hpow1 : (1 / 2 : ℝ) ^ (-1 / 2 + 1 : ℝ) = (Real.sqrt 2)⁻¹ := by
        rw [show (-1 / 2 + 1 : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
          Real.sqrt_div zero_le_one, Real.sqrt_one, one_div]
      have hpow0 : (0 : ℝ) ^ (-1 / 2 + 1 : ℝ) = 0 := by
        rw [show (-1 / 2 + 1 : ℝ) = 1 / 2 by norm_num]
        norm_num
      rw [hpow1, hpow0]
      field_simp
      rw [Real.sq_sqrt (by norm_num)]
      ring
    have hstep2 : ∫ p in U2, hMaj p ≤ Real.pi ^ 2 * (1 - r) ^ (-1 / 2 : ℝ) := by
      rw [hU2_eq, ← houter_eval]
      refine setIntegral_mono_on ?_ houter_int measurableSet_Ioo hinner
      have hU2_prod : Integrable hMaj ((volume.restrict (Set.Ioo (1 / 2 : ℝ) 1)).prod
          (volume.restrict (Set.Ioo (-Real.pi) Real.pi))) := by
        rwa [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact hU2_prod.integral_prod_left
    have hfin : 8 * Real.pi + Real.pi ^ 2 * (1 - r) ^ (-1 / 2 : ℝ) ≤
        (4 * (volume : Measure ℂ).real (Metric.ball 0 1) + 8 * Real.pi + Real.pi ^ 2) *
          (1 - r) ^ (-1 / 2 : ℝ) := by
      have h0 : 0 ≤ (volume : Measure ℂ).real (Metric.ball 0 1) := MeasureTheory.measureReal_nonneg
      nlinarith [Real.pi_pos]
    linarith [hstep1, hstep2, hfin]

lemma disk_inv_sq_integrableOn (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    IntegrableOn (fun z : ℂ => ‖1 - (r : ℂ) * z‖ ^ (-2 : ℤ)) (Metric.ball 0 1) volume := by
  refine IntegrableOn.of_bound measure_ball_lt_top (Measurable.aestronglyMeasurable (by fun_prop))
    ((1 - r) ^ (-2 : ℤ)) ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
  rw [Metric.mem_ball, dist_zero_right] at hz
  have h1 : 1 - r ≤ ‖1 - (r : ℂ) * z‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) ((r : ℂ) * z)
    rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0] at htri
    nlinarith [norm_nonneg z]
  have hpos : 0 < ‖1 - (r : ℂ) * z‖ := by linarith
  rw [Real.norm_of_nonneg (by positivity), show (-2 : ℤ) = -(2 : ℕ) by rfl, zpow_neg, zpow_neg,
    zpow_natCast, zpow_natCast, inv_le_inv₀ (pow_pos hpos 2) (by positivity)]
  exact pow_le_pow_left₀ (by linarith) h1 2

def isoC : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun z := WithLp.toLp 2 ![z.re, z.im]
  invFun x := ⟨x 0, x 1⟩
  left_inv z := Complex.ext (by simp) (by simp)
  right_inv x := by ext i; fin_cases i <;> rfl
  map_add' z w := by ext i; fin_cases i <;> simp
  map_smul' r z := by ext i; fin_cases i <;> simp
  norm_map' z := by
    change ‖WithLp.toLp 2 ![z.re, z.im]‖ = ‖z‖
    have hsq : ‖WithLp.toLp 2 ![z.re, z.im]‖ ^ 2 = ‖z‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [sq]
    nlinarith [norm_nonneg (WithLp.toLp 2 ![z.re, z.im]), norm_nonneg z]

def isoCn (m : ℕ) : EuclideanSpace ℂ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m × Fin 2) where
  toFun ζ := WithLp.toLp 2 fun p => if p.2 = 0 then (ζ p.1).re else (ζ p.1).im
  invFun x := WithLp.toLp 2 fun i => ⟨x (i, 0), x (i, 1)⟩
  left_inv ζ := by ext i; simp
  right_inv x := by
    ext ⟨i, j⟩
    fin_cases j <;> rfl
  map_add' ζ₁ ζ₂ := by
    ext ⟨i, j⟩
    fin_cases j <;> simp
  map_smul' r ζ := by
    ext ⟨i, j⟩
    fin_cases j <;> simp
  norm_map' ζ := by
    change ‖WithLp.toLp 2 (fun p : Fin m × Fin 2 => if p.2 = 0 then (ζ p.1).re else (ζ p.1).im)‖ = ‖ζ‖
    have hsq : ‖WithLp.toLp 2 (fun p : Fin m × Fin 2 => if p.2 = 0 then (ζ p.1).re else (ζ p.1).im)‖ ^ 2 =
        ‖ζ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fin.sum_univ_two, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [sq]
    nlinarith [norm_nonneg (WithLp.toLp 2 (fun p : Fin m × Fin 2 => if p.2 = 0 then (ζ p.1).re else (ζ p.1).im)),
      norm_nonneg ζ]

lemma split_measurePreserving (d : ℕ) :
    ∃ Φ : ℂ × EuclideanSpace ℂ (Fin d) ≃ᵐ EuclideanSpace ℂ (Fin (d + 1)),
      MeasurePreserving Φ (volume.prod volume) volume ∧
      (∀ z0 u, (Φ (z0, u)) 0 = z0) ∧
      (∀ z0 u j, (Φ (z0, u)) (Fin.succ j) = u j) ∧
      (∀ z0 u, ‖Φ (z0, u)‖ ^ 2 = ‖z0‖ ^ 2 + ‖u‖ ^ 2) := by
  let eIdx : (Fin (d + 1) × Fin 2) ≃ Fin 2 ⊕ (Fin d × Fin 2) :=
    { toFun := fun p => Fin.cases (Sum.inl p.2) (fun j => Sum.inr (j, p.2)) p.1
      invFun := fun s => Sum.elim (fun k => (0, k)) (fun p => (p.1.succ, p.2)) s
      left_inv := fun ⟨i, k⟩ => by
        refine Fin.cases ?_ ?_ i <;> simp
      right_inv := fun s => by
        rcases s with k | ⟨j, k⟩ <;> simp }
  let eIso : EuclideanSpace ℝ (Fin (d + 1) × Fin 2) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin 2 ⊕ (Fin d × Fin 2)) :=
    { toFun := fun x => WithLp.toLp 2 (fun s => x (eIdx.symm s))
      invFun := fun y => WithLp.toLp 2 (fun p => y (eIdx p))
      left_inv := fun x => by ext p; simp
      right_inv := fun y => by ext s; simp
      map_add' := fun _ _ => by ext _; simp
      map_smul' := fun _ _ => by ext _; simp
      norm_map' := fun x => by
        change ‖WithLp.toLp 2 (fun s => x (eIdx.symm s))‖ = ‖x‖
        have hsq : ‖WithLp.toLp 2 (fun s => x (eIdx.symm s))‖ ^ 2 = ‖x‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          refine Fintype.sum_equiv eIdx.symm _ _ fun s => rfl
        nlinarith [norm_nonneg (WithLp.toLp 2 (fun s => x (eIdx.symm s))), norm_nonneg x] }
  let pPred : Fin 2 ⊕ (Fin d × Fin 2) → Prop := fun s => s.isLeft = true
  let eL : {s : Fin 2 ⊕ (Fin d × Fin 2) // pPred s} ≃ Fin 2 :=
    { toFun := fun ⟨s, hs⟩ => match s, hs with | Sum.inl k, _ => k
      invFun := fun k => ⟨Sum.inl k, rfl⟩
      left_inv := fun ⟨s, hs⟩ => by rcases s with k | p <;> [rfl; exact False.elim (by simp [pPred] at hs)]
      right_inv := fun _ => rfl }
  let eR : {s : Fin 2 ⊕ (Fin d × Fin 2) // ¬pPred s} ≃ Fin d × Fin 2 :=
    { toFun := fun ⟨s, hs⟩ => match s, hs with | Sum.inr p, _ => p
      invFun := fun p => ⟨Sum.inr p, by simp [pPred]⟩
      left_inv := fun ⟨s, hs⟩ => by rcases s with k | p <;> [exact False.elim (by simp [pPred] at hs); rfl]
      right_inv := fun _ => rfl }
  let mSum : (Fin 2 ⊕ (Fin d × Fin 2) → ℝ) ≃ᵐ (Fin 2 → ℝ) × (Fin d × Fin 2 → ℝ) :=
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ => ℝ) pPred).trans
      (MeasurableEquiv.prodCongr
        (MeasurableEquiv.piCongrLeft (fun _ => ℝ) eL)
        (MeasurableEquiv.piCongrLeft (fun _ => ℝ) eR))
  have hmSum : MeasurePreserving mSum volume (volume.prod volume) := by
    have h1 := volume_preserving_piEquivPiSubtypeProd (fun _ : Fin 2 ⊕ (Fin d × Fin 2) => ℝ) pPred
    have h2 : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ => ℝ) eL) volume volume :=
      ⟨(MeasurableEquiv.piCongrLeft _ _).measurable,
        Measure.pi_map_piCongrLeft eL (fun _ => (volume : Measure ℝ))⟩
    have h3 : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ => ℝ) eR) volume volume :=
      ⟨(MeasurableEquiv.piCongrLeft _ _).measurable,
        Measure.pi_map_piCongrLeft eR (fun _ => (volume : Measure ℝ))⟩
    rw [← Measure.volume_eq_prod]
    exact (h2.prod h3).comp h1
  let eLpC : EuclideanSpace ℝ (Fin 2) ≃ᵐ (Fin 2 → ℝ) := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm
  let eLpD : EuclideanSpace ℝ (Fin d × Fin 2) ≃ᵐ (Fin d × Fin 2 → ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin d × Fin 2 → ℝ)).symm
  let eLpS : EuclideanSpace ℝ (Fin 2 ⊕ (Fin d × Fin 2)) ≃ᵐ (Fin 2 ⊕ (Fin d × Fin 2) → ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin 2 ⊕ (Fin d × Fin 2) → ℝ)).symm
  let Ψ : EuclideanSpace ℂ (Fin (d + 1)) ≃ᵐ ℂ × EuclideanSpace ℂ (Fin d) :=
    ((isoCn (d + 1)).toHomeomorph.toMeasurableEquiv.trans eIso.toHomeomorph.toMeasurableEquiv).trans
      (eLpS.trans (mSum.trans ((eLpC.symm.prodCongr eLpD.symm).trans
        (isoC.symm.toHomeomorph.toMeasurableEquiv.prodCongr (isoCn d).symm.toHomeomorph.toMeasurableEquiv))))
  have hΨ : MeasurePreserving Ψ volume (volume.prod volume) := by
    have hA : MeasurePreserving (isoCn (d + 1)).toHomeomorph.toMeasurableEquiv volume volume :=
      (isoCn (d + 1)).measurePreserving
    have hB : MeasurePreserving eIso.toHomeomorph.toMeasurableEquiv volume volume :=
      eIso.measurePreserving
    have hC : MeasurePreserving eLpS volume volume :=
      PiLp.volume_preserving_ofLp (Fin 2 ⊕ (Fin d × Fin 2))
    have hD : MeasurePreserving eLpC.symm volume volume := PiLp.volume_preserving_toLp (Fin 2)
    have hE : MeasurePreserving eLpD.symm volume volume := PiLp.volume_preserving_toLp (Fin d × Fin 2)
    have hF : MeasurePreserving isoC.symm.toHomeomorph.toMeasurableEquiv volume volume :=
      isoC.symm.measurePreserving
    have hG : MeasurePreserving (isoCn d).symm.toHomeomorph.toMeasurableEquiv volume volume :=
      (isoCn d).symm.measurePreserving
    exact (hF.prod hG).comp ((hD.prod hE).comp (hmSum.comp (hC.comp (hB.comp hA))))
  have hΨ_eq : ∀ ζ : EuclideanSpace ℂ (Fin (d + 1)),
      Ψ ζ = (ζ 0, WithLp.toLp 2 fun j : Fin d => ζ j.succ) := by
    intro ζ
    refine Prod.ext (Complex.ext rfl rfl) ?_
    ext j
    exact Complex.ext rfl rfl
  have h0 : ∀ z0 u, (Ψ.symm (z0, u)) 0 = z0 := fun z0 u => by
    have h := congrArg Prod.fst (hΨ_eq (Ψ.symm (z0, u)))
    rw [Ψ.apply_symm_apply] at h
    exact h.symm
  have hs : ∀ z0 u j, (Ψ.symm (z0, u)) (Fin.succ j) = u j := fun z0 u j => by
    have h := congrArg (fun p : ℂ × EuclideanSpace ℂ (Fin d) => p.2 j) (hΨ_eq (Ψ.symm (z0, u)))
    rw [Ψ.apply_symm_apply] at h
    exact h.symm
  refine ⟨Ψ.symm, hΨ.symm _, h0, hs, ?_⟩
  intro z0 u
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, h0]
  congr 1
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hs]

lemma ball_slice_lintegral_le (d : ℕ) :
    ∃ C : ENNReal, C ≠ ⊤ ∧ ∀ (r : ℝ), 0 ≤ r → r < 1 →
      ∫⁻ ζ in Metric.ball (0 : EuclideanSpace ℂ (Fin (d + 1))) 1,
        ENNReal.ofReal ‖(1 - (r : ℂ) * ζ ⟨0, Nat.succ_pos d⟩) ^ (-(d + 2 : ℤ))‖ ≤
        C * ENNReal.ofReal ((1 - r) ^ (-1 / 2 : ℝ)) := by
  let Kdisk : ℝ := 4 * (volume : Measure ℂ).real (Metric.ball 0 1) + 8 * Real.pi + Real.pi ^ 2
  have hdisk_le : ∀ (r : ℝ), 0 ≤ r → r < 1 →
      ∫⁻ z in Metric.ball (0 : ℂ) 1, ENNReal.ofReal (‖1 - (r : ℂ) * z‖ ^ (-2 : ℤ)) ≤
        ENNReal.ofReal Kdisk * ENNReal.ofReal ((1 - r) ^ (-1 / 2 : ℝ)) := by
    intro r hr0 hr1
    have h1 := disk_inv_sq_integral_le r hr0 hr1
    have hint := disk_inv_sq_integrableOn r hr0 hr1
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => by positivity),
      ← ENNReal.ofReal_mul (by have : 0 ≤ (volume : Measure ℂ).real (Metric.ball 0 1) :=
        MeasureTheory.measureReal_nonneg; positivity)]
    exact ENNReal.ofReal_le_ofReal h1
  cases d with
  | zero =>
    refine ⟨ENNReal.ofReal Kdisk, ENNReal.ofReal_ne_top, fun r hr0 hr1 => ?_⟩
    let eIso : EuclideanSpace ℂ (Fin 1) ≃ₗᵢ[ℝ] ℂ :=
      { toFun := fun ζ => ζ 0
        invFun := fun z => WithLp.toLp 2 (fun _ => z)
        left_inv := fun ζ => by ext i; fin_cases i; rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        norm_map' := fun ζ => by
          change ‖ζ 0‖ = ‖ζ‖
          have hsq : ‖ζ‖ ^ 2 = ‖ζ 0‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
          nlinarith [norm_nonneg ζ, norm_nonneg (ζ 0)] }
    let e : EuclideanSpace ℂ (Fin 1) ≃ᵐ ℂ := eIso.toHomeomorph.toMeasurableEquiv
    have hmp : MeasurePreserving e volume volume := eIso.measurePreserving
    have he_ball : ∀ ζ : EuclideanSpace ℂ (Fin 1), e ζ ∈ Metric.ball (0 : ℂ) 1 ↔ ζ ∈ Metric.ball 0 1 :=
      fun ζ => by
        rw [Metric.mem_ball, Metric.mem_ball, dist_zero_right, dist_zero_right]
        exact iff_of_eq (congrArg (· < 1) (eIso.norm_map ζ))
    have hrew : (∫⁻ ζ in Metric.ball (0 : EuclideanSpace ℂ (Fin (0 + 1))) 1,
          ENNReal.ofReal ‖(1 - (r : ℂ) * ζ ⟨0, Nat.succ_pos 0⟩) ^ (-(↑(0 : ℕ) + 2 : ℤ))‖) =
        ∫⁻ z in Metric.ball (0 : ℂ) 1, ENNReal.ofReal (‖1 - (r : ℂ) * z‖ ^ (-2 : ℤ)) := by
      rw [← lintegral_indicator measurableSet_ball, ← lintegral_indicator measurableSet_ball,
        ← hmp.lintegral_comp_emb e.measurableEmbedding]
      refine lintegral_congr fun ζ => ?_
      by_cases hζ : ζ ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin 1)) 1
      · have hζ' : ζ ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin (0 + 1))) 1 := hζ
        have heζ : e ζ ∈ Metric.ball (0 : ℂ) 1 := (he_ball ζ).mpr hζ
        rw [Set.indicator_of_mem hζ', Set.indicator_of_mem heζ, norm_zpow,
          show (-(↑(0 : ℕ) + 2 : ℤ)) = -2 by norm_num]
        rfl
      · have heζ : e ζ ∉ Metric.ball (0 : ℂ) 1 := fun h => hζ ((he_ball ζ).mp h)
        rw [Set.indicator_of_notMem hζ, Set.indicator_of_notMem heζ]
    rw [hrew]
    exact hdisk_le r hr0 hr1
  | succ d' =>
    let d := d' + 1
    let C : ENNReal := (volume : Measure (EuclideanSpace ℂ (Fin d))) (Metric.ball 0 1) *
      ENNReal.ofReal (2 ^ d * Kdisk)
    have hC_ne : C ≠ ⊤ := ENNReal.mul_ne_top measure_ball_lt_top.ne ENNReal.ofReal_ne_top
    refine ⟨C, hC_ne, fun r hr0 hr1 => ?_⟩
    obtain ⟨Φ, hmp, hΦ0, _hΦs, hΦnorm⟩ := split_measurePreserving d
    have hΦball : ∀ (p : ℂ × EuclideanSpace ℂ (Fin d)),
        Φ p ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin (d + 1))) 1 ↔
          p.1 ∈ Metric.ball (0 : ℂ) 1 ∧
            p.2 ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin d)) (Real.sqrt (1 - ‖p.1‖ ^ 2)) := by
      intro ⟨z0, u⟩
      simp only [Metric.mem_ball, dist_zero_right]
      constructor
      · intro hlt
        have hsq : ‖z0‖ ^ 2 + ‖u‖ ^ 2 < 1 := by
          rw [← hΦnorm z0 u]
          exact pow_lt_one₀ (norm_nonneg _) hlt (by norm_num)
        have hz0_sq : ‖z0‖ ^ 2 < 1 := by nlinarith [sq_nonneg ‖u‖]
        have hz0 : ‖z0‖ < 1 := by nlinarith [norm_nonneg z0]
        refine ⟨hz0, ?_⟩
        rw [Real.lt_sqrt (norm_nonneg u)]
        linarith
      · rintro ⟨hz0, hu⟩
        have hu_sq : ‖u‖ ^ 2 < 1 - ‖z0‖ ^ 2 := (Real.lt_sqrt (norm_nonneg u)).mp hu
        have hsq : ‖Φ (z0, u)‖ ^ 2 < 1 := by
          rw [hΦnorm z0 u]
          linarith
        nlinarith [norm_nonneg (Φ (z0, u))]
    have hl1 : (∫⁻ ζ in Metric.ball (0 : EuclideanSpace ℂ (Fin (d + 1))) 1,
          ENNReal.ofReal ‖(1 - (r : ℂ) * ζ ⟨0, Nat.succ_pos d⟩) ^ (-(d + 2 : ℤ))‖) =
        ∫⁻ z0 in Metric.ball (0 : ℂ) 1,
          ENNReal.ofReal (‖1 - (r : ℂ) * z0‖ ^ (-(d + 2 : ℤ))) *
            (volume : Measure (EuclideanSpace ℂ (Fin d)))
              (Metric.ball 0 (Real.sqrt (1 - ‖z0‖ ^ 2))) := by
      rw [← lintegral_indicator measurableSet_ball, ← hmp.lintegral_comp_emb Φ.measurableEmbedding]
      have hprod := lintegral_prod (μ := (volume : Measure ℂ))
        (ν := (volume : Measure (EuclideanSpace ℂ (Fin d))))
        (fun p : ℂ × EuclideanSpace ℂ (Fin d) =>
          Set.indicator (Metric.ball 0 1)
            (fun ζ => ENNReal.ofReal ‖(1 - (r : ℂ) * ζ ⟨0, Nat.succ_pos d⟩) ^ (-(d + 2 : ℤ))‖) (Φ p))
        (Measurable.aemeasurable (by
          refine Measurable.comp (Measurable.indicator ?_ measurableSet_ball) Φ.measurable
          fun_prop))
      rw [hprod, ← lintegral_indicator measurableSet_ball]
      refine lintegral_congr fun z0 => ?_
      by_cases hz0 : z0 ∈ Metric.ball (0 : ℂ) 1
      · rw [Set.indicator_of_mem hz0]
        have hsub : (fun u : EuclideanSpace ℂ (Fin d) =>
            Set.indicator (Metric.ball 0 1)
              (fun ζ => ENNReal.ofReal ‖(1 - (r : ℂ) * ζ ⟨0, Nat.succ_pos d⟩) ^ (-(d + 2 : ℤ))‖)
              (Φ (z0, u))) =
            fun u => Set.indicator (Metric.ball (0 : EuclideanSpace ℂ (Fin d)) (Real.sqrt (1 - ‖z0‖ ^ 2)))
              (fun _ => ENNReal.ofReal (‖1 - (r : ℂ) * z0‖ ^ (-(d + 2 : ℤ)))) u := by
          ext u
          by_cases hu : u ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin d)) (Real.sqrt (1 - ‖z0‖ ^ 2))
          · have hΦm : Φ (z0, u) ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin (d + 1))) 1 :=
              (hΦball (z0, u)).mpr ⟨hz0, hu⟩
            rw [Set.indicator_of_mem hΦm, Set.indicator_of_mem hu]
            congr 1
            rw [norm_zpow, show (⟨0, Nat.succ_pos d⟩ : Fin (d + 1)) = 0 from rfl, hΦ0]
          · have hΦm : Φ (z0, u) ∉ Metric.ball (0 : EuclideanSpace ℂ (Fin (d + 1))) 1 := by
              intro hm
              exact hu ((hΦball (z0, u)).mp hm).2
            rw [Set.indicator_of_notMem hΦm, Set.indicator_of_notMem hu]
        rw [hsub, lintegral_indicator measurableSet_ball, setLIntegral_const]
      · rw [Set.indicator_of_notMem hz0]
        have hzero : (fun u : EuclideanSpace ℂ (Fin d) =>
            Set.indicator (Metric.ball 0 1)
              (fun ζ => ENNReal.ofReal ‖(1 - (r : ℂ) * ζ ⟨0, Nat.succ_pos d⟩) ^ (-(d + 2 : ℤ))‖)
              (Φ (z0, u))) = 0 := by
          ext u
          have hΦm : Φ (z0, u) ∉ Metric.ball (0 : EuclideanSpace ℂ (Fin (d + 1))) 1 := by
            intro hm
            exact hz0 ((hΦball (z0, u)).mp hm).1
          exact Set.indicator_of_notMem hΦm _
        rw [hzero]
        exact lintegral_zero
    rw [hl1]
    have hnt : Nontrivial (EuclideanSpace ℂ (Fin d)) := inferInstance
    have hfinrank : Module.finrank ℝ (EuclideanSpace ℂ (Fin d)) = 2 * d := by
      rw [(isoCn d).toLinearEquiv.finrank_eq, finrank_euclideanSpace, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_fin]
      ring
    have hl2 : (∫⁻ z0 in Metric.ball (0 : ℂ) 1,
          ENNReal.ofReal (‖1 - (r : ℂ) * z0‖ ^ (-(d + 2 : ℤ))) *
            (volume : Measure (EuclideanSpace ℂ (Fin d)))
              (Metric.ball 0 (Real.sqrt (1 - ‖z0‖ ^ 2)))) ≤
        (volume : Measure (EuclideanSpace ℂ (Fin d))) (Metric.ball 0 1) * ENNReal.ofReal (2 ^ d) *
          ∫⁻ z0 in Metric.ball (0 : ℂ) 1, ENNReal.ofReal (‖1 - (r : ℂ) * z0‖ ^ (-2 : ℤ)) := by
      rw [← lintegral_const_mul ((volume : Measure (EuclideanSpace ℂ (Fin d))) (Metric.ball 0 1) *
        ENNReal.ofReal (2 ^ d)) (by fun_prop : Measurable fun z0 : ℂ => ENNReal.ofReal (‖1 - (r : ℂ) * z0‖ ^ (-2 : ℤ)))]
      refine setLIntegral_mono' measurableSet_ball fun z0 hz0 => ?_
      rw [Metric.mem_ball, dist_zero_right] at hz0
      have hsq_nn : 0 ≤ 1 - ‖z0‖ ^ 2 := by nlinarith [norm_nonneg z0]
      rw [Measure.addHaar_ball volume 0 (Real.sqrt_nonneg _), hfinrank,
        show (Real.sqrt (1 - ‖z0‖ ^ 2)) ^ (2 * d) = (1 - ‖z0‖ ^ 2) ^ d by
          rw [pow_mul, Real.sq_sqrt hsq_nn]]
      have hnorm_pos : 0 < ‖1 - (r : ℂ) * z0‖ := by
        have htri := norm_sub_norm_le (1 : ℂ) ((r : ℂ) * z0)
        rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0] at htri
        nlinarith [norm_nonneg z0]
      have hbound_real : ‖1 - (r : ℂ) * z0‖ ^ (-(d + 2 : ℤ)) * (1 - ‖z0‖ ^ 2) ^ d ≤
          2 ^ d * ‖1 - (r : ℂ) * z0‖ ^ (-2 : ℤ) := by
        have h1z : 1 - ‖z0‖ ^ 2 ≤ 2 * ‖1 - (r : ℂ) * z0‖ := by
          have htri := norm_sub_norm_le (1 : ℂ) ((r : ℂ) * z0)
          rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0] at htri
          have : 1 - ‖z0‖ ≤ 1 - r * ‖z0‖ := by nlinarith [norm_nonneg z0]
          have : 1 - ‖z0‖ ^ 2 ≤ 2 * (1 - ‖z0‖) := by nlinarith [norm_nonneg z0]
          linarith
        have hpow_le : (1 - ‖z0‖ ^ 2) ^ d ≤ (2 * ‖1 - (r : ℂ) * z0‖) ^ d :=
          pow_le_pow_left₀ hsq_nn h1z d
        rw [mul_pow] at hpow_le
        calc ‖1 - (r : ℂ) * z0‖ ^ (-(d + 2 : ℤ)) * (1 - ‖z0‖ ^ 2) ^ d
            ≤ ‖1 - (r : ℂ) * z0‖ ^ (-(d + 2 : ℤ)) * (2 ^ d * ‖1 - (r : ℂ) * z0‖ ^ d) := by
              gcongr
          _ = 2 ^ d * (‖1 - (r : ℂ) * z0‖ ^ (-(d + 2 : ℤ)) * ‖1 - (r : ℂ) * z0‖ ^ (d : ℤ)) := by
              rw [zpow_natCast]; ring
          _ = 2 ^ d * ‖1 - (r : ℂ) * z0‖ ^ (-2 : ℤ) := by
              rw [← zpow_add₀ hnorm_pos.ne', show -(d + 2 : ℤ) + (d : ℤ) = -2 by ring]
      calc ENNReal.ofReal (‖1 - (r : ℂ) * z0‖ ^ (-(d + 2 : ℤ))) *
            (ENNReal.ofReal ((1 - ‖z0‖ ^ 2) ^ d) *
              (volume : Measure (EuclideanSpace ℂ (Fin d))) (Metric.ball 0 1))
          = (volume : Measure (EuclideanSpace ℂ (Fin d))) (Metric.ball 0 1) *
              ENNReal.ofReal (‖1 - (r : ℂ) * z0‖ ^ (-(d + 2 : ℤ)) * (1 - ‖z0‖ ^ 2) ^ d) := by
              rw [mul_comm (ENNReal.ofReal ((1 - ‖z0‖ ^ 2) ^ d)), ← mul_assoc,
                mul_comm (ENNReal.ofReal (‖1 - (r : ℂ) * z0‖ ^ (-(d + 2 : ℤ)))),
                mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        _ ≤ (volume : Measure (EuclideanSpace ℂ (Fin d))) (Metric.ball 0 1) *
              ENNReal.ofReal (2 ^ d * ‖1 - (r : ℂ) * z0‖ ^ (-2 : ℤ)) := by
              gcongr
        _ = (volume : Measure (EuclideanSpace ℂ (Fin d))) (Metric.ball 0 1) * ENNReal.ofReal (2 ^ d) *
              ENNReal.ofReal (‖1 - (r : ℂ) * z0‖ ^ (-2 : ℤ)) := by
              rw [ENNReal.ofReal_mul (by positivity), mul_assoc]
    calc (∫⁻ z0 in Metric.ball (0 : ℂ) 1,
          ENNReal.ofReal (‖1 - (r : ℂ) * z0‖ ^ (-(d + 2 : ℤ))) *
            (volume : Measure (EuclideanSpace ℂ (Fin d)))
              (Metric.ball 0 (Real.sqrt (1 - ‖z0‖ ^ 2))))
        ≤ (volume : Measure (EuclideanSpace ℂ (Fin d))) (Metric.ball 0 1) * ENNReal.ofReal (2 ^ d) *
            ∫⁻ z0 in Metric.ball (0 : ℂ) 1, ENNReal.ofReal (‖1 - (r : ℂ) * z0‖ ^ (-2 : ℤ)) := hl2
      _ ≤ (volume : Measure (EuclideanSpace ℂ (Fin d))) (Metric.ball 0 1) * ENNReal.ofReal (2 ^ d) *
            (ENNReal.ofReal Kdisk * ENNReal.ofReal ((1 - r) ^ (-1 / 2 : ℝ))) := by
            gcongr
            exact hdisk_le r hr0 hr1
      _ = C * ENNReal.ofReal ((1 - r) ^ (-1 / 2 : ℝ)) := by
            dsimp only [C]
            rw [ENNReal.ofReal_mul (by positivity)]
            ring

lemma bergmanKernel_l1 {n : ℕ} (hn : 0 < n) :
    Integrable (Function.uncurry (bergmanKernel n)) ((normVol n).prod (normVol n)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hprob := normVol_isProbabilityMeasure hn
  have hmeas : AEStronglyMeasurable (Function.uncurry (bergmanKernel (d + 1)))
      ((normVol (d + 1)).prod (normVol (d + 1))) := by
    refine Measurable.aestronglyMeasurable ?_
    unfold Function.uncurry bergmanKernel
    fun_prop
  refine ⟨hmeas, ?_⟩
  rw [HasFiniteIntegral]
  have heq_enorm : (fun p : EuclideanSpace ℂ (Fin (d + 1)) × EuclideanSpace ℂ (Fin (d + 1)) =>
      ‖Function.uncurry (bergmanKernel (d + 1)) p‖ₑ) =
      fun p => ENNReal.ofReal ‖bergmanKernel (d + 1) p.1 p.2‖ := by
    ext p
    rw [ofReal_norm]
    rfl
  rw [heq_enorm, lintegral_prod _ (Measurable.aemeasurable (by unfold bergmanKernel; fun_prop))]
  obtain ⟨C, hC_ne, hC_le⟩ := ball_slice_lintegral_le d
  obtain ⟨hpos, hlt⟩ := ball_measure_pos hn
  let V : ENNReal := (volume : Measure (EuclideanSpace ℂ (Fin (d + 1)))) (Metric.ball 0 1)
  let C' : ENNReal := max 1 (V⁻¹ * C)
  have hC'_ne : C' ≠ ⊤ := max_ne_top ENNReal.one_ne_top (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hpos.ne') hC_ne)
  have hinner_ae : ∀ᵐ w ∂(normVol (d + 1)),
      (∫⁻ ζ, ENNReal.ofReal ‖bergmanKernel (d + 1) w ζ‖ ∂(normVol (d + 1))) ≤
        C' * ENNReal.ofReal ((1 - ‖w‖) ^ (-1 / 2 : ℝ)) := by
    have hball_ae : ∀ᵐ w ∂(normVol (d + 1)), w ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin (d + 1))) 1 := by
      rw [ae_iff]
      unfold normVol ProbabilityTheory.cond
      rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply' measurableSet_ball]
      have hempty : {a : EuclideanSpace ℂ (Fin (d + 1)) | a ∉ Metric.ball 0 1} ∩ Metric.ball 0 1 = ∅ :=
        Set.compl_inter_self _
      rw [hempty, measure_empty, mul_zero]
    filter_upwards [hball_ae] with w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    by_cases hw0 : w = 0
    · subst hw0
      have h1 : ∀ ζ, ENNReal.ofReal ‖bergmanKernel (d + 1) 0 ζ‖ = 1 := fun ζ => by
        simp [bergmanKernel]
      simp_rw [h1, lintegral_const, measure_univ, mul_one]
      calc (1 : ENNReal) ≤ C' := le_max_left _ _
        _ = C' * ENNReal.ofReal ((1 - ‖(0 : EuclideanSpace ℂ (Fin (d + 1)))‖) ^ (-1 / 2 : ℝ)) := by
            simp
    · let r := ‖w‖
      have hr0 : 0 ≤ r := norm_nonneg w
      have hr_pos : 0 < r := norm_pos_iff.mpr hw0
      let v : EuclideanSpace ℂ (Fin (d + 1)) := r⁻¹ • w
      have hv : ‖v‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr0)]
        dsimp only [r]
        exact inv_mul_cancel₀ hr_pos.ne'
      obtain ⟨U, hU⟩ := exists_unitary_single hn v hv
      let UR : EuclideanSpace ℂ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin (d + 1)) :=
        { toLinearEquiv := U.toLinearEquiv.restrictScalars ℝ
          norm_map' := U.norm_map }
      have hmp := linearIsometryEquiv_measurePreserving_normVol UR
      have heq_int : (∫⁻ ζ, ENNReal.ofReal ‖bergmanKernel (d + 1) w ζ‖ ∂(normVol (d + 1))) =
          ∫⁻ ζ, ENNReal.ofReal ‖(1 - (r : ℂ) * ζ ⟨0, Nat.succ_pos d⟩) ^ (-(d + 2 : ℤ))‖ ∂(normVol (d + 1)) := by
        rw [← hmp.lintegral_comp_emb UR.toHomeomorph.measurableEmbedding]
        refine lintegral_congr fun ζ => ?_
        have hinn : inner ℂ (UR ζ) w = star ((r : ℂ) * ζ ⟨0, Nat.succ_pos d⟩) := by
          have hw_eq : w = U ((r : ℂ) • EuclideanSpace.single ⟨0, hn⟩ (1 : ℂ)) := by
            rw [map_smul, hU]
            simp [v, r, smul_smul, mul_inv_cancel₀ hr_pos.ne']
          have h1 : inner ℂ w (U ζ) = (r : ℂ) * ζ ⟨0, Nat.succ_pos d⟩ := by
            rw [hw_eq, U.inner_map_map, inner_smul_left]
            simp [EuclideanSpace.inner_single_left]
          change inner ℂ (U ζ) w = star ((r : ℂ) * ζ ⟨0, Nat.succ_pos d⟩)
          rw [← inner_conj_symm, h1]
          rfl
        unfold bergmanKernel
        rw [hinn, show (1 - star ((r : ℂ) * ζ ⟨0, Nat.succ_pos d⟩)) =
          star (1 - (r : ℂ) * ζ ⟨0, Nat.succ_pos d⟩) by simp,
          norm_zpow, norm_star, ← norm_zpow,
          show -(↑(d + 1) + 1 : ℤ) = -(d + 2 : ℤ) by push_cast; ring]
      rw [heq_int]
      have hnv : (∫⁻ ζ, ENNReal.ofReal ‖(1 - (r : ℂ) * ζ ⟨0, Nat.succ_pos d⟩) ^ (-(d + 2 : ℤ))‖
            ∂(normVol (d + 1))) =
          V⁻¹ * ∫⁻ ζ in Metric.ball (0 : EuclideanSpace ℂ (Fin (d + 1))) 1,
            ENNReal.ofReal ‖(1 - (r : ℂ) * ζ ⟨0, Nat.succ_pos d⟩) ^ (-(d + 2 : ℤ))‖ := by
        unfold normVol ProbabilityTheory.cond
        rw [lintegral_smul_measure]
        rfl
      rw [hnv]
      calc V⁻¹ * ∫⁻ ζ in Metric.ball (0 : EuclideanSpace ℂ (Fin (d + 1))) 1,
            ENNReal.ofReal ‖(1 - (r : ℂ) * ζ ⟨0, Nat.succ_pos d⟩) ^ (-(d + 2 : ℤ))‖
          ≤ V⁻¹ * (C * ENNReal.ofReal ((1 - r) ^ (-1 / 2 : ℝ))) := by
            gcongr
            exact hC_le r hr0 hw
        _ = (V⁻¹ * C) * ENNReal.ofReal ((1 - r) ^ (-1 / 2 : ℝ)) := by ring
        _ ≤ C' * ENNReal.ofReal ((1 - ‖w‖) ^ (-1 / 2 : ℝ)) := by
            gcongr
            exact le_max_right _ _
  have houter_fin : ∫⁻ w, C' * ENNReal.ofReal ((1 - ‖w‖) ^ (-1 / 2 : ℝ)) ∂(normVol (d + 1)) < ⊤ := by
    rw [lintegral_const_mul C' (by fun_prop : Measurable fun w : EuclideanSpace ℂ (Fin (d + 1)) =>
      ENNReal.ofReal ((1 - ‖w‖) ^ (-1 / 2 : ℝ)))]
    refine ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hC'_ne) ?_
    have hnt : Nontrivial (EuclideanSpace ℂ (Fin (d + 1))) := inferInstance
    have h1d : IntegrableOn (fun y : ℝ => y ^ (Module.finrank ℝ (EuclideanSpace ℂ (Fin (d + 1))) - 1) •
        (1 - y) ^ (-1 / 2 : ℝ)) (Set.Ioo 0 1) volume := by
      have hi : IntervalIntegrable (fun y : ℝ => (1 - y) ^ (-1 / 2 : ℝ)) volume 0 1 := by
        have h0 := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
          (r := -1 / 2) (by norm_num)).comp_sub_left 1
        rw [show (1 : ℝ) - 1 = 0 by norm_num, show (1 : ℝ) - 0 = 1 by norm_num] at h0
        exact h0.symm
      have hIoo : IntegrableOn (fun y : ℝ => (1 - y) ^ (-1 / 2 : ℝ)) (Set.Ioo 0 1) volume :=
        hi.1.mono_set Set.Ioo_subset_Ioc_self
      refine Integrable.bdd_mul (c := 1) hIoo (Measurable.aestronglyMeasurable (by fun_prop)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      rw [Real.norm_of_nonneg (pow_nonneg hy.1.le _)]
      exact pow_le_one₀ hy.1.le hy.2.le
    have hball_int : IntegrableOn (fun w : EuclideanSpace ℂ (Fin (d + 1)) =>
        (1 - ‖w‖) ^ (-1 / 2 : ℝ)) (Metric.ball 0 1) volume :=
      (integrableOn_fun_norm_addHaar volume).mpr h1d
    have hfin := hball_int.hasFiniteIntegral
    unfold normVol ProbabilityTheory.cond
    rw [lintegral_smul_measure]
    refine ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr (ENNReal.inv_ne_top.mpr hpos.ne')) ?_
    have hfin' : ∫⁻ w in Metric.ball (0 : EuclideanSpace ℂ (Fin (d + 1))) 1,
        ENNReal.ofReal ((1 - ‖w‖) ^ (-1 / 2 : ℝ)) ∂volume < ⊤ := by
      refine (lintegral_mono_ae ?_).trans_lt hfin
      filter_upwards [ae_restrict_mem measurableSet_ball] with w hw
      rw [Metric.mem_ball, dist_zero_right] at hw
      rw [← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)]
    exact hfin'
  exact (lintegral_mono_ae hinner_ae).trans_lt houter_fin
def mobius1 (r : ℝ) (z : ℂ) : ℂ := ((r : ℂ) - z) / (1 - (r : ℂ) * z)

lemma mobius1_norm_sq {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {z : ℂ} (hz : ‖z‖ < 1) :
    1 - (r : ℂ) * z ≠ 0 ∧
    1 - ‖mobius1 r z‖ ^ 2 = (1 - r ^ 2) * (1 - ‖z‖ ^ 2) / ‖1 - (r : ℂ) * z‖ ^ 2 := by
  have hne : 1 - (r : ℂ) * z ≠ 0 := by
    intro h0
    have h1 : (1 : ℝ) ≤ ‖(r : ℂ) * z‖ := by
      have := congrArg norm (sub_eq_zero.mp h0)
      exact le_of_eq (by simpa using this)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0] at h1
    nlinarith [norm_nonneg z]
  refine ⟨hne, ?_⟩
  have hpos : ‖1 - (r : ℂ) * z‖ ≠ 0 := norm_ne_zero_iff.mpr hne
  rw [mobius1, norm_div, div_pow, one_sub_div (pow_ne_zero 2 hpos)]
  congr 1
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_one,
    Complex.normSq_mul, Complex.normSq_ofReal]
  simp only [one_mul, map_mul, Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.conj_re, Complex.conj_im, zero_mul, mul_neg, sub_neg_eq_add]
  ring

lemma mobius1_mem_ball {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {z : ℂ} (hz : z ∈ Metric.ball 0 1) :
    mobius1 r z ∈ Metric.ball 0 1 := by
  rw [Metric.mem_ball, dist_zero_right] at hz ⊢
  obtain ⟨hne, hsq⟩ := mobius1_norm_sq hr0 hr1 hz
  have hpos1 : 0 < 1 - r ^ 2 := by nlinarith
  have hpos2 : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hpos3 : 0 < ‖1 - (r : ℂ) * z‖ ^ 2 := pow_pos (norm_pos_iff.mpr hne) 2
  have hlt : 0 < 1 - ‖mobius1 r z‖ ^ 2 := by rw [hsq]; positivity
  nlinarith [norm_nonneg (mobius1 r z)]

lemma mobius1_invol {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {z : ℂ} (hz : z ∈ Metric.ball 0 1) :
    mobius1 r (mobius1 r z) = z := by
  rw [Metric.mem_ball, dist_zero_right] at hz
  obtain ⟨hne, _⟩ := mobius1_norm_sq hr0 hr1 hz
  have hden : 1 - (r : ℂ) * mobius1 r z = ((1 - r ^ 2 : ℝ) : ℂ) / (1 - (r : ℂ) * z) := by
    rw [mobius1]
    field_simp
    push_cast
    ring
  have h1r : ((1 - r ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by nlinarith)
  rw [mobius1, hden, mobius1]
  field_simp
  push_cast
  ring

lemma mobius1_image_ball {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    mobius1 r '' Metric.ball 0 1 = Metric.ball 0 1 := by
  ext w
  refine ⟨?_, fun hw => ⟨mobius1 r w, mobius1_mem_ball hr0 hr1 hw, mobius1_invol hr0 hr1 hw⟩⟩
  rintro ⟨z, hz, rfl⟩
  exact mobius1_mem_ball hr0 hr1 hz

lemma mobius1_injOn {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Set.InjOn (mobius1 r) (Metric.ball 0 1) := by
  intro x hx y hy hxy
  have := congrArg (mobius1 r) hxy
  rwa [mobius1_invol hr0 hr1 hx, mobius1_invol hr0 hr1 hy] at this

def mulRealCLM (a : ℂ) : ℂ →L[ℝ] ℂ where
  toFun z := a * z
  map_add' _ _ := mul_add _ _ _
  map_smul' r z := by simp [Complex.real_smul]; ring
  cont := continuous_const.mul continuous_id

lemma mulRealCLM_det (a : ℂ) : (mulRealCLM a).det = ‖a‖ ^ 2 := by
  change LinearMap.det (mulRealCLM a : ℂ →ₗ[ℝ] ℂ) = ‖a‖ ^ 2
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  have h00 : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI (mulRealCLM a : ℂ →ₗ[ℝ] ℂ) 0 0 = a.re := by
    rw [LinearMap.toMatrix_apply]
    change (Complex.basisOneI.equivFun (a * Complex.basisOneI 0)) 0 = a.re
    simp [Complex.basisOneI]
  have h01 : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI (mulRealCLM a : ℂ →ₗ[ℝ] ℂ) 0 1 = -a.im := by
    rw [LinearMap.toMatrix_apply]
    change (Complex.basisOneI.equivFun (a * Complex.basisOneI 1)) 0 = -a.im
    simp [Complex.basisOneI]
  have h10 : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI (mulRealCLM a : ℂ →ₗ[ℝ] ℂ) 1 0 = a.im := by
    rw [LinearMap.toMatrix_apply]
    change (Complex.basisOneI.equivFun (a * Complex.basisOneI 0)) 1 = a.im
    simp [Complex.basisOneI]
  have h11 : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI (mulRealCLM a : ℂ →ₗ[ℝ] ℂ) 1 1 = a.re := by
    rw [LinearMap.toMatrix_apply]
    change (Complex.basisOneI.equivFun (a * Complex.basisOneI 1)) 1 = a.re
    simp [Complex.basisOneI]
  rw [h00, h01, h10, h11, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

lemma mobius1_hasFDerivWithinAt {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {z : ℂ} (hz : z ∈ Metric.ball 0 1) :
    HasFDerivWithinAt (mobius1 r)
      (mulRealCLM (-((1 - (r : ℂ) ^ 2) / (1 - (r : ℂ) * z) ^ 2))) (Metric.ball 0 1) z := by
  rw [Metric.mem_ball, dist_zero_right] at hz
  obtain ⟨hne, _⟩ := mobius1_norm_sq hr0 hr1 hz
  have hnum : HasDerivAt (fun w : ℂ => (r : ℂ) - w) (-1) z := (hasDerivAt_id z).const_sub (r : ℂ)
  have hden : HasDerivAt (fun w : ℂ => 1 - (r : ℂ) * w) (-(r : ℂ)) z := by
    simpa using ((hasDerivAt_id z).const_mul (r : ℂ)).const_sub (1 : ℂ)
  have hdiv0 : HasDerivAt (fun w : ℂ => ((r : ℂ) - w) / (1 - (r : ℂ) * w))
      ((-1 * (1 - (r : ℂ) * z) - ((r : ℂ) - z) * (-(r : ℂ))) / (1 - (r : ℂ) * z) ^ 2) z :=
    hnum.div hden hne
  have hderiv : (-1 * (1 - (r : ℂ) * z) - ((r : ℂ) - z) * (-(r : ℂ))) / (1 - (r : ℂ) * z) ^ 2 =
      -((1 - (r : ℂ) ^ 2) / (1 - (r : ℂ) * z) ^ 2) := by ring
  have hdiv : HasDerivAt (mobius1 r) (-((1 - (r : ℂ) ^ 2) / (1 - (r : ℂ) * z) ^ 2)) z := by
    rw [hderiv] at hdiv0
    exact hdiv0
  have hf := hdiv.hasFDerivAt.restrictScalars ℝ
  have heq : (ContinuousLinearMap.toSpanSingleton ℂ (-((1 - (r : ℂ) ^ 2) / (1 - (r : ℂ) * z) ^ 2))).restrictScalars ℝ =
      mulRealCLM (-((1 - (r : ℂ) ^ 2) / (1 - (r : ℂ) * z) ^ 2)) := by
    ext1 w
    simp [mulRealCLM, mul_comm]
  rw [heq] at hf
  exact hf.hasFDerivWithinAt

def mobiusRad (d : ℕ) (r : ℝ) (w : EuclideanSpace ℂ (Fin (d + 1))) : EuclideanSpace ℂ (Fin (d + 1)) :=
  WithLp.toLp 2 (Fin.cases (mobius1 r (w 0))
    (fun j => (-((Real.sqrt (1 - r ^ 2) : ℂ) / (1 - (r : ℂ) * w 0))) * w j.succ))

lemma lintegral_ball_smul_complex {d : ℕ} {c : ℂ} (hc : c ≠ 0) (s : ℝ)
    (g : EuclideanSpace ℂ (Fin d) → ENNReal) :
    ∫⁻ u' in Metric.ball (0 : EuclideanSpace ℂ (Fin d)) (‖c‖ * s), g u' =
      ENNReal.ofReal (‖c‖ ^ (2 * d)) *
        ∫⁻ u in Metric.ball (0 : EuclideanSpace ℂ (Fin d)) s, g (c • u) := by
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  let U := smulIsometry (n := d) (c / (‖c‖ : ℂ)) (by simp [hc_pos.ne'])
  let a : ℝ := ‖c‖
  let T : EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d) := a • ContinuousLinearMap.id ℝ _
  have hT_img : T '' Metric.ball (0 : EuclideanSpace ℂ (Fin d)) s =
      Metric.ball (0 : EuclideanSpace ℂ (Fin d)) (‖c‖ * s) := by
    ext y
    simp only [Set.mem_image, Metric.mem_ball, dist_zero_right, FunLike.coe_smul,
      Pi.smul_apply, ContinuousLinearMap.coe_id', id_eq, T]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [norm_smul, Real.norm_of_nonneg hc_pos.le]
      exact mul_lt_mul_of_pos_left hx hc_pos
    · intro hy
      refine ⟨a⁻¹ • y, ?_, by simp [a, smul_smul, mul_inv_cancel₀ hc_pos.ne']⟩
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc_pos.le)]
      calc a⁻¹ * ‖y‖ < a⁻¹ * (a * s) := mul_lt_mul_of_pos_left hy (inv_pos.mpr hc_pos)
        _ = s := inv_mul_cancel_left₀ hc_pos.ne' s
  have hT_inj : Set.InjOn T (Metric.ball 0 s) := fun x₁ _ x₂ _ h => by
    have : a⁻¹ • (a • x₁) = a⁻¹ • (a • x₂) := congrArg (a⁻¹ • ·) h
    simpa [a, smul_smul, inv_mul_cancel₀ hc_pos.ne'] using this
  have hT_det : |T.det| = ‖c‖ ^ (2 * d) := by
    change |LinearMap.det (a • (LinearMap.id : EuclideanSpace ℂ (Fin d) →ₗ[ℝ] _))| = _
    rw [LinearMap.det_smul, LinearMap.det_id, mul_one]
    have hfin : Module.finrank ℝ (EuclideanSpace ℂ (Fin d)) = 2 * d := by
      rw [(isoCn d).toLinearEquiv.finrank_eq, finrank_euclideanSpace, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_fin]
      ring
    rw [hfin, abs_of_nonneg (pow_nonneg hc_pos.le _)]
  rw [← hT_img, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume measurableSet_ball
    (fun x _ => T.hasFDerivWithinAt) hT_inj g]
  simp_rw [hT_det]
  change ∫⁻ x in Metric.ball (0 : EuclideanSpace ℂ (Fin d)) s,
      ENNReal.ofReal (‖c‖ ^ (2 * d)) * g (a • x) = _
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  have hU_ball : ∀ u : EuclideanSpace ℂ (Fin d), U u ∈ Metric.ball 0 s ↔ u ∈ Metric.ball 0 s :=
    fun u => by
      rw [Metric.mem_ball, Metric.mem_ball, dist_zero_right, dist_zero_right, U.norm_map]
  rw [← lintegral_indicator measurableSet_ball, ← lintegral_indicator measurableSet_ball,
    ← U.measurePreserving.lintegral_comp_emb U.toHomeomorph.measurableEmbedding]
  refine lintegral_congr fun u => ?_
  by_cases hu : u ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin d)) s
  · rw [Set.indicator_of_mem ((hU_ball u).mpr hu), Set.indicator_of_mem hu]
    congr 1
    change a • ((c / (‖c‖ : ℂ)) • u) = c • u
    rw [← Complex.coe_smul, smul_smul]
    congr 1
    field_simp [Complex.ofReal_ne_zero.mpr hc_pos.ne']
    rfl
  · rw [Set.indicator_of_notMem (fun h => hu ((hU_ball u).mp h)), Set.indicator_of_notMem hu]

lemma integral_ball_smul_complex {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {c : ℂ} (hc : c ≠ 0) (s : ℝ) (g : EuclideanSpace ℂ (Fin d) → F) :
    ∫ u' in Metric.ball (0 : EuclideanSpace ℂ (Fin d)) (‖c‖ * s), g u' =
      (‖c‖ ^ (2 * d)) • ∫ u in Metric.ball (0 : EuclideanSpace ℂ (Fin d)) s, g (c • u) := by
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  let U := smulIsometry (n := d) (c / (‖c‖ : ℂ)) (by simp [hc_pos.ne'])
  let a : ℝ := ‖c‖
  let T : EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d) := a • ContinuousLinearMap.id ℝ _
  have hT_img : T '' Metric.ball (0 : EuclideanSpace ℂ (Fin d)) s =
      Metric.ball (0 : EuclideanSpace ℂ (Fin d)) (‖c‖ * s) := by
    ext y
    simp only [Set.mem_image, Metric.mem_ball, dist_zero_right, FunLike.coe_smul,
      Pi.smul_apply, ContinuousLinearMap.coe_id', id_eq, T]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [norm_smul, Real.norm_of_nonneg hc_pos.le]
      exact mul_lt_mul_of_pos_left hx hc_pos
    · intro hy
      refine ⟨a⁻¹ • y, ?_, by simp [a, smul_smul, mul_inv_cancel₀ hc_pos.ne']⟩
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc_pos.le)]
      calc a⁻¹ * ‖y‖ < a⁻¹ * (a * s) := mul_lt_mul_of_pos_left hy (inv_pos.mpr hc_pos)
        _ = s := inv_mul_cancel_left₀ hc_pos.ne' s
  have hT_inj : Set.InjOn T (Metric.ball 0 s) := fun x₁ _ x₂ _ h => by
    have : a⁻¹ • (a • x₁) = a⁻¹ • (a • x₂) := congrArg (a⁻¹ • ·) h
    simpa [a, smul_smul, inv_mul_cancel₀ hc_pos.ne'] using this
  have hT_det : |T.det| = ‖c‖ ^ (2 * d) := by
    change |LinearMap.det (a • (LinearMap.id : EuclideanSpace ℂ (Fin d) →ₗ[ℝ] _))| = _
    rw [LinearMap.det_smul, LinearMap.det_id, mul_one]
    have hfin : Module.finrank ℝ (EuclideanSpace ℂ (Fin d)) = 2 * d := by
      rw [(isoCn d).toLinearEquiv.finrank_eq, finrank_euclideanSpace, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_fin]
      ring
    rw [hfin, abs_of_nonneg (pow_nonneg hc_pos.le _)]
  rw [← hT_img, integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_ball
    (fun x _ => T.hasFDerivWithinAt) hT_inj g]
  simp_rw [hT_det]
  change ∫ x in Metric.ball (0 : EuclideanSpace ℂ (Fin d)) s,
      (‖c‖ ^ (2 * d)) • g (a • x) = _
  rw [integral_smul]
  congr 1
  have hU_ball : ∀ u : EuclideanSpace ℂ (Fin d), U u ∈ Metric.ball 0 s ↔ u ∈ Metric.ball 0 s :=
    fun u => by
      rw [Metric.mem_ball, Metric.mem_ball, dist_zero_right, dist_zero_right, U.norm_map]
  rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball,
    ← U.measurePreserving.integral_comp U.toHomeomorph.measurableEmbedding]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  dsimp only
  by_cases hu : u ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin d)) s
  · rw [Set.indicator_of_mem ((hU_ball u).mpr hu), Set.indicator_of_mem hu]
    congr 1
    change a • ((c / (‖c‖ : ℂ)) • u) = c • u
    rw [← Complex.coe_smul, smul_smul]
    congr 1
    field_simp [Complex.ofReal_ne_zero.mpr hc_pos.ne']
    rfl
  · rw [Set.indicator_of_notMem (fun h => hu ((hU_ball u).mp h)), Set.indicator_of_notMem hu]

lemma mobiusRad_measurable (d : ℕ) (r : ℝ) : Measurable (mobiusRad d r) := by
  unfold mobiusRad
  refine (MeasurableEquiv.toLp 2 (Fin (d + 1) → ℂ)).measurable.comp (measurable_pi_lambda _ fun i => ?_)
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
  · simp only [Fin.cases_zero]; unfold mobius1; fun_prop
  · simp only [Fin.cases_succ]; fun_prop

lemma mobiusRad_lintegral (d : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (g : EuclideanSpace ℂ (Fin (d + 1)) → ENNReal) (hg : Measurable g) :
    ∫⁻ ζ in Metric.ball 0 1,
        ENNReal.ofReal ((1 - r ^ 2) ^ (d + 2) / ‖1 - (r : ℂ) * ζ 0‖ ^ (2 * (d + 2))) * g ζ =
      ∫⁻ w in Metric.ball 0 1, g (mobiusRad d r w) := by
  obtain ⟨Φ, hmp, hΦ0, hΦs, hΦnorm⟩ := split_measurePreserving d
  have hΦball : ∀ (p : ℂ × EuclideanSpace ℂ (Fin d)),
      Φ p ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin (d + 1))) 1 ↔
        p.1 ∈ Metric.ball (0 : ℂ) 1 ∧
          p.2 ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin d)) (Real.sqrt (1 - ‖p.1‖ ^ 2)) := by
    intro ⟨z0, u⟩
    simp only [Metric.mem_ball, dist_zero_right]
    constructor
    · intro hlt
      have hsq : ‖z0‖ ^ 2 + ‖u‖ ^ 2 < 1 := by
        rw [← hΦnorm z0 u]
        exact pow_lt_one₀ (norm_nonneg _) hlt (by norm_num)
      have hz0_sq : ‖z0‖ ^ 2 < 1 := by nlinarith [sq_nonneg ‖u‖]
      have hz0 : ‖z0‖ < 1 := by nlinarith [norm_nonneg z0]
      refine ⟨hz0, ?_⟩
      rw [Real.lt_sqrt (norm_nonneg u)]
      linarith
    · rintro ⟨hz0, hu⟩
      have hu_sq : ‖u‖ ^ 2 < 1 - ‖z0‖ ^ 2 := (Real.lt_sqrt (norm_nonneg u)).mp hu
      have hsq : ‖Φ (z0, u)‖ ^ 2 < 1 := by
        rw [hΦnorm z0 u]
        linarith
      nlinarith [norm_nonneg (Φ (z0, u))]
  let J0 : ℂ → ℝ := fun z0 => (1 - r ^ 2) ^ (d + 2) / ‖1 - (r : ℂ) * z0‖ ^ (2 * (d + 2))
  have hL : (∫⁻ ζ in Metric.ball 0 1, ENNReal.ofReal (J0 (ζ 0)) * g ζ) =
      ∫⁻ z0 in Metric.ball (0 : ℂ) 1,
        ENNReal.ofReal (J0 z0) *
          ∫⁻ u in Metric.ball (0 : EuclideanSpace ℂ (Fin d)) (Real.sqrt (1 - ‖z0‖ ^ 2)),
            g (Φ (z0, u)) := by
    rw [← lintegral_indicator measurableSet_ball, ← hmp.lintegral_comp_emb Φ.measurableEmbedding]
    have hprod := lintegral_prod (μ := (volume : Measure ℂ))
      (ν := (volume : Measure (EuclideanSpace ℂ (Fin d))))
      (fun p : ℂ × EuclideanSpace ℂ (Fin d) =>
        Set.indicator (Metric.ball 0 1) (fun ζ => ENNReal.ofReal (J0 (ζ 0)) * g ζ) (Φ p))
      (Measurable.aemeasurable (by
        refine Measurable.comp (Measurable.indicator ?_ measurableSet_ball) Φ.measurable
        exact (Measurable.comp ENNReal.measurable_ofReal (by fun_prop)).mul hg))
    rw [hprod, ← lintegral_indicator measurableSet_ball]
    refine lintegral_congr fun z0 => ?_
    by_cases hz0 : z0 ∈ Metric.ball (0 : ℂ) 1
    · rw [Set.indicator_of_mem hz0]
      have hsub : (fun u : EuclideanSpace ℂ (Fin d) =>
          Set.indicator (Metric.ball 0 1) (fun ζ => ENNReal.ofReal (J0 (ζ 0)) * g ζ) (Φ (z0, u))) =
          fun u => Set.indicator (Metric.ball (0 : EuclideanSpace ℂ (Fin d)) (Real.sqrt (1 - ‖z0‖ ^ 2)))
            (fun u => ENNReal.ofReal (J0 z0) * g (Φ (z0, u))) u := by
        ext u
        by_cases hu : u ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin d)) (Real.sqrt (1 - ‖z0‖ ^ 2))
        · rw [Set.indicator_of_mem ((hΦball (z0, u)).mpr ⟨hz0, hu⟩), Set.indicator_of_mem hu, hΦ0]
        · rw [Set.indicator_of_notMem (fun hm => hu ((hΦball (z0, u)).mp hm).2),
            Set.indicator_of_notMem hu]
      rw [hsub, lintegral_indicator measurableSet_ball,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    · rw [Set.indicator_of_notMem hz0]
      have hzero : (fun u : EuclideanSpace ℂ (Fin d) =>
          Set.indicator (Metric.ball 0 1) (fun ζ => ENNReal.ofReal (J0 (ζ 0)) * g ζ) (Φ (z0, u))) = 0 := by
        ext u
        exact Set.indicator_of_notMem (fun hm => hz0 ((hΦball (z0, u)).mp hm).1) _
      rw [hzero]
      exact lintegral_zero
  have hR : (∫⁻ w in Metric.ball 0 1, g (mobiusRad d r w)) =
      ∫⁻ w0 in Metric.ball (0 : ℂ) 1,
        ∫⁻ u in Metric.ball (0 : EuclideanSpace ℂ (Fin d)) (Real.sqrt (1 - ‖w0‖ ^ 2)),
          g (mobiusRad d r (Φ (w0, u))) := by
    rw [← lintegral_indicator measurableSet_ball, ← hmp.lintegral_comp_emb Φ.measurableEmbedding]
    have hprod := lintegral_prod (μ := (volume : Measure ℂ))
      (ν := (volume : Measure (EuclideanSpace ℂ (Fin d))))
      (fun p : ℂ × EuclideanSpace ℂ (Fin d) =>
        Set.indicator (Metric.ball 0 1) (fun w => g (mobiusRad d r w)) (Φ p))
      (Measurable.aemeasurable (by
        refine Measurable.comp (Measurable.indicator (hg.comp (mobiusRad_measurable d r))
          measurableSet_ball) Φ.measurable))
    rw [hprod, ← lintegral_indicator measurableSet_ball]
    refine lintegral_congr fun w0 => ?_
    by_cases hw0 : w0 ∈ Metric.ball (0 : ℂ) 1
    · rw [Set.indicator_of_mem hw0]
      have hsub : (fun u : EuclideanSpace ℂ (Fin d) =>
          Set.indicator (Metric.ball 0 1) (fun w => g (mobiusRad d r w)) (Φ (w0, u))) =
          fun u => Set.indicator (Metric.ball (0 : EuclideanSpace ℂ (Fin d)) (Real.sqrt (1 - ‖w0‖ ^ 2)))
            (fun u => g (mobiusRad d r (Φ (w0, u)))) u := by
        ext u
        by_cases hu : u ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin d)) (Real.sqrt (1 - ‖w0‖ ^ 2))
        · rw [Set.indicator_of_mem ((hΦball (w0, u)).mpr ⟨hw0, hu⟩), Set.indicator_of_mem hu]
        · rw [Set.indicator_of_notMem (fun hm => hu ((hΦball (w0, u)).mp hm).2),
            Set.indicator_of_notMem hu]
      rw [hsub, lintegral_indicator measurableSet_ball]
    · rw [Set.indicator_of_notMem hw0]
      have hzero : (fun u : EuclideanSpace ℂ (Fin d) =>
          Set.indicator (Metric.ball 0 1) (fun w => g (mobiusRad d r w)) (Φ (w0, u))) = 0 := by
        ext u
        exact Set.indicator_of_notMem (fun hm => hw0 ((hΦball (w0, u)).mp hm).1) _
      rw [hzero]
      exact lintegral_zero
  rw [hL, hR]
  have hcov := lintegral_image_eq_lintegral_abs_det_fderiv_mul (volume : Measure ℂ) measurableSet_ball
    (fun w0 hw0 => mobius1_hasFDerivWithinAt hr0 hr1 hw0) (mobius1_injOn hr0 hr1)
    (fun z0 => ENNReal.ofReal (J0 z0) *
      ∫⁻ u' in Metric.ball (0 : EuclideanSpace ℂ (Fin d)) (Real.sqrt (1 - ‖z0‖ ^ 2)),
        g (Φ (z0, u')))
  rw [mobius1_image_ball hr0 hr1] at hcov
  rw [hcov, ← lintegral_indicator measurableSet_ball, ← lintegral_indicator measurableSet_ball]
  refine lintegral_congr fun w0 => ?_
  by_cases hw0 : w0 ∈ Metric.ball (0 : ℂ) 1
  · rw [Set.indicator_of_mem hw0, Set.indicator_of_mem hw0]
    have hw0_n : ‖w0‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw0
    obtain ⟨hne, hsq⟩ := mobius1_norm_sq hr0 hr1 hw0_n
    let c : ℂ := -((Real.sqrt (1 - r ^ 2) : ℂ) / (1 - (r : ℂ) * w0))
    have h1r_pos : 0 < 1 - r ^ 2 := by nlinarith
    have hc_ne : c ≠ 0 := by
      dsimp only [c]
      refine neg_ne_zero.mpr (div_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr h1r_pos).ne') hne)
    have hcnorm : ‖c‖ = Real.sqrt (1 - r ^ 2) / ‖1 - (r : ℂ) * w0‖ := by
      dsimp only [c]
      rw [norm_neg, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hsqrt_eq : Real.sqrt (1 - ‖mobius1 r w0‖ ^ 2) = ‖c‖ * Real.sqrt (1 - ‖w0‖ ^ 2) := by
      rw [hsq, hcnorm, Real.sqrt_div (mul_nonneg h1r_pos.le (by nlinarith [norm_nonneg w0])),
        Real.sqrt_mul h1r_pos.le, Real.sqrt_sq (norm_nonneg _)]
      ring
    rw [hsqrt_eq, lintegral_ball_smul_complex hc_ne (Real.sqrt (1 - ‖w0‖ ^ 2))
      (fun u' => g (Φ (mobius1 r w0, u')))]
    have hΦ_mob : ∀ u : EuclideanSpace ℂ (Fin d),
        Φ (mobius1 r w0, c • u) = mobiusRad d r (Φ (w0, u)) := fun u => by
      ext i
      unfold mobiusRad
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · simp only [Fin.cases_zero, hΦ0]
      · simp only [Fin.cases_succ, hΦs, hΦ0]; rfl
    simp_rw [hΦ_mob]
    have hdet1 : |(mulRealCLM (-((1 - (r : ℂ) ^ 2) / (1 - (r : ℂ) * w0) ^ 2))).det| =
        (1 - r ^ 2) ^ 2 / ‖1 - (r : ℂ) * w0‖ ^ 4 := by
      rw [mulRealCLM_det, norm_neg, norm_div,
        show (1 - (r : ℂ) ^ 2) = ((1 - r ^ 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg h1r_pos.le, norm_pow, div_pow, ← pow_mul,
        abs_of_nonneg (by positivity)]
    have h1r_mob : ‖1 - (r : ℂ) * mobius1 r w0‖ = (1 - r ^ 2) / ‖1 - (r : ℂ) * w0‖ := by
      have heq : 1 - (r : ℂ) * mobius1 r w0 = ((1 - r ^ 2 : ℝ) : ℂ) / (1 - (r : ℂ) * w0) := by
        rw [mobius1]
        field_simp
        push_cast
        ring
      rw [heq, norm_div, Complex.norm_real, Real.norm_of_nonneg h1r_pos.le]
    have hJ_eq : J0 (mobius1 r w0) = ‖1 - (r : ℂ) * w0‖ ^ (2 * (d + 2)) / (1 - r ^ 2) ^ (d + 2) := by
      dsimp only [J0]
      rw [h1r_mob, div_pow, div_div_eq_mul_div,
        show (1 - r ^ 2) ^ (d + 2) * ‖1 - (r : ℂ) * w0‖ ^ (2 * (d + 2)) / (1 - r ^ 2) ^ (2 * (d + 2)) =
          ‖1 - (r : ℂ) * w0‖ ^ (2 * (d + 2)) / (1 - r ^ 2) ^ (d + 2) by
        rw [show 2 * (d + 2) = (d + 2) + (d + 2) by ring, pow_add]
        field_simp
        rw [← pow_mul, ← pow_add]
        congr 1
        ring]
    have hcnorm_pow : ‖c‖ ^ (2 * d) = (1 - r ^ 2) ^ d / ‖1 - (r : ℂ) * w0‖ ^ (2 * d) := by
      rw [hcnorm, div_pow, pow_mul, Real.sq_sqrt h1r_pos.le]
    have hfac1 : ((1 - r ^ 2) ^ 2 / ‖1 - (r : ℂ) * w0‖ ^ 4) *
        J0 (mobius1 r w0) * ‖c‖ ^ (2 * d) = 1 := by
      rw [hJ_eq, hcnorm_pow]
      have hn0 : ‖1 - (r : ℂ) * w0‖ ≠ 0 := norm_ne_zero_iff.mpr hne
      have hrn0 : 1 - r ^ 2 ≠ 0 := h1r_pos.ne'
      field_simp
      calc (1 - r ^ 2) ^ 2 * ‖1 - (r : ℂ) * w0‖ ^ (2 * (d + 2)) * (1 - r ^ 2) ^ d
          = (1 - r ^ 2) ^ (2 + d) * ‖1 - (r : ℂ) * w0‖ ^ (2 * (d + 2)) := by
              rw [mul_assoc _ (‖1 - (r : ℂ) * w0‖ ^ (2 * (d + 2))),
                mul_comm (‖1 - (r : ℂ) * w0‖ ^ (2 * (d + 2))), ← mul_assoc, ← pow_add]
        _ = ‖1 - (r : ℂ) * w0‖ ^ 4 * (1 - r ^ 2) ^ (d + 2) * ‖1 - (r : ℂ) * w0‖ ^ (2 * d) := by
            rw [show 2 + d = d + 2 by ring, show 2 * (d + 2) = 4 + 2 * d by ring, pow_add]
            ring
    rw [hdet1, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity), hfac1, ENNReal.ofReal_one, one_mul]
  · rw [Set.indicator_of_notMem hw0, Set.indicator_of_notMem hw0]

lemma mobiusRad_mem_ball (d : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {w : EuclideanSpace ℂ (Fin (d + 1))} (hw : w ∈ Metric.ball 0 1) :
    mobiusRad d r w ∈ Metric.ball 0 1 := by
  rw [Metric.mem_ball, dist_zero_right] at hw ⊢
  have hw0 : ‖w 0‖ < 1 := by
    have hle : ‖w 0‖ ^ 2 ≤ ‖w‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.single_le_sum (f := fun i : Fin (d + 1) => ‖w i‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ 0)
    nlinarith [norm_nonneg w, norm_nonneg (w 0)]
  obtain ⟨hne, hsq⟩ := mobius1_norm_sq hr0 hr1 hw0
  have h1r : 0 < 1 - r ^ 2 := by nlinarith
  have hnorm_sq : 1 - ‖mobiusRad d r w‖ ^ 2 =
      (1 - r ^ 2) * (1 - ‖w‖ ^ 2) / ‖1 - (r : ℂ) * w 0‖ ^ 2 := by
    have heq_succ : ∀ j : Fin d, ‖(mobiusRad d r w) j.succ‖ ^ 2 =
        ((1 - r ^ 2) / ‖1 - (r : ℂ) * w 0‖ ^ 2) * ‖w j.succ‖ ^ 2 := fun j => by
      simp only [mobiusRad, Fin.cases_succ, norm_mul, mul_pow, norm_neg, norm_div,
        Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow, Real.sq_sqrt h1r.le]
    have hsum : ‖mobiusRad d r w‖ ^ 2 =
        ‖mobius1 r (w 0)‖ ^ 2 +
          ((1 - r ^ 2) / ‖1 - (r : ℂ) * w 0‖ ^ 2) * (∑ j : Fin d, ‖w j.succ‖ ^ 2) := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
      congr 1
      simp_rw [heq_succ, ← Finset.mul_sum]
    have hw_sum : ‖w‖ ^ 2 = ‖w 0‖ ^ 2 + ∑ j : Fin d, ‖w j.succ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
    rw [hsum, hw_sum, show 1 - (‖mobius1 r (w 0)‖ ^ 2 + _) =
      (1 - ‖mobius1 r (w 0)‖ ^ 2) - ((1 - r ^ 2) / ‖1 - (r : ℂ) * w 0‖ ^ 2) *
        ∑ j : Fin d, ‖w j.succ‖ ^ 2 by ring, hsq]
    ring
  have hpos : 0 < 1 - ‖mobiusRad d r w‖ ^ 2 := by
    rw [hnorm_sq]
    have : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
    have : 0 < ‖1 - (r : ℂ) * w 0‖ ^ 2 := pow_pos (norm_pos_iff.mpr hne) 2
    positivity
  nlinarith [norm_nonneg (mobiusRad d r w)]

lemma mobiusRad_integrableOn (d : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {g : EuclideanSpace ℂ (Fin (d + 1)) → ℂ} (hg : IntegrableOn g (Metric.ball 0 1) volume) :
    IntegrableOn (fun w => g (mobiusRad d r w)) (Metric.ball 0 1) volume := by
  let g0 := hg.aestronglyMeasurable.mk g
  have hg0_m : Measurable g0 := hg.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hae : ∀ᵐ ζ ∂(volume.restrict (Metric.ball (0 : EuclideanSpace ℂ (Fin (d + 1))) 1)), g ζ = g0 ζ :=
    hg.aestronglyMeasurable.ae_eq_mk
  have hN_null : (volume : Measure (EuclideanSpace ℂ (Fin (d + 1))))
      ({ζ ∈ Metric.ball 0 1 | g ζ ≠ g0 ζ}) = 0 := by
    have hsub : {ζ ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin (d + 1))) 1 | g ζ ≠ g0 ζ} =
        {ζ | g ζ ≠ g0 ζ} ∩ Metric.ball 0 1 := by
      ext ζ; simp [and_comm]
    rw [hsub, ← Measure.restrict_apply' measurableSet_ball]
    exact ae_iff.mp hae
  obtain ⟨N', hN'_sub, hN'_meas, hN'_zero⟩ := exists_measurable_superset_of_null hN_null
  have hcov_null := mobiusRad_lintegral d hr0 hr1 (Set.indicator N' (fun _ => (1 : ENNReal)))
    (measurable_const.indicator hN'_meas)
  have hL_zero : (∫⁻ ζ in Metric.ball (0 : EuclideanSpace ℂ (Fin (d + 1))) 1,
      ENNReal.ofReal ((1 - r ^ 2) ^ (d + 2) / ‖1 - (r : ℂ) * ζ 0‖ ^ (2 * (d + 2))) *
        Set.indicator N' (fun _ => (1 : ENNReal)) ζ) = 0 := by
    have hle : ∀ ζ ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin (d + 1))) 1,
        ENNReal.ofReal ((1 - r ^ 2) ^ (d + 2) / ‖1 - (r : ℂ) * ζ 0‖ ^ (2 * (d + 2))) *
          Set.indicator N' (fun _ => (1 : ENNReal)) ζ ≤
        ENNReal.ofReal ((1 - r ^ 2) ^ (d + 2) / (1 - r) ^ (2 * (d + 2))) *
          Set.indicator N' (fun _ => (1 : ENNReal)) ζ := by
      intro ζ hζ
      rw [Metric.mem_ball, dist_zero_right] at hζ
      have hζ0 : ‖ζ 0‖ < 1 := by
        have hle0 : ‖ζ 0‖ ^ 2 ≤ ‖ζ‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          exact Finset.single_le_sum (f := fun i : Fin (d + 1) => ‖ζ i‖ ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ 0)
        nlinarith [norm_nonneg ζ, norm_nonneg (ζ 0)]
      have h1r : 1 - r ≤ ‖1 - (r : ℂ) * ζ 0‖ := by
        have htri := norm_sub_norm_le (1 : ℂ) ((r : ℂ) * ζ 0)
        rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0] at htri
        nlinarith [norm_nonneg (ζ 0)]
      have hpos1 : 0 < 1 - r := sub_pos.mpr hr1
      have h1r_sq_nn : 0 ≤ 1 - r ^ 2 := by nlinarith
      refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le
      exact div_le_div_of_nonneg_left (pow_nonneg h1r_sq_nn _) (pow_pos hpos1 _)
        (pow_le_pow_left₀ hpos1.le h1r _)
    rw [← le_zero_iff]
    calc _ ≤ ∫⁻ ζ in Metric.ball 0 1,
          ENNReal.ofReal ((1 - r ^ 2) ^ (d + 2) / (1 - r) ^ (2 * (d + 2))) *
            Set.indicator N' (fun _ => (1 : ENNReal)) ζ := setLIntegral_mono' measurableSet_ball hle
      _ ≤ ∫⁻ ζ, ENNReal.ofReal ((1 - r ^ 2) ^ (d + 2) / (1 - r) ^ (2 * (d + 2))) *
            Set.indicator N' (fun _ => (1 : ENNReal)) ζ := setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal ((1 - r ^ 2) ^ (d + 2) / (1 - r) ^ (2 * (d + 2))) * volume N' := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_indicator hN'_meas,
            setLIntegral_one]
      _ = 0 := by rw [hN'_zero, mul_zero]
  rw [hL_zero] at hcov_null
  have hae_mob : ∀ᵐ w ∂(volume.restrict (Metric.ball (0 : EuclideanSpace ℂ (Fin (d + 1))) 1)),
      g (mobiusRad d r w) = g0 (mobiusRad d r w) := by
    have h0 : ∫⁻ w in Metric.ball 0 1, Set.indicator N' (fun _ => (1 : ENNReal)) (mobiusRad d r w) = 0 :=
      hcov_null.symm
    have hae_n := (lintegral_eq_zero_iff (Measurable.comp (measurable_const.indicator hN'_meas)
      (mobiusRad_measurable d r))).mp h0
    filter_upwards [hae_n, ae_restrict_mem measurableSet_ball] with w hw_not hw_ball
    by_contra hne
    have hmem : mobiusRad d r w ∈ {ζ ∈ Metric.ball 0 1 | g ζ ≠ g0 ζ} :=
      ⟨mobiusRad_mem_ball d hr0 hr1 hw_ball, hne⟩
    have hmem' : mobiusRad d r w ∈ N' := hN'_sub hmem
    simp [Set.indicator_of_mem hmem'] at hw_not
  have hmeas_mob : AEStronglyMeasurable (fun w => g (mobiusRad d r w))
      (volume.restrict (Metric.ball 0 1)) :=
    (hg0_m.comp (mobiusRad_measurable d r)).aestronglyMeasurable.congr (hae_mob.mono fun _ h => h.symm)
  refine ⟨hmeas_mob, ?_⟩
  rw [HasFiniteIntegral]
  have hfin_g0 : ∫⁻ ζ in Metric.ball (0 : EuclideanSpace ℂ (Fin (d + 1))) 1, ‖g0 ζ‖ₑ < ⊤ := by
    have hcongr : ∫⁻ ζ in Metric.ball (0 : EuclideanSpace ℂ (Fin (d + 1))) 1, ‖g0 ζ‖ₑ =
        ∫⁻ ζ in Metric.ball (0 : EuclideanSpace ℂ (Fin (d + 1))) 1, ‖g ζ‖ₑ := by
      refine lintegral_congr_ae ?_
      filter_upwards [hae] with ζ hζ
      rw [hζ]
    rw [hcongr]
    exact hg.hasFiniteIntegral
  have hcov_enorm := mobiusRad_lintegral d hr0 hr1 (fun ζ => ‖g0 ζ‖ₑ)
    (Measurable.comp measurable_enorm hg0_m)
  have hcongr2 : ∫⁻ w in Metric.ball (0 : EuclideanSpace ℂ (Fin (d + 1))) 1, ‖g (mobiusRad d r w)‖ₑ =
      ∫⁻ w in Metric.ball (0 : EuclideanSpace ℂ (Fin (d + 1))) 1, ‖g0 (mobiusRad d r w)‖ₑ := by
    refine lintegral_congr_ae ?_
    filter_upwards [hae_mob] with w hw
    rw [hw]
  rw [hcongr2, ← hcov_enorm]
  have hle_bd : ∀ ζ ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin (d + 1))) 1,
      ENNReal.ofReal ((1 - r ^ 2) ^ (d + 2) / ‖1 - (r : ℂ) * ζ 0‖ ^ (2 * (d + 2))) * ‖g0 ζ‖ₑ ≤
      ENNReal.ofReal ((1 - r ^ 2) ^ (d + 2) / (1 - r) ^ (2 * (d + 2))) * ‖g0 ζ‖ₑ := by
    intro ζ hζ
    rw [Metric.mem_ball, dist_zero_right] at hζ
    have hζ0 : ‖ζ 0‖ < 1 := by
      have hle0 : ‖ζ 0‖ ^ 2 ≤ ‖ζ‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        exact Finset.single_le_sum (f := fun i : Fin (d + 1) => ‖ζ i‖ ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ 0)
      nlinarith [norm_nonneg ζ, norm_nonneg (ζ 0)]
    have h1r : 1 - r ≤ ‖1 - (r : ℂ) * ζ 0‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) ((r : ℂ) * ζ 0)
      rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0] at htri
      nlinarith [norm_nonneg (ζ 0)]
    have hpos1 : 0 < 1 - r := sub_pos.mpr hr1
    have h1r_sq_nn : 0 ≤ 1 - r ^ 2 := by nlinarith
    refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le
    exact div_le_div_of_nonneg_left (pow_nonneg h1r_sq_nn _) (pow_pos hpos1 _)
      (pow_le_pow_left₀ hpos1.le h1r _)
  calc ∫⁻ ζ in Metric.ball 0 1,
        ENNReal.ofReal ((1 - r ^ 2) ^ (d + 2) / ‖1 - (r : ℂ) * ζ 0‖ ^ (2 * (d + 2))) * ‖g0 ζ‖ₑ
      ≤ ∫⁻ ζ in Metric.ball 0 1,
          ENNReal.ofReal ((1 - r ^ 2) ^ (d + 2) / (1 - r) ^ (2 * (d + 2))) * ‖g0 ζ‖ₑ :=
        setLIntegral_mono' measurableSet_ball hle_bd
    _ = ENNReal.ofReal ((1 - r ^ 2) ^ (d + 2) / (1 - r) ^ (2 * (d + 2))) *
          ∫⁻ ζ in Metric.ball 0 1, ‖g0 ζ‖ₑ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ < ⊤ := ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr ENNReal.ofReal_ne_top) hfin_g0

lemma mobiusRad_integral (d : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {g : EuclideanSpace ℂ (Fin (d + 1)) → ℂ} (hg : IntegrableOn g (Metric.ball 0 1) volume) :
    ∫ ζ in Metric.ball 0 1,
        ((1 - r ^ 2) ^ (d + 2) / ‖1 - (r : ℂ) * ζ 0‖ ^ (2 * (d + 2))) • g ζ =
      ∫ w in Metric.ball 0 1, g (mobiusRad d r w) := by
  obtain ⟨Φ, hmp, hΦ0, hΦs, hΦnorm⟩ := split_measurePreserving d
  have hΦball : ∀ (p : ℂ × EuclideanSpace ℂ (Fin d)),
      Φ p ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin (d + 1))) 1 ↔
        p.1 ∈ Metric.ball (0 : ℂ) 1 ∧
          p.2 ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin d)) (Real.sqrt (1 - ‖p.1‖ ^ 2)) := by
    intro ⟨z0, u⟩
    simp only [Metric.mem_ball, dist_zero_right]
    constructor
    · intro hlt
      have hsq : ‖z0‖ ^ 2 + ‖u‖ ^ 2 < 1 := by
        rw [← hΦnorm z0 u]
        exact pow_lt_one₀ (norm_nonneg _) hlt (by norm_num)
      have hz0_sq : ‖z0‖ ^ 2 < 1 := by nlinarith [sq_nonneg ‖u‖]
      have hz0 : ‖z0‖ < 1 := by nlinarith [norm_nonneg z0]
      refine ⟨hz0, ?_⟩
      rw [Real.lt_sqrt (norm_nonneg u)]
      linarith
    · rintro ⟨hz0, hu⟩
      have hu_sq : ‖u‖ ^ 2 < 1 - ‖z0‖ ^ 2 := (Real.lt_sqrt (norm_nonneg u)).mp hu
      have hsq : ‖Φ (z0, u)‖ ^ 2 < 1 := by
        rw [hΦnorm z0 u]
        linarith
      nlinarith [norm_nonneg (Φ (z0, u))]
  let J0 : ℂ → ℝ := fun z0 => (1 - r ^ 2) ^ (d + 2) / ‖1 - (r : ℂ) * z0‖ ^ (2 * (d + 2))
  have hJ_int : IntegrableOn (fun ζ => J0 (ζ 0) • g ζ) (Metric.ball 0 1) volume := by
    have heq_mul : (fun ζ => J0 (ζ 0) • g ζ) = fun ζ => (J0 (ζ 0) : ℂ) * g ζ := by
      ext ζ; exact Complex.real_smul
    rw [heq_mul]
    refine Integrable.bdd_mul (c := (1 - r ^ 2) ^ (d + 2) / (1 - r) ^ (2 * (d + 2))) hg
      (Measurable.aestronglyMeasurable
        (by fun_prop : Measurable fun ζ : EuclideanSpace ℂ (Fin (d + 1)) => (J0 (ζ 0) : ℂ))) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with ζ hζ
    rw [Metric.mem_ball, dist_zero_right] at hζ
    have hζ0 : ‖ζ 0‖ < 1 := by
      have hle0 : ‖ζ 0‖ ^ 2 ≤ ‖ζ‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        exact Finset.single_le_sum (f := fun i : Fin (d + 1) => ‖ζ i‖ ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ 0)
      nlinarith [norm_nonneg ζ, norm_nonneg (ζ 0)]
    have h1r : 1 - r ≤ ‖1 - (r : ℂ) * ζ 0‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) ((r : ℂ) * ζ 0)
      rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0] at htri
      nlinarith [norm_nonneg (ζ 0)]
    dsimp only [J0]
    rw [Complex.norm_real, Real.norm_of_nonneg (div_nonneg (pow_nonneg (by nlinarith) _) (by positivity))]
    have hpos1 : 0 < 1 - r := sub_pos.mpr hr1
    have h1r_sq_nn : 0 ≤ 1 - r ^ 2 := by nlinarith
    exact div_le_div_of_nonneg_left (pow_nonneg h1r_sq_nn _) (pow_pos hpos1 _)
      (pow_le_pow_left₀ hpos1.le h1r _)
  have hM_int : IntegrableOn (fun w => g (mobiusRad d r w)) (Metric.ball 0 1) volume :=
    mobiusRad_integrableOn d hr0 hr1 hg
  have hL : (∫ ζ in Metric.ball 0 1, J0 (ζ 0) • g ζ) =
      ∫ z0 in Metric.ball (0 : ℂ) 1,
        J0 z0 • ∫ u in Metric.ball (0 : EuclideanSpace ℂ (Fin d)) (Real.sqrt (1 - ‖z0‖ ^ 2)),
          g (Φ (z0, u)) := by
    let F : ℂ × EuclideanSpace ℂ (Fin d) → ℂ := fun p =>
      Set.indicator (Metric.ball 0 1) (fun ζ => J0 (ζ 0) • g ζ) (Φ p)
    have hF_int : Integrable F (volume.prod volume) := by
      change Integrable ((Set.indicator (Metric.ball 0 1) (fun ζ => J0 (ζ 0) • g ζ)) ∘ Φ)
        (volume.prod volume)
      rw [hmp.integrable_comp_emb Φ.measurableEmbedding, integrable_indicator_iff measurableSet_ball]
      exact hJ_int
    rw [← integral_indicator measurableSet_ball, ← hmp.integral_comp Φ.measurableEmbedding]
    change ∫ p, F p ∂(volume.prod volume) = _
    rw [integral_prod F hF_int, ← integral_indicator measurableSet_ball]
    refine integral_congr_ae (ae_of_all _ fun z0 => ?_)
    dsimp only
    by_cases hz0 : z0 ∈ Metric.ball (0 : ℂ) 1
    · rw [Set.indicator_of_mem hz0]
      have hsub : (fun u => F (z0, u)) =
          fun u => Set.indicator (Metric.ball (0 : EuclideanSpace ℂ (Fin d)) (Real.sqrt (1 - ‖z0‖ ^ 2)))
            (fun u => J0 z0 • g (Φ (z0, u))) u := by
        ext u
        dsimp only [F]
        by_cases hu : u ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin d)) (Real.sqrt (1 - ‖z0‖ ^ 2))
        · rw [Set.indicator_of_mem ((hΦball (z0, u)).mpr ⟨hz0, hu⟩), Set.indicator_of_mem hu, hΦ0]
        · rw [Set.indicator_of_notMem (fun hm => hu ((hΦball (z0, u)).mp hm).2),
            Set.indicator_of_notMem hu]
      rw [hsub, integral_indicator measurableSet_ball, integral_smul]
    · rw [Set.indicator_of_notMem hz0]
      have hzero : (fun u => F (z0, u)) = 0 := by
        ext u
        exact Set.indicator_of_notMem (fun hm => hz0 ((hΦball (z0, u)).mp hm).1) _
      rw [hzero]
      exact integral_zero (EuclideanSpace ℂ (Fin d)) ℂ
  have hR : (∫ w in Metric.ball 0 1, g (mobiusRad d r w)) =
      ∫ w0 in Metric.ball (0 : ℂ) 1,
        ∫ u in Metric.ball (0 : EuclideanSpace ℂ (Fin d)) (Real.sqrt (1 - ‖w0‖ ^ 2)),
          g (mobiusRad d r (Φ (w0, u))) := by
    let G : ℂ × EuclideanSpace ℂ (Fin d) → ℂ := fun p =>
      Set.indicator (Metric.ball 0 1) (fun w => g (mobiusRad d r w)) (Φ p)
    have hG_int : Integrable G (volume.prod volume) := by
      change Integrable ((Set.indicator (Metric.ball 0 1) (fun w => g (mobiusRad d r w))) ∘ Φ)
        (volume.prod volume)
      rw [hmp.integrable_comp_emb Φ.measurableEmbedding, integrable_indicator_iff measurableSet_ball]
      exact hM_int
    rw [← integral_indicator measurableSet_ball, ← hmp.integral_comp Φ.measurableEmbedding]
    change ∫ p, G p ∂(volume.prod volume) = _
    rw [integral_prod G hG_int, ← integral_indicator measurableSet_ball]
    refine integral_congr_ae (ae_of_all _ fun w0 => ?_)
    dsimp only
    by_cases hw0 : w0 ∈ Metric.ball (0 : ℂ) 1
    · rw [Set.indicator_of_mem hw0]
      have hsub : (fun u => G (w0, u)) =
          fun u => Set.indicator (Metric.ball (0 : EuclideanSpace ℂ (Fin d)) (Real.sqrt (1 - ‖w0‖ ^ 2)))
            (fun u => g (mobiusRad d r (Φ (w0, u)))) u := by
        ext u
        dsimp only [G]
        by_cases hu : u ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin d)) (Real.sqrt (1 - ‖w0‖ ^ 2))
        · rw [Set.indicator_of_mem ((hΦball (w0, u)).mpr ⟨hw0, hu⟩), Set.indicator_of_mem hu]
        · rw [Set.indicator_of_notMem (fun hm => hu ((hΦball (w0, u)).mp hm).2),
            Set.indicator_of_notMem hu]
      rw [hsub, integral_indicator measurableSet_ball]
    · rw [Set.indicator_of_notMem hw0]
      have hzero : (fun u => G (w0, u)) = 0 := by
        ext u
        exact Set.indicator_of_notMem (fun hm => hw0 ((hΦball (w0, u)).mp hm).1) _
      rw [hzero]
      exact integral_zero (EuclideanSpace ℂ (Fin d)) ℂ
  rw [hL, hR]
  have hcov := integral_image_eq_integral_abs_det_fderiv_smul (volume : Measure ℂ) measurableSet_ball
    (fun w0 hw0 => mobius1_hasFDerivWithinAt hr0 hr1 hw0) (mobius1_injOn hr0 hr1)
    (fun z0 => J0 z0 •
      ∫ u' in Metric.ball (0 : EuclideanSpace ℂ (Fin d)) (Real.sqrt (1 - ‖z0‖ ^ 2)),
        g (Φ (z0, u')))
  rw [mobius1_image_ball hr0 hr1] at hcov
  rw [hcov]
  refine setIntegral_congr_fun measurableSet_ball fun w0 hw0 => ?_
  have hw0_n : ‖w0‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw0
  obtain ⟨hne, hsq⟩ := mobius1_norm_sq hr0 hr1 hw0_n
  let c : ℂ := -((Real.sqrt (1 - r ^ 2) : ℂ) / (1 - (r : ℂ) * w0))
  have h1r_pos : 0 < 1 - r ^ 2 := by nlinarith
  have hc_ne : c ≠ 0 := by
    dsimp only [c]
    refine neg_ne_zero.mpr (div_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr h1r_pos).ne') hne)
  have hcnorm : ‖c‖ = Real.sqrt (1 - r ^ 2) / ‖1 - (r : ℂ) * w0‖ := by
    dsimp only [c]
    rw [norm_neg, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hsqrt_eq : Real.sqrt (1 - ‖mobius1 r w0‖ ^ 2) = ‖c‖ * Real.sqrt (1 - ‖w0‖ ^ 2) := by
    rw [hsq, hcnorm, Real.sqrt_div (mul_nonneg h1r_pos.le (by nlinarith [norm_nonneg w0])),
      Real.sqrt_mul h1r_pos.le, Real.sqrt_sq (norm_nonneg _)]
    ring
  rw [hsqrt_eq, integral_ball_smul_complex hc_ne (Real.sqrt (1 - ‖w0‖ ^ 2))
    (fun u' => g (Φ (mobius1 r w0, u')))]
  have hΦ_mob : ∀ u : EuclideanSpace ℂ (Fin d),
      Φ (mobius1 r w0, c • u) = mobiusRad d r (Φ (w0, u)) := fun u => by
    ext i
    unfold mobiusRad
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · simp only [Fin.cases_zero, hΦ0]
    · simp only [Fin.cases_succ, hΦs, hΦ0]; rfl
  simp_rw [hΦ_mob]
  have hdet1 : |(mulRealCLM (-((1 - (r : ℂ) ^ 2) / (1 - (r : ℂ) * w0) ^ 2))).det| =
      (1 - r ^ 2) ^ 2 / ‖1 - (r : ℂ) * w0‖ ^ 4 := by
    rw [mulRealCLM_det, norm_neg, norm_div,
      show (1 - (r : ℂ) ^ 2) = ((1 - r ^ 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg h1r_pos.le, norm_pow, div_pow, ← pow_mul,
      abs_of_nonneg (by positivity)]
  have h1r_mob : ‖1 - (r : ℂ) * mobius1 r w0‖ = (1 - r ^ 2) / ‖1 - (r : ℂ) * w0‖ := by
    have heq : 1 - (r : ℂ) * mobius1 r w0 = ((1 - r ^ 2 : ℝ) : ℂ) / (1 - (r : ℂ) * w0) := by
      rw [mobius1]
      field_simp
      push_cast
      ring
    rw [heq, norm_div, Complex.norm_real, Real.norm_of_nonneg h1r_pos.le]
  have hJ_eq : J0 (mobius1 r w0) = ‖1 - (r : ℂ) * w0‖ ^ (2 * (d + 2)) / (1 - r ^ 2) ^ (d + 2) := by
    dsimp only [J0]
    rw [h1r_mob, div_pow, div_div_eq_mul_div,
      show (1 - r ^ 2) ^ (d + 2) * ‖1 - (r : ℂ) * w0‖ ^ (2 * (d + 2)) / (1 - r ^ 2) ^ (2 * (d + 2)) =
        ‖1 - (r : ℂ) * w0‖ ^ (2 * (d + 2)) / (1 - r ^ 2) ^ (d + 2) by
      rw [show 2 * (d + 2) = (d + 2) + (d + 2) by ring, pow_add]
      field_simp
      rw [← pow_mul, ← pow_add]
      congr 1
      ring]
  have hcnorm_pow : ‖c‖ ^ (2 * d) = (1 - r ^ 2) ^ d / ‖1 - (r : ℂ) * w0‖ ^ (2 * d) := by
    rw [hcnorm, div_pow, pow_mul, Real.sq_sqrt h1r_pos.le]
  have hfac1 : ((1 - r ^ 2) ^ 2 / ‖1 - (r : ℂ) * w0‖ ^ 4) *
      J0 (mobius1 r w0) * ‖c‖ ^ (2 * d) = 1 := by
    rw [hJ_eq, hcnorm_pow]
    have hn0 : ‖1 - (r : ℂ) * w0‖ ≠ 0 := norm_ne_zero_iff.mpr hne
    have hrn0 : 1 - r ^ 2 ≠ 0 := h1r_pos.ne'
    field_simp
    calc (1 - r ^ 2) ^ 2 * ‖1 - (r : ℂ) * w0‖ ^ (2 * (d + 2)) * (1 - r ^ 2) ^ d
        = (1 - r ^ 2) ^ (2 + d) * ‖1 - (r : ℂ) * w0‖ ^ (2 * (d + 2)) := by
            rw [mul_assoc _ (‖1 - (r : ℂ) * w0‖ ^ (2 * (d + 2))),
              mul_comm (‖1 - (r : ℂ) * w0‖ ^ (2 * (d + 2))), ← mul_assoc, ← pow_add]
      _ = ‖1 - (r : ℂ) * w0‖ ^ 4 * (1 - r ^ 2) ^ (d + 2) * ‖1 - (r : ℂ) * w0‖ ^ (2 * d) := by
          rw [show 2 + d = d + 2 by ring, show 2 * (d + 2) = 4 + 2 * d by ring, pow_add]
          ring
  rw [hdet1, smul_smul, smul_smul, hfac1, one_smul]

lemma normVol_ae_mem_ball {n : ℕ} (hn : 0 < n) :
    ∀ᵐ w ∂(normVol n), w ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1 := by
  rw [ae_iff]
  unfold normVol ProbabilityTheory.cond
  obtain ⟨hpos, hlt⟩ := ball_measure_pos hn
  rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply' measurableSet_ball]
  have hempty : {a : EuclideanSpace ℂ (Fin n) | a ∉ Metric.ball 0 1} ∩ Metric.ball 0 1 = ∅ :=
    Set.compl_inter_self _
  rw [hempty, measure_empty, mul_zero]

lemma mobiusBall_eq_unitary (d : ℕ) {lam : EuclideanSpace ℂ (Fin (d + 1))}
    (hlam0 : lam ≠ 0) (_hlam1 : ‖lam‖ < 1) :
    ∃ U : EuclideanSpace ℂ (Fin (d + 1)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (d + 1)),
      lam = U ((‖lam‖ : ℂ) • EuclideanSpace.single ⟨0, Nat.succ_pos d⟩ (1 : ℂ)) ∧
      (∀ w, U.symm (mobiusBall (d + 1) lam (U w)) = mobiusRad d ‖lam‖ w) := by
  let r := ‖lam‖
  have hr_pos : 0 < r := norm_pos_iff.mpr hlam0
  have hv : ‖r⁻¹ • lam‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le)]
    exact inv_mul_cancel₀ hr_pos.ne'
  obtain ⟨U, hU⟩ := exists_unitary_single (Nat.succ_pos d) (r⁻¹ • lam) hv
  have hlam_eq : lam = U ((r : ℂ) • EuclideanSpace.single ⟨0, Nat.succ_pos d⟩ (1 : ℂ)) := by
    rw [map_smul, hU]
    simp [r, smul_smul, mul_inv_cancel₀ hr_pos.ne']
  refine ⟨U, hlam_eq, fun w => ?_⟩
  have hinn : inner ℂ lam (U w) = (r : ℂ) * w 0 := by
    rw [hlam_eq, U.inner_map_map, inner_smul_left]
    simp [EuclideanSpace.inner_single_left]
  unfold mobiusBall
  rw [if_neg hlam0, hinn]
  have hU_lam : U.symm lam = (r : ℂ) • EuclideanSpace.single ⟨0, Nat.succ_pos d⟩ (1 : ℂ) := by
    rw [hlam_eq, U.symm_apply_apply]
  have hr_eq : ‖lam‖ = r := rfl
  simp_rw [hr_eq]
  simp only [map_smul, map_sub, U.symm_apply_apply, hU_lam]
  ext i
  unfold mobiusRad
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
  · have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
    simp [mobius1]
    field_simp
    ring
  · simp [Fin.succ_ne_zero]
    ring

lemma memLp_top_ae_norm_le {n : ℕ} {g : EuclideanSpace ℂ (Fin n) → ℂ} (hg : MemLp g ⊤ (normVol n)) :
    ∀ᵐ ζ ∂(normVol n), ‖g ζ‖ ≤ (eLpNormEssSup g (normVol n)).toReal := by
  have hlt : eLpNormEssSup g (normVol n) ≠ ⊤ := by
    have h := hg.eLpNorm_lt_top
    rw [eLpNorm_exponent_top] at h
    exact h.ne
  filter_upwards [ae_le_eLpNormEssSup (f := g) (μ := normVol n)] with ζ hζ
  simpa using ENNReal.toReal_mono hlt hζ

lemma memLp_top_normVol_iff_integrableOn {n : ℕ} (hn : 0 < n)
    {g : EuclideanSpace ℂ (Fin n) → ℂ} (hg : MemLp g ⊤ (normVol n)) :
    IntegrableOn g (Metric.ball 0 1) volume ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ ζ ∂(volume.restrict (Metric.ball 0 1)), ‖g ζ‖ ≤ C := by
  obtain ⟨hpos, hlt⟩ := ball_measure_pos hn
  have hae_le : ∀ᵐ ζ ∂(normVol n), ‖g ζ‖ ≤ (eLpNormEssSup g (normVol n)).toReal :=
    memLp_top_ae_norm_le hg
  have hne0 : (volume (Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1))⁻¹ ≠ 0 :=
    ENNReal.inv_ne_zero.mpr hlt
  have hae_vol : ∀ᵐ ζ ∂(volume.restrict (Metric.ball 0 1)),
      ‖g ζ‖ ≤ (eLpNormEssSup g (normVol n)).toReal := by
    unfold normVol ProbabilityTheory.cond at hae_le
    rwa [ae_iff, Measure.smul_apply, smul_eq_mul, mul_eq_zero, or_iff_right hne0, ← ae_iff] at hae_le
  have hae_m : AEStronglyMeasurable g (volume.restrict (Metric.ball 0 1)) := by
    obtain ⟨g', hg'm, hg'eq⟩ := hg.aestronglyMeasurable
    refine ⟨g', hg'm, ?_⟩
    unfold normVol ProbabilityTheory.cond at hg'eq
    change ∀ᵐ ζ ∂((volume (Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1))⁻¹ •
      volume.restrict (Metric.ball 0 1)), g ζ = g' ζ at hg'eq
    rwa [ae_iff, Measure.smul_apply, smul_eq_mul, mul_eq_zero, or_iff_right hne0, ← ae_iff] at hg'eq
  have hint : IntegrableOn g (Metric.ball 0 1) volume :=
    IntegrableOn.of_bound measure_ball_lt_top hae_m ((eLpNormEssSup g (normVol n)).toReal) hae_vol
  exact ⟨hint, (eLpNormEssSup g (normVol n)).toReal, ENNReal.toReal_nonneg, hae_vol⟩

lemma mobiusBall_memLp_and_berezin {n : ℕ} (hn : 0 < n)
    {lam : EuclideanSpace ℂ (Fin n)} (hlam : ‖lam‖ < 1)
    {f : EuclideanSpace ℂ (Fin n) → ℂ} (hf : MemLp f ⊤ (normVol n)) :
    MemLp (fun w => f (mobiusBall n lam w)) ⊤ (normVol n) ∧
      ∫ w, f (mobiusBall n lam w) ∂(normVol n) = berezinTransform n f lam := by
  by_cases hlam0 : lam = 0
  · subst hlam0
    let S := smulIsometry (n := n) (-1) (by simp)
    have hmp := linearIsometryEquiv_measurePreserving_normVol S
    have heq_f : (fun w => f (mobiusBall n 0 w)) = f ∘ S := by
      ext w; simp [mobiusBall, S, smulIsometry]
    rw [heq_f]
    refine ⟨hf.comp_measurePreserving hmp, ?_⟩
    change ∫ w, f (S w) ∂(normVol n) = berezinTransform n f 0
    rw [hmp.integral_comp S.toHomeomorph.measurableEmbedding f]
    unfold berezinTransform bergmanKernel
    simp
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    obtain ⟨U, hlam_eq, hU_mob⟩ := mobiusBall_eq_unitary d hlam0 hlam
    let r := ‖lam‖
    have hr0 : 0 ≤ r := norm_nonneg _
    have hmpU : MeasurePreserving U (normVol (d + 1)) (normVol (d + 1)) :=
      linearIsometryEquiv_measurePreserving_normVol
        ({ toLinearEquiv := U.toLinearEquiv.restrictScalars ℝ, norm_map' := U.norm_map } :
          EuclideanSpace ℂ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin (d + 1)))
    have hfU : MemLp (f ∘ U) ⊤ (normVol (d + 1)) := hf.comp_measurePreserving hmpU
    obtain ⟨hfU_int, C, hC0, hfU_bd⟩ := memLp_top_normVol_iff_integrableOn hn hfU
    have hmob_int : IntegrableOn (fun w => f (U (mobiusRad d r w))) (Metric.ball 0 1) volume :=
      mobiusRad_integrableOn d hr0 hlam hfU_int
    have hfU_ae_m := hfU_int.aestronglyMeasurable
    let g0 := hfU_ae_m.mk (f ∘ U)
    have hg0_m : Measurable g0 := hfU_ae_m.stronglyMeasurable_mk.measurable
    have hae_g0 : ∀ᵐ ζ ∂(volume.restrict (Metric.ball 0 1)), f (U ζ) = g0 ζ := hfU_ae_m.ae_eq_mk
    have hN_null : (volume : Measure (EuclideanSpace ℂ (Fin (d + 1))))
        ({ζ ∈ Metric.ball 0 1 | f (U ζ) ≠ g0 ζ ∨ C < ‖f (U ζ)‖}) = 0 := by
      have h1 : {ζ ∈ Metric.ball 0 1 | f (U ζ) ≠ g0 ζ ∨ C < ‖f (U ζ)‖} =
          ({ζ | f (U ζ) ≠ g0 ζ} ∪ {ζ | C < ‖f (U ζ)‖}) ∩ Metric.ball 0 1 := by
        ext ζ; simp [and_comm]
      rw [h1, ← Measure.restrict_apply' measurableSet_ball]
      have hae_or : ∀ᵐ ζ ∂(volume.restrict (Metric.ball 0 1)),
          ¬(f (U ζ) ≠ g0 ζ ∨ C < ‖f (U ζ)‖) := by
        filter_upwards [hae_g0, hfU_bd] with ζ h1 h2
        push Not
        exact ⟨h1, h2⟩
      have hset : ({ζ | f (U ζ) ≠ g0 ζ} ∪ {ζ | C < ‖f (U ζ)‖}) =
          {ζ | ¬¬(f (U ζ) ≠ g0 ζ ∨ C < ‖f (U ζ)‖)} := by
        ext ζ; simp only [Set.mem_union, Set.mem_ofPred_eq, ne_eq, not_not]
      rw [hset]
      exact ae_iff.mp hae_or
    obtain ⟨N', hN'_sub, hN'_meas, hN'_zero⟩ := exists_measurable_superset_of_null hN_null
    have hcov_null := mobiusRad_lintegral d hr0 hlam (Set.indicator N' (fun _ => (1 : ENNReal)))
      (measurable_const.indicator hN'_meas)
    have hL_zero : (∫⁻ ζ in Metric.ball (0 : EuclideanSpace ℂ (Fin (d + 1))) 1,
        ENNReal.ofReal ((1 - r ^ 2) ^ (d + 2) / ‖1 - (r : ℂ) * ζ 0‖ ^ (2 * (d + 2))) *
          Set.indicator N' (fun _ => (1 : ENNReal)) ζ) = 0 := by
      have hle : ∀ ζ ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin (d + 1))) 1,
          ENNReal.ofReal ((1 - r ^ 2) ^ (d + 2) / ‖1 - (r : ℂ) * ζ 0‖ ^ (2 * (d + 2))) *
            Set.indicator N' (fun _ => (1 : ENNReal)) ζ ≤
          ENNReal.ofReal ((1 - r ^ 2) ^ (d + 2) / (1 - r) ^ (2 * (d + 2))) *
            Set.indicator N' (fun _ => (1 : ENNReal)) ζ := by
        intro ζ hζ
        rw [Metric.mem_ball, dist_zero_right] at hζ
        have hζ0 : ‖ζ 0‖ < 1 := by
          have hle0 : ‖ζ 0‖ ^ 2 ≤ ‖ζ‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]
            exact Finset.single_le_sum (f := fun i : Fin (d + 1) => ‖ζ i‖ ^ 2)
              (fun _ _ => sq_nonneg _) (Finset.mem_univ 0)
          nlinarith [norm_nonneg ζ, norm_nonneg (ζ 0)]
        have h1r : 1 - r ≤ ‖1 - (r : ℂ) * ζ 0‖ := by
          have htri := norm_sub_norm_le (1 : ℂ) ((r : ℂ) * ζ 0)
          rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0] at htri
          nlinarith [norm_nonneg (ζ 0)]
        have hpos1 : 0 < 1 - r := sub_pos.mpr hlam
        have h1r_sq_nn : 0 ≤ 1 - r ^ 2 := by nlinarith
        refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le
        exact div_le_div_of_nonneg_left (pow_nonneg h1r_sq_nn _) (pow_pos hpos1 _)
          (pow_le_pow_left₀ hpos1.le h1r _)
      rw [← le_zero_iff]
      calc _ ≤ ∫⁻ ζ in Metric.ball 0 1,
            ENNReal.ofReal ((1 - r ^ 2) ^ (d + 2) / (1 - r) ^ (2 * (d + 2))) *
              Set.indicator N' (fun _ => (1 : ENNReal)) ζ := setLIntegral_mono' measurableSet_ball hle
        _ ≤ ∫⁻ ζ, ENNReal.ofReal ((1 - r ^ 2) ^ (d + 2) / (1 - r) ^ (2 * (d + 2))) *
              Set.indicator N' (fun _ => (1 : ENNReal)) ζ := setLIntegral_le_lintegral _ _
        _ = ENNReal.ofReal ((1 - r ^ 2) ^ (d + 2) / (1 - r) ^ (2 * (d + 2))) * volume N' := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_indicator hN'_meas,
              setLIntegral_one]
        _ = 0 := by rw [hN'_zero, mul_zero]
    rw [hL_zero] at hcov_null
    have hae_mob_bd : ∀ᵐ w ∂(volume.restrict (Metric.ball (0 : EuclideanSpace ℂ (Fin (d + 1))) 1)),
        ‖f (U (mobiusRad d r w))‖ ≤ C := by
      have h0 : ∫⁻ w in Metric.ball 0 1, Set.indicator N' (fun _ => (1 : ENNReal)) (mobiusRad d r w) = 0 :=
        hcov_null.symm
      have hae_n := (lintegral_eq_zero_iff (Measurable.comp (measurable_const.indicator hN'_meas)
        (mobiusRad_measurable d r))).mp h0
      filter_upwards [hae_n, ae_restrict_mem measurableSet_ball] with w hw_not hw_ball
      by_contra hgt
      push Not at hgt
      have hmem : mobiusRad d r w ∈ {ζ ∈ Metric.ball 0 1 | f (U ζ) ≠ g0 ζ ∨ C < ‖f (U ζ)‖} :=
        ⟨mobiusRad_mem_ball d hr0 hlam hw_ball, Or.inr hgt⟩
      simp [Set.indicator_of_mem (hN'_sub hmem)] at hw_not
    obtain ⟨hpos, hlt⟩ := ball_measure_pos hn
    have hne0 : (volume (Metric.ball (0 : EuclideanSpace ℂ (Fin (d + 1))) 1))⁻¹ ≠ 0 :=
      ENNReal.inv_ne_zero.mpr hlt
    have hae_mob_nv : ∀ᵐ w ∂(normVol (d + 1)), ‖f (U (mobiusRad d r w))‖ ≤ C := by
      unfold normVol ProbabilityTheory.cond
      rw [ae_iff, Measure.smul_apply, smul_eq_mul, mul_eq_zero, or_iff_right hne0, ← ae_iff]
      exact hae_mob_bd
    have hmob_m_nv : AEStronglyMeasurable (fun w => f (U (mobiusRad d r w))) (normVol (d + 1)) := by
      unfold normVol ProbabilityTheory.cond
      exact hmob_int.aestronglyMeasurable.smul_measure _
    have hmem_rad : MemLp (fun w => f (U (mobiusRad d r w))) ⊤ (normVol (d + 1)) :=
      memLp_top_of_bound hmob_m_nv C hae_mob_nv
    have hrel : (fun w => f (mobiusBall (d + 1) lam w)) =
        (fun w => f (U (mobiusRad d r w))) ∘ U.symm := by
      ext w
      dsimp only [Function.comp_apply]
      rw [← hU_mob (U.symm w), U.apply_symm_apply, U.apply_symm_apply]
    have hmpUsymm : MeasurePreserving U.symm (normVol (d + 1)) (normVol (d + 1)) :=
      linearIsometryEquiv_measurePreserving_normVol
        ({ toLinearEquiv := U.symm.toLinearEquiv.restrictScalars ℝ, norm_map' := U.symm.norm_map } :
          EuclideanSpace ℂ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin (d + 1)))
    refine ⟨hrel ▸ hmem_rad.comp_measurePreserving hmpUsymm, ?_⟩
    have hint_eq : ∫ w, f (mobiusBall (d + 1) lam w) ∂(normVol (d + 1)) =
        ∫ w, f (U (mobiusRad d r w)) ∂(normVol (d + 1)) := by
      rw [hrel]
      change ∫ w, (fun w => f (U (mobiusRad d r w))) (U.symm w) ∂(normVol (d + 1)) =
        ∫ w, f (U (mobiusRad d r w)) ∂(normVol (d + 1))
      exact hmpUsymm.integral_comp U.symm.toHomeomorph.measurableEmbedding (fun w => f (U (mobiusRad d r w)))
    rw [hint_eq]
    have hcov := mobiusRad_integral d hr0 hlam hfU_int
    dsimp only [Function.comp_apply] at hcov
    have hber_U : berezinTransform (d + 1) f lam =
        ∫ ζ, ((1 - r ^ 2) ^ (d + 2) / ‖1 - (r : ℂ) * ζ 0‖ ^ (2 * (d + 2))) • f (U ζ)
          ∂(normVol (d + 1)) := by
      unfold berezinTransform
      rw [← hmpU.integral_comp U.toHomeomorph.measurableEmbedding]
      have hlam_k : (bergmanKernel (d + 1) lam lam)⁻¹ = (((1 - r ^ 2) ^ (d + 2) : ℝ) : ℂ) := by
        unfold bergmanKernel
        have heq : 1 - inner ℂ lam lam = ((1 - r ^ 2 : ℝ) : ℂ) := by
          rw [inner_self_eq_norm_sq_to_K]
          dsimp only [r]
          simp
        rw [heq, show -(↑(d + 1) + 1 : ℤ) = -((d + 2 : ℕ) : ℤ) by push_cast; ring,
          zpow_neg, zpow_natCast, inv_inv]
        push_cast; ring
      rw [hlam_k, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun ζ => ?_)
      dsimp only
      have hinn : inner ℂ lam (U ζ) = (r : ℂ) * ζ 0 := by
        rw [hlam_eq, U.inner_map_map, inner_smul_left, Complex.conj_ofReal,
          EuclideanSpace.inner_single_left]
        simp [r]
      have hbk : ‖bergmanKernel (d + 1) (U ζ) lam‖ ^ 2 =
          (‖1 - (r : ℂ) * ζ 0‖ ^ (2 * (d + 2)))⁻¹ := by
        unfold bergmanKernel
        rw [hinn, norm_zpow, show -(↑(d + 1) + 1 : ℤ) = -((d + 2 : ℕ) : ℤ) by push_cast; ring,
          zpow_neg, zpow_natCast, inv_pow, ← pow_mul, mul_comm (d + 2) 2]
      rw [hbk]
      simp only [Complex.real_smul]
      push_cast
      ring
    rw [hber_U]
    unfold normVol ProbabilityTheory.cond
    rw [integral_smul_measure, integral_smul_measure, hcov]

lemma bergmanProj_conj_repro {n : ℕ} (hn : 0 < n)
    {g : EuclideanSpace ℂ (Fin n) → ℂ} (hg : MemLp g ⊤ (normVol n))
    {z : EuclideanSpace ℂ (Fin n)} (hz : ‖z‖ < 1) :
    Integrable (fun w => star (bergmanProj n (fun ζ => star (g ζ)) w) * bergmanKernel n z w)
        (normVol n) ∧
      bergmanProj n (fun w => star (bergmanProj n (fun ζ => star (g ζ)) w)) z =
        ∫ ζ, g ζ ∂(normVol n) := by
  have hprob := normVol_isProbabilityMeasure hn
  have hball_ae := normVol_ae_mem_ball hn
  have hl1 := bergmanKernel_l1 hn
  let Cg : ℝ := (eLpNormEssSup g (normVol n)).toReal
  have hg_bd : ∀ᵐ ζ ∂(normVol n), ‖g ζ‖ ≤ Cg := memLp_top_ae_norm_le hg
  have hz_bd : ∀ᵐ w ∂(normVol n), ‖bergmanKernel n z w‖ ≤ (1 - ‖z‖) ^ (-(n + 1 : ℤ)) := by
    filter_upwards [hball_ae] with w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    have h1z : 1 - ‖z‖ ≤ ‖1 - inner ℂ w z‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) (inner ℂ w z)
      rw [norm_one] at htri
      have hinn := norm_inner_le_norm (𝕜 := ℂ) w z
      nlinarith [norm_nonneg w, norm_nonneg z]
    have hpos : 0 < 1 - ‖z‖ := sub_pos.mpr hz
    unfold bergmanKernel
    rw [norm_zpow, show -(↑n + 1 : ℤ) = -((n + 1 : ℕ) : ℤ) by push_cast; ring,
      zpow_neg, zpow_neg, zpow_natCast, zpow_natCast,
      inv_le_inv₀ (pow_pos (hpos.trans_le h1z) _) (pow_pos hpos _)]
    exact pow_le_pow_left₀ hpos.le h1z _
  let H : EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin n) → ℂ := fun p =>
    g p.1 * bergmanKernel n p.1 p.2 * bergmanKernel n z p.2
  have hH_meas : AEStronglyMeasurable H ((normVol n).prod (normVol n)) := by
    have hg_m : AEStronglyMeasurable (fun p : EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin n) => g p.1)
        ((normVol n).prod (normVol n)) :=
      hg.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
    have hk1_m : AEStronglyMeasurable
        (fun p : EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin n) => bergmanKernel n p.1 p.2)
        ((normVol n).prod (normVol n)) :=
      Measurable.aestronglyMeasurable (by unfold bergmanKernel; fun_prop)
    have hk2_m : AEStronglyMeasurable
        (fun p : EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin n) => bergmanKernel n z p.2)
        ((normVol n).prod (normVol n)) :=
      Measurable.aestronglyMeasurable (by unfold bergmanKernel; fun_prop)
    exact (hg_m.mul hk1_m).mul hk2_m
  have hae_fst : ∀ᵐ p ∂((normVol n).prod (normVol n)), ‖g p.1‖ ≤ Cg :=
    Measure.quasiMeasurePreserving_fst.ae hg_bd
  have hae_snd : ∀ᵐ p ∂((normVol n).prod (normVol n)),
      ‖bergmanKernel n z p.2‖ ≤ (1 - ‖z‖) ^ (-(n + 1 : ℤ)) :=
    Measure.quasiMeasurePreserving_snd.ae hz_bd
  have hH_int : Integrable H ((normVol n).prod (normVol n)) := by
    have hbd_fn : Integrable (fun p : EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin n) =>
        (Cg * (1 - ‖z‖) ^ (-(n + 1 : ℤ))) * ‖Function.uncurry (bergmanKernel n) p‖)
        ((normVol n).prod (normVol n)) :=
      hl1.norm.const_mul _
    refine hbd_fn.mono hH_meas ?_
    filter_upwards [hae_fst, hae_snd] with p hp1 hp2
    dsimp only [H, Function.uncurry]
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (mul_nonneg (mul_nonneg ENNReal.toReal_nonneg
      (by positivity)) (norm_nonneg _))]
    calc ‖g p.1‖ * ‖bergmanKernel n p.1 p.2‖ * ‖bergmanKernel n z p.2‖
        ≤ Cg * ‖bergmanKernel n p.1 p.2‖ * ((1 - ‖z‖) ^ (-(n + 1 : ℤ))) := by
          gcongr
      _ = Cg * (1 - ‖z‖) ^ (-(n + 1 : ℤ)) * ‖bergmanKernel n p.1 p.2‖ := by ring
  have hstar_k : ∀ a b : EuclideanSpace ℂ (Fin n), star (bergmanKernel n b a) = bergmanKernel n a b := by
    intro a b
    unfold bergmanKernel
    rw [Complex.star_def, map_zpow₀ (starRingEnd ℂ), map_sub, map_one, inner_conj_symm]
  have h_inner_ζ : ∀ w : EuclideanSpace ℂ (Fin n),
      star (bergmanProj n (fun ζ => star (g ζ)) w) * bergmanKernel n z w =
        ∫ ζ, H (ζ, w) ∂(normVol n) := by
    intro w
    unfold bergmanProj
    rw [Complex.star_def, ← integral_conj, ← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun ζ => ?_)
    dsimp only [H]
    rw [map_mul]
    change star (star (g ζ)) * star (bergmanKernel n w ζ) * bergmanKernel n z w =
      g ζ * bergmanKernel n ζ w * bergmanKernel n z w
    rw [star_star, hstar_k]
  have h_right_int := hH_int.integral_prod_right
  have hint1 : Integrable (fun w => star (bergmanProj n (fun ζ => star (g ζ)) w) * bergmanKernel n z w)
      (normVol n) := h_right_int.congr (ae_of_all _ fun w => (h_inner_ζ w).symm)
  refine ⟨hint1, ?_⟩
  change ∫ w, star (bergmanProj n (fun ζ => star (g ζ)) w) * bergmanKernel n z w ∂(normVol n) =
    ∫ ζ, g ζ ∂(normVol n)
  have hrew : (∫ w, star (bergmanProj n (fun ζ => star (g ζ)) w) * bergmanKernel n z w ∂(normVol n)) =
      ∫ w, ∫ ζ, H (ζ, w) ∂(normVol n) ∂(normVol n) :=
    integral_congr_ae (ae_of_all _ fun w => h_inner_ζ w)
  have hH_swap : Integrable (Function.uncurry fun w ζ => H (ζ, w)) ((normVol n).prod (normVol n)) :=
    hH_int.swap
  rw [hrew, integral_integral_swap hH_swap]
  refine integral_congr_ae ?_
  filter_upwards [hball_ae] with ζ hζ
  rw [Metric.mem_ball, dist_zero_right] at hζ
  dsimp only [H]
  simp_rw [mul_assoc, integral_const_mul]
  rw [bergmanKernel_repro_const hn hζ hz, mul_one]

end

end OMA.P_mo_472830

theorem OMA.solution : type_of% @OMA.S_mo_472830.main := by
  intro n hn p lam hlam f hf
  obtain ⟨hg_mem, hber⟩ := OMA.P_mo_472830.mobiusBall_memLp_and_berezin hn hlam hf
  have hprob := OMA.P_mo_472830.normVol_isProbabilityMeasure hn
  have hball_ae := OMA.P_mo_472830.normVol_ae_mem_ball hn
  have hae_eq :
      (fun z => bergmanProj n (fun w => f (mobiusBall n lam w)) z - berezinTransform n f lam) =ᵐ[normVol n]
      (fun z => bergmanProj n
        (fun w => f (mobiusBall n lam w) -
          star (bergmanProj n (fun ζ => star (f (mobiusBall n lam ζ))) w))
        z) := by
    filter_upwards [hball_ae] with z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    obtain ⟨hint2, hrepro⟩ := OMA.P_mo_472830.bergmanProj_conj_repro hn hg_mem hz
    have hint1 : Integrable (fun w => f (mobiusBall n lam w) * bergmanKernel n z w) (normVol n) := by
      have hz_bd : ∀ᵐ w ∂(normVol n), ‖bergmanKernel n z w‖ ≤ (1 - ‖z‖) ^ (-(n + 1 : ℤ)) := by
        filter_upwards [hball_ae] with w hw
        rw [Metric.mem_ball, dist_zero_right] at hw
        have h1z : 1 - ‖z‖ ≤ ‖1 - inner ℂ w z‖ := by
          have htri := norm_sub_norm_le (1 : ℂ) (inner ℂ w z)
          rw [norm_one] at htri
          have hinn := norm_inner_le_norm (𝕜 := ℂ) w z
          nlinarith [norm_nonneg w, norm_nonneg z]
        have hpos : 0 < 1 - ‖z‖ := sub_pos.mpr hz
        unfold bergmanKernel
        rw [norm_zpow, show -(↑n + 1 : ℤ) = -((n + 1 : ℕ) : ℤ) by push_cast; ring,
          zpow_neg, zpow_neg, zpow_natCast, zpow_natCast,
          inv_le_inv₀ (pow_pos (hpos.trans_le h1z) _) (pow_pos hpos _)]
        exact pow_le_pow_left₀ hpos.le h1z _
      have hg_bd := OMA.P_mo_472830.memLp_top_ae_norm_le hg_mem
      have hm : AEStronglyMeasurable (fun w => f (mobiusBall n lam w) * bergmanKernel n z w) (normVol n) :=
        hg_mem.aestronglyMeasurable.mul (Measurable.aestronglyMeasurable (by unfold bergmanKernel; fun_prop))
      refine Integrable.of_bound hm ((eLpNormEssSup (fun w => f (mobiusBall n lam w)) (normVol n)).toReal *
        (1 - ‖z‖) ^ (-(n + 1 : ℤ))) ?_
      filter_upwards [hg_bd, hz_bd] with w hw1 hw2
      rw [norm_mul]
      exact mul_le_mul hw1 hw2 (norm_nonneg _) ENNReal.toReal_nonneg
    rw [← hber, ← hrepro]
    change (∫ w, f (mobiusBall n lam w) * bergmanKernel n z w ∂(normVol n)) -
      (∫ w, star (bergmanProj n (fun ζ => star (f (mobiusBall n lam ζ))) w) * bergmanKernel n z w ∂(normVol n)) =
      ∫ w, (f (mobiusBall n lam w) -
        star (bergmanProj n (fun ζ => star (f (mobiusBall n lam ζ))) w)) * bergmanKernel n z w ∂(normVol n)
    rw [← integral_sub hint1 hint2]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    ring
  exact eLpNorm_congr_ae hae_eq
