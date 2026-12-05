import OMAStatements.S_mo_224877
import Mathlib

namespace OMA.P_mo_224877

open MeasureTheory ComplexConjugate Complex

/-- The sign `+1` or `-1` attached to a boolean. -/
def sg (b : Bool) : ℂ := if b then 1 else -1

lemma sum_sg_pow (j : ℕ) : ∑ b : Bool, sg b ^ (j + 1) = 1 + (-1) ^ (j + 1) := by
  simp [sg]

/-- Polarization: `∑_ε (∏ εᵢ) (∑ εᵢ zᵢ)^m` vanishes for `m < n` and is `2^n n! ∏ zᵢ` at `m = n`. -/
lemma polar : ∀ (n : ℕ) (z : Fin n → ℂ) (m : ℕ), m ≤ n →
    ∑ s : Fin n → Bool, (∏ i, sg (s i)) * (∑ i, sg (s i) * z i) ^ m =
      if m = n then 2 ^ n * (n.factorial : ℂ) * ∏ i, z i else 0 := by
  intro n
  induction n with
  | zero =>
    intro z m hm
    obtain rfl : m = 0 := by omega
    simp
  | succ n ih =>
    intro z m hm
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.sum_univ_succ,
      Fin.cons_zero, Fin.cons_succ]
    have key : ∀ b : Bool, ∀ s : Fin n → Bool,
        sg b * (∏ i, sg (s i)) * (sg b * z 0 + ∑ i, sg (s i) * z i.succ) ^ m =
        ∑ j ∈ Finset.range (m + 1), ((m.choose j : ℂ) * z 0 ^ j) * sg b ^ (j + 1) *
          ((∏ i, sg (s i)) * (∑ i, sg (s i) * z i.succ) ^ (m - j)) := by
      intro b s
      rw [add_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    simp_rw [key]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n → Bool)))]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    simp_rw [← Finset.sum_mul, ← Finset.mul_sum, sum_sg_pow]
    rw [Finset.sum_range_succ']
    have h0 : (1 : ℂ) + (-1) ^ (0 + 1) = 0 := by norm_num
    rw [h0, mul_zero, zero_mul, add_zero]
    rw [Finset.sum_congr rfl fun k hk => by
      rw [ih (fun i => z i.succ) (m - (k + 1)) (by omega)]]
    rcases Nat.lt_or_ge m (n + 1) with hlt | hge
    · rw [if_neg (by omega)]
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [Finset.mem_range] at hk
      rw [if_neg (by omega), mul_zero]
    · obtain rfl : m = n + 1 := by omega
      rw [if_pos rfl, Finset.sum_eq_single 0]
      · rw [if_pos (by omega)]
        simp [Nat.factorial_succ]
        ring
      · intro k hk' hk
        rw [Finset.mem_range] at hk'
        rw [if_neg (by omega), mul_zero]
      · intro h
        exact absurd (Finset.mem_range.2 (Nat.succ_pos n)) h

lemma norm_sg (b : Bool) : ‖sg b‖ = 1 := by cases b <;> simp [sg]

lemma conj_sg (b : Bool) : conj (sg b) = sg b := by cases b <;> simp [sg]

/-- One-variable Poisson formula for `ξ ↦ ξ^m`. -/
lemma poisson1 (b : ℂ) (hb : ‖b‖ < 1) (m : ℕ) :
    Real.circleAverage (fun ξ : ℂ => ((ξ + b) / (ξ - b)).re • ξ ^ m) 0 1 = b ^ m := by
  have h := (Differentiable.diffContOnCl (s := Metric.ball (0 : ℂ) 1)
    (f := fun ξ : ℂ => ξ ^ m) (by fun_prop)).circleAverage_re_herglotzRieszKernel_smul'
    (w := b) (c := 0) (by simpa using hb)
  simpa using h

lemma kernel_eq (ξ b : ℂ) (hξ : ‖ξ‖ = 1) (hb : ‖b‖ < 1) :
    ((1 + ξ * conj b) / (1 - ξ * conj b)).re = ((ξ + b) / (ξ - b)).re := by
  have hξ' : ξ * conj ξ = 1 := by
    rw [mul_conj, normSq_eq_norm_sq, hξ]; simp
  have h1 : ξ - b ≠ 0 := by
    intro h
    rw [sub_eq_zero] at h
    rw [h] at hξ; linarith
  have h2 : 1 - conj ξ * b ≠ 0 := by
    intro h
    rw [sub_eq_zero] at h
    have : ‖conj ξ * b‖ = ‖b‖ := by rw [norm_mul, RCLike.norm_conj, hξ, one_mul]
    rw [← h] at this; simp at this; linarith
  have : (ξ + b) / (ξ - b) = conj ((1 + ξ * conj b) / (1 - ξ * conj b)) := by
    rw [map_div₀, map_add, map_sub, map_one, map_mul, conj_conj, div_eq_div_iff h1 h2]
    linear_combination (-2 * b) * hξ'
  rw [this, conj_re]


open OMA.S_mo_224877

/-- The radius `1/(n+1)`. -/
noncomputable def rr (n : ℕ) : ℝ := 1 / (n + 1)

lemma rr_pos (n : ℕ) : 0 < rr n := by unfold rr; positivity

lemma n_rr_lt (n : ℕ) : (n : ℝ) * rr n < 1 := by
  unfold rr; rw [mul_one_div, div_lt_one (by positivity)]; linarith

/-- The circle `θ ↦ r e^{iθ} ε` in direction of the sign vector `ε`. -/
noncomputable def gam (n : ℕ) (s : Fin n → Bool) (θ : ℝ) : Fin n → ℂ :=
  fun i => (rr n : ℂ) * circleMap 0 1 θ * sg (s i)

/-- Normalized Lebesgue measure on `(0, 2π]`. -/
noncomputable def nu : Measure ℝ :=
  ENNReal.ofReal (2 * Real.pi)⁻¹ • volume.restrict (Set.Ioc 0 (2 * Real.pi))

/-- The closed polydisc of radius `r`. -/
def B (n : ℕ) : Set (Fin n → ℂ) := Set.univ.pi fun _ => Metric.closedBall (0 : ℂ) (rr n)

lemma measurable_gam (n : ℕ) (s : Fin n → Bool) : Measurable (gam n s) := by
  apply Continuous.measurable
  unfold gam
  fun_prop

lemma gam_mem (n : ℕ) (s : Fin n → Bool) (θ : ℝ) : gam n s θ ∈ B n := by
  intro i _
  simp [gam, norm_sg, abs_of_pos (rr_pos n)]

lemma measurableSet_B (n : ℕ) : MeasurableSet (B n) :=
  MeasurableSet.univ_pi fun _ => Metric.isClosed_closedBall.measurableSet

lemma nu_univ : nu Set.univ = 1 := by
  simp only [nu, Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    Real.volume_Ioc, sub_zero, smul_eq_mul]
  rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one]

lemma comp_univ (n : ℕ) (s : Fin n → Bool) : nu.map (gam n s) Set.univ = 1 := by
  rw [Measure.map_apply (measurable_gam n s) MeasurableSet.univ, Set.preimage_univ, nu_univ]

lemma comp_null (n : ℕ) (s : Fin n → Bool) : nu.map (gam n s) (B n)ᶜ = 0 := by
  rw [Measure.map_apply (measurable_gam n s) (measurableSet_B n).compl]
  have : gam n s ⁻¹' (B n)ᶜ = ∅ := by
    ext θ; simp [gam_mem n s θ]
  rw [this, measure_empty]

instance (n : ℕ) (s : Fin n → Bool) : IsFiniteMeasure (nu.map (gam n s)) :=
  ⟨by rw [comp_univ]; exact ENNReal.one_lt_top⟩

/-- The measure `μ`: average over sign vectors `ε` of the uniform measure on the circle
`θ ↦ r e^{iθ} ε`. -/
noncomputable def mu (n : ℕ) : Measure (Fin n → ℂ) :=
  ∑ s : Fin n → Bool, ((2 : ENNReal) ^ n)⁻¹ • nu.map (gam n s)

/-- The constant `C = 1 / (r^{2n} n!)`. -/
noncomputable def CC (n : ℕ) : ℂ := ((rr n : ℂ) ^ (2 * n) * (n.factorial : ℂ))⁻¹

/-- The function `q(ζ) = C ζ₁ ⋯ ζₙ`. -/
noncomputable def qq (n : ℕ) (ζ : Fin n → ℂ) : ℂ := CC n * ∏ i, ζ i

lemma mu_univ (n : ℕ) : mu n Set.univ = 1 := by
  simp only [mu, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, comp_univ,
    smul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul]
  push_cast
  exact ENNReal.mul_inv_cancel (by simp) (by simp)

lemma mu_null (n : ℕ) : mu n (B n)ᶜ = 0 := by
  simp [mu, comp_null]

lemma herm_bound (n : ℕ) (ζ z : Fin n → ℂ) (hζ : ζ ∈ B n) (hz : z ∈ polydisc n) :
    ‖herm n ζ z‖ < 1 := by
  unfold herm
  calc ‖∑ i, ζ i * conj (z i)‖ ≤ ∑ i, ‖ζ i * conj (z i)‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin n, rr n := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_mul, RCLike.norm_conj]
        have h1 : ‖ζ i‖ ≤ rr n := by simpa using hζ i (Set.mem_univ i)
        have h2 : ‖z i‖ ≤ 1 := hz i
        nlinarith [norm_nonneg (ζ i), norm_nonneg (z i)]
    _ = n * rr n := by simp
    _ < 1 := n_rr_lt n

lemma integrable_of_null (n : ℕ) (z : Fin n → ℂ) (hz : z ∈ polydisc n)
    (ρ : Measure (Fin n → ℂ)) [IsFiniteMeasure ρ] (hρ : ρ (B n)ᶜ = 0) :
    Integrable (integrand n (qq n) z) ρ := by
  have hden : ∀ ζ ∈ B n, 1 - herm n ζ z ≠ 0 := by
    intro ζ hζ h
    have := herm_bound n ζ z hζ hz
    rw [← sub_eq_zero.1 h] at this; simp at this
  have hcont : ContinuousOn (integrand n (qq n) z) (B n) := by
    unfold integrand
    apply ContinuousOn.mul (by unfold qq; fun_prop)
    apply Complex.continuous_ofReal.comp_continuousOn
    apply Complex.continuous_re.comp_continuousOn
    apply ContinuousOn.div (by unfold herm; fun_prop) (by unfold herm; fun_prop) hden
  have hB : IntegrableOn (integrand n (qq n) z) (B n) ρ :=
    hcont.integrableOn_compact (isCompact_univ_pi fun _ => isCompact_closedBall _ _)
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff]; exact hρ)] at hB


lemma integral_comp (n : ℕ) (z : Fin n → ℂ) (hz : z ∈ polydisc n) (s : Fin n → Bool) :
    ∫ ζ, integrand n (qq n) z ζ ∂(nu.map (gam n s)) =
      CC n * (rr n : ℂ) ^ n * (∏ i, sg (s i)) * (∑ i, (rr n : ℂ) * sg (s i) * z i) ^ n := by
  rw [integral_map (measurable_gam n s).aemeasurable
    (integrable_of_null n z hz _ (comp_null n s)).aestronglyMeasurable]
  rw [nu, integral_smul_measure, ← intervalIntegral.integral_of_le (by positivity),
    ENNReal.toReal_ofReal (by positivity)]
  change Real.circleAverage
    (fun ξ => integrand n (qq n) z (fun i => (rr n : ℂ) * ξ * sg (s i))) 0 1 = _
  set b := ∑ i, (rr n : ℂ) * sg (s i) * z i with hbdef
  have hb : ‖b‖ < 1 := by
    calc ‖b‖ ≤ ∑ i, ‖(rr n : ℂ) * sg (s i) * z i‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin n, rr n := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [norm_mul, norm_mul, norm_sg, Complex.norm_real, Real.norm_of_nonneg (rr_pos n).le]
          have h2 : ‖z i‖ ≤ 1 := hz i
          nlinarith [rr_pos n]
      _ = n * rr n := by simp
      _ < 1 := n_rr_lt n
  rw [Real.circleAverage_congr_sphere (f₂ := fun ξ => (CC n * (rr n : ℂ) ^ n *
    ∏ i, sg (s i)) • (((ξ + b) / (ξ - b)).re • ξ ^ n))]
  · rw [Real.circleAverage_fun_smul, poisson1 b hb, smul_eq_mul]
  · intro ξ hξ
    have hξ' : ‖ξ‖ = 1 := by simpa using hξ
    have hh : herm n (fun i => (rr n : ℂ) * ξ * sg (s i)) z = ξ * conj b := by
      unfold herm
      rw [hbdef, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [map_mul, conj_sg, Complex.conj_ofReal]
      ring
    simp only [integrand, qq]
    rw [hh, kernel_eq ξ b hξ' hb, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      Complex.real_smul]
    ring

lemma B_sub (n : ℕ) : B n ⊆ lOneBall n := by
  intro ζ hζ
  show ∑ i, ‖ζ i‖ ≤ 1
  calc ∑ i, ‖ζ i‖ ≤ ∑ _i : Fin n, rr n :=
        Finset.sum_le_sum fun i _ => by simpa using hζ i (Set.mem_univ i)
    _ = n * rr n := by simp
    _ ≤ 1 := (n_rr_lt n).le

lemma isPowerSeries (n : ℕ) : IsPowerSeriesOn n (qq n) := by
  classical
  refine ⟨fun p => if p = (fun _ => 1, fun _ => 0) then CC n else 0, fun ζ _ => ⟨?_, ?_⟩⟩
  · apply summable_of_ne_finset_zero (s := {((fun _ => 1, fun _ => 0) :
      (Fin n → ℕ) × (Fin n → ℕ))})
    intro p hp
    rw [Finset.mem_singleton] at hp
    simp [hp]
  · rw [tsum_eq_single ((fun _ => 1, fun _ => 0) : (Fin n → ℕ) × (Fin n → ℕ))]
    · simp [qq, monomial]
    · intro p hp
      simp [hp]

end OMA.P_mo_224877

open OMA.S_mo_224877 OMA.P_mo_224877 in
theorem OMA.solution : type_of% @OMA.S_mo_224877.main := by
  intro n
  have : MeasureTheory.IsProbabilityMeasure (mu n) := ⟨mu_univ n⟩
  refine ⟨mu n, inferInstance,
    MeasureTheory.measure_mono_null (Set.compl_subset_compl.2 (B_sub n)) (mu_null n),
    qq n, isPowerSeries n, fun z hz => ⟨?_, integrable_of_null n z hz _ (mu_null n), ?_⟩⟩
  · rw [MeasureTheory.ae_iff]
    refine MeasureTheory.measure_mono_null ?_ (mu_null n)
    intro ζ hζ hB
    have := herm_bound n ζ z hB hz
    simp only [Set.mem_ofPred_eq, not_not] at hζ
    rw [hζ] at this; simp at this
  · unfold transform
    rw [mu, MeasureTheory.integral_finsetSum_measure (fun s _ =>
      (integrable_of_null n z hz _ (comp_null n s)).smul_measure (by simp))]
    simp_rw [MeasureTheory.integral_smul_measure, integral_comp n z hz]
    have hpow : ∀ s : Fin n → Bool, (∑ i, (rr n : ℂ) * sg (s i) * z i) ^ n =
        (rr n : ℂ) ^ n * (∑ i, sg (s i) * z i) ^ n := by
      intro s
      rw [← mul_pow, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    simp_rw [hpow]
    have hsum := polar n z n le_rfl
    rw [if_pos rfl] at hsum
    calc ∑ s : Fin n → Bool, ((2 : ENNReal) ^ n)⁻¹.toReal •
          (CC n * (rr n : ℂ) ^ n * (∏ i, sg (s i)) * ((rr n : ℂ) ^ n * (∑ i, sg (s i) * z i) ^ n))
        = ((2 : ℂ) ^ n)⁻¹ * (CC n * (rr n : ℂ) ^ n * (rr n : ℂ) ^ n) *
            ∑ s : Fin n → Bool, (∏ i, sg (s i)) * (∑ i, sg (s i) * z i) ^ n := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat, Complex.real_smul]
          push_cast
          ring
      _ = ∏ i, z i := by
          rw [hsum, CC]
          have hr : (rr n : ℂ) ≠ 0 := by exact_mod_cast (rr_pos n).ne'
          have hf : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
          field_simp
          ring
