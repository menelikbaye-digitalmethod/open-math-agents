import OMAStatements.S_mo_131165
import Mathlib

open OMA.S_mo_131165 MeasureTheory Set

private lemma schwinger_1d {a α : ℝ} (ha : 0 < a) (hα : 0 < α) :
    IntegrableOn (fun t : ℝ => Real.exp (-(a * t)) * t ^ (α - 1)) (Ioi 0) ∧
    ∫ t in Ioi (0 : ℝ), Real.exp (-(a * t)) * t ^ (α - 1) = a ^ (-α) * Real.Gamma α := by
  have hG : IntegrableOn (fun u : ℝ => Real.exp (-u) * u ^ (α - 1)) (Ioi 0) :=
    Real.GammaIntegral_convergent hα
  have hcomp : IntegrableOn (fun t : ℝ => Real.exp (-(a * t)) * (a * t) ^ (α - 1)) (Ioi 0) := by
    have h1 := (integrableOn_Ioi_comp_mul_left_iff
      (fun u : ℝ => Real.exp (-u) * u ^ (α - 1)) 0 ha).mpr (by simpa using hG)
    exact h1
  have hpow_ne : a ^ (α - 1) ≠ 0 := (Real.rpow_pos_of_pos ha _).ne'
  have heq : ∀ t ∈ Ioi (0 : ℝ),
      Real.exp (-(a * t)) * t ^ (α - 1) =
        (a ^ (α - 1))⁻¹ * (Real.exp (-(a * t)) * (a * t) ^ (α - 1)) := by
    intro t ht
    rw [Real.mul_rpow ha.le (le_of_lt ht)]
    field_simp [hpow_ne]
  have hint : IntegrableOn (fun t : ℝ => Real.exp (-(a * t)) * t ^ (α - 1)) (Ioi 0) :=
    IntegrableOn.congr_fun (hcomp.const_mul (a ^ (α - 1))⁻¹)
      (fun t ht => (heq t ht).symm) measurableSet_Ioi
  refine ⟨hint, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul]
  have hscale : ∫ t in Ioi (0 : ℝ), Real.exp (-(a * t)) * (a * t) ^ (α - 1) =
      a⁻¹ * ∫ u in Ioi (0 : ℝ), Real.exp (-u) * u ^ (α - 1) := by
    have := integral_comp_mul_left_Ioi (fun u : ℝ => Real.exp (-u) * u ^ (α - 1)) 0 ha
    simpa [smul_eq_mul] using this
  rw [hscale, ← Real.Gamma_eq_integral hα]
  have hpow : (a ^ (α - 1))⁻¹ * a⁻¹ = a ^ (-α) := by
    rw [Real.rpow_sub ha, Real.rpow_one, Real.rpow_neg ha.le]
    field_simp [ha.ne', (Real.rpow_pos_of_pos ha α).ne']
  calc (a ^ (α - 1))⁻¹ * (a⁻¹ * Real.Gamma α)
      = ((a ^ (α - 1))⁻¹ * a⁻¹) * Real.Gamma α := by ring
    _ = a ^ (-α) * Real.Gamma α := by rw [hpow]

private lemma schwinger_prod {n : ℕ} {a α : Fin n → ℝ}
    (ha : ∀ i, 0 < a i) (hα : ∀ i, 0 < α i) :
    ENNReal.ofReal (∏ i : Fin n, a i ^ (-α i) * Real.Gamma (α i)) =
      ∫⁻ t : Fin n → ℝ in Set.univ.pi (fun _ => Ioi (0 : ℝ)),
        ENNReal.ofReal (∏ i : Fin n, (Real.exp (-(a i * t i)) * t i ^ (α i - 1))) := by
  have hmeas : (volume : Measure (Fin n → ℝ)).restrict (Set.univ.pi (fun _ => Ioi (0 : ℝ))) =
      Measure.pi (fun _ : Fin n => (volume : Measure ℝ).restrict (Ioi (0 : ℝ))) := by
    rw [volume_pi, Measure.restrict_pi_pi]
  rw [hmeas]
  have hint : Integrable
      (fun t : Fin n → ℝ => ∏ i : Fin n, (Real.exp (-(a i * t i)) * t i ^ (α i - 1)))
      (Measure.pi (fun _ : Fin n => (volume : Measure ℝ).restrict (Ioi (0 : ℝ)))) :=
    Integrable.fintype_prod (fun i => (schwinger_1d (ha i) (hα i)).1)
  have hnn : 0 ≤ᵐ[Measure.pi (fun _ : Fin n => (volume : Measure ℝ).restrict (Ioi (0 : ℝ)))]
      (fun t : Fin n → ℝ => ∏ i : Fin n, (Real.exp (-(a i * t i)) * t i ^ (α i - 1))) := by
    rw [← hmeas]
    filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_Ioi)] with t ht
    exact Finset.prod_nonneg fun i _ =>
      mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (le_of_lt (ht i (mem_univ i))) _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
  congr 1
  have hprod := integral_fintype_prod_eq_prod
    (μ := fun _ : Fin n => (volume : Measure ℝ).restrict (Ioi (0 : ℝ)))
    (fun i (t : ℝ) => Real.exp (-(a i * t)) * t ^ (α i - 1))
  rw [hprod]
  exact Finset.prod_congr rfl fun i _ => (schwinger_1d (ha i) (hα i)).2.symm

private lemma complete_square_1d {n : ℕ} (t x : Fin n → ℝ) (q : ℝ) (hS : ∑ i, t i ≠ 0) :
    ∑ i : Fin n, t i * (q - x i) ^ 2 =
      (∑ i, t i) * (q - (∑ i, t i)⁻¹ * ∑ i, t i * x i) ^ 2 +
      (∑ i : Fin n, ∑ j : Fin n, t i * t j * (x i - x j) ^ 2) / (2 * ∑ i, t i) := by
  set S := ∑ i : Fin n, t i
  set M := ∑ i : Fin n, t i * x i
  set Q2 := ∑ i : Fin n, t i * (x i) ^ 2
  have hlhs : ∑ i : Fin n, t i * (q - x i) ^ 2 = S * q ^ 2 - 2 * q * M + Q2 := by
    have h1 : ∀ i : Fin n, t i * (q - x i) ^ 2 =
        t i * q ^ 2 - 2 * q * (t i * x i) + t i * (x i) ^ 2 := fun i => by ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum]
    rfl
  have hdbl : ∑ i : Fin n, ∑ j : Fin n, t i * t j * (x i - x j) ^ 2 =
      2 * S * Q2 - 2 * M ^ 2 := by
    have h1 : ∀ i j : Fin n, t i * t j * (x i - x j) ^ 2 =
        (t i * (x i) ^ 2) * t j + t i * (t j * (x j) ^ 2) - 2 * ((t i * x i) * (t j * x j)) :=
      fun i j => by ring
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul]
    change Q2 * S + S * Q2 - 2 * (M * M) = 2 * S * Q2 - 2 * M ^ 2
    ring
  rw [hlhs, hdbl]
  field_simp [hS]
  ring

private lemma complete_square {d n : ℕ} (t : Fin n → ℝ) (hS : 0 < ∑ i, t i)
    (q : EuclideanSpace ℝ (Fin d)) (k : Fin n → EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin n, t i * ‖q - k i‖ ^ 2 =
      (∑ i, t i) * ‖q - (∑ i, t i)⁻¹ • ∑ i, t i • k i‖ ^ 2 +
      (∑ i : Fin n, ∑ j : Fin n, t i * t j * ‖k i - k j‖ ^ 2) / (2 * ∑ i, t i) := by
  have hcoord : ∀ c : Fin d,
      (q - (∑ i, t i)⁻¹ • ∑ i, t i • k i) c =
        q c - (∑ i, t i)⁻¹ * ∑ i, t i * k i c := by
    intro c
    simp [PiLp.sub_apply, PiLp.smul_apply, Finset.sum_apply, smul_eq_mul]
  have hlhs : ∑ i : Fin n, t i * ‖q - k i‖ ^ 2 =
      ∑ c : Fin d, ∑ i : Fin n, t i * (q c - k i c) ^ 2 := by
    simp_rw [EuclideanSpace.real_norm_sq_eq, PiLp.sub_apply, Finset.mul_sum]
    exact Finset.sum_comm
  have hrhs1 : (∑ i, t i) * ‖q - (∑ i, t i)⁻¹ • ∑ i, t i • k i‖ ^ 2 =
      ∑ c : Fin d, (∑ i, t i) * (q c - (∑ i, t i)⁻¹ * ∑ i, t i * k i c) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by rw [hcoord c]
  have hrhs2 : (∑ i : Fin n, ∑ j : Fin n, t i * t j * ‖k i - k j‖ ^ 2) / (2 * ∑ i, t i) =
      ∑ c : Fin d, (∑ i : Fin n, ∑ j : Fin n, t i * t j * (k i c - k j c) ^ 2) /
        (2 * ∑ i, t i) := by
    rw [← Finset.sum_div]
    congr 1
    simp_rw [EuclideanSpace.real_norm_sq_eq, PiLp.sub_apply, Finset.mul_sum]
    trans (∑ i : Fin n, ∑ c : Fin d, ∑ j : Fin n, t i * t j * (k i c - k j c) ^ 2)
    · exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    · exact Finset.sum_comm
  rw [hlhs, hrhs1, hrhs2, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun c _ => complete_square_1d t (fun i => k i c) (q c) hS.ne'

private lemma gaussian_euclidean {d : ℕ} {S : ℝ} (hS : 0 < S)
    (μ₀ : EuclideanSpace ℝ (Fin d)) :
    ∫⁻ q : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (Real.exp (-S * ‖q - μ₀‖ ^ 2)) =
      ENNReal.ofReal (Real.pi ^ ((d : ℝ) / 2) * S ^ (-(d : ℝ) / 2)) := by
  have hshift :
      ∫⁻ q : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (Real.exp (-S * ‖q - μ₀‖ ^ 2)) =
        ∫⁻ q : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (Real.exp (-S * ‖q‖ ^ 2)) := by
    have := lintegral_add_right_eq_self (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (fun q : EuclideanSpace ℝ (Fin d) => ENNReal.ofReal (Real.exp (-S * ‖q‖ ^ 2))) (-μ₀)
    simpa [sub_eq_add_neg] using this
  rw [hshift]
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin d)
  have htoPi :
      ∫⁻ q : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (Real.exp (-S * ‖q‖ ^ 2)) =
        ∫⁻ x : Fin d → ℝ, ENNReal.ofReal (∏ c : Fin d, Real.exp (-S * (x c) ^ 2)) := by
    have h1 := hmp.lintegral_comp_emb (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding
      (fun x : Fin d → ℝ => ENNReal.ofReal (∏ c : Fin d, Real.exp (-S * (x c) ^ 2)))
    rw [← h1]
    congr 1
    ext q
    congr 1
    rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum, Real.exp_sum]
    rfl
  rw [htoPi]
  have hint : Integrable (fun x : Fin d → ℝ => ∏ c : Fin d, Real.exp (-S * (x c) ^ 2)) volume := by
    rw [volume_pi]
    exact Integrable.fintype_prod (fun _ => integrable_exp_neg_mul_sq hS)
  have hnn : 0 ≤ᵐ[volume] (fun x : Fin d → ℝ => ∏ c : Fin d, Real.exp (-S * (x c) ^ 2)) :=
    Filter.Eventually.of_forall fun x => Finset.prod_nonneg fun c _ => (Real.exp_pos _).le
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
  congr 1
  have hprod := integral_fintype_prod_volume_eq_pow (ι := Fin d)
    (fun x : ℝ => Real.exp (-S * x ^ 2))
  rw [hprod, Fintype.card_fin, integral_gaussian]
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg Real.pi_pos.le hS.le)]
  rw [Real.div_rpow Real.pi_pos.le hS.le, div_eq_mul_inv, ← Real.rpow_neg hS.le]
  ring_nf

private lemma multiFactor_schwinger (d n : ℕ) (hd : 0 < d) (hn : 0 < n)
    (ν : Fin n → ℝ) (hν : ∀ i, 0 < ν i) (k : Fin n → EuclideanSpace ℝ (Fin d)) :
    multiFactorIntegral ν k =
      ENNReal.ofReal (Real.pi ^ ((d : ℝ) / 2) / ∏ i : Fin n, Real.Gamma (ν i / 2)) *
      ∫⁻ t : Fin n → ℝ in Set.univ.pi (fun _ => Set.Ioi (0 : ℝ)),
        ENNReal.ofReal (
          (∏ i : Fin n, t i ^ (ν i / 2 - 1)) *
          (∑ i : Fin n, t i) ^ (-(d : ℝ) / 2) *
          Real.exp (-(∑ i : Fin n, ∑ j : Fin n, t i * t j * ‖k i - k j‖ ^ 2) /
            (2 * ∑ i : Fin n, t i))) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := by
    refine ⟨0, WithLp.toLp 2 (fun _ : Fin d => (1 : ℝ)), ?_⟩
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin d) => v ⟨0, hd⟩) h
    simp at h0
  set G : ℝ := ∏ i : Fin n, Real.Gamma (ν i / 2)
  have hG_pos : 0 < G := Finset.prod_pos fun i _ => Real.Gamma_pos_of_pos (half_pos (hν i))
  set μt : Measure (Fin n → ℝ) := volume.restrict (Set.univ.pi (fun _ => Set.Ioi (0 : ℝ)))
  have hae_ne : ∀ᵐ q : EuclideanSpace ℝ (Fin d) ∂volume, ∀ i : Fin n, q ≠ k i := by
    rw [ae_all_iff]
    intro i
    change volume ({q : EuclideanSpace ℝ (Fin d) | ¬ q ≠ k i}) = 0
    simp only [not_not]
    exact measure_singleton (k i)
  have hmul : ENNReal.ofReal G * multiFactorIntegral ν k =
      ∫⁻ q : EuclideanSpace ℝ (Fin d),
        ∫⁻ t : Fin n → ℝ,
          ENNReal.ofReal (∏ i : Fin n, (Real.exp (-(‖q - k i‖ ^ 2 * t i)) * t i ^ (ν i / 2 - 1)))
        ∂μt := by
    rw [multiFactorIntegral, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr_ae ?_
    filter_upwards [hae_ne] with q hq
    have ha : ∀ i : Fin n, 0 < ‖q - k i‖ ^ 2 := fun i =>
      sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hq i)))
    have hα : ∀ i : Fin n, 0 < ν i / 2 := fun i => half_pos (hν i)
    have hsp := schwinger_prod ha hα
    rw [← hsp, ← ENNReal.ofReal_mul hG_pos.le]
    congr 1
    rw [Finset.prod_mul_distrib, mul_comm G]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    have hnorm : 0 < ‖q - k i‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hq i))
    rw [show ‖q - k i‖ ^ 2 = ‖q - k i‖ ^ (2 : ℝ) by norm_cast]
    rw [← Real.rpow_mul hnorm.le]
    congr 1
    ring
  have hmeas_uncurry : Measurable
      (Function.uncurry fun (q : EuclideanSpace ℝ (Fin d)) (t : Fin n → ℝ) =>
        ENNReal.ofReal (∏ i : Fin n, (Real.exp (-(‖q - k i‖ ^ 2 * t i)) * t i ^ (ν i / 2 - 1)))) := by
    unfold Function.uncurry
    fun_prop
  rw [lintegral_lintegral_swap hmeas_uncurry.aemeasurable] at hmul
  have hinner :
      (∫⁻ t : Fin n → ℝ,
        (∫⁻ q : EuclideanSpace ℝ (Fin d),
          ENNReal.ofReal (∏ i : Fin n, (Real.exp (-(‖q - k i‖ ^ 2 * t i)) * t i ^ (ν i / 2 - 1))))
        ∂μt) =
      ENNReal.ofReal (Real.pi ^ ((d : ℝ) / 2)) *
      ∫⁻ t : Fin n → ℝ,
        ENNReal.ofReal (
          (∏ i : Fin n, t i ^ (ν i / 2 - 1)) *
          (∑ i : Fin n, t i) ^ (-(d : ℝ) / 2) *
          Real.exp (-(∑ i : Fin n, ∑ j : Fin n, t i * t j * ‖k i - k j‖ ^ 2) /
            (2 * ∑ i : Fin n, t i))) ∂μt := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_Ioi)] with t ht
    have ht_pos : ∀ i : Fin n, 0 < t i := fun i => ht i (mem_univ i)
    have hS : 0 < ∑ i : Fin n, t i :=
      Finset.sum_pos (fun i _ => ht_pos i) Finset.univ_nonempty
    set S := ∑ i : Fin n, t i
    set μ₀ : EuclideanSpace ℝ (Fin d) := S⁻¹ • ∑ i : Fin n, t i • k i
    set C : ℝ := (∑ i : Fin n, ∑ j : Fin n, t i * t j * ‖k i - k j‖ ^ 2) / (2 * S)
    set P : ℝ := ∏ i : Fin n, t i ^ (ν i / 2 - 1)
    have hP_nn : 0 ≤ P := Finset.prod_nonneg fun i _ => Real.rpow_nonneg (ht_pos i).le _
    have hrew : ∀ q : EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal (∏ i : Fin n, (Real.exp (-(‖q - k i‖ ^ 2 * t i)) * t i ^ (ν i / 2 - 1))) =
          ENNReal.ofReal (P * Real.exp (-C)) *
            ENNReal.ofReal (Real.exp (-S * ‖q - μ₀‖ ^ 2)) := by
      intro q
      rw [← ENNReal.ofReal_mul (mul_nonneg hP_nn (Real.exp_pos _).le)]
      congr 1
      rw [Finset.prod_mul_distrib, ← Real.exp_sum, mul_comm _ P, mul_assoc, ← Real.exp_add]
      congr 2
      have hcs := complete_square t hS q k
      have hsum : ∑ i : Fin n, -(‖q - k i‖ ^ 2 * t i) = -(∑ i : Fin n, t i * ‖q - k i‖ ^ 2) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hsum, hcs]
      ring
    simp_rw [hrew]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, gaussian_euclidean hS μ₀]
    rw [← ENNReal.ofReal_mul (mul_nonneg hP_nn (Real.exp_pos _).le),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg Real.pi_pos.le _)]
    congr 1
    have hC_neg : -C = -(∑ i : Fin n, ∑ j : Fin n, t i * t j * ‖k i - k j‖ ^ 2) / (2 * S) := by
      simp only [C, neg_div]
    rw [hC_neg]
    ring
  rw [hinner] at hmul
  have hG_ne0 : ENNReal.ofReal G ≠ 0 := (ENNReal.ofReal_pos.mpr hG_pos).ne'
  have hG_neTop : ENNReal.ofReal G ≠ ⊤ := ENNReal.ofReal_ne_top
  calc multiFactorIntegral ν k
      = (ENNReal.ofReal G)⁻¹ * (ENNReal.ofReal G * multiFactorIntegral ν k) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hG_ne0 hG_neTop, one_mul]
    _ = (ENNReal.ofReal G)⁻¹ *
          (ENNReal.ofReal (Real.pi ^ ((d : ℝ) / 2)) *
            ∫⁻ t : Fin n → ℝ in Set.univ.pi (fun _ => Set.Ioi (0 : ℝ)),
              ENNReal.ofReal (
                (∏ i : Fin n, t i ^ (ν i / 2 - 1)) *
                (∑ i : Fin n, t i) ^ (-(d : ℝ) / 2) *
                Real.exp (-(∑ i : Fin n, ∑ j : Fin n, t i * t j * ‖k i - k j‖ ^ 2) /
                  (2 * ∑ i : Fin n, t i)))) := by rw [hmul]
    _ = ((ENNReal.ofReal G)⁻¹ * ENNReal.ofReal (Real.pi ^ ((d : ℝ) / 2))) *
          ∫⁻ t : Fin n → ℝ in Set.univ.pi (fun _ => Set.Ioi (0 : ℝ)),
            ENNReal.ofReal (
              (∏ i : Fin n, t i ^ (ν i / 2 - 1)) *
              (∑ i : Fin n, t i) ^ (-(d : ℝ) / 2) *
              Real.exp (-(∑ i : Fin n, ∑ j : Fin n, t i * t j * ‖k i - k j‖ ^ 2) /
                (2 * ∑ i : Fin n, t i))) := by rw [mul_assoc]
    _ = ENNReal.ofReal (Real.pi ^ ((d : ℝ) / 2) / G) *
          ∫⁻ t : Fin n → ℝ in Set.univ.pi (fun _ => Set.Ioi (0 : ℝ)),
            ENNReal.ofReal (
              (∏ i : Fin n, t i ^ (ν i / 2 - 1)) *
              (∑ i : Fin n, t i) ^ (-(d : ℝ) / 2) *
              Real.exp (-(∑ i : Fin n, ∑ j : Fin n, t i * t j * ‖k i - k j‖ ^ 2) /
                (2 * ∑ i : Fin n, t i))) := by
          congr 1
          rw [← ENNReal.ofReal_inv_of_pos hG_pos,
            ← ENNReal.ofReal_mul (inv_nonneg.mpr hG_pos.le), inv_mul_eq_div]

private lemma threeFactor_symm (d : ℕ) (ν₁ ν₂ ν₃ : ℝ)
    (k₁ k₂ : EuclideanSpace ℝ (Fin d)) :
    threeFactorIntegral ν₁ ν₂ ν₃ k₁ k₂ 1 1 =
      threeFactorIntegral ν₁ ν₂ ν₃ k₁ k₂ (-1) (-1) ∧
    threeFactorIntegral ν₁ ν₂ ν₃ k₁ k₂ 1 (-1) =
      threeFactorIntegral ν₁ ν₂ ν₃ k₁ k₂ (-1) 1 := by
  have hflip : ∀ s₁ s₂ : ℝ,
      threeFactorIntegral ν₁ ν₂ ν₃ k₁ k₂ s₁ s₂ =
        threeFactorIntegral ν₁ ν₂ ν₃ k₁ k₂ (-s₁) (-s₂) := by
    intro s₁ s₂
    unfold threeFactorIntegral
    rw [← lintegral_neg_eq_self]
    congr 1
    ext q
    have h1 : ‖-q + s₁ • k₁‖ = ‖q + (-s₁) • k₁‖ := by
      rw [← norm_neg (-q + s₁ • k₁)]
      congr 1
      simp [neg_smul, add_comm]
    have h2 : ‖-q + s₂ • k₂‖ = ‖q + (-s₂) • k₂‖ := by
      rw [← norm_neg (-q + s₂ • k₂)]
      congr 1
      simp [neg_smul, add_comm]
    rw [norm_neg, h1, h2]
  exact ⟨hflip 1 1, by simpa using hflip 1 (-1)⟩

private lemma integrable_abs_sub_rpow_Icc (c : ℝ) :
    IntegrableOn (fun x : ℝ => |x - c| ^ (-(1 / 2 : ℝ))) (Icc (-3) 3) := by
  have hmp_sub : MeasurePreserving (fun x : ℝ => x - c) volume volume :=
    measurePreserving_sub_right volume c
  have hsub_iff :
      IntegrableOn (fun x : ℝ => |x - c| ^ (-(1 / 2 : ℝ))) (Icc (-3) 3) ↔
        IntegrableOn (fun y : ℝ => |y| ^ (-(1 / 2 : ℝ))) (Icc (-3 - c) (3 - c)) := by
    have hpre : (fun x : ℝ => x - c) ⁻¹' Icc (-3 - c) (3 - c) = Icc (-3) 3 := by
      ext x; simp only [mem_preimage, mem_Icc]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    rw [← hpre]
    exact (hmp_sub.integrableOn_comp_preimage (Homeomorph.subRight c).measurableEmbedding
      (f := fun y : ℝ => |y| ^ (-(1 / 2 : ℝ))) (s := Icc (-3 - c) (3 - c)))
  rw [hsub_iff]
  set M : ℝ := max |(-3 - c)| |3 - c| + 1
  have hM : 0 < M := by positivity
  have hpos : IntegrableOn (fun y : ℝ => |y| ^ (-(1 / 2 : ℝ))) (Ioc 0 M) := by
    have h1 : IntegrableOn (fun y : ℝ => y ^ (-(1 / 2 : ℝ))) (Ioc 0 M) :=
      (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := M) (by norm_num)).1
    exact IntegrableOn.congr_fun h1 (fun y hy => by rw [abs_of_pos hy.1]) measurableSet_Ioc
  have hneg : IntegrableOn (fun y : ℝ => |y| ^ (-(1 / 2 : ℝ))) (Ico (-M) 0) := by
    have hmp_neg : MeasurePreserving (fun y : ℝ => -y) volume volume :=
      Measure.measurePreserving_neg volume
    have hpre : (fun y : ℝ => -y) ⁻¹' Ioc 0 M = Ico (-M) 0 := by
      ext y; simp only [mem_preimage, mem_Ioc, mem_Ico]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    have h1 : IntegrableOn (fun y : ℝ => |-y| ^ (-(1 / 2 : ℝ))) (Ico (-M) 0) := by
      rw [← hpre]
      exact (hmp_neg.integrableOn_comp_preimage (Homeomorph.neg ℝ).measurableEmbedding
        (f := fun y : ℝ => |y| ^ (-(1 / 2 : ℝ))) (s := Ioc 0 M)).mpr hpos
    simpa [abs_neg] using h1
  have hzero : IntegrableOn (fun y : ℝ => |y| ^ (-(1 / 2 : ℝ))) ({0} : Set ℝ) :=
    integrableOn_singleton (hx := by rw [Real.volume_singleton]; exact ENNReal.zero_lt_top)
  have hsub : Icc (-3 - c) (3 - c) ⊆ Ioc 0 M ∪ Ico (-M) 0 ∪ {0} := by
    intro y ⟨hy1, hy2⟩
    have hyM1 : -M ≤ y := by
      have : -3 - c ≥ -|(-3 - c)| := neg_abs_le _
      have : |(-3 - c)| ≤ max |(-3 - c)| |3 - c| := le_max_left _ _
      linarith
    have hyM2 : y ≤ M := by
      have : 3 - c ≤ |3 - c| := le_abs_self _
      have : |3 - c| ≤ max |(-3 - c)| |3 - c| := le_max_right _ _
      linarith
    rcases lt_trichotomy y 0 with hlt | rfl | hgt
    · left; right; exact ⟨hyM1, hlt⟩
    · right; rfl
    · left; left; exact ⟨hgt, hyM2⟩
  exact ((hpos.union hneg).union hzero).mono_set hsub

private lemma integrable_threeFactor_1d :
    Integrable (fun x : ℝ => |x| ^ (-(1 / 2 : ℝ)) * |x + 1| ^ (-(1 / 2 : ℝ)) *
      |x + 2| ^ (-(1 / 2 : ℝ))) volume := by
  set f : ℝ → ℝ := fun x => |x| ^ (-(1 / 2 : ℝ)) * |x + 1| ^ (-(1 / 2 : ℝ)) *
    |x + 2| ^ (-(1 / 2 : ℝ))
  have hf_meas : AEStronglyMeasurable f volume := by fun_prop
  have hhalf : (1 / 2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 2 := by
    rw [Real.rpow_neg (by norm_num), one_div, Real.inv_rpow (by norm_num), inv_inv]
    have : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    simpa using this
  have hIcc : IntegrableOn f (Icc (-3) 3) := by
    have hg : IntegrableOn
        (fun x : ℝ => (8 : ℝ) + 4 * |x - 0| ^ (-(1 / 2 : ℝ)) +
          4 * |x - (-1)| ^ (-(1 / 2 : ℝ)) + 4 * |x - (-2)| ^ (-(1 / 2 : ℝ)))
        (Icc (-3) 3) := by
      exact (((integrableOn_const (hs := measure_Icc_lt_top.ne)).add
        ((integrable_abs_sub_rpow_Icc 0).const_mul 4)).add
        ((integrable_abs_sub_rpow_Icc (-1)).const_mul 4)).add
        ((integrable_abs_sub_rpow_Icc (-2)).const_mul 4)
    refine hg.mono' hf_meas.restrict ?_
    filter_upwards with x
    have hf_nn : 0 ≤ f x := by
      exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
        (Real.rpow_nonneg (abs_nonneg _) _)) (Real.rpow_nonneg (abs_nonneg _) _)
    rw [Real.norm_of_nonneg hf_nn]
    have hbound : ∀ u : ℝ, 1 / 2 ≤ u → u ^ (-(1 / 2 : ℝ)) ≤ 2 := fun u hu =>
      (Real.rpow_le_rpow_of_nonpos (by norm_num) hu (by norm_num)).trans hhalf
    have hn0 : 0 ≤ |x - 0| ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (abs_nonneg _) _
    have hn1 : 0 ≤ |x - (-1)| ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (abs_nonneg _) _
    have hn2 : 0 ≤ |x - (-2)| ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (abs_nonneg _) _
    by_cases hx0 : |x| < 1 / 2
    · have hx1 : 1 / 2 ≤ |x + 1| := by
        have := abs_lt.mp hx0; rw [abs_of_nonneg (by linarith)]; linarith
      have hx2 : 1 / 2 ≤ |x + 2| := by
        have := abs_lt.mp hx0; rw [abs_of_nonneg (by linarith)]; linarith
      have h1 := hbound _ hx1
      have h2 := hbound _ hx2
      have hprod : f x ≤ |x| ^ (-(1 / 2 : ℝ)) * 2 * 2 := by
        dsimp only [f]
        have := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (abs_nonneg x) (-(1 / 2 : ℝ)))
        have := mul_le_mul this h2 (Real.rpow_nonneg (abs_nonneg (x + 2)) (-(1 / 2 : ℝ)))
          (mul_nonneg (Real.rpow_nonneg (abs_nonneg x) _) (by norm_num))
        exact this
      simp only [sub_zero] at hn0 ⊢
      linarith
    · by_cases hx1 : |x + 1| < 1 / 2
      · have hx0' : 1 / 2 ≤ |x| := le_of_not_gt hx0
        have hx2 : 1 / 2 ≤ |x + 2| := by
          have := abs_lt.mp hx1; rw [abs_of_nonneg (by linarith)]; linarith
        have h0 := hbound _ hx0'
        have h2 := hbound _ hx2
        have hprod : f x ≤ 2 * |x + 1| ^ (-(1 / 2 : ℝ)) * 2 := by
          dsimp only [f]
          have := mul_le_mul_of_nonneg_right h0 (Real.rpow_nonneg (abs_nonneg (x + 1)) (-(1 / 2 : ℝ)))
          exact mul_le_mul this h2 (Real.rpow_nonneg (abs_nonneg (x + 2)) _)
            (mul_nonneg (by norm_num) (Real.rpow_nonneg (abs_nonneg (x + 1)) _))
        rw [show x - (-1 : ℝ) = x + 1 by ring] at hn1 ⊢
        linarith
      · by_cases hx2 : |x + 2| < 1 / 2
        · have hx0' : 1 / 2 ≤ |x| := le_of_not_gt hx0
          have hx1' : 1 / 2 ≤ |x + 1| := le_of_not_gt hx1
          have h0 := hbound _ hx0'
          have h1 := hbound _ hx1'
          have hprod : f x ≤ 2 * 2 * |x + 2| ^ (-(1 / 2 : ℝ)) := by
            dsimp only [f]
            have := mul_le_mul h0 h1 (Real.rpow_nonneg (abs_nonneg (x + 1)) _) (by norm_num)
            exact mul_le_mul_of_nonneg_right this (Real.rpow_nonneg (abs_nonneg (x + 2)) _)
          rw [show x - (-2 : ℝ) = x + 2 by ring] at hn2 ⊢
          linarith
        · have h0 := hbound _ (le_of_not_gt hx0)
          have h1 := hbound _ (le_of_not_gt hx1)
          have h2 := hbound _ (le_of_not_gt hx2)
          have hprod : f x ≤ 2 * 2 * 2 := by
            dsimp only [f]
            have := mul_le_mul h0 h1 (Real.rpow_nonneg (abs_nonneg (x + 1)) _) (by norm_num)
            exact mul_le_mul this h2 (Real.rpow_nonneg (abs_nonneg (x + 2)) _) (by norm_num)
          linarith
  have hIoi : IntegrableOn f (Ioi 3) := by
    have hg : IntegrableOn (fun x : ℝ => x ^ (-(3 / 2 : ℝ))) (Ioi 3) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)
    refine hg.mono' hf_meas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 < x := by linarith [mem_Ioi.mp hx]
    have hf_nn : 0 ≤ f x := mul_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
      (Real.rpow_nonneg (abs_nonneg _) _)) (Real.rpow_nonneg (abs_nonneg _) _)
    rw [Real.norm_of_nonneg hf_nn]
    have h0 : |x| = x := abs_of_pos hx0
    have h1 : x ≤ |x + 1| := by rw [abs_of_pos (by linarith)]; linarith
    have h2 : x ≤ |x + 2| := by rw [abs_of_pos (by linarith)]; linarith
    have hr1 : |x + 1| ^ (-(1 / 2 : ℝ)) ≤ x ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hx0 h1 (by norm_num)
    have hr2 : |x + 2| ^ (-(1 / 2 : ℝ)) ≤ x ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hx0 h2 (by norm_num)
    have hprod : f x ≤ x ^ (-(1 / 2 : ℝ)) * x ^ (-(1 / 2 : ℝ)) * x ^ (-(1 / 2 : ℝ)) := by
      dsimp only [f]
      rw [h0]
      have h12 := mul_le_mul_of_nonneg_left hr1 (Real.rpow_nonneg hx0.le (-(1 / 2 : ℝ)))
      exact mul_le_mul h12 hr2 (Real.rpow_nonneg (abs_nonneg _) _)
        (mul_nonneg (Real.rpow_nonneg hx0.le _) (Real.rpow_nonneg hx0.le _))
    calc f x ≤ x ^ (-(1 / 2 : ℝ)) * x ^ (-(1 / 2 : ℝ)) * x ^ (-(1 / 2 : ℝ)) := hprod
      _ = x ^ (-(3 / 2 : ℝ)) := by
          rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]; norm_num
  have hIio : IntegrableOn f (Iio (-3)) := by
    have hg : IntegrableOn (fun x : ℝ => (3 : ℝ) * (-x) ^ (-(3 / 2 : ℝ))) (Iio (-3)) := by
      have h1 : IntegrableOn (fun y : ℝ => y ^ (-(3 / 2 : ℝ))) (Ioi 3) :=
        integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)
      have h2 : IntegrableOn (fun x : ℝ => (-x) ^ (-(3 / 2 : ℝ))) (Iio (-3)) := by
        have hmp_neg : MeasurePreserving (fun x : ℝ => -x) volume volume :=
          Measure.measurePreserving_neg volume
        have hpre : (fun x : ℝ => -x) ⁻¹' Ioi (3 : ℝ) = Iio (-3) := by
          ext x; simp only [mem_preimage, mem_Ioi, mem_Iio]; constructor <;> intro h <;> linarith
        rw [← hpre]
        exact (hmp_neg.integrableOn_comp_preimage (Homeomorph.neg ℝ).measurableEmbedding
          (f := fun y : ℝ => y ^ (-(3 / 2 : ℝ))) (s := Ioi 3)).mpr h1
      exact h2.const_mul 3
    refine hg.mono' hf_meas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Iio] with x hx
    have hx3 : x < -3 := mem_Iio.mp hx
    have hnx : 0 < -x := by linarith
    have hf_nn : 0 ≤ f x := mul_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
      (Real.rpow_nonneg (abs_nonneg _) _)) (Real.rpow_nonneg (abs_nonneg _) _)
    rw [Real.norm_of_nonneg hf_nn]
    have h0 : |x| = -x := abs_of_neg (by linarith)
    have h1 : (-x) / 3 ≤ |x + 1| := by rw [abs_of_neg (by linarith)]; linarith
    have h2 : (-x) / 3 ≤ |x + 2| := by rw [abs_of_neg (by linarith)]; linarith
    have hr1 : |x + 1| ^ (-(1 / 2 : ℝ)) ≤ ((-x) / 3) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) h1 (by norm_num)
    have hr2 : |x + 2| ^ (-(1 / 2 : ℝ)) ≤ ((-x) / 3) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) h2 (by norm_num)
    have hprod : f x ≤ (-x) ^ (-(1 / 2 : ℝ)) * ((-x) / 3) ^ (-(1 / 2 : ℝ)) *
        ((-x) / 3) ^ (-(1 / 2 : ℝ)) := by
      dsimp only [f]
      rw [h0]
      have h12 := mul_le_mul_of_nonneg_left hr1 (Real.rpow_nonneg hnx.le (-(1 / 2 : ℝ)))
      exact mul_le_mul h12 hr2 (Real.rpow_nonneg (abs_nonneg _) _)
        (mul_nonneg (Real.rpow_nonneg hnx.le _) (Real.rpow_nonneg (by linarith) _))
    calc f x ≤ (-x) ^ (-(1 / 2 : ℝ)) * ((-x) / 3) ^ (-(1 / 2 : ℝ)) *
          ((-x) / 3) ^ (-(1 / 2 : ℝ)) := hprod
      _ = (-x) ^ (-(1 / 2 : ℝ)) * ((-x) ^ (-(1 / 2 : ℝ)) / (3 : ℝ) ^ (-(1 / 2 : ℝ))) *
          ((-x) ^ (-(1 / 2 : ℝ)) / (3 : ℝ) ^ (-(1 / 2 : ℝ))) := by
          rw [Real.div_rpow hnx.le (by norm_num)]
      _ = ((3 : ℝ) ^ (-(1 / 2 : ℝ)) * (3 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ *
          ((-x) ^ (-(1 / 2 : ℝ)) * (-x) ^ (-(1 / 2 : ℝ)) * (-x) ^ (-(1 / 2 : ℝ))) := by ring
      _ = 3 * (-x) ^ (-(3 / 2 : ℝ)) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3), ← Real.rpow_add hnx,
            ← Real.rpow_add hnx]
          norm_num
  have huniv : Icc (-3 : ℝ) 3 ∪ Ioi 3 ∪ Iio (-3) = univ := by
    ext x
    simp only [mem_union, mem_Icc, mem_Ioi, mem_Iio, mem_univ, iff_true]
    by_cases h1 : x < -3
    · right; exact h1
    · by_cases h2 : 3 < x
      · left; right; exact h2
      · left; left; exact ⟨le_of_not_gt h1, le_of_not_gt h2⟩
  rw [← integrableOn_univ, ← huniv]
  exact (hIcc.union hIoi).union hIio

private lemma threeFactor_asymm :
    ∃ (d : ℕ) (_ : 0 < d) (ν₁ ν₂ ν₃ : ℝ) (_ : 0 < ν₁) (_ : 0 < ν₂) (_ : 0 < ν₃)
      (k₁ k₂ : EuclideanSpace ℝ (Fin d)),
      k₁ ≠ 0 ∧ k₂ ≠ 0 ∧ k₁ ≠ k₂ ∧ k₁ ≠ -k₂ ∧
      threeFactorIntegral ν₁ ν₂ ν₃ k₁ k₂ 1 (-1) <
        threeFactorIntegral ν₁ ν₂ ν₃ k₁ k₂ 1 1 ∧
      threeFactorIntegral ν₁ ν₂ ν₃ k₁ k₂ 1 1 ≠ ⊤ := by
  let k₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 => (1 : ℝ))
  let k₂ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 => (2 : ℝ))
  refine ⟨1, by norm_num, 1 / 2, 1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, k₁, k₂,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; have := congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) h; norm_num [k₁] at this
  · intro h; have := congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) h; norm_num [k₂] at this
  · intro h; have := congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) h; norm_num [k₁, k₂] at this
  · intro h; have := congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) h; norm_num [k₁, k₂] at this
  · -- Strict inequality I(1, -1) < I(1, 1) via Schwinger parameterization
    let ν : Fin 3 → ℝ := fun _ => 1 / 2
    let kp : Fin 3 → EuclideanSpace ℝ (Fin 1) := ![0, -k₁, -k₂]
    let km : Fin 3 → EuclideanSpace ℝ (Fin 1) := ![0, -k₁, k₂]
    have hIp : threeFactorIntegral (1 / 2) (1 / 2) (1 / 2) k₁ k₂ 1 1 =
        multiFactorIntegral ν kp := by
      unfold threeFactorIntegral multiFactorIntegral
      congr 1; ext q; congr 1
      rw [Fin.prod_univ_three]
      simp [ν, kp, sub_neg_eq_add]
    have hIm : threeFactorIntegral (1 / 2) (1 / 2) (1 / 2) k₁ k₂ 1 (-1) =
        multiFactorIntegral ν km := by
      unfold threeFactorIntegral multiFactorIntegral
      congr 1; ext q; congr 1
      rw [Fin.prod_univ_three]
      simp [ν, km, sub_eq_add_neg]
    have hfin_p : threeFactorIntegral (1 / 2) (1 / 2) (1 / 2) k₁ k₂ 1 1 ≠ ⊤ := by
      unfold threeFactorIntegral
      have hmp1 := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin 1)
      have hmp2 := volume_preserving_funUnique (Fin 1) ℝ
      have hmp := hmp2.comp hmp1
      have heq :
          (∫⁻ q : EuclideanSpace ℝ (Fin 1),
            ENNReal.ofReal (‖q‖ ^ (-(1 / 2 : ℝ)) * ‖q + (1 : ℝ) • k₁‖ ^ (-(1 / 2 : ℝ)) *
              ‖q + (1 : ℝ) • k₂‖ ^ (-(1 / 2 : ℝ)))) =
          ∫⁻ x : ℝ, ENNReal.ofReal (|x| ^ (-(1 / 2 : ℝ)) * |x + 1| ^ (-(1 / 2 : ℝ)) *
            |x + 2| ^ (-(1 / 2 : ℝ))) := by
        have h1 := hmp.lintegral_comp_emb
          ((MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding.comp
            (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.measurableEmbedding)
          (fun x : ℝ => ENNReal.ofReal (|x| ^ (-(1 / 2 : ℝ)) * |x + 1| ^ (-(1 / 2 : ℝ)) *
            |x + 2| ^ (-(1 / 2 : ℝ))))
        rw [← h1]
        congr 1; ext q; congr 1
        have hnorm : ∀ v : EuclideanSpace ℝ (Fin 1), ‖v‖ = |v 0| := by
          intro v
          rw [EuclideanSpace.norm_eq, Finset.univ_unique, Finset.sum_singleton, Real.sqrt_sq (norm_nonneg _)]
          rfl
        simp [hnorm, k₁, k₂]
      rw [heq]
      have hnn : 0 ≤ᵐ[volume] (fun x : ℝ => |x| ^ (-(1 / 2 : ℝ)) * |x + 1| ^ (-(1 / 2 : ℝ)) *
          |x + 2| ^ (-(1 / 2 : ℝ))) :=
        Filter.Eventually.of_forall fun x =>
          mul_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
            (Real.rpow_nonneg (abs_nonneg _) _)) (Real.rpow_nonneg (abs_nonneg _) _)
      rw [← ofReal_integral_eq_lintegral_ofReal integrable_threeFactor_1d hnn]
      exact ENNReal.ofReal_ne_top
    rw [hIp, hIm, multiFactor_schwinger 1 3 (by norm_num) (by norm_num) ν (fun _ => by norm_num) kp,
      multiFactor_schwinger 1 3 (by norm_num) (by norm_num) ν (fun _ => by norm_num) km]
    simp only [Nat.cast_one]
    set C := Real.pi ^ ((1 : ℝ) / 2) / ∏ i : Fin 3, Real.Gamma (ν i / 2)
    have hC_pos : 0 < C := div_pos (Real.rpow_pos_of_pos Real.pi_pos _)
      (Finset.prod_pos fun i _ => Real.Gamma_pos_of_pos (by norm_num [ν]))
    have hC_ne0 : ENNReal.ofReal C ≠ 0 := (ENNReal.ofReal_pos.mpr hC_pos).ne'
    have hC_neTop : ENNReal.ofReal C ≠ ⊤ := ENNReal.ofReal_ne_top
    refine ENNReal.mul_lt_mul_right hC_ne0 hC_neTop ?_
    set μt : Measure (Fin 3 → ℝ) := volume.restrict (Set.univ.pi (fun _ => Set.Ioi (0 : ℝ)))
    have hμt_ne0 : μt ≠ 0 := by
      intro h0
      have h1 : μt (Set.univ.pi (fun _ : Fin 3 => Set.Ioo (1 : ℝ) 2)) = 0 := by rw [h0]; simp
      have hsub : Set.univ.pi (fun _ : Fin 3 => Set.Ioo (1 : ℝ) 2) ⊆
          Set.univ.pi (fun _ : Fin 3 => Set.Ioi (0 : ℝ)) := by
        intro t ht i _; exact lt_trans (by norm_num) (ht i (mem_univ i)).1
      rw [Measure.restrict_apply (MeasurableSet.univ_pi fun _ => measurableSet_Ioo),
        inter_eq_left.mpr hsub, Real.volume_pi_Ioo] at h1
      simp at h1
    have hlt_ae : ∀ᵐ t : Fin 3 → ℝ ∂μt,
        ENNReal.ofReal (
          (∏ i : Fin 3, t i ^ (ν i / 2 - 1)) *
          (∑ i : Fin 3, t i) ^ (-(1 : ℝ) / 2) *
          Real.exp (-(∑ i : Fin 3, ∑ j : Fin 3, t i * t j * ‖km i - km j‖ ^ 2) /
            (2 * ∑ i : Fin 3, t i))) <
        ENNReal.ofReal (
          (∏ i : Fin 3, t i ^ (ν i / 2 - 1)) *
          (∑ i : Fin 3, t i) ^ (-(1 : ℝ) / 2) *
          Real.exp (-(∑ i : Fin 3, ∑ j : Fin 3, t i * t j * ‖kp i - kp j‖ ^ 2) /
            (2 * ∑ i : Fin 3, t i))) := by
      filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_Ioi)] with t ht
      have ht0 : 0 < t 0 := ht 0 (mem_univ 0)
      have ht1 : 0 < t 1 := ht 1 (mem_univ 1)
      have ht2 : 0 < t 2 := ht 2 (mem_univ 2)
      have hS : 0 < ∑ i : Fin 3, t i := by rw [Fin.sum_univ_three]; linarith
      have hpre_pos : 0 < (∏ i : Fin 3, t i ^ (ν i / 2 - 1)) *
          (∑ i : Fin 3, t i) ^ (-(1 : ℝ) / 2) :=
        mul_pos (Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (ht i (mem_univ i)) _)
          (Real.rpow_pos_of_pos hS _)
      have hnorm_sq : ∀ v : EuclideanSpace ℝ (Fin 1), ‖v‖ ^ 2 = (v 0) ^ 2 := by
        intro v; rw [EuclideanSpace.real_norm_sq_eq, Finset.univ_unique, Finset.sum_singleton]; rfl
      have hdbl_lt :
          ∑ i : Fin 3, ∑ j : Fin 3, t i * t j * ‖kp i - kp j‖ ^ 2 <
          ∑ i : Fin 3, ∑ j : Fin 3, t i * t j * ‖km i - km j‖ ^ 2 := by
        simp [Fin.sum_univ_three, hnorm_sq, kp, km, k₁, k₂]
        nlinarith
      have hexp_lt :
          Real.exp (-(∑ i : Fin 3, ∑ j : Fin 3, t i * t j * ‖km i - km j‖ ^ 2) /
            (2 * ∑ i : Fin 3, t i)) <
          Real.exp (-(∑ i : Fin 3, ∑ j : Fin 3, t i * t j * ‖kp i - kp j‖ ^ 2) /
            (2 * ∑ i : Fin 3, t i)) := by
        apply Real.exp_lt_exp.mpr
        exact div_lt_div_of_pos_right (neg_lt_neg hdbl_lt) (by linarith)
      have hrhs_pos : 0 < (∏ i : Fin 3, t i ^ (ν i / 2 - 1)) *
          (∑ i : Fin 3, t i) ^ (-(1 : ℝ) / 2) *
          Real.exp (-(∑ i : Fin 3, ∑ j : Fin 3, t i * t j * ‖kp i - kp j‖ ^ 2) /
            (2 * ∑ i : Fin 3, t i)) := mul_pos hpre_pos (Real.exp_pos _)
      exact (ENNReal.ofReal_lt_ofReal_iff hrhs_pos).mpr (mul_lt_mul_of_pos_left hexp_lt hpre_pos)
    have hmeas_p : AEMeasurable (fun t : Fin 3 → ℝ =>
        ENNReal.ofReal (
          (∏ i : Fin 3, t i ^ (ν i / 2 - 1)) *
          (∑ i : Fin 3, t i) ^ (-(1 : ℝ) / 2) *
          Real.exp (-(∑ i : Fin 3, ∑ j : Fin 3, t i * t j * ‖kp i - kp j‖ ^ 2) /
            (2 * ∑ i : Fin 3, t i)))) μt := by fun_prop
    have hfin_schwinger_m :
        (∫⁻ t : Fin 3 → ℝ,
          ENNReal.ofReal (
            (∏ i : Fin 3, t i ^ (ν i / 2 - 1)) *
            (∑ i : Fin 3, t i) ^ (-(1 : ℝ) / 2) *
            Real.exp (-(∑ i : Fin 3, ∑ j : Fin 3, t i * t j * ‖km i - km j‖ ^ 2) /
              (2 * ∑ i : Fin 3, t i))) ∂μt) ≠ ⊤ := by
      have hle :
          (∫⁻ t : Fin 3 → ℝ,
            ENNReal.ofReal (
              (∏ i : Fin 3, t i ^ (ν i / 2 - 1)) *
              (∑ i : Fin 3, t i) ^ (-(1 : ℝ) / 2) *
              Real.exp (-(∑ i : Fin 3, ∑ j : Fin 3, t i * t j * ‖km i - km j‖ ^ 2) /
                (2 * ∑ i : Fin 3, t i))) ∂μt) ≤
          (∫⁻ t : Fin 3 → ℝ,
            ENNReal.ofReal (
              (∏ i : Fin 3, t i ^ (ν i / 2 - 1)) *
              (∑ i : Fin 3, t i) ^ (-(1 : ℝ) / 2) *
              Real.exp (-(∑ i : Fin 3, ∑ j : Fin 3, t i * t j * ‖kp i - kp j‖ ^ 2) /
                (2 * ∑ i : Fin 3, t i))) ∂μt) :=
        lintegral_mono_ae (hlt_ae.mono fun _ h => le_of_lt h)
      have hfin_schwinger_p :
          (∫⁻ t : Fin 3 → ℝ,
            ENNReal.ofReal (
              (∏ i : Fin 3, t i ^ (ν i / 2 - 1)) *
              (∑ i : Fin 3, t i) ^ (-(1 : ℝ) / 2) *
              Real.exp (-(∑ i : Fin 3, ∑ j : Fin 3, t i * t j * ‖kp i - kp j‖ ^ 2) /
                (2 * ∑ i : Fin 3, t i))) ∂μt) ≠ ⊤ := by
        intro htop
        rw [hIp, multiFactor_schwinger 1 3 (by norm_num) (by norm_num) ν
          (fun _ => by norm_num) kp] at hfin_p
        simp only [Nat.cast_one] at hfin_p
        exact hfin_p (by rw [htop, ENNReal.mul_top hC_ne0])
      exact ne_top_of_le_ne_top hfin_schwinger_p hle
    exact lintegral_strict_mono hμt_ne0 hmeas_p hfin_schwinger_m hlt_ae
  · -- Finiteness of I(1, 1)
    unfold threeFactorIntegral
    have hmp1 := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin 1)
    have hmp2 := volume_preserving_funUnique (Fin 1) ℝ
    have hmp := hmp2.comp hmp1
    have heq :
        (∫⁻ q : EuclideanSpace ℝ (Fin 1),
          ENNReal.ofReal (‖q‖ ^ (-(1 / 2 : ℝ)) * ‖q + (1 : ℝ) • k₁‖ ^ (-(1 / 2 : ℝ)) *
            ‖q + (1 : ℝ) • k₂‖ ^ (-(1 / 2 : ℝ)))) =
        ∫⁻ x : ℝ, ENNReal.ofReal (|x| ^ (-(1 / 2 : ℝ)) * |x + 1| ^ (-(1 / 2 : ℝ)) *
          |x + 2| ^ (-(1 / 2 : ℝ))) := by
      have h1 := hmp.lintegral_comp_emb
        ((MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding.comp
          (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.measurableEmbedding)
        (fun x : ℝ => ENNReal.ofReal (|x| ^ (-(1 / 2 : ℝ)) * |x + 1| ^ (-(1 / 2 : ℝ)) *
          |x + 2| ^ (-(1 / 2 : ℝ))))
      rw [← h1]
      congr 1; ext q; congr 1
      have hnorm : ∀ v : EuclideanSpace ℝ (Fin 1), ‖v‖ = |v 0| := by
        intro v
        rw [EuclideanSpace.norm_eq, Finset.univ_unique, Finset.sum_singleton, Real.sqrt_sq (norm_nonneg _)]
        rfl
      simp [hnorm, k₁, k₂]
    rw [heq]
    have hnn : 0 ≤ᵐ[volume] (fun x : ℝ => |x| ^ (-(1 / 2 : ℝ)) * |x + 1| ^ (-(1 / 2 : ℝ)) *
        |x + 2| ^ (-(1 / 2 : ℝ))) :=
      Filter.Eventually.of_forall fun x =>
        mul_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
          (Real.rpow_nonneg (abs_nonneg _) _)) (Real.rpow_nonneg (abs_nonneg _) _)
    rw [← ofReal_integral_eq_lintegral_ofReal integrable_threeFactor_1d hnn]
    exact ENNReal.ofReal_ne_top

theorem OMA.solution : type_of% @OMA.S_mo_131165.main := by
  refine ⟨multiFactor_schwinger, threeFactor_symm, threeFactor_asymm⟩
