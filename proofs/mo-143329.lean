import OMAStatements.S_mo_143329

namespace OMA.M_mo_143329

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal

private lemma summable_exp_neg_mul_sq_nat {a : ℝ} (ha : 0 < a) :
    Summable (fun n : ℕ => Real.exp (-a * (n : ℝ) ^ 2)) := by
  have hgeom : Summable (fun n : ℕ => (Real.exp (-a)) ^ n) := by
    refine summable_geometric_of_lt_one (Real.exp_pos (-a)).le ?_
    rw [Real.exp_lt_one_iff]
    linarith
  refine Summable.of_nonneg_of_le (fun n => (Real.exp_pos _).le) (fun n => ?_) hgeom
  rw [← Real.exp_nat_mul]
  refine Real.exp_le_exp.mpr ?_
  have hn_le : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · norm_num
    · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
  nlinarith

private lemma summable_exp_neg_mul_sq_int {a : ℝ} (ha : 0 < a) :
    Summable (fun k : ℤ => Real.exp (-a * (k : ℝ) ^ 2)) := by
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨?_, ?_⟩
  · simpa using summable_exp_neg_mul_sq_nat ha
  · simpa [Int.cast_neg, neg_sq] using summable_exp_neg_mul_sq_nat ha

private lemma one_le_tsum_exp_neg_mul_sq_int {a : ℝ} (ha : 0 < a) :
    1 ≤ ∑' k : ℤ, Real.exp (-a * (k : ℝ) ^ 2) := by
  have h := (summable_exp_neg_mul_sq_int ha).le_tsum (0 : ℤ) (fun _ _ => (Real.exp_pos _).le)
  simpa using h

end OMA.M_mo_143329

open MeasureTheory ProbabilityTheory Real Set Filter OMA.M_mo_143329
open scoped ENNReal NNReal

theorem OMA.solution : type_of% @OMA.S_mo_143329.main := by
  intro Ω _ P _ s₁ s₂ hs₁ hs₂ rho Z X₁ X₂ hX₁_meas hX₂_meas h_indep hX₁_pmf hX₂_pmf
  have hrho_eq : ∀ s (k : ℤ), rho s k = Real.exp (-(s⁻¹ ^ 2) * (k : ℝ) ^ 2) := by
    intro s k
    dsimp only [rho]
    congr 1
    ring
  have hZ₁_ge : 1 ≤ Z s₁ := by
    dsimp only [Z]
    simp_rw [hrho_eq s₁]
    exact one_le_tsum_exp_neg_mul_sq_int (sq_pos_of_pos (inv_pos.mpr hs₁))
  have hZ₂_ge : 1 ≤ Z s₂ := by
    dsimp only [Z]
    simp_rw [hrho_eq s₂]
    exact one_le_tsum_exp_neg_mul_sq_int (sq_pos_of_pos (inv_pos.mpr hs₂))
  have hZ₁_pos : 0 < Z s₁ := by linarith
  have hZ₂_pos : 0 < Z s₂ := by linarith
  let E : ℤ × ℤ → Set Ω := fun p => {ω | X₁ ω = p.1 ∧ X₂ ω = p.2}
  have hE_meas : ∀ p : ℤ × ℤ, MeasurableSet (E p) := by
    intro p
    have hEq : E p = (X₁ ⁻¹' {p.1}) ∩ (X₂ ⁻¹' {p.2}) := rfl
    rw [hEq]
    exact (hX₁_meas (measurableSet_singleton p.1)).inter (hX₂_meas (measurableSet_singleton p.2))
  have hE_prob : ∀ p : ℤ × ℤ,
      P (E p) = ENNReal.ofReal ((rho s₁ p.1 / Z s₁) * (rho s₂ p.2 / Z s₂)) := by
    intro p
    have hEq : E p = (X₁ ⁻¹' {p.1}) ∩ (X₂ ⁻¹' {p.2}) := rfl
    have h_ind : P (E p) = P (X₁ ⁻¹' {p.1}) * P (X₂ ⁻¹' {p.2}) := by
      rw [hEq]
      exact h_indep.measure_inter_preimage_eq_mul {p.1} {p.2} (measurableSet_singleton p.1)
        (measurableSet_singleton p.2)
    have h_toReal : (P (E p)).toReal = (rho s₁ p.1 / Z s₁) * (rho s₂ p.2 / Z s₂) := by
      rw [h_ind, ENNReal.toReal_mul]
      exact congrArg₂ (· * ·) (hX₁_pmf p.1) (hX₂_pmf p.2)
    rw [← ENNReal.ofReal_toReal (measure_ne_top P (E p)), h_toReal]
  have h_upper : ∀ lam : ℝ, 0 < lam → lam < 2 / (s₁ * s₂) →
      Integrable (fun ω => Real.exp (lam * |(X₁ ω : ℝ) * X₂ ω|)) P ∧
      ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t →
        (P {ω | t ≤ |(X₁ ω : ℝ) * X₂ ω|}).toReal ≤ C * Real.exp (-lam * t) := by
    intro lam hlam hlam_lt
    let eps : ℝ := 1 - lam * s₁ * s₂ / 2
    have heps_pos : 0 < eps := by
      have hs₁₂ : 0 < s₁ * s₂ := mul_pos hs₁ hs₂
      have hmul : lam * (s₁ * s₂) < 2 := (lt_div_iff₀ hs₁₂).mp hlam_lt
      dsimp only [eps]
      linarith
    let f : ℤ × ℤ → ℝ := fun p =>
      (rho s₁ p.1 / Z s₁) * (rho s₂ p.2 / Z s₂) * Real.exp (lam * |(p.1 : ℝ) * p.2|)
    let g₁ : ℤ → ℝ := fun k₁ => (Z s₁)⁻¹ * Real.exp (-(eps * s₁⁻¹ ^ 2) * (k₁ : ℝ) ^ 2)
    let g₂ : ℤ → ℝ := fun k₂ => (Z s₂)⁻¹ * Real.exp (-(eps * s₂⁻¹ ^ 2) * (k₂ : ℝ) ^ 2)
    have hg₁ : Summable g₁ := by
      simpa [g₁, inv_pow] using
        (summable_exp_neg_mul_sq_int (mul_pos heps_pos (inv_pos.mpr (sq_pos_of_pos hs₁)))).mul_left
          (Z s₁)⁻¹
    have hg₂ : Summable g₂ := by
      simpa [g₂, inv_pow] using
        (summable_exp_neg_mul_sq_int (mul_pos heps_pos (inv_pos.mpr (sq_pos_of_pos hs₂)))).mul_left
          (Z s₂)⁻¹
    have hg_prod : Summable (fun p : ℤ × ℤ => g₁ p.1 * g₂ p.2) := by
      rw [summable_prod_of_nonneg fun p => mul_nonneg
        (mul_nonneg (inv_nonneg.mpr hZ₁_pos.le) (Real.exp_pos _).le)
        (mul_nonneg (inv_nonneg.mpr hZ₂_pos.le) (Real.exp_pos _).le)]
      refine ⟨fun k₁ => hg₂.mul_left (g₁ k₁), ?_⟩
      have hsum : (fun k₁ : ℤ => ∑' k₂ : ℤ, g₁ k₁ * g₂ k₂) = fun k₁ => g₁ k₁ * ∑' k₂ : ℤ, g₂ k₂ := by
        ext k₁
        exact tsum_mul_left
      rw [hsum]
      exact hg₁.mul_right (∑' k₂ : ℤ, g₂ k₂)
    have hf_nonneg : ∀ p : ℤ × ℤ, 0 ≤ f p := fun p =>
      mul_nonneg (mul_nonneg (div_nonneg (Real.exp_pos _).le hZ₁_pos.le)
        (div_nonneg (Real.exp_pos _).le hZ₂_pos.le)) (Real.exp_pos _).le
    have hf_le : ∀ p : ℤ × ℤ, f p ≤ g₁ p.1 * g₂ p.2 := by
      intro p
      have hamgm : 2 * (|(p.1 : ℝ)| / s₁) * (|(p.2 : ℝ)| / s₂) ≤
          ((p.1 : ℝ) ^ 2 / s₁ ^ 2 + (p.2 : ℝ) ^ 2 / s₂ ^ 2) := by
        have h2 := two_mul_le_add_sq (|(p.1 : ℝ)| / s₁) (|(p.2 : ℝ)| / s₂)
        simpa [div_pow, sq_abs] using h2
      have hlam_amgm : lam * |(p.1 : ℝ) * p.2| ≤
          (lam * s₁ * s₂ / 2) * ((p.1 : ℝ) ^ 2 / s₁ ^ 2 + (p.2 : ℝ) ^ 2 / s₂ ^ 2) := by
        have hmul : lam * |(p.1 : ℝ) * p.2| =
            (lam * s₁ * s₂ / 2) * (2 * (|(p.1 : ℝ)| / s₁) * (|(p.2 : ℝ)| / s₂)) := by
          rw [abs_mul]
          field_simp [hs₁.ne', hs₂.ne']
        rw [hmul]
        exact mul_le_mul_of_nonneg_left hamgm (by positivity)
      dsimp only [f, g₁, g₂, rho]
      have h_lhs : (Real.exp (-(p.1 : ℝ) ^ 2 / s₁ ^ 2) / Z s₁) *
          (Real.exp (-(p.2 : ℝ) ^ 2 / s₂ ^ 2) / Z s₂) * Real.exp (lam * |(p.1 : ℝ) * p.2|) =
          (Z s₁)⁻¹ * (Z s₂)⁻¹ * Real.exp (-(p.1 : ℝ) ^ 2 / s₁ ^ 2 - (p.2 : ℝ) ^ 2 / s₂ ^ 2 +
            lam * |(p.1 : ℝ) * p.2|) := by
        have hexp : Real.exp (-(p.1 : ℝ) ^ 2 / s₁ ^ 2) * Real.exp (-(p.2 : ℝ) ^ 2 / s₂ ^ 2) *
            Real.exp (lam * |(p.1 : ℝ) * p.2|) =
            Real.exp (-(p.1 : ℝ) ^ 2 / s₁ ^ 2 - (p.2 : ℝ) ^ 2 / s₂ ^ 2 +
              lam * |(p.1 : ℝ) * p.2|) := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 1
          ring
        rw [← hexp]
        ring
      have h_rhs : (Z s₁)⁻¹ * Real.exp (-(eps * s₁⁻¹ ^ 2) * (p.1 : ℝ) ^ 2) *
          ((Z s₂)⁻¹ * Real.exp (-(eps * s₂⁻¹ ^ 2) * (p.2 : ℝ) ^ 2)) =
          (Z s₁)⁻¹ * (Z s₂)⁻¹ * Real.exp (-(eps * s₁⁻¹ ^ 2) * (p.1 : ℝ) ^ 2 +
            -(eps * s₂⁻¹ ^ 2) * (p.2 : ℝ) ^ 2) := by
        rw [Real.exp_add]
        ring
      rw [h_lhs, h_rhs]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      have h_id : -(eps * s₁⁻¹ ^ 2) * (p.1 : ℝ) ^ 2 + -(eps * s₂⁻¹ ^ 2) * (p.2 : ℝ) ^ 2 =
          -(p.1 : ℝ) ^ 2 / s₁ ^ 2 - (p.2 : ℝ) ^ 2 / s₂ ^ 2 +
            (lam * s₁ * s₂ / 2) * ((p.1 : ℝ) ^ 2 / s₁ ^ 2 + (p.2 : ℝ) ^ 2 / s₂ ^ 2) := by
        dsimp only [eps]
        field_simp [hs₁.ne', hs₂.ne']
        ring
      linarith
    have hf_sum : Summable f := Summable.of_nonneg_of_le hf_nonneg hf_le hg_prod
    let C : ℝ := ∑' p : ℤ × ℤ, f p
    have hC_pos : 0 < C := by
      have h0 : f (0, 0) ≤ C := hf_sum.le_tsum (0, 0) (fun p _ => hf_nonneg p)
      have hf0 : 0 < f (0, 0) := by
        dsimp only [f, rho]
        positivity
      linarith
    have h_univ : (⋃ p : ℤ × ℤ, E p) = Set.univ := by
      ext ω
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      exact ⟨(X₁ ω, X₂ ω), rfl, rfl⟩
    have hE_disj : Pairwise (fun p q => Disjoint (E p) (E q)) := by
      intro p q hpq
      rw [Set.disjoint_left]
      rintro ω ⟨h1, h2⟩ ⟨h3, h4⟩
      exact hpq (Prod.ext (h1.symm.trans h3) (h2.symm.trans h4))
    have h_lint : (∫⁻ ω, ENNReal.ofReal (Real.exp (lam * |(X₁ ω : ℝ) * X₂ ω|)) ∂P) =
        ENNReal.ofReal C := by
      calc (∫⁻ ω, ENNReal.ofReal (Real.exp (lam * |(X₁ ω : ℝ) * X₂ ω|)) ∂P)
        _ = ∫⁻ ω in (⋃ p : ℤ × ℤ, E p),
              ENNReal.ofReal (Real.exp (lam * |(X₁ ω : ℝ) * X₂ ω|)) ∂P := by
            rw [h_univ, setLIntegral_univ]
        _ = ∑' p : ℤ × ℤ, ∫⁻ ω in E p,
              ENNReal.ofReal (Real.exp (lam * |(X₁ ω : ℝ) * X₂ ω|)) ∂P :=
            lintegral_iUnion hE_meas hE_disj _
        _ = ∑' p : ℤ × ℤ, ENNReal.ofReal (f p) := by
            refine tsum_congr fun p => ?_
            have hcongr : EqOn (fun ω => ENNReal.ofReal (Real.exp (lam * |(X₁ ω : ℝ) * X₂ ω|)))
                (fun _ => ENNReal.ofReal (Real.exp (lam * |(p.1 : ℝ) * p.2|))) (E p) := by
              intro ω hω
              dsimp only
              rw [hω.1, hω.2]
            rw [setLIntegral_congr_fun (hE_meas p) hcongr, setLIntegral_const, hE_prob p]
            rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
            congr 1
            dsimp only [f]
            ring
        _ = ENNReal.ofReal C := (ENNReal.ofReal_tsum_of_nonneg hf_nonneg hf_sum).symm
    have h_exp_meas : Measurable (fun ω => Real.exp (lam * |(X₁ ω : ℝ) * X₂ ω|)) := by
      refine Real.measurable_exp.comp (measurable_const.mul ?_)
      exact ((measurable_from_top.comp hX₁_meas).mul (measurable_from_top.comp hX₂_meas)).abs
    have h_exp_int : Integrable (fun ω => Real.exp (lam * |(X₁ ω : ℝ) * X₂ ω|)) P := by
      refine ⟨h_exp_meas.aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      have h_enorm : (fun ω => ‖Real.exp (lam * |(X₁ ω : ℝ) * X₂ ω|)‖ₑ) =
          fun ω => ENNReal.ofReal (Real.exp (lam * |(X₁ ω : ℝ) * X₂ ω|)) := by
        ext ω
        exact Real.enorm_of_nonneg (Real.exp_pos _).le
      rw [h_enorm, h_lint]
      exact ENNReal.ofReal_lt_top
    refine ⟨h_exp_int, C, hC_pos, fun t _ => ?_⟩
    have h_set_eq : {ω | t ≤ |(X₁ ω : ℝ) * X₂ ω|} =
        {ω | Real.exp (lam * t) ≤ Real.exp (lam * |(X₁ ω : ℝ) * X₂ ω|)} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Real.exp_le_exp, mul_le_mul_iff_of_pos_left hlam]
    have h_markov := mul_meas_ge_le_lintegral₀ (μ := P)
      (h_exp_meas.aemeasurable (μ := P)).ennreal_ofReal (ENNReal.ofReal (Real.exp (lam * t)))
    have h_set_eq2 : {ω | ENNReal.ofReal (Real.exp (lam * t)) ≤
        ENNReal.ofReal (Real.exp (lam * |(X₁ ω : ℝ) * X₂ ω|))} =
        {ω | t ≤ |(X₁ ω : ℝ) * X₂ ω|} := by
      rw [h_set_eq]
      ext ω
      simp only [Set.mem_ofPred_eq, ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le]
    rw [h_set_eq2, h_lint] at h_markov
    have h_toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top h_markov
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le,
      ENNReal.toReal_ofReal hC_pos.le] at h_toReal
    have h_le : (P {ω | t ≤ |(X₁ ω : ℝ) * X₂ ω|}).toReal ≤ C / Real.exp (lam * t) :=
      (le_div_iff₀' (Real.exp_pos _)).mpr h_toReal
    refine h_le.trans_eq ?_
    rw [div_eq_mul_inv, ← Real.exp_neg, neg_mul]
  have h_lower_k : ∀ k : ℕ,
      (Z s₁ * Z s₂)⁻¹ * Real.exp (-(s₁⁻¹ ^ 2 + s₂⁻¹ ^ 2) * (k : ℝ) ^ 2) ≤
        (P {ω | (k : ℝ) ^ 2 ≤ |(X₁ ω : ℝ) * X₂ ω|}).toReal := by
    intro k
    have hsub : E ((k : ℤ), (k : ℤ)) ⊆ {ω | (k : ℝ) ^ 2 ≤ |(X₁ ω : ℝ) * X₂ ω|} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, E] at hω ⊢
      rw [hω.1, hω.2, Int.cast_natCast, ← sq, abs_of_nonneg (sq_nonneg (k : ℝ))]
    have h_mono := ENNReal.toReal_mono (measure_ne_top P _) (measure_mono hsub)
    rw [hE_prob ((k : ℤ), (k : ℤ)), ENNReal.toReal_ofReal] at h_mono
    · refine le_trans ?_ h_mono
      dsimp only [rho]
      rw [Int.cast_natCast, div_eq_mul_inv, div_eq_mul_inv]
      have h_eq : (Z s₁ * Z s₂)⁻¹ * Real.exp (-(s₁⁻¹ ^ 2 + s₂⁻¹ ^ 2) * (k : ℝ) ^ 2) =
          Real.exp (-(k : ℝ) ^ 2 / s₁ ^ 2) * (Z s₁)⁻¹ *
            (Real.exp (-(k : ℝ) ^ 2 / s₂ ^ 2) * (Z s₂)⁻¹) := by
        rw [mul_inv, mul_comm (Z s₁)⁻¹ (Z s₂)⁻¹]
        have hexp : Real.exp (-(s₁⁻¹ ^ 2 + s₂⁻¹ ^ 2) * (k : ℝ) ^ 2) =
            Real.exp (-(k : ℝ) ^ 2 / s₁ ^ 2) * Real.exp (-(k : ℝ) ^ 2 / s₂ ^ 2) := by
          rw [← Real.exp_add]
          congr 1
          field_simp [hs₁.ne', hs₂.ne']
          ring
        rw [hexp]
        ring
      exact h_eq.le
    · exact mul_nonneg (div_nonneg (Real.exp_pos _).le hZ₁_pos.le)
        (div_nonneg (Real.exp_pos _).le hZ₂_pos.le)
  have h_not_subG : ¬ ∃ C c : ℝ, 0 < c ∧ ∀ t : ℝ, 0 ≤ t →
      (P {ω | t ≤ |(X₁ ω : ℝ) * X₂ ω|}).toReal ≤ C * Real.exp (-c * t ^ 2) := by
    rintro ⟨C, c, hc, hbound⟩
    let a : ℝ := s₁⁻¹ ^ 2 + s₂⁻¹ ^ 2
    obtain ⟨N, hN⟩ := exists_nat_gt (max (max 1 ((a + 1) / c)) (|C * (Z s₁ * Z s₂)| + 1))
    have hN1 : (1 : ℝ) < N := (le_max_left _ _).trans (le_max_left _ _ ) |>.trans_lt hN
    have hNac : (a + 1) / c < N := (le_max_right _ _).trans (le_max_left _ _) |>.trans_lt hN
    have hNC : |C * (Z s₁ * Z s₂)| + 1 < N := (le_max_right _ _).trans_lt hN
    have hcN : a + 1 ≤ c * (N : ℝ) := by
      have := (div_lt_iff₀ hc).mp hNac
      linarith
    have hcN2 : a + 1 ≤ c * (N : ℝ) ^ 2 := by
      have h1 : c * (N : ℝ) ≤ c * (N : ℝ) ^ 2 := by
        calc c * (N : ℝ)
          _ = c * (N : ℝ) * 1 := (mul_one _).symm
          _ ≤ c * (N : ℝ) * (N : ℝ) := mul_le_mul_of_nonneg_left hN1.le (by positivity)
          _ = c * (N : ℝ) ^ 2 := by ring
      linarith
    have h_lower_N := h_lower_k N
    have h_upper_N := hbound ((N : ℝ) ^ 2) (sq_nonneg _)
    have h_comb : (Z s₁ * Z s₂)⁻¹ * Real.exp (-a * (N : ℝ) ^ 2) ≤
        C * Real.exp (-c * (N : ℝ) ^ 4) := by
      refine h_lower_N.trans (h_upper_N.trans_eq ?_)
      congr 2
      ring
    have h_mul : Real.exp (c * (N : ℝ) ^ 4 - a * (N : ℝ) ^ 2) ≤ C * (Z s₁ * Z s₂) := by
      have h1 : Real.exp (-a * (N : ℝ) ^ 2) ≤ C * (Z s₁ * Z s₂) * Real.exp (-c * (N : ℝ) ^ 4) := by
        have := mul_le_mul_of_nonneg_left h_comb (mul_pos hZ₁_pos hZ₂_pos).le
        rw [← mul_assoc, mul_inv_cancel₀ (mul_pos hZ₁_pos hZ₂_pos).ne', one_mul] at this
        linarith [show C * Real.exp (-c * (N : ℝ) ^ 4) * (Z s₁ * Z s₂) =
          C * (Z s₁ * Z s₂) * Real.exp (-c * (N : ℝ) ^ 4) by ring]
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (c * (N : ℝ) ^ 4)).le
      rw [← Real.exp_add, mul_assoc (C * (Z s₁ * Z s₂)), ← Real.exp_add] at h2
      simpa [sub_eq_add_neg, add_comm] using h2
    have hexp_ge : (N : ℝ) ^ 2 ≤ c * (N : ℝ) ^ 4 - a * (N : ℝ) ^ 2 := by nlinarith [sq_nonneg (N : ℝ)]
    have hN_le_exp : (N : ℝ) < Real.exp ((N : ℝ) ^ 2) := by
      have h1 : (N : ℝ) ^ 2 + 1 ≤ Real.exp ((N : ℝ) ^ 2) := Real.add_one_le_exp ((N : ℝ) ^ 2)
      nlinarith
    have h_contr : (N : ℝ) < C * (Z s₁ * Z s₂) :=
      hN_le_exp.trans_le ((Real.exp_le_exp.mpr hexp_ge).trans h_mul)
    linarith [le_abs_self (C * (Z s₁ * Z s₂))]
  exact ⟨h_upper, h_lower_k, h_not_subG⟩
