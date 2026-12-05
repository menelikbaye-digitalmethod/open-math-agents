import OMAStatements.S_mo_432767

namespace OMAProof_mo_432767

open MeasureTheory ProbabilityTheory InformationTheory Set Filter Finset Matrix
open scoped ENNReal NNReal Topology BigOperators

universe u v w

noncomputable def negLogENN (t : ℝ≥0) : ℝ≥0∞ :=
  if t = 0 then ∞ else ENNReal.ofReal (-Real.log (t : ℝ))

lemma negLogENN_zero : negLogENN 0 = ∞ := by simp [negLogENN]

lemma negLogENN_of_ne_zero {t : ℝ≥0} (ht : t ≠ 0) :
    negLogENN t = ENNReal.ofReal (-Real.log (t : ℝ)) := by
  simp [negLogENN, ht]

lemma measurable_negLogENN : Measurable negLogENN := by
  refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
  exact ENNReal.measurable_ofReal.comp
    (Real.measurable_log.neg.comp measurable_subtype_coe)

lemma continuous_negLogENN : Continuous negLogENN := by
  rw [continuous_iff_continuousAt]
  intro a
  by_cases ha : a = 0
  · subst ha
    rw [ContinuousAt, negLogENN_zero, ENNReal.tendsto_nhds_top_iff_nnreal]
    intro M
    have hpos : (0 : ℝ≥0) < ⟨Real.exp (-(M : ℝ) - 1), (Real.exp_pos _).le⟩ := by
      exact_mod_cast Real.exp_pos (-(M : ℝ) - 1)
    filter_upwards [Iio_mem_nhds hpos] with t ht
    by_cases ht0 : t = 0
    · simp [ht0, negLogENN]
    · rw [negLogENN_of_ne_zero ht0]
      have ht_pos : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht0)
      have ht_lt : (t : ℝ) < Real.exp (-(M : ℝ) - 1) := by exact_mod_cast ht
      have hlog : Real.log (t : ℝ) < -(M : ℝ) - 1 := by
        rw [← Real.log_exp (-(M : ℝ) - 1)]
        exact Real.log_lt_log ht_pos ht_lt
      have hM : (M : ℝ) < -Real.log (t : ℝ) := by linarith
      rw [← ENNReal.ofReal_coe_nnreal]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [M.coe_nonneg])).mpr hM
  · have hpos : (0 : ℝ≥0) < a := pos_iff_ne_zero.mpr ha
    have heq : negLogENN =ᶠ[𝓝 a] fun t : ℝ≥0 => ENNReal.ofReal (-Real.log (t : ℝ)) := by
      filter_upwards [Ioi_mem_nhds hpos] with t ht
      exact negLogENN_of_ne_zero (ne_of_gt ht)
    refine ContinuousAt.congr ?_ heq.symm
    have hcont_log : ContinuousAt (fun t : ℝ≥0 => -Real.log (t : ℝ)) a :=
      ((Real.continuousAt_log (NNReal.coe_ne_zero.mpr ha)).comp
        NNReal.continuous_coe.continuousAt).neg
    exact ENNReal.continuous_ofReal.continuousAt.comp hcont_log

lemma countable_support_of_tsum_ne_top {α : Type*} {f : α → ℝ≥0}
    (hf : (∑' x, (f x : ℝ≥0∞)) ≠ ∞) : {x | f x ≠ 0}.Countable := by
  have hsub : {x | f x ≠ 0} ⊆ ⋃ n : ℕ, {x | (((n + 1 : ℕ) : ℝ≥0∞)⁻¹) ≤ (f x : ℝ≥0∞)} := by
    intro x hx
    simp only [mem_iUnion, mem_ofPred_eq]
    have hpos : (0 : ℝ) < (f x : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hx)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
    refine ⟨n, ?_⟩
    rw [← ENNReal.ofReal_coe_nnreal]
    have h1 : (((n + 1 : ℕ) : ℝ≥0∞)⁻¹) = ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
      rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity), ← Nat.cast_add_one,
        ENNReal.ofReal_natCast]
    rw [h1]
    exact ENNReal.ofReal_le_ofReal hn.le
  refine (Set.countable_iUnion fun n => ?_).mono hsub
  set S : Set α := {x | (((n + 1 : ℕ) : ℝ≥0∞)⁻¹) ≤ (f x : ℝ≥0∞)}
  by_contra hinf
  have hinf' : S.Infinite := fun hfin => hinf hfin.countable
  obtain ⟨N, hN⟩ := exists_nat_gt (((n + 1 : ℕ) : ℝ) * (∑' x, (f x : ℝ≥0∞)).toReal)
  obtain ⟨F, hFS, hFcard⟩ := hinf'.exists_subset_card_eq N
  have hle1 : (F.card : ℝ≥0∞) * (((n + 1 : ℕ) : ℝ≥0∞)⁻¹) ≤ ∑ x ∈ F, (f x : ℝ≥0∞) := by
    calc (F.card : ℝ≥0∞) * (((n + 1 : ℕ) : ℝ≥0∞)⁻¹)
        = ∑ _x ∈ F, (((n + 1 : ℕ) : ℝ≥0∞)⁻¹) := by simp
      _ ≤ ∑ x ∈ F, (f x : ℝ≥0∞) := Finset.sum_le_sum fun x hx => hFS hx
  have hle2 : ∑ x ∈ F, (f x : ℝ≥0∞) ≤ ∑' x, (f x : ℝ≥0∞) :=
    ENNReal.sum_le_tsum F
  have hle3 : (N : ℝ≥0∞) * (((n + 1 : ℕ) : ℝ≥0∞)⁻¹) ≤ ∑' x, (f x : ℝ≥0∞) := by
    rw [← hFcard]; exact hle1.trans hle2
  have hle4 : (N : ℝ≥0∞) ≤ ((n + 1 : ℕ) : ℝ≥0∞) * ∑' x, (f x : ℝ≥0∞) := by
    have hpos_n : ((n + 1 : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have htop_n : ((n + 1 : ℕ) : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
    calc (N : ℝ≥0∞)
        = ((n + 1 : ℕ) : ℝ≥0∞) * ((N : ℝ≥0∞) * (((n + 1 : ℕ) : ℝ≥0∞)⁻¹)) := by
          rw [mul_left_comm, ENNReal.mul_inv_cancel hpos_n htop_n, mul_one]
      _ ≤ ((n + 1 : ℕ) : ℝ≥0∞) * ∑' x, (f x : ℝ≥0∞) := by gcongr
  have hle5 : (N : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * (∑' x, (f x : ℝ≥0∞)).toReal := by
    have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hf) hle4
    rw [ENNReal.toReal_natCast, ENNReal.toReal_mul, ENNReal.toReal_natCast] at hto
    exact hto
  linarith

lemma klFun_add_two_mul_le {a r : ℝ} (ha0 : 0 < a) (hr : 0 ≤ r) :
    klFun r + 2 * r ≤ r * (-Real.log a) + a * r * r + 1 := by
  rcases eq_or_lt_of_le hr with rfl | hrpos
  · simp [klFun]
  · have hlog : Real.log (a * r) ≤ a * r - 1 := Real.log_le_sub_one_of_pos (mul_pos ha0 hrpos)
    have hlog_mul : Real.log (a * r) = Real.log a + Real.log r :=
      Real.log_mul ha0.ne' hrpos.ne'
    have hmul : r * (Real.log a + Real.log r) ≤ r * (a * r - 1) := by
      rw [← hlog_mul]
      exact mul_le_mul_of_nonneg_left hlog hrpos.le
    unfold klFun
    linarith

lemma setLIntegral_rnDeriv_slice_le_one {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    (Q : Measure (X × Y)) [IsProbabilityMeasure Q]
    (hQac : Q ≪ (Q.map Prod.fst).prod (Q.map Prod.snd)) (x : X) :
    ∫⁻ xy in ({x} ×ˢ (univ : Set Y)), Q.rnDeriv ((Q.map Prod.fst).prod (Q.map Prod.snd)) xy ∂Q ≤ 1 := by
  set R : Measure (X × Y) := (Q.map Prod.fst).prod (Q.map Prod.snd)
  set Qx : Measure X := Q.map Prod.fst
  set Qy : Measure Y := Q.map Prod.snd
  set S : Set (X × Y) := {x} ×ˢ (univ : Set Y)
  have hS : MeasurableSet S := (measurableSet_singleton x).prod MeasurableSet.univ
  have hQS : Q S = Qx {x} := by
    rw [Measure.map_apply measurable_fst (measurableSet_singleton x)]
    congr 1; ext ⟨x', y'⟩; simp [S]
  by_cases hx0 : Qx {x} = 0
  · have : Q.restrict S = 0 := by
      rw [Measure.restrict_eq_zero, hQS, hx0]
    simp [this]
  · set c : ℝ≥0∞ := (Qx {x})⁻¹
    have hc_ne_top : c ≠ ∞ := ENNReal.inv_ne_top.mpr hx0
    have hQx_ne_top : Qx {x} ≠ ∞ := measure_ne_top Qx {x}
    have hbound : ∀ A : Set (X × Y), MeasurableSet A → Q (A ∩ S) ≤ c * R (A ∩ S) := by
      intro A hA
      set Ay : Set Y := {y | (x, y) ∈ A}
      have hAy : MeasurableSet Ay := hA.preimage (measurable_const.prodMk measurable_id)
      have hAS : A ∩ S = {x} ×ˢ Ay := by
        ext ⟨x', y'⟩
        simp only [mem_inter_iff, mem_prod, mem_singleton_iff, mem_univ, and_true, S, Ay, mem_ofPred_eq]
        constructor
        · rintro ⟨hmem, rfl⟩; exact ⟨rfl, hmem⟩
        · rintro ⟨rfl, hmem⟩; exact ⟨hmem, rfl⟩
      rw [hAS]
      have h1 : Q ({x} ×ˢ Ay) ≤ Qy Ay := by
        rw [Measure.map_apply measurable_snd hAy]
        exact measure_mono (show {x} ×ˢ Ay ⊆ Prod.snd ⁻¹' Ay from fun _ hy => hy.2)
      have h2 : R ({x} ×ˢ Ay) = Qx {x} * Qy Ay := Measure.prod_prod {x} Ay
      rw [h2, ← mul_assoc, ENNReal.inv_mul_cancel hx0 hQx_ne_top, one_mul]
      exact h1
    have hae_R : ∀ᵐ xy ∂(R.restrict S), Q.rnDeriv R xy ≤ c := by
      have hnull : R ({xy | c < Q.rnDeriv R xy} ∩ S) = 0 := by
        have hcov : {xy | c < Q.rnDeriv R xy} ⊆
            ⋃ n : ℕ, {xy | c + (((n + 1 : ℕ) : ℝ≥0∞)⁻¹) ≤ Q.rnDeriv R xy} := by
          intro xy hxy
          simp only [mem_iUnion, mem_ofPred_eq]
          by_cases htop : Q.rnDeriv R xy = ∞
          · exact ⟨0, by simp [htop]⟩
          · have hlt : c.toReal < (Q.rnDeriv R xy).toReal :=
              (ENNReal.toReal_lt_toReal hc_ne_top htop).mpr hxy
            obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
            refine ⟨n, ?_⟩
            have hinv : (((n + 1 : ℕ) : ℝ≥0∞)⁻¹) = ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
              rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity), ← Nat.cast_add_one,
                ENNReal.ofReal_natCast]
            rw [← ENNReal.ofReal_toReal hc_ne_top, ← ENNReal.ofReal_toReal htop, hinv,
              ← ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity)]
            exact ENNReal.ofReal_le_ofReal (by linarith)
        refine measure_mono_null (inter_subset_inter_left S hcov) ?_
        rw [iUnion_inter, measure_iUnion_null_iff]
        intro n
        set E := {xy | c + (((n + 1 : ℕ) : ℝ≥0∞)⁻¹) ≤ Q.rnDeriv R xy}
        have hE : MeasurableSet E :=
          measurableSet_le measurable_const (Measure.measurable_rnDeriv Q R)
        have hES : MeasurableSet (E ∩ S) := hE.inter hS
        have hle_left : (c + (((n + 1 : ℕ) : ℝ≥0∞)⁻¹)) * R (E ∩ S) ≤ Q (E ∩ S) := by
          calc (c + (((n + 1 : ℕ) : ℝ≥0∞)⁻¹)) * R (E ∩ S)
              = ∫⁻ _ in (E ∩ S), (c + (((n + 1 : ℕ) : ℝ≥0∞)⁻¹)) ∂ R := by simp
            _ ≤ ∫⁻ xy in (E ∩ S), Q.rnDeriv R xy ∂ R :=
                setLIntegral_mono_ae (Measure.measurable_rnDeriv Q R).aemeasurable
                  (ae_of_all _ fun xy hxy => hxy.1)
            _ = Q (E ∩ S) := Measure.setLIntegral_rnDeriv' hQac hES
        have hle_both : (c + (((n + 1 : ℕ) : ℝ≥0∞)⁻¹)) * R (E ∩ S) ≤ c * R (E ∩ S) :=
          hle_left.trans (hbound E hE)
        have hlt_coeff : c < c + (((n + 1 : ℕ) : ℝ≥0∞)⁻¹) :=
          ENNReal.lt_add_right hc_ne_top (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))
        by_contra hne
        have hfin_R : R (E ∩ S) ≠ ∞ := measure_ne_top R _
        have hstrict : c * R (E ∩ S) < (c + (((n + 1 : ℕ) : ℝ≥0∞)⁻¹)) * R (E ∩ S) := by
          rw [mul_comm c, mul_comm (c + _)]
          exact ENNReal.mul_lt_mul_right hne hfin_R hlt_coeff
        exact not_lt_of_ge hle_both hstrict
      rw [ae_iff]
      simp only [not_le]
      rw [Measure.restrict_apply' hS]
      exact hnull
    have hae_Q : ∀ᵐ xy ∂(Q.restrict S), Q.rnDeriv R xy ≤ c :=
      (hQac.restrict S) hae_R
    calc ∫⁻ xy in S, Q.rnDeriv R xy ∂Q
        ≤ ∫⁻ _ in S, c ∂Q := lintegral_mono_ae hae_Q
      _ = c * Q S := by simp
      _ = (Qx {x})⁻¹ * Qx {x} := by rw [hQS]
      _ = 1 := ENNReal.inv_mul_cancel hx0 hQx_ne_top

lemma setLIntegral_rnDeriv_slice_snd_le_one {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    (Q : Measure (X × Y)) [IsProbabilityMeasure Q]
    (hQac : Q ≪ (Q.map Prod.fst).prod (Q.map Prod.snd)) (y : Y) :
    ∫⁻ xy in ((univ : Set X) ×ˢ {y}), Q.rnDeriv ((Q.map Prod.fst).prod (Q.map Prod.snd)) xy ∂Q ≤ 1 := by
  set R : Measure (X × Y) := (Q.map Prod.fst).prod (Q.map Prod.snd)
  set Qx : Measure X := Q.map Prod.fst
  set Qy : Measure Y := Q.map Prod.snd
  set S : Set (X × Y) := (univ : Set X) ×ˢ {y}
  have hS : MeasurableSet S := MeasurableSet.univ.prod (measurableSet_singleton y)
  have hQS : Q S = Qy {y} := by
    rw [Measure.map_apply measurable_snd (measurableSet_singleton y)]
    congr 1; ext ⟨x', y'⟩; simp [S]
  by_cases hy0 : Qy {y} = 0
  · have : Q.restrict S = 0 := by
      rw [Measure.restrict_eq_zero, hQS, hy0]
    simp [this]
  · set c : ℝ≥0∞ := (Qy {y})⁻¹
    have hc_ne_top : c ≠ ∞ := ENNReal.inv_ne_top.mpr hy0
    have hQy_ne_top : Qy {y} ≠ ∞ := measure_ne_top Qy {y}
    have hbound : ∀ A : Set (X × Y), MeasurableSet A → Q (A ∩ S) ≤ c * R (A ∩ S) := by
      intro A hA
      set Ax : Set X := {x | (x, y) ∈ A}
      have hAx : MeasurableSet Ax := hA.preimage (measurable_id.prodMk measurable_const)
      have hAS : A ∩ S = Ax ×ˢ {y} := by
        ext ⟨x', y'⟩
        simp only [mem_inter_iff, mem_prod, mem_singleton_iff, mem_univ, true_and, S, Ax, mem_ofPred_eq]
        constructor
        · rintro ⟨hmem, rfl⟩; exact ⟨hmem, rfl⟩
        · rintro ⟨hmem, rfl⟩; exact ⟨hmem, rfl⟩
      rw [hAS]
      have h1 : Q (Ax ×ˢ {y}) ≤ Qx Ax := by
        rw [Measure.map_apply measurable_fst hAx]
        exact measure_mono (show Ax ×ˢ {y} ⊆ Prod.fst ⁻¹' Ax from fun _ hx => hx.1)
      have h2 : R (Ax ×ˢ {y}) = Qx Ax * Qy {y} := Measure.prod_prod Ax {y}
      rw [h2, mul_left_comm, ENNReal.inv_mul_cancel hy0 hQy_ne_top, mul_one]
      exact h1
    have hae_R : ∀ᵐ xy ∂(R.restrict S), Q.rnDeriv R xy ≤ c := by
      have hnull : R ({xy | c < Q.rnDeriv R xy} ∩ S) = 0 := by
        have hcov : {xy | c < Q.rnDeriv R xy} ⊆
            ⋃ n : ℕ, {xy | c + (((n + 1 : ℕ) : ℝ≥0∞)⁻¹) ≤ Q.rnDeriv R xy} := by
          intro xy hxy
          simp only [mem_iUnion, mem_ofPred_eq]
          by_cases htop : Q.rnDeriv R xy = ∞
          · exact ⟨0, by simp [htop]⟩
          · have hlt : c.toReal < (Q.rnDeriv R xy).toReal :=
              (ENNReal.toReal_lt_toReal hc_ne_top htop).mpr hxy
            obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
            refine ⟨n, ?_⟩
            have hinv : (((n + 1 : ℕ) : ℝ≥0∞)⁻¹) = ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
              rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity), ← Nat.cast_add_one,
                ENNReal.ofReal_natCast]
            rw [← ENNReal.ofReal_toReal hc_ne_top, ← ENNReal.ofReal_toReal htop, hinv,
              ← ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity)]
            exact ENNReal.ofReal_le_ofReal (by linarith)
        refine measure_mono_null (inter_subset_inter_left S hcov) ?_
        rw [iUnion_inter, measure_iUnion_null_iff]
        intro n
        set E := {xy | c + (((n + 1 : ℕ) : ℝ≥0∞)⁻¹) ≤ Q.rnDeriv R xy}
        have hE : MeasurableSet E :=
          measurableSet_le measurable_const (Measure.measurable_rnDeriv Q R)
        have hES : MeasurableSet (E ∩ S) := hE.inter hS
        have hle_left : (c + (((n + 1 : ℕ) : ℝ≥0∞)⁻¹)) * R (E ∩ S) ≤ Q (E ∩ S) := by
          calc (c + (((n + 1 : ℕ) : ℝ≥0∞)⁻¹)) * R (E ∩ S)
              = ∫⁻ _ in (E ∩ S), (c + (((n + 1 : ℕ) : ℝ≥0∞)⁻¹)) ∂ R := by simp
            _ ≤ ∫⁻ xy in (E ∩ S), Q.rnDeriv R xy ∂ R :=
                setLIntegral_mono_ae (Measure.measurable_rnDeriv Q R).aemeasurable
                  (ae_of_all _ fun xy hxy => hxy.1)
            _ = Q (E ∩ S) := Measure.setLIntegral_rnDeriv' hQac hES
        have hle_both : (c + (((n + 1 : ℕ) : ℝ≥0∞)⁻¹)) * R (E ∩ S) ≤ c * R (E ∩ S) :=
          hle_left.trans (hbound E hE)
        have hlt_coeff : c < c + (((n + 1 : ℕ) : ℝ≥0∞)⁻¹) :=
          ENNReal.lt_add_right hc_ne_top (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))
        by_contra hne
        have hfin_R : R (E ∩ S) ≠ ∞ := measure_ne_top R _
        have hstrict : c * R (E ∩ S) < (c + (((n + 1 : ℕ) : ℝ≥0∞)⁻¹)) * R (E ∩ S) := by
          rw [mul_comm c, mul_comm (c + _)]
          exact ENNReal.mul_lt_mul_right hne hfin_R hlt_coeff
        exact not_lt_of_ge hle_both hstrict
      rw [ae_iff]
      simp only [not_le]
      rw [Measure.restrict_apply' hS]
      exact hnull
    have hae_Q : ∀ᵐ xy ∂(Q.restrict S), Q.rnDeriv R xy ≤ c :=
      (hQac.restrict S) hae_R
    calc ∫⁻ xy in S, Q.rnDeriv R xy ∂Q
        ≤ ∫⁻ _ in S, c ∂Q := lintegral_mono_ae hae_Q
      _ = c * Q S := by simp
      _ = (Qy {y})⁻¹ * Qy {y} := by rw [hQS]
      _ = 1 := ENNReal.inv_mul_cancel hy0 hQy_ne_top

lemma jointInformation_le_budgetCost {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    (Q : Measure (X × Y)) [IsProbabilityMeasure Q]
    (u : X → ℝ≥0) (v : Y → ℝ≥0)
    (hu : Measurable u) (hv : Measurable v)
    (hsum : (∑' x, (u x : ℝ≥0∞)) + (∑' y, (v y : ℝ≥0∞)) ≤ 1) :
    klDiv Q ((Q.map Prod.fst).prod (Q.map Prod.snd)) ≤
      ∫⁻ xy, negLogENN (u xy.1 + v xy.2) ∂Q := by
  set R : Measure (X × Y) := (Q.map Prod.fst).prod (Q.map Prod.snd)
  set cost : ℝ≥0∞ := ∫⁻ xy, negLogENN (u xy.1 + v xy.2) ∂Q
  by_cases hcost_top : cost = ∞
  · rw [hcost_top]; exact le_top
  have hu_le : (∑' x, (u x : ℝ≥0∞)) ≤ 1 := le_trans le_self_add hsum
  have hv_le : (∑' y, (v y : ℝ≥0∞)) ≤ 1 := le_trans le_add_self hsum
  have hSu : ({x | u x ≠ 0} : Set X).Countable :=
    countable_support_of_tsum_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top hu_le)
  have hSv : ({y | v y ≠ 0} : Set Y).Countable :=
    countable_support_of_tsum_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top hv_le)
  have huv_le_one : ∀ x y, (u x + v y : ℝ≥0) ≤ 1 := by
    intro x y
    have h1 : ((u x + v y : ℝ≥0) : ℝ≥0∞) ≤ 1 := by
      calc ((u x + v y : ℝ≥0) : ℝ≥0∞)
          = (u x : ℝ≥0∞) + (v y : ℝ≥0∞) := by simp
        _ ≤ (∑' x', (u x' : ℝ≥0∞)) + (∑' y', (v y' : ℝ≥0∞)) :=
            add_le_add (ENNReal.le_tsum x) (ENNReal.le_tsum y)
        _ ≤ 1 := hsum
    exact_mod_cast h1
  have hae_pos : ∀ᵐ xy ∂Q, u xy.1 + v xy.2 ≠ 0 := by
    have hmeas : Measurable (fun xy : X × Y => negLogENN (u xy.1 + v xy.2)) :=
      measurable_negLogENN.comp ((hu.comp measurable_fst).add (hv.comp measurable_snd))
    have hlt := ae_lt_top hmeas hcost_top
    filter_upwards [hlt] with xy hxy hzero
    rw [hzero, negLogENN_zero] at hxy
    exact lt_irrefl ∞ hxy
  have hQac : Q ≪ R := by
    refine Measure.AbsolutelyContinuous.mk fun B hB hRB => ?_
    have hzero_set : Q {xy | u xy.1 + v xy.2 = 0} = 0 := by
      simpa [ae_iff] using hae_pos
    have hcov : B ⊆ {xy | u xy.1 + v xy.2 = 0} ∪
        (⋃ x ∈ {x | u x ≠ 0}, B ∩ ({x} ×ˢ Set.univ)) ∪
        (⋃ y ∈ {y | v y ≠ 0}, B ∩ (Set.univ ×ˢ {y})) := by
      intro ⟨x, y⟩ hxy
      by_cases huv : u x + v y = 0
      · exact Or.inl (Or.inl huv)
      · have hne : u x ≠ 0 ∨ v y ≠ 0 := by
          by_contra h
          push Not at h
          exact huv (by simp [h.1, h.2])
        rcases hne with hux | hvy
        · exact Or.inl (Or.inr (mem_biUnion hux ⟨hxy, rfl, trivial⟩))
        · exact Or.inr (mem_biUnion hvy ⟨hxy, trivial, rfl⟩)
    refine measure_mono_null hcov ?_
    refine measure_union_null (measure_union_null hzero_set ?_) ?_
    · rw [measure_biUnion_null_iff hSu]
      intro x _
      set Bx : Set Y := {y | (x, y) ∈ B}
      have hBx : MeasurableSet Bx := hB.preimage (measurable_const.prodMk measurable_id)
      have hEq : B ∩ ({x} ×ˢ Set.univ) = {x} ×ˢ Bx := by
        ext ⟨x', y'⟩
        simp only [mem_inter_iff, mem_prod, mem_singleton_iff, Set.mem_univ, and_true, Bx, mem_ofPred_eq]
        constructor
        · rintro ⟨hmem, rfl⟩; exact ⟨rfl, hmem⟩
        · rintro ⟨rfl, hmem⟩; exact ⟨hmem, rfl⟩
      rw [hEq]
      have hR0 : Q.map Prod.fst {x} * Q.map Prod.snd Bx = 0 := by
        rw [← Measure.prod_prod]
        exact measure_mono_null (hEq ▸ inter_subset_left) hRB
      rcases mul_eq_zero.mp hR0 with h1 | h2
      · refine measure_mono_null (show {x} ×ˢ Bx ⊆ Prod.fst ⁻¹' {x} from fun _ h => h.1) ?_
        rwa [← Measure.map_apply measurable_fst (measurableSet_singleton x)]
      · refine measure_mono_null (show {x} ×ˢ Bx ⊆ Prod.snd ⁻¹' Bx from fun _ h => h.2) ?_
        rwa [← Measure.map_apply measurable_snd hBx]
    · rw [measure_biUnion_null_iff hSv]
      intro y _
      set By : Set X := {x | (x, y) ∈ B}
      have hBy : MeasurableSet By := hB.preimage (measurable_id.prodMk measurable_const)
      have hEq : B ∩ (Set.univ ×ˢ {y}) = By ×ˢ {y} := by
        ext ⟨x', y'⟩
        simp only [mem_inter_iff, mem_prod, mem_singleton_iff, Set.mem_univ, true_and, By, mem_ofPred_eq]
        constructor
        · rintro ⟨hmem, rfl⟩; exact ⟨hmem, rfl⟩
        · rintro ⟨hmem, rfl⟩; exact ⟨hmem, rfl⟩
      rw [hEq]
      have hR0 : Q.map Prod.fst By * Q.map Prod.snd {y} = 0 := by
        rw [← Measure.prod_prod]
        exact measure_mono_null (hEq ▸ inter_subset_left) hRB
      rcases mul_eq_zero.mp hR0 with h1 | h2
      · refine measure_mono_null (show By ×ˢ {y} ⊆ Prod.fst ⁻¹' By from fun _ h => h.1) ?_
        rwa [← Measure.map_apply measurable_fst hBy]
      · refine measure_mono_null (show By ×ˢ {y} ⊆ Prod.snd ⁻¹' {y} from fun _ h => h.2) ?_
        rwa [← Measure.map_apply measurable_snd (measurableSet_singleton y)]
  set f : X × Y → ℝ≥0∞ := Q.rnDeriv R
  have hf_meas : Measurable f := Measure.measurable_rnDeriv Q R
  have hu_int : ∫⁻ xy, (u xy.1 : ℝ≥0∞) * f xy ∂Q ≤ ∑' x, (u x : ℝ≥0∞) := by
    have : Countable ({x | u x ≠ 0} : Set X) := hSu.to_subtype
    have hfun : (fun xy : X × Y => (u xy.1 : ℝ≥0∞) * f xy) =
        fun xy => ∑' x : ({x | u x ≠ 0} : Set X),
          ({x.1} ×ˢ (Set.univ : Set Y)).indicator (fun xy => (u x.1 : ℝ≥0∞) * f xy) xy := by
      ext ⟨x, y⟩
      by_cases hx : u x = 0
      · rw [hx, ENNReal.coe_zero, zero_mul]
        symm
        refine ENNReal.tsum_eq_zero.mpr fun x' => ?_
        apply indicator_of_notMem
        simp only [mem_prod, mem_singleton_iff, Set.mem_univ, and_true]
        exact fun h => x'.2 (h ▸ hx)
      · rw [tsum_eq_single ⟨x, hx⟩]
        · simp
        · intro x' hx'
          have hne : x ≠ x'.1 := fun h => hx' (Subtype.ext h.symm)
          simp [hne]
    rw [hfun]
    rw [lintegral_tsum (f := fun (x : ({x | u x ≠ 0} : Set X)) (xy : X × Y) =>
        ({x.1} ×ˢ (Set.univ : Set Y)).indicator (fun xy => (u x.1 : ℝ≥0∞) * f xy) xy) fun x =>
      ((measurable_const.mul hf_meas).indicator
        ((measurableSet_singleton x.1).prod MeasurableSet.univ)).aemeasurable]
    calc ∑' x : ({x | u x ≠ 0} : Set X),
            ∫⁻ xy, ({x.1} ×ˢ (Set.univ : Set Y)).indicator (fun xy => (u x.1 : ℝ≥0∞) * f xy) xy ∂Q
        = ∑' x : ({x | u x ≠ 0} : Set X), (u x.1 : ℝ≥0∞) * ∫⁻ xy in ({x.1} ×ˢ Set.univ), f xy ∂Q := by
          congr 1; ext x
          rw [lintegral_indicator ((measurableSet_singleton x.1).prod MeasurableSet.univ),
            lintegral_const_mul _ hf_meas]
      _ ≤ ∑' x : ({x | u x ≠ 0} : Set X), (u x.1 : ℝ≥0∞) * 1 := by
          refine ENNReal.tsum_le_tsum fun x => ?_
          gcongr
          exact setLIntegral_rnDeriv_slice_le_one Q hQac x.1
      _ = ∑' x, (u x : ℝ≥0∞) := by
          simp only [mul_one]
          exact tsum_subtype_eq_of_support_subset (f := fun x => (u x : ℝ≥0∞))
            (s := {x | u x ≠ 0}) fun x hx => by simpa using hx
  have hv_int : ∫⁻ xy, (v xy.2 : ℝ≥0∞) * f xy ∂Q ≤ ∑' y, (v y : ℝ≥0∞) := by
    have : Countable ({y | v y ≠ 0} : Set Y) := hSv.to_subtype
    have hfun : (fun xy : X × Y => (v xy.2 : ℝ≥0∞) * f xy) =
        fun xy => ∑' y : ({y | v y ≠ 0} : Set Y),
          ((Set.univ : Set X) ×ˢ {y.1}).indicator (fun xy => (v y.1 : ℝ≥0∞) * f xy) xy := by
      ext ⟨x, y⟩
      by_cases hy : v y = 0
      · rw [hy, ENNReal.coe_zero, zero_mul]
        symm
        refine ENNReal.tsum_eq_zero.mpr fun y' => ?_
        apply indicator_of_notMem
        simp only [mem_prod, mem_singleton_iff, Set.mem_univ, true_and]
        exact fun h => y'.2 (h ▸ hy)
      · rw [tsum_eq_single ⟨y, hy⟩]
        · simp
        · intro y' hy'
          have hne : y ≠ y'.1 := fun h => hy' (Subtype.ext h.symm)
          simp [hne]
    rw [hfun]
    rw [lintegral_tsum (f := fun (y : ({y | v y ≠ 0} : Set Y)) (xy : X × Y) =>
        ((Set.univ : Set X) ×ˢ {y.1}).indicator (fun xy => (v y.1 : ℝ≥0∞) * f xy) xy) fun y =>
      ((measurable_const.mul hf_meas).indicator
        (MeasurableSet.univ.prod (measurableSet_singleton y.1))).aemeasurable]
    calc ∑' y : ({y | v y ≠ 0} : Set Y),
            ∫⁻ xy, ((Set.univ : Set X) ×ˢ {y.1}).indicator (fun xy => (v y.1 : ℝ≥0∞) * f xy) xy ∂Q
        = ∑' y : ({y | v y ≠ 0} : Set Y), (v y.1 : ℝ≥0∞) * ∫⁻ xy in ((Set.univ : Set X) ×ˢ {y.1}), f xy ∂Q := by
          congr 1; ext y
          rw [lintegral_indicator (MeasurableSet.univ.prod (measurableSet_singleton y.1)),
            lintegral_const_mul _ hf_meas]
      _ ≤ ∑' y : ({y | v y ≠ 0} : Set Y), (v y.1 : ℝ≥0∞) * 1 := by
          refine ENNReal.tsum_le_tsum fun y => ?_
          gcongr
          exact setLIntegral_rnDeriv_slice_snd_le_one Q hQac y.1
      _ = ∑' y, (v y : ℝ≥0∞) := by
          simp only [mul_one]
          exact tsum_subtype_eq_of_support_subset (f := fun y => (v y : ℝ≥0∞))
            (s := {y | v y ≠ 0}) fun y hy => by simpa using hy
  have hmeas_u_enn : Measurable (fun xy : X × Y => (u xy.1 : ℝ≥0∞)) := by fun_prop
  have hmeas_uv : Measurable (fun xy : X × Y => ((u xy.1 + v xy.2 : ℝ≥0) : ℝ≥0∞)) := by fun_prop
  have huv_int : ∫⁻ xy, ((u xy.1 + v xy.2 : ℝ≥0) : ℝ≥0∞) * f xy ∂Q ≤ 1 := by
    have hadd : (fun xy : X × Y => ((u xy.1 + v xy.2 : ℝ≥0) : ℝ≥0∞) * f xy) =
        fun xy => (u xy.1 : ℝ≥0∞) * f xy + (v xy.2 : ℝ≥0∞) * f xy := by
      ext xy; simp [add_mul]
    have hmeas_uf : Measurable (fun xy : X × Y => (u xy.1 : ℝ≥0∞) * f xy) := hmeas_u_enn.mul hf_meas
    rw [hadd, lintegral_add_left hmeas_uf]
    exact (add_le_add hu_int hv_int).trans hsum
  rw [klDiv_eq_lintegral_klFun_of_ac hQac]
  have hf_lt_top : ∀ᵐ xy ∂ R, f xy < ∞ := Measure.rnDeriv_lt_top Q R
  have hf_zero_on_null : ∀ᵐ xy ∂ R, u xy.1 + v xy.2 = 0 → f xy = 0 := by
    have hZ : MeasurableSet {xy : X × Y | u xy.1 + v xy.2 = 0} :=
      (measurableSet_singleton 0).preimage ((hu.comp measurable_fst).add (hv.comp measurable_snd))
    have hQZ : Q {xy : X × Y | u xy.1 + v xy.2 = 0} = 0 := by simpa [ae_iff] using hae_pos
    have hint0 : ∫⁻ xy in {xy : X × Y | u xy.1 + v xy.2 = 0}, f xy ∂ R = 0 := by
      rw [Measure.setLIntegral_rnDeriv' hQac hZ, hQZ]
    rw [lintegral_eq_zero_iff hf_meas] at hint0
    exact (ae_restrict_iff' hZ).mp hint0
  have hpt : ∀ᵐ xy ∂ R,
      ENNReal.ofReal (klFun (f xy).toReal) + 2 * f xy ≤
        f xy * negLogENN (u xy.1 + v xy.2) +
          ((u xy.1 + v xy.2 : ℝ≥0) : ℝ≥0∞) * f xy * f xy + 1 := by
    filter_upwards [hf_lt_top, hf_zero_on_null] with xy hfin hzero
    by_cases hf0 : f xy = 0
    · simp [hf0, klFun]
    · have huv0 : u xy.1 + v xy.2 ≠ 0 := fun h => hf0 (hzero h)
      have ha_pos : (0 : ℝ) < ((u xy.1 + v xy.2 : ℝ≥0) : ℝ) :=
        NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr huv0)
      have ha_le : ((u xy.1 + v xy.2 : ℝ≥0) : ℝ) ≤ 1 :=
        NNReal.coe_le_coe.mpr (huv_le_one xy.1 xy.2)
      have hr_nonneg : 0 ≤ (f xy).toReal := ENNReal.toReal_nonneg
      have hineq := klFun_add_two_mul_le ha_pos hr_nonneg
      have hlog_nonneg : 0 ≤ -Real.log ((u xy.1 + v xy.2 : ℝ≥0) : ℝ) :=
        neg_nonneg.mpr (Real.log_nonpos ha_pos.le ha_le)
      have hLHS : ENNReal.ofReal (klFun (f xy).toReal) + 2 * f xy =
          ENNReal.ofReal (klFun (f xy).toReal + 2 * (f xy).toReal) := by
        rw [ENNReal.ofReal_add (klFun_nonneg hr_nonneg) (by positivity),
          ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_toReal hfin.ne]
      have hRHS : f xy * negLogENN (u xy.1 + v xy.2) +
          ((u xy.1 + v xy.2 : ℝ≥0) : ℝ≥0∞) * f xy * f xy + 1 =
          ENNReal.ofReal ((f xy).toReal * (-Real.log ((u xy.1 + v xy.2 : ℝ≥0) : ℝ)) +
            ((u xy.1 + v xy.2 : ℝ≥0) : ℝ) * (f xy).toReal * (f xy).toReal + 1) := by
        rw [negLogENN_of_ne_zero huv0,
          ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add (mul_nonneg hr_nonneg hlog_nonneg) (by positivity),
          ENNReal.ofReal_mul hr_nonneg, ENNReal.ofReal_toReal hfin.ne,
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul ha_pos.le,
          ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_toReal hfin.ne, ENNReal.ofReal_one]
      rw [hLHS, hRHS]
      exact ENNReal.ofReal_le_ofReal hineq
  have hmeas_kl : Measurable (fun xy => ENNReal.ofReal (klFun (f xy).toReal)) := by fun_prop
  have hmeas_g : Measurable (fun xy : X × Y => negLogENN (u xy.1 + v xy.2)) :=
    measurable_negLogENN.comp ((hu.comp measurable_fst).add (hv.comp measurable_snd))
  have hmeas_fg : Measurable (fun xy : X × Y => f xy * negLogENN (u xy.1 + v xy.2)) :=
    hf_meas.mul hmeas_g
  have hmeas_uvff : Measurable (fun xy : X × Y => ((u xy.1 + v xy.2 : ℝ≥0) : ℝ≥0∞) * f xy * f xy) :=
    (hmeas_uv.mul hf_meas).mul hf_meas
  have hmeas_sum12 : Measurable (fun xy : X × Y =>
      f xy * negLogENN (u xy.1 + v xy.2) + ((u xy.1 + v xy.2 : ℝ≥0) : ℝ≥0∞) * f xy * f xy) :=
    hmeas_fg.add hmeas_uvff
  have hint_le := lintegral_mono_ae hpt
  have hf_int : ∫⁻ a, f a ∂ R = 1 := by
    rw [← setLIntegral_univ, Measure.setLIntegral_rnDeriv' hQac MeasurableSet.univ, measure_univ]
  rw [lintegral_add_left hmeas_kl, lintegral_const_mul _ hf_meas, hf_int, mul_one] at hint_le
  rw [lintegral_add_left hmeas_sum12, lintegral_add_left hmeas_fg] at hint_le
  have hterm1 : ∫⁻ xy, f xy * negLogENN (u xy.1 + v xy.2) ∂ R = cost := by
    have hwd := Measure.withDensity_rnDeriv_eq Q R hQac
    dsimp only [cost]
    conv_rhs => rw [← hwd]
    rw [lintegral_withDensity_eq_lintegral_mul _ hf_meas hmeas_g]
    rfl
  have hterm2 : ∫⁻ xy, ((u xy.1 + v xy.2 : ℝ≥0) : ℝ≥0∞) * f xy * f xy ∂ R ≤ 1 := by
    have hwd := Measure.withDensity_rnDeriv_eq Q R hQac
    have hmeas_uvf : Measurable (fun xy : X × Y => ((u xy.1 + v xy.2 : ℝ≥0) : ℝ≥0∞) * f xy) :=
      hmeas_uv.mul hf_meas
    have heq : ∫⁻ xy, ((u xy.1 + v xy.2 : ℝ≥0) : ℝ≥0∞) * f xy * f xy ∂ R =
        ∫⁻ xy, ((u xy.1 + v xy.2 : ℝ≥0) : ℝ≥0∞) * f xy ∂Q := by
      conv_rhs => rw [← hwd]
      rw [lintegral_withDensity_eq_lintegral_mul _ hf_meas hmeas_uvf]
      congr 1; ext xy; simp only [Pi.mul_apply]; ring
    rw [heq]
    exact huv_int
  have hterm3 : ∫⁻ _ : X × Y, (1 : ℝ≥0∞) ∂ R = 1 := by
    have : IsProbabilityMeasure (Q.map Prod.fst) := Measure.isProbabilityMeasure_map measurable_fst.aemeasurable
    have : IsProbabilityMeasure (Q.map Prod.snd) := Measure.isProbabilityMeasure_map measurable_snd.aemeasurable
    simp [R]
  rw [hterm1, hterm3] at hint_le
  have hbound2 : (∫⁻ xy, ENNReal.ofReal (klFun (f xy).toReal) ∂ R) + 2 ≤ cost + 2 := by
    calc (∫⁻ xy, ENNReal.ofReal (klFun (f xy).toReal) ∂ R) + 2
        ≤ cost + (∫⁻ xy, ((u xy.1 + v xy.2 : ℝ≥0) : ℝ≥0∞) * f xy * f xy ∂ R) + 1 := hint_le
      _ ≤ cost + 1 + 1 := by gcongr
      _ = cost + 2 := by rw [add_assoc]; norm_num
  exact (ENNReal.add_le_add_iff_right (by simp : (2 : ℝ≥0∞) ≠ ∞)).mp hbound2

theorem finite_duality {ι₁ ι₂ : Type} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (p : ι₁ → ι₂ → ℝ≥0) (hp : ∑ i, ∑ j, p i j = 1) :
    ∃ (u : ι₁ → ℝ≥0) (v : ι₂ → ℝ≥0)
      (Z : Type) (_ : Fintype Z) (_ : DecidableEq Z)
      (α : Z → ℝ≥0) (q : Z → ι₁ → ι₂ → ℝ≥0),
      (∑ i, u i) + (∑ j, v j) = 1 ∧
      (∀ z, 0 < α z) ∧
      (∑ z, α z = 1) ∧
      (∀ z, ∑ i, ∑ j, q z i j = 1) ∧
      (∀ i j, ∑ z, α z * q z i j = p i j) ∧
      (∀ z i j₁ j₂, q z i j₁ ≠ 0 → q z i j₂ ≠ 0 → j₁ = j₂) ∧
      (∀ z i₁ i₂ j, q z i₁ j ≠ 0 → q z i₂ j ≠ 0 → i₁ = i₂) ∧
      (∀ z i j, q z i j ≠ 0 → q z i j = u i + v j) := by
  classical
  have hpR : ∑ i : ι₁, ∑ j : ι₂, (p i j : ℝ) = 1 := by exact_mod_cast hp
  let u0 : ι₁ → ℝ := fun i => ∑ j : ι₂, (p i j : ℝ)
  let v0 : ι₂ → ℝ := fun _ => 0
  have hu0_nonneg : ∀ i, 0 ≤ u0 i := fun i => sum_nonneg fun j _ => (p i j).coe_nonneg
  have hv0_nonneg : ∀ j, 0 ≤ v0 j := fun _ => le_rfl
  have huv0_sum : (∑ i, u0 i) + (∑ j, v0 j) = 1 := by simp [u0, v0, hpR]
  have huv0_pos : ∀ i j, p i j ≠ 0 → 0 < u0 i + v0 j := by
    intro i j hij
    simp only [v0, add_zero, u0]
    have hpos : (0 : ℝ) < (p i j : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hij)
    exact lt_of_lt_of_le hpos (single_le_sum (fun j' _ => (p i j').coe_nonneg) (Finset.mem_univ j))
  let S : Finset (ι₁ × ι₂) := univ.filter fun ij => p ij.1 ij.2 ≠ 0
  have hS_nonempty : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have hall : ∀ i j, p i j = 0 := by
      intro i j
      by_contra hne
      have hmem : (i, j) ∈ S := by simp [S, hne]
      rw [h] at hmem
      exact notMem_empty _ hmem
    have : ∑ i : ι₁, ∑ j : ι₂, p i j = 0 := by simp [hall]
    rw [hp] at this
    exact one_ne_zero this
  obtain ⟨ij_min, hij_min_mem, hij_min_le⟩ := exists_min_image S (fun ij => (p ij.1 ij.2 : ℝ)) hS_nonempty
  set pmin : ℝ := (p ij_min.1 ij_min.2 : ℝ)
  have hpmin_pos : 0 < pmin := by
    have hne : p ij_min.1 ij_min.2 ≠ 0 := (mem_filter.mp hij_min_mem).2
    exact NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hne)
  let costR : (ι₁ → ℝ) × (ι₂ → ℝ) → ℝ := fun uv =>
    ∑ i : ι₁, ∑ j : ι₂, if p i j = 0 then 0 else (p i j : ℝ) * (-Real.log (uv.1 i + uv.2 j))
  set M0 : ℝ := costR (u0, v0)
  set δ : ℝ := Real.exp (-(M0 + 1) / pmin)
  have hδ_pos : 0 < δ := Real.exp_pos _
  have hdelta_of_le : ∀ (u : ι₁ → ℝ) (v : ι₂ → ℝ),
      (∀ i, 0 ≤ u i) → (∀ j, 0 ≤ v j) → (∑ i, u i) + (∑ j, v j) = 1 →
      (∀ i j, p i j ≠ 0 → 0 < u i + v j) → costR (u, v) ≤ M0 →
      ∀ i j, p i j ≠ 0 → δ ≤ u i + v j := by
    intro u v hu hv hsum hpos hcost i j hij
    have hterm_nonneg : ∀ i' j', 0 ≤ (if p i' j' = 0 then (0 : ℝ) else
        (p i' j' : ℝ) * (-Real.log (u i' + v j'))) := by
      intro i' j'
      split_ifs with h0
      · exact le_rfl
      · have hle1 : u i' + v j' ≤ 1 := by
          have := add_le_add (single_le_sum (fun a _ => hu a) (Finset.mem_univ i'))
            (single_le_sum (fun b _ => hv b) (Finset.mem_univ j'))
          linarith
        exact mul_nonneg (p i' j').coe_nonneg (neg_nonneg.mpr (Real.log_nonpos (hpos i' j' h0).le hle1))
    have hsingle : (p i j : ℝ) * (-Real.log (u i + v j)) ≤ costR (u, v) := by
      have h1 : (if p i j = 0 then (0 : ℝ) else (p i j : ℝ) * (-Real.log (u i + v j))) ≤
          ∑ j', if p i j' = 0 then (0 : ℝ) else (p i j' : ℝ) * (-Real.log (u i + v j')) :=
        single_le_sum (fun j' _ => hterm_nonneg i j') (Finset.mem_univ j)
      have h2 : (∑ j', if p i j' = 0 then (0 : ℝ) else (p i j' : ℝ) * (-Real.log (u i + v j'))) ≤
          costR (u, v) :=
        single_le_sum (fun i' _ => sum_nonneg fun j' _ => hterm_nonneg i' j') (Finset.mem_univ i)
      simpa [hij] using h1.trans h2
    have hpmin_le : pmin ≤ (p i j : ℝ) := hij_min_le (i, j) (by simp [S, hij])
    have hlog_nonneg : 0 ≤ -Real.log (u i + v j) := by
      have hle1 : u i + v j ≤ 1 := by
        have := add_le_add (single_le_sum (fun a _ => hu a) (Finset.mem_univ i))
          (single_le_sum (fun b _ => hv b) (Finset.mem_univ j))
        linarith
      exact neg_nonneg.mpr (Real.log_nonpos (hpos i j hij).le hle1)
    have hmul : pmin * (-Real.log (u i + v j)) ≤ M0 + 1 := by
      calc pmin * (-Real.log (u i + v j))
          ≤ (p i j : ℝ) * (-Real.log (u i + v j)) := mul_le_mul_of_nonneg_right hpmin_le hlog_nonneg
        _ ≤ costR (u, v) := hsingle
        _ ≤ M0 := hcost
        _ ≤ M0 + 1 := by linarith
    have hlog_ge : -(M0 + 1) / pmin ≤ Real.log (u i + v j) := by
      rw [div_le_iff₀ hpmin_pos]
      linarith
    calc δ = Real.exp (-(M0 + 1) / pmin) := rfl
      _ ≤ Real.exp (Real.log (u i + v j)) := Real.exp_le_exp.mpr hlog_ge
      _ = u i + v j := Real.exp_log (hpos i j hij)
  let K' : Set ((ι₁ → ℝ) × (ι₂ → ℝ)) :=
    {uv | (∀ i, 0 ≤ uv.1 i) ∧ (∀ j, 0 ≤ uv.2 j) ∧
      (∑ i, uv.1 i) + (∑ j, uv.2 j) = 1 ∧
      (∀ i j, p i j ≠ 0 → δ ≤ uv.1 i + uv.2 j)}
  have hK'_mem0 : (u0, v0) ∈ K' :=
    ⟨hu0_nonneg, hv0_nonneg, huv0_sum, hdelta_of_le u0 v0 hu0_nonneg hv0_nonneg huv0_sum huv0_pos le_rfl⟩
  have hK'_compact : IsCompact K' := by
    let B : Set ((ι₁ → ℝ) × (ι₂ → ℝ)) :=
      (Set.pi univ fun _ : ι₁ => Icc (0 : ℝ) 1) ×ˢ (Set.pi univ fun _ : ι₂ => Icc (0 : ℝ) 1)
    have hB_compact : IsCompact B :=
      (isCompact_univ_pi fun _ => isCompact_Icc).prod (isCompact_univ_pi fun _ => isCompact_Icc)
    have hK'_sub : K' ⊆ B := by
      rintro ⟨u, v⟩ ⟨hu, hv, hsum, _⟩
      refine ⟨fun i _ => ⟨hu i, ?_⟩, fun j _ => ⟨hv j, ?_⟩⟩
      · have h1 : u i ≤ ∑ i', u i' := single_le_sum (fun i' _ => hu i') (Finset.mem_univ i)
        have h2 : 0 ≤ ∑ j', v j' := sum_nonneg fun j' _ => hv j'
        linarith
      · have h1 : v j ≤ ∑ j', v j' := single_le_sum (fun j' _ => hv j') (Finset.mem_univ j)
        have h2 : 0 ≤ ∑ i', u i' := sum_nonneg fun i' _ => hu i'
        linarith
    have hK'_closed : IsClosed K' := by
      have h1 : IsClosed {uv : (ι₁ → ℝ) × (ι₂ → ℝ) | ∀ i, 0 ≤ uv.1 i} := by
        simp only [Set.ofPred_forall]
        exact isClosed_iInter fun i => isClosed_le continuous_const ((continuous_apply i).comp continuous_fst)
      have h2 : IsClosed {uv : (ι₁ → ℝ) × (ι₂ → ℝ) | ∀ j, 0 ≤ uv.2 j} := by
        simp only [Set.ofPred_forall]
        exact isClosed_iInter fun j => isClosed_le continuous_const ((continuous_apply j).comp continuous_snd)
      have h3 : IsClosed {uv : (ι₁ → ℝ) × (ι₂ → ℝ) | (∑ i, uv.1 i) + (∑ j, uv.2 j) = 1} :=
        isClosed_eq ((continuous_finsetSum _ fun i _ => (continuous_apply i).comp continuous_fst).add
          (continuous_finsetSum _ fun j _ => (continuous_apply j).comp continuous_snd)) continuous_const
      have h4 : IsClosed {uv : (ι₁ → ℝ) × (ι₂ → ℝ) | ∀ i j, p i j ≠ 0 → δ ≤ uv.1 i + uv.2 j} := by
        simp only [Set.ofPred_forall]
        exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
          isClosed_le continuous_const (((continuous_apply i).comp continuous_fst).add
            ((continuous_apply j).comp continuous_snd))
      exact h1.inter (h2.inter (h3.inter h4))
    exact hB_compact.of_isClosed_subset hK'_closed hK'_sub
  have hcost_cont : ContinuousOn costR K' := by
    refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => ?_
    by_cases h0 : p i j = 0
    · simp only [h0, ↓reduceIte]; exact continuousOn_const
    · simp only [h0, ↓reduceIte]
      refine continuousOn_const.mul (ContinuousOn.neg ?_)
      have hsum_cont : ContinuousOn (fun uv : (ι₁ → ℝ) × (ι₂ → ℝ) => uv.1 i + uv.2 j) K' :=
        (((continuous_apply i).comp continuous_fst).add ((continuous_apply j).comp continuous_snd)).continuousOn
      refine hsum_cont.log ?_
      intro uv huv
      exact (lt_of_lt_of_le hδ_pos (huv.2.2.2 i j h0)).ne'
  obtain ⟨⟨uS, vS⟩, hmin_mem, hmin_le⟩ := hK'_compact.exists_isMinOn ⟨(u0, v0), hK'_mem0⟩ hcost_cont
  have huS_nonneg : ∀ i, 0 ≤ uS i := hmin_mem.1
  have hvS_nonneg : ∀ j, 0 ≤ vS j := hmin_mem.2.1
  have huvS_sum : (∑ i, uS i) + (∑ j, vS j) = 1 := hmin_mem.2.2.1
  have huvS_pos : ∀ i j, p i j ≠ 0 → 0 < uS i + vS j :=
    fun i j hij => lt_of_lt_of_le hδ_pos (hmin_mem.2.2.2 i j hij)
  have hmin_global : ∀ (u : ι₁ → ℝ) (v : ι₂ → ℝ),
      (∀ i, 0 ≤ u i) → (∀ j, 0 ≤ v j) → (∑ i, u i) + (∑ j, v j) = 1 →
      (∀ i j, p i j ≠ 0 → 0 < u i + v j) → costR (uS, vS) ≤ costR (u, v) := by
    intro u v hu hv hsum hpos
    by_cases hle : costR (u, v) ≤ M0
    · exact hmin_le ⟨hu, hv, hsum, hdelta_of_le u v hu hv hsum hpos hle⟩
    · have hminM0 : costR (uS, vS) ≤ M0 := hmin_le hK'_mem0
      linarith
  let W : Matrix ι₁ ι₂ ℝ := fun i j => if p i j = 0 then 0 else (p i j : ℝ) / (uS i + vS j)
  have hW_nonneg : ∀ i j, 0 ≤ W i j := by
    intro i j; dsimp [W]; split_ifs with h0
    · exact le_rfl
    · exact div_nonneg (p i j).coe_nonneg (huvS_pos i j h0).le
  have hW_row : ∀ i₀, ∑ j, W i₀ j ≤ 1 := by
    intro i₀
    let g : ℝ → ℝ := fun t =>
      Real.log (1 + t) - ∑ i : ι₁, ∑ j : ι₂,
        if p i j = 0 then 0 else (p i j : ℝ) * Real.log (uS i + vS j + if i = i₀ then t else 0)
    have hg_ge : ∀ t : ℝ, 0 ≤ t → g 0 ≤ g t := by
      intro t ht
      let ut : ι₁ → ℝ := fun i => (uS i + if i = i₀ then t else 0) / (1 + t)
      let vt : ι₂ → ℝ := fun j => vS j / (1 + t)
      have h1t : 0 < 1 + t := by linarith
      have hut : ∀ i, 0 ≤ ut i := fun i => div_nonneg (by split_ifs <;> linarith [huS_nonneg i]) h1t.le
      have hvt : ∀ j, 0 ≤ vt j := fun j => div_nonneg (hvS_nonneg j) h1t.le
      have hsumt : (∑ i, ut i) + (∑ j, vt j) = 1 := by
        simp only [ut, vt, ← sum_div, sum_add_distrib, sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [← add_div, add_right_comm, huvS_sum, div_self h1t.ne']
      have hpost : ∀ i j, p i j ≠ 0 → 0 < ut i + vt j := by
        intro i j hij
        have heq : ut i + vt j = (uS i + vS j + if i = i₀ then t else 0) / (1 + t) := by
          simp only [ut, vt, ← add_div]; ring
        rw [heq]
        refine div_pos ?_ h1t
        split_ifs <;> linarith [huvS_pos i j hij]
      have hgt : costR (ut, vt) = g t := by
        simp only [costR, g]
        have hterm : ∀ i j, (if p i j = 0 then (0 : ℝ) else (p i j : ℝ) * (-Real.log (ut i + vt j))) =
            (p i j : ℝ) * Real.log (1 + t) -
              (if p i j = 0 then 0 else (p i j : ℝ) * Real.log (uS i + vS j + if i = i₀ then t else 0)) := by
          intro i j
          by_cases h0 : p i j = 0
          · simp [h0]
          · simp only [h0, ↓reduceIte]
            have heq : ut i + vt j = (uS i + vS j + if i = i₀ then t else 0) / (1 + t) := by
              simp only [ut, vt, ← add_div]; ring
            have hnum : 0 < uS i + vS j + if i = i₀ then t else 0 := by
              split_ifs <;> linarith [huvS_pos i j h0]
            rw [heq, Real.log_div hnum.ne' h1t.ne']
            ring
        simp_rw [hterm, sum_sub_distrib, ← sum_mul, hpR, one_mul]
      have hg0 : costR (uS, vS) = g 0 := by
        simp only [costR, g, add_zero, Real.log_one, zero_sub, ← sum_neg_distrib]
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
        by_cases h0 : p i j = 0 <;> simp [h0]
      rw [← hg0, ← hgt]
      exact hmin_global ut vt hut hvt hsumt hpost
    have hg_deriv : HasDerivAt g (1 - ∑ j, W i₀ j) 0 := by
      have hd1 : HasDerivAt (fun t : ℝ => Real.log (1 + t)) 1 0 := by
        have h := ((hasDerivAt_id (0 : ℝ)).const_add 1).log (by norm_num : (1 : ℝ) + 0 ≠ 0)
        simpa using h
      have hd2 : HasDerivAt (fun t : ℝ => ∑ i : ι₁, ∑ j : ι₂,
          if p i j = 0 then 0 else (p i j : ℝ) * Real.log (uS i + vS j + if i = i₀ then t else 0))
          (∑ i : ι₁, ∑ j : ι₂, if i = i₀ then W i j else 0) 0 := by
        refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
        by_cases h0 : p i j = 0
        · simp only [h0, ↓reduceIte, W]
          split_ifs <;> exact hasDerivAt_const 0 0
        · simp only [h0, ↓reduceIte, W]
          by_cases hi : i = i₀
          · simp only [hi, ↓reduceIte]
            have hlin : HasDerivAt (fun t : ℝ => uS i₀ + vS j + t) 1 0 := by
              simpa using (hasDerivAt_id (0 : ℝ)).const_add (uS i₀ + vS j)
            have hlog := hlin.log (by simpa using (huvS_pos i₀ j (hi ▸ h0)).ne')
            have hmul := hlog.const_mul (p i₀ j : ℝ)
            simpa [div_eq_mul_inv] using hmul
          · simp only [hi, ↓reduceIte]
            exact hasDerivAt_const 0 _
      have hsum_eq : (∑ i : ι₁, ∑ j : ι₂, if i = i₀ then W i j else 0) = ∑ j : ι₂, W i₀ j := by
        rw [Finset.sum_comm]
        refine sum_congr rfl fun j _ => by simp
      rw [← hsum_eq]
      exact hd1.sub hd2
    have hnonneg : 0 ≤ 1 - ∑ j, W i₀ j := by
      have htend : Tendsto (fun t : ℝ => (g t - g 0) / t) (𝓝[>] 0) (𝓝 (1 - ∑ j, W i₀ j)) := by
        have h := hg_deriv.tendsto_slope_zero_right
        simpa [smul_eq_mul, div_eq_inv_mul] using h
      refine ge_of_tendsto htend ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact div_nonneg (sub_nonneg.mpr (hg_ge t (le_of_lt ht))) (le_of_lt ht)
    linarith
  have hW_col : ∀ j₀, ∑ i, W i j₀ ≤ 1 := by
    intro j₀
    let g : ℝ → ℝ := fun t =>
      Real.log (1 + t) - ∑ i : ι₁, ∑ j : ι₂,
        if p i j = 0 then 0 else (p i j : ℝ) * Real.log (uS i + vS j + if j = j₀ then t else 0)
    have hg_ge : ∀ t : ℝ, 0 ≤ t → g 0 ≤ g t := by
      intro t ht
      let ut : ι₁ → ℝ := fun i => uS i / (1 + t)
      let vt : ι₂ → ℝ := fun j => (vS j + if j = j₀ then t else 0) / (1 + t)
      have h1t : 0 < 1 + t := by linarith
      have hut : ∀ i, 0 ≤ ut i := fun i => div_nonneg (huS_nonneg i) h1t.le
      have hvt : ∀ j, 0 ≤ vt j := fun j => div_nonneg (by split_ifs <;> linarith [hvS_nonneg j]) h1t.le
      have hsumt : (∑ i, ut i) + (∑ j, vt j) = 1 := by
        simp only [ut, vt, ← sum_div, sum_add_distrib, sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [← add_div, ← add_assoc, huvS_sum, div_self h1t.ne']
      have hpost : ∀ i j, p i j ≠ 0 → 0 < ut i + vt j := by
        intro i j hij
        have heq : ut i + vt j = (uS i + vS j + if j = j₀ then t else 0) / (1 + t) := by
          simp only [ut, vt, ← add_div]; ring
        rw [heq]
        refine div_pos ?_ h1t
        split_ifs <;> linarith [huvS_pos i j hij]
      have hgt : costR (ut, vt) = g t := by
        simp only [costR, g]
        have hterm : ∀ i j, (if p i j = 0 then (0 : ℝ) else (p i j : ℝ) * (-Real.log (ut i + vt j))) =
            (p i j : ℝ) * Real.log (1 + t) -
              (if p i j = 0 then 0 else (p i j : ℝ) * Real.log (uS i + vS j + if j = j₀ then t else 0)) := by
          intro i j
          by_cases h0 : p i j = 0
          · simp [h0]
          · simp only [h0, ↓reduceIte]
            have heq : ut i + vt j = (uS i + vS j + if j = j₀ then t else 0) / (1 + t) := by
              simp only [ut, vt, ← add_div]; ring
            have hnum : 0 < uS i + vS j + if j = j₀ then t else 0 := by
              split_ifs <;> linarith [huvS_pos i j h0]
            rw [heq, Real.log_div hnum.ne' h1t.ne']
            ring
        simp_rw [hterm, sum_sub_distrib, ← sum_mul, hpR, one_mul]
      have hg0 : costR (uS, vS) = g 0 := by
        simp only [costR, g, add_zero, Real.log_one, zero_sub, ← sum_neg_distrib]
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
        by_cases h0 : p i j = 0 <;> simp [h0]
      rw [← hg0, ← hgt]
      exact hmin_global ut vt hut hvt hsumt hpost
    have hg_deriv : HasDerivAt g (1 - ∑ i, W i j₀) 0 := by
      have hd1 : HasDerivAt (fun t : ℝ => Real.log (1 + t)) 1 0 := by
        have h := ((hasDerivAt_id (0 : ℝ)).const_add 1).log (by norm_num : (1 : ℝ) + 0 ≠ 0)
        simpa using h
      have hd2 : HasDerivAt (fun t : ℝ => ∑ i : ι₁, ∑ j : ι₂,
          if p i j = 0 then 0 else (p i j : ℝ) * Real.log (uS i + vS j + if j = j₀ then t else 0))
          (∑ i : ι₁, ∑ j : ι₂, if j = j₀ then W i j else 0) 0 := by
        refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
        by_cases h0 : p i j = 0
        · simp only [h0, ↓reduceIte, W]
          split_ifs <;> exact hasDerivAt_const 0 0
        · simp only [h0, ↓reduceIte, W]
          by_cases hj : j = j₀
          · simp only [hj, ↓reduceIte]
            have hlin : HasDerivAt (fun t : ℝ => uS i + vS j₀ + t) 1 0 := by
              simpa using (hasDerivAt_id (0 : ℝ)).const_add (uS i + vS j₀)
            have hlog := hlin.log (by simpa using (huvS_pos i j₀ (hj ▸ h0)).ne')
            have hmul := hlog.const_mul (p i j₀ : ℝ)
            simpa [div_eq_mul_inv] using hmul
          · simp only [hj, ↓reduceIte]
            exact hasDerivAt_const 0 _
      have hsum_eq : (∑ i : ι₁, ∑ j : ι₂, if j = j₀ then W i j else 0) = ∑ i : ι₁, W i j₀ := by
        refine sum_congr rfl fun i _ => by simp
      rw [← hsum_eq]
      exact hd1.sub hd2
    have hnonneg : 0 ≤ 1 - ∑ i, W i j₀ := by
      have htend : Tendsto (fun t : ℝ => (g t - g 0) / t) (𝓝[>] 0) (𝓝 (1 - ∑ i, W i j₀)) := by
        have h := hg_deriv.tendsto_slope_zero_right
        simpa [smul_eq_mul, div_eq_inv_mul] using h
      refine ge_of_tendsto htend ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact div_nonneg (sub_nonneg.mpr (hg_ge t (le_of_lt ht))) (le_of_lt ht)
    linarith
  let M : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ := fun a b =>
    match a, b with
    | Sum.inl i, Sum.inl i' => if i = i' then 1 - ∑ j, W i j else 0
    | Sum.inl i, Sum.inr j => W i j
    | Sum.inr j, Sum.inl i => W i j
    | Sum.inr j, Sum.inr j' => if j = j' then 1 - ∑ i, W i j else 0
  have hM_ds : M ∈ doublyStochastic ℝ (ι₁ ⊕ ι₂) := by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨?_, ?_, ?_⟩
    · intro a b
      cases a with
      | inl i =>
        cases b with
        | inl i' =>
          dsimp [M]; split_ifs
          · linarith [hW_row i]
          · exact le_rfl
        | inr j => exact hW_nonneg i j
      | inr j =>
        cases b with
        | inl i => exact hW_nonneg i j
        | inr j' =>
          dsimp [M]; split_ifs
          · linarith [hW_col j]
          · exact le_rfl
    · intro a
      rw [Fintype.sum_sum_type]
      cases a <;> simp [M]
    · intro b
      rw [Fintype.sum_sum_type]
      cases b <;> simp [M, eq_comm]
  obtain ⟨w, hw_nonneg, hw_sum, hw_eq⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hM_ds
  have hW_decomp : ∀ i j, ∑ σ : Equiv.Perm (ι₁ ⊕ ι₂),
      w σ * (if σ (Sum.inl i) = Sum.inr j then (1 : ℝ) else 0) = W i j := by
    intro i j
    have hent := congr_fun (congr_fun hw_eq (Sum.inl i)) (Sum.inr j)
    simpa [M, Matrix.sum_apply, Matrix.smul_apply, PEquiv.toMatrix_apply,
      Equiv.toPEquiv_apply, smul_eq_mul, eq_comm] using hent
  let mass : Equiv.Perm (ι₁ ⊕ ι₂) → ℝ := fun σ =>
    ∑ i : ι₁, ∑ j : ι₂, if σ (Sum.inl i) = Sum.inr j then uS i + vS j else 0
  have hmass_le : ∀ σ, mass σ ≤ 1 := by
    intro σ
    have hsplit : mass σ =
        (∑ i : ι₁, uS i * (∑ j : ι₂, if σ (Sum.inl i) = Sum.inr j then (1 : ℝ) else 0)) +
        (∑ j : ι₂, vS j * (∑ i : ι₁, if σ (Sum.inl i) = Sum.inr j then (1 : ℝ) else 0)) := by
      simp only [mass]
      have h1 : ∀ i j, (if σ (Sum.inl i) = Sum.inr j then uS i + vS j else (0 : ℝ)) =
          uS i * (if σ (Sum.inl i) = Sum.inr j then 1 else 0) +
          vS j * (if σ (Sum.inl i) = Sum.inr j then 1 else 0) := by
        intro i j; split_ifs <;> ring
      simp_rw [h1, sum_add_distrib, ← mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine sum_congr rfl fun j _ => by rw [mul_sum]
    rw [hsplit]
    have hrow1 : ∀ i, (∑ j : ι₂, if σ (Sum.inl i) = Sum.inr j then (1 : ℝ) else 0) ≤ 1 := by
      intro i
      cases h : σ (Sum.inl i) with
      | inl i' => simp
      | inr j' => simp
    have hcol1 : ∀ j, (∑ i : ι₁, if σ (Sum.inl i) = Sum.inr j then (1 : ℝ) else 0) ≤ 1 := by
      intro j
      cases h : σ.symm (Sum.inr j) with
      | inl i' =>
        have hiff : ∀ i : ι₁, σ (Sum.inl i) = Sum.inr j ↔ i = i' := by
          intro i
          rw [← Equiv.eq_symm_apply σ, h, Sum.inl.injEq]
        simp_rw [hiff]
        simp
      | inr j' =>
        have hfalse : ∀ i : ι₁, σ (Sum.inl i) ≠ Sum.inr j := by
          intro i heq
          have := (Equiv.eq_symm_apply σ).mpr heq
          rw [h] at this
          exact Sum.inl_ne_inr this
        simp [hfalse]
    calc (∑ i : ι₁, uS i * (∑ j : ι₂, if σ (Sum.inl i) = Sum.inr j then (1 : ℝ) else 0)) +
          (∑ j : ι₂, vS j * (∑ i : ι₁, if σ (Sum.inl i) = Sum.inr j then (1 : ℝ) else 0))
        ≤ (∑ i : ι₁, uS i * 1) + (∑ j : ι₂, vS j * 1) :=
          add_le_add (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hrow1 i) (huS_nonneg i))
            (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hcol1 j) (hvS_nonneg j))
      _ = 1 := by simp [huvS_sum]
  have hmass_avg : ∑ σ : Equiv.Perm (ι₁ ⊕ ι₂), w σ * mass σ = 1 := by
    simp only [mass, mul_sum]
    rw [Finset.sum_comm]
    have h1 : ∀ i : ι₁,
        (∑ σ : Equiv.Perm (ι₁ ⊕ ι₂), ∑ j : ι₂, w σ * if σ (Sum.inl i) = Sum.inr j then uS i + vS j else 0) =
        ∑ j : ι₂, (p i j : ℝ) := by
      intro i
      rw [Finset.sum_comm]
      refine sum_congr rfl fun j _ => ?_
      have hterm : ∀ σ : Equiv.Perm (ι₁ ⊕ ι₂),
          (w σ * if σ (Sum.inl i) = Sum.inr j then uS i + vS j else 0) =
          (w σ * if σ (Sum.inl i) = Sum.inr j then (1 : ℝ) else 0) * (uS i + vS j) := by
        intro σ; split_ifs <;> ring
      simp_rw [hterm, ← sum_mul, hW_decomp i j]
      dsimp [W]
      split_ifs with h0
      · simp [h0]
      · exact div_mul_cancel₀ _ (huvS_pos i j h0).ne'
    simp_rw [h1, hpR]
  have hmass_eq_one : ∀ σ, 0 < w σ → mass σ = 1 := by
    intro σ hσ
    have hdiff : ∑ τ : Equiv.Perm (ι₁ ⊕ ι₂), w τ * (1 - mass τ) = 0 := by
      simp_rw [mul_sub, mul_one, sum_sub_distrib, hw_sum, hmass_avg, sub_self]
    have hzero := (sum_eq_zero_iff_of_nonneg (fun τ _ =>
      mul_nonneg (hw_nonneg τ) (sub_nonneg.mpr (hmass_le τ)))).mp hdiff σ (Finset.mem_univ σ)
    rcases mul_eq_zero.mp hzero with hw0 | hm0
    · linarith
    · linarith
  let uNN : ι₁ → ℝ≥0 := fun i => ⟨uS i, huS_nonneg i⟩
  let vNN : ι₂ → ℝ≥0 := fun j => ⟨vS j, hvS_nonneg j⟩
  let Z : Type := {σ : Equiv.Perm (ι₁ ⊕ ι₂) // 0 < w σ}
  let α : Z → ℝ≥0 := fun z => ⟨w z.1, z.2.le⟩
  let q : Z → ι₁ → ι₂ → ℝ≥0 := fun z i j =>
    if z.1 (Sum.inl i) = Sum.inr j then uNN i + vNN j else 0
  refine ⟨uNN, vNN, Z, inferInstance, inferInstance, α, q, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply NNReal.coe_injective
    push_cast
    exact huvS_sum
  · intro z; exact NNReal.coe_pos.mp z.2
  · apply NNReal.coe_injective
    push_cast
    change ∑ z : {σ : Equiv.Perm (ι₁ ⊕ ι₂) // 0 < w σ}, w z.1 = 1
    rw [← hw_sum, ← Finset.sum_subtype (univ.filter fun σ => 0 < w σ) (p := fun σ => 0 < w σ) (by simp)]
    refine sum_subset (Finset.subset_univ _) fun σ _ hnot => ?_
    simp only [mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
    exact le_antisymm hnot (hw_nonneg σ)
  · intro z
    apply NNReal.coe_injective
    push_cast
    have : (∑ i : ι₁, ∑ j : ι₂, (q z i j : ℝ)) = mass z.1 := by
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      change ((if z.1 (Sum.inl i) = Sum.inr j then uNN i + vNN j else 0 : ℝ≥0) : ℝ) = _
      by_cases h : z.1 (Sum.inl i) = Sum.inr j
      · simp only [h, ↓reduceIte]; rfl
      · simp [h]
    rw [this, hmass_eq_one z.1 z.2]
  · intro i j
    apply NNReal.coe_injective
    push_cast
    have h1 : (∑ z : Z, (α z : ℝ) * (q z i j : ℝ)) =
        ∑ σ : Equiv.Perm (ι₁ ⊕ ι₂), w σ * (if σ (Sum.inl i) = Sum.inr j then uS i + vS j else 0) := by
      have hterm_z : ∀ z : Z, (α z : ℝ) * (q z i j : ℝ) =
          w z.1 * (if z.1 (Sum.inl i) = Sum.inr j then uS i + vS j else 0) := by
        intro z
        change w z.1 * ((if z.1 (Sum.inl i) = Sum.inr j then uNN i + vNN j else 0 : ℝ≥0) : ℝ) = _
        by_cases h : z.1 (Sum.inl i) = Sum.inr j
        · simp only [h, ↓reduceIte]; rfl
        · simp [h]
      simp_rw [hterm_z]
      change ∑ z : {σ : Equiv.Perm (ι₁ ⊕ ι₂) // 0 < w σ},
          w z.1 * (if z.1 (Sum.inl i) = Sum.inr j then uS i + vS j else 0) = _
      rw [← Finset.sum_subtype (univ.filter fun σ => 0 < w σ) (p := fun σ => 0 < w σ)
        (f := fun σ => w σ * if σ (Sum.inl i) = Sum.inr j then uS i + vS j else 0) (by simp)]
      refine sum_subset (Finset.subset_univ _) fun σ _ hnot => ?_
      simp only [mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
      have hw0 : w σ = 0 := le_antisymm hnot (hw_nonneg σ)
      simp [hw0]
    rw [h1]
    have hterm : ∀ σ : Equiv.Perm (ι₁ ⊕ ι₂),
        (w σ * if σ (Sum.inl i) = Sum.inr j then uS i + vS j else 0) =
        (w σ * if σ (Sum.inl i) = Sum.inr j then (1 : ℝ) else 0) * (uS i + vS j) := by
      intro σ; split_ifs <;> ring
    simp_rw [hterm, ← sum_mul, hW_decomp i j]
    dsimp [W]
    split_ifs with h0
    · simp [h0]
    · exact div_mul_cancel₀ _ (huvS_pos i j h0).ne'
  · intro z i j₁ j₂ h1 h2
    dsimp [q] at h1 h2
    split_ifs at h1 with hm1
    swap; · exact absurd rfl h1
    split_ifs at h2 with hm2
    swap; · exact absurd rfl h2
    exact Sum.inr.inj (hm1.symm.trans hm2)
  · intro z i₁ i₂ j h1 h2
    dsimp [q] at h1 h2
    split_ifs at h1 with hm1
    swap; · exact absurd rfl h1
    split_ifs at h2 with hm2
    swap; · exact absurd rfl h2
    exact Sum.inl.inj (z.1.injective (hm1.trans hm2.symm))
  · intro z i j hne
    dsimp [q] at hne ⊢
    split_ifs at hne ⊢ with hm
    · rfl
    · exact absurd rfl hne

lemma klDiv_matching {ι₁ ι₂ : Type} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (q : ι₁ → ι₂ → ℝ≥0) (hq : ∑ i, ∑ j, q i j = 1)
    (hrow : ∀ i j₁ j₂, q i j₁ ≠ 0 → q i j₂ ≠ 0 → j₁ = j₂)
    (hcol : ∀ i₁ i₂ j, q i₁ j ≠ 0 → q i₂ j ≠ 0 → i₁ = i₂) :
    letI : MeasurableSpace ι₁ := ⊤
    letI : MeasurableSpace ι₂ := ⊤
    let Q : Measure (ι₁ × ι₂) := Measure.sum fun ij : ι₁ × ι₂ => (q ij.1 ij.2 : ℝ≥0∞) • Measure.dirac ij
    klDiv Q ((Q.map Prod.fst).prod (Q.map Prod.snd)) =
      ∑ i : ι₁, ∑ j : ι₂, (q i j : ℝ≥0∞) * negLogENN (q i j) := by
  classical
  let : MeasurableSpace ι₁ := ⊤
  let : MeasurableSpace ι₂ := ⊤
  have : DiscreteMeasurableSpace ι₁ := ⟨fun _ => trivial⟩
  have : DiscreteMeasurableSpace ι₂ := ⟨fun _ => trivial⟩
  dsimp only
  set Q : Measure (ι₁ × ι₂) := Measure.sum fun ij : ι₁ × ι₂ => (q ij.1 ij.2 : ℝ≥0∞) • Measure.dirac ij
  set R : Measure (ι₁ × ι₂) := (Q.map Prod.fst).prod (Q.map Prod.snd)
  have hQ_sing : ∀ i j, Q {(i, j)} = (q i j : ℝ≥0∞) := by
    intro i j
    rw [Measure.sum_apply _ (measurableSet_singleton _)]
    rw [tsum_eq_single (i, j)]
    · simp
    · intro xy hxy
      simp [Measure.dirac_apply' _ (measurableSet_singleton _), hxy.symm]
  have hQ_prob : IsProbabilityMeasure Q := by
    refine ⟨?_⟩
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp only [Measure.smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ,
      Pi.one_apply, smul_eq_mul, mul_one, tsum_fintype, Fintype.sum_prod_type]
    exact_mod_cast hq
  have hQx_prob : IsProbabilityMeasure (Q.map Prod.fst) :=
    Measure.isProbabilityMeasure_map measurable_fst.aemeasurable
  have hQy_prob : IsProbabilityMeasure (Q.map Prod.snd) :=
    Measure.isProbabilityMeasure_map measurable_snd.aemeasurable
  have hR_prob : IsProbabilityMeasure R := Measure.prod.instIsProbabilityMeasure _ _
  have hQx_sing : ∀ i, Q.map Prod.fst {i} = ∑ j : ι₂, (q i j : ℝ≥0∞) := by
    intro i
    rw [Measure.map_apply measurable_fst (measurableSet_singleton i)]
    have hpre : Prod.fst ⁻¹' ({i} : Set ι₁) = ⋃ j ∈ (Finset.univ : Finset ι₂), ({(i, j)} : Set (ι₁ × ι₂)) := by
      ext ⟨i', j'⟩; simp [eq_comm]
    rw [hpre, measure_biUnion_finset]
    · exact sum_congr rfl fun j _ => hQ_sing i j
    · intro j₁ _ j₂ _ hj
      exact Set.disjoint_singleton.mpr (fun h => hj (Prod.mk.inj h).2)
    · intro j _; exact measurableSet_singleton _
  have hQy_sing : ∀ j, Q.map Prod.snd {j} = ∑ i : ι₁, (q i j : ℝ≥0∞) := by
    intro j
    rw [Measure.map_apply measurable_snd (measurableSet_singleton j)]
    have hpre : Prod.snd ⁻¹' ({j} : Set ι₂) = ⋃ i ∈ (Finset.univ : Finset ι₁), ({(i, j)} : Set (ι₁ × ι₂)) := by
      ext ⟨i', j'⟩; simp [eq_comm]
    rw [hpre, measure_biUnion_finset]
    · exact sum_congr rfl fun i _ => hQ_sing i j
    · intro i₁ _ i₂ _ hi
      exact Set.disjoint_singleton.mpr (fun h => hi (Prod.mk.inj h).1)
    · intro i _; exact measurableSet_singleton _
  have hR_sing_pos : ∀ i j, q i j ≠ 0 → R {(i, j)} = (q i j : ℝ≥0∞) * (q i j : ℝ≥0∞) := by
    intro i j hij
    have hprod : ({(i, j)} : Set (ι₁ × ι₂)) = ({i} : Set ι₁) ×ˢ ({j} : Set ι₂) := by
      ext ⟨i', j'⟩; simp
    rw [hprod, Measure.prod_prod, hQx_sing, hQy_sing]
    have hx : ∑ j' : ι₂, (q i j' : ℝ≥0∞) = (q i j : ℝ≥0∞) := by
      rw [Finset.sum_eq_single j]
      · intro j' _ hj'
        have h0 : q i j' = 0 := by
          by_contra hne
          exact hj' (hrow i j' j hne hij)
        simp [h0]
      · intro h; exact absurd (Finset.mem_univ j) h
    have hy : ∑ i' : ι₁, (q i' j : ℝ≥0∞) = (q i j : ℝ≥0∞) := by
      rw [Finset.sum_eq_single i]
      · intro i' _ hi'
        have h0 : q i' j = 0 := by
          by_contra hne
          exact hi' (hcol i' i j hne hij)
        simp [h0]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [hx, hy]
  have hQac : Q ≪ R := by
    refine Measure.AbsolutelyContinuous.mk fun s _ hs => ?_
    have hs_eq : s = ⋃ ij ∈ (Finset.univ.filter fun ij : ι₁ × ι₂ => ij ∈ s), ({ij} : Set (ι₁ × ι₂)) := by
      ext xy; simp
    rw [hs_eq, measure_biUnion_finset]
    · refine Finset.sum_eq_zero fun xy hxy => ?_
      have hxy_s : xy ∈ s := (Finset.mem_filter.mp hxy).2
      have hR0 : R {xy} = 0 := measure_mono_null (Set.singleton_subset_iff.mpr hxy_s) hs
      by_cases hq0 : q xy.1 xy.2 = 0
      · rw [hQ_sing, hq0, ENNReal.coe_zero]
      · rw [hR_sing_pos xy.1 xy.2 hq0] at hR0
        have hne : (q xy.1 xy.2 : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hq0
        exact absurd hR0 (mul_ne_zero hne hne)
    · intro a _ b _ hab; exact Set.disjoint_singleton.mpr hab
    · intro _ _; exact measurableSet_singleton _
  have hrn_pos : ∀ i j, q i j ≠ 0 → Q.rnDeriv R (i, j) = (q i j : ℝ≥0∞)⁻¹ := by
    intro i j hij
    have hset := Measure.setLIntegral_rnDeriv' hQac (measurableSet_singleton (i, j))
    rw [lintegral_singleton, hQ_sing, hR_sing_pos i j hij] at hset
    have hne : (q i j : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hij
    have htop : (q i j : ℝ≥0∞) ≠ ∞ := ENNReal.coe_ne_top
    have hmul : Q.rnDeriv R (i, j) * ((q i j : ℝ≥0∞) * (q i j : ℝ≥0∞)) =
        (q i j : ℝ≥0∞)⁻¹ * ((q i j : ℝ≥0∞) * (q i j : ℝ≥0∞)) := by
      rw [hset, ← mul_assoc, ENNReal.inv_mul_cancel hne htop, one_mul]
    exact (ENNReal.mul_left_inj (mul_ne_zero hne hne) (ENNReal.mul_ne_top htop htop)).mp hmul
  rw [klDiv_of_ac_of_integrable hQac Integrable.of_finite]
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, add_sub_cancel_right]
  rw [integral_fintype Integrable.of_finite, Fintype.sum_prod_type]
  have hq_le_one : ∀ i j, q i j ≤ 1 := by
    intro i j
    have h1 : q i j ≤ ∑ j', q i j' :=
      single_le_sum (f := fun j' => q i j') (fun _ _ => bot_le) (Finset.mem_univ j)
    have h2 : ∑ j', q i j' ≤ ∑ i', ∑ j', q i' j' :=
      single_le_sum (f := fun i' => ∑ j', q i' j') (fun _ _ => bot_le) (Finset.mem_univ i)
    exact (h1.trans h2).trans_eq hq
  have hterm_nonneg : ∀ i j, 0 ≤ (Q {(i, j)}).toReal * llr Q R (i, j) := by
    intro i j
    rw [hQ_sing]
    by_cases hij : q i j = 0
    · rw [hij, ENNReal.coe_zero, ENNReal.toReal_zero, zero_mul]
    · simp only [ENNReal.coe_toReal, llr_def, hrn_pos i j hij, ENNReal.toReal_inv, Real.log_inv]
      refine mul_nonneg (q i j).coe_nonneg (neg_nonneg.mpr ?_)
      exact Real.log_nonpos (q i j).coe_nonneg (NNReal.coe_le_coe.mpr (hq_le_one i j))
  simp_rw [smul_eq_mul]
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => sum_nonneg fun j _ => by simpa [measureReal_def] using hterm_nonneg i j)]
  refine sum_congr rfl fun i _ => ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => by simpa [measureReal_def] using hterm_nonneg i j)]
  refine sum_congr rfl fun j _ => ?_
  simp only [measureReal_def, hQ_sing]
  by_cases hij : q i j = 0
  · simp [hij]
  · simp only [negLogENN_of_ne_zero hij, ENNReal.coe_toReal, llr_def, hrn_pos i j hij,
      ENNReal.toReal_inv, Real.log_inv, ENNReal.ofReal_mul (q i j).coe_nonneg,
      ENNReal.ofReal_coe_nnreal]

lemma lift_finite_decomposition {X : Type u} {Y : Type v} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure (X × Y)) [IsProbabilityMeasure P]
    {ι₁ ι₂ : Type} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (φ : X → ι₁) (ψ : Y → ι₂)
    (hφ : ∀ i, MeasurableSet (φ ⁻¹' {i})) (hψ : ∀ j, MeasurableSet (ψ ⁻¹' {j}))
    (u : ι₁ → ℝ≥0) (v : ι₂ → ℝ≥0)
    (Z₀ : Type) [Fintype Z₀] [DecidableEq Z₀]
    (α : Z₀ → ℝ≥0) (q : Z₀ → ι₁ → ι₂ → ℝ≥0)
    (hα_pos : ∀ z, 0 < α z)
    (hα_sum : ∑ z, α z = 1)
    (hq_sum : ∀ z, ∑ i, ∑ j, q z i j = 1)
    (hmix : ∀ i j, (∑ z, (α z : ℝ≥0∞) * (q z i j : ℝ≥0∞)) = P ((φ ⁻¹' {i}) ×ˢ (ψ ⁻¹' {j})))
    (hrow : ∀ z i j₁ j₂, q z i j₁ ≠ 0 → q z i j₂ ≠ 0 → j₁ = j₂)
    (hcol : ∀ z i₁ i₂ j, q z i₁ j ≠ 0 → q z i₂ j ≠ 0 → i₁ = i₂)
    (hval : ∀ z i j, q z i j ≠ 0 → q z i j = u i + v j) :
    ∃ (Z : Type w) (mZ : MeasurableSpace Z),
      letI := mZ
      ∃ (ν : Measure Z) (κ : Kernel Z (X × Y)),
        IsProbabilityMeasure ν ∧ IsMarkovKernel κ ∧ κ ∘ₘ ν = P ∧
        ∫⁻ xy, negLogENN (u (φ xy.1) + v (ψ xy.2)) ∂P ≤
          OMA.S_mo_432767.conditionalInformation ν κ := by
  let : MeasurableSpace ι₁ := ⊤
  let : MeasurableSpace ι₂ := ⊤
  have : DiscreteMeasurableSpace ι₁ := ⟨fun _ => trivial⟩
  have : DiscreteMeasurableSpace ι₂ := ⟨fun _ => trivial⟩
  have hφ_meas : Measurable φ := measurable_to_countable' hφ
  have hψ_meas : Measurable ψ := measurable_to_countable' hψ
  let E : ι₁ → ι₂ → Set (X × Y) := fun i j => (φ ⁻¹' {i}) ×ˢ (ψ ⁻¹' {j})
  have hE_meas : ∀ i j, MeasurableSet (E i j) := fun i j => (hφ i).prod (hψ j)
  have hq_zero_of_P_zero : ∀ z i j, P (E i j) = 0 → q z i j = 0 := by
    intro z i j hP0
    have hsum0 : ∑ z' : Z₀, (α z' : ℝ≥0∞) * (q z' i j : ℝ≥0∞) = 0 := (hmix i j).trans hP0
    have hterm0 := (Finset.sum_eq_zero_iff.mp hsum0) z (Finset.mem_univ z)
    rcases mul_eq_zero.mp hterm0 with hα0 | hq0
    · exact absurd (ENNReal.coe_eq_zero.mp hα0) (hα_pos z).ne'
    · exact ENNReal.coe_eq_zero.mp hq0
  have hq_cancel : ∀ z i j, ((q z i j : ℝ≥0∞) / P (E i j)) * P (E i j) = (q z i j : ℝ≥0∞) := by
    intro z i j
    by_cases hP0 : P (E i j) = 0
    · simp [hP0, hq_zero_of_P_zero z i j hP0]
    · exact ENNReal.div_mul_cancel hP0 (measure_ne_top P _)
  let Z : Type w := ULift.{w} Z₀
  let mZ : MeasurableSpace Z := ⊤
  let : MeasurableSpace Z := mZ
  have : DiscreteMeasurableSpace Z := ⟨fun _ => trivial⟩
  have : Fintype Z := Fintype.ofEquiv Z₀ Equiv.ulift.symm
  let ν : Measure Z := Measure.sum fun z : Z => (α z.down : ℝ≥0∞) • Measure.dirac z
  have hν_sing : ∀ z : Z, ν {z} = (α z.down : ℝ≥0∞) := by
    intro z
    rw [Measure.sum_apply _ (measurableSet_singleton z), tsum_eq_single z]
    · simp
    · intro z' hz'
      simp [Measure.dirac_apply' _ (measurableSet_singleton z), hz'.symm]
  have hν_prob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp only [Measure.smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ,
      Pi.one_apply, smul_eq_mul, mul_one, tsum_fintype]
    rw [Fintype.sum_equiv Equiv.ulift (fun z : Z => (α z.down : ℝ≥0∞)) (fun z : Z₀ => (α z : ℝ≥0∞)) (fun _ => rfl)]
    exact_mod_cast hα_sum
  let κfun : Z → Measure (X × Y) := fun z =>
    Measure.sum fun ij : ι₁ × ι₂ => ((q z.down ij.1 ij.2 : ℝ≥0∞) / P (E ij.1 ij.2)) • P.restrict (E ij.1 ij.2)
  have hκ_apply : ∀ z (S : Set (X × Y)), MeasurableSet S →
      κfun z S = ∑ i : ι₁, ∑ j : ι₂, ((q z.down i j : ℝ≥0∞) / P (E i j)) * P (S ∩ E i j) := by
    intro z S hS
    rw [Measure.sum_apply _ hS, tsum_fintype, Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [Measure.smul_apply, Measure.restrict_apply hS, smul_eq_mul]
  have hκ_prob : ∀ z : Z, IsProbabilityMeasure (κfun z) := by
    intro z
    refine ⟨?_⟩
    rw [hκ_apply z univ MeasurableSet.univ]
    simp only [Set.univ_inter, hq_cancel]
    exact_mod_cast hq_sum z.down
  let κ : Kernel Z (X × Y) := ⟨κfun, Measurable.of_discrete⟩
  have hκ_markov : IsMarkovKernel κ := ⟨hκ_prob⟩
  have hcomp : κ ∘ₘ ν = P := by
    ext S hS
    rw [Measure.comp_eq_sum_of_countable, Measure.sum_apply _ hS, tsum_fintype]
    have h1 : ∀ z : Z, (ν {z} • κ z) S =
        ∑ i : ι₁, ∑ j : ι₂, (α z.down : ℝ≥0∞) * (((q z.down i j : ℝ≥0∞) / P (E i j)) * P (S ∩ E i j)) := by
      intro z
      rw [Measure.smul_apply, smul_eq_mul, hν_sing z]
      change (α z.down : ℝ≥0∞) * κfun z S = _
      rw [hκ_apply z S hS, Finset.mul_sum]
      refine sum_congr rfl fun i _ => by rw [Finset.mul_sum]
    simp_rw [h1]
    rw [Fintype.sum_equiv Equiv.ulift
      (fun z : Z => ∑ i : ι₁, ∑ j : ι₂, (α z.down : ℝ≥0∞) * (((q z.down i j : ℝ≥0∞) / P (E i j)) * P (S ∩ E i j)))
      (fun z : Z₀ => ∑ i : ι₁, ∑ j : ι₂, (α z : ℝ≥0∞) * (((q z i j : ℝ≥0∞) / P (E i j)) * P (S ∩ E i j)))
      (fun _ => rfl)]
    rw [Finset.sum_comm]
    have hinner : ∀ i : ι₁,
        (∑ z : Z₀, ∑ j : ι₂, (α z : ℝ≥0∞) * (((q z i j : ℝ≥0∞) / P (E i j)) * P (S ∩ E i j))) =
        ∑ j : ι₂, P (S ∩ E i j) := by
      intro i
      rw [Finset.sum_comm]
      refine sum_congr rfl fun j _ => ?_
      have hterm : ∀ z : Z₀,
          (α z : ℝ≥0∞) * (((q z i j : ℝ≥0∞) / P (E i j)) * P (S ∩ E i j)) =
          ((α z : ℝ≥0∞) * (q z i j : ℝ≥0∞)) * ((P (E i j))⁻¹ * P (S ∩ E i j)) := by
        intro z; rw [div_eq_mul_inv]; ring
      simp_rw [hterm, ← Finset.sum_mul, hmix i j]
      by_cases hP0 : P (E i j) = 0
      · have hS0 : P (S ∩ E i j) = 0 := measure_mono_null inter_subset_right hP0
        simp [hS0]
      · rw [← mul_assoc, ENNReal.mul_inv_cancel hP0 (measure_ne_top P _), one_mul]
    simp_rw [hinner]
    have hunion : S = ⋃ ij ∈ (Finset.univ : Finset (ι₁ × ι₂)), (S ∩ E ij.1 ij.2) := by
      ext ⟨x, y⟩
      simp only [mem_iUnion, Finset.mem_univ, exists_true_left, mem_inter_iff, E, mem_prod,
        Set.mem_preimage, mem_singleton_iff]
      exact ⟨fun h => ⟨(φ x, ψ y), h, rfl, rfl⟩, fun ⟨_, h, _⟩ => h⟩
    have hdisj : ((Finset.univ : Finset (ι₁ × ι₂)) : Set (ι₁ × ι₂)).PairwiseDisjoint
        (fun ij => S ∩ E ij.1 ij.2) := by
      intro a _ b _ hab
      refine Set.disjoint_left.mpr fun ⟨x, y⟩ ha hb => hab ?_
      have hx : φ x = a.1 ∧ φ x = b.1 := ⟨ha.2.1, hb.2.1⟩
      have hy : ψ y = a.2 ∧ ψ y = b.2 := ⟨ha.2.2, hb.2.2⟩
      exact Prod.ext (hx.1.symm.trans hx.2) (hy.1.symm.trans hy.2)
    conv_rhs => rw [hunion]
    rw [measure_biUnion_finset hdisj (fun ij _ => hS.inter (hE_meas ij.1 ij.2)),
      Fintype.sum_prod_type]
  let Qfin : Z₀ → Measure (ι₁ × ι₂) := fun z =>
    Measure.sum fun ij : ι₁ × ι₂ => (q z ij.1 ij.2 : ℝ≥0∞) • Measure.dirac ij
  have hmap_eq : ∀ z : Z, (κ z).map (Prod.map φ ψ) = Qfin z.down := by
    intro z
    refine Measure.ext_of_singleton fun ⟨i, j⟩ => ?_
    have hpre : Prod.map φ ψ ⁻¹' ({(i, j)} : Set (ι₁ × ι₂)) = E i j := by
      ext ⟨x, y⟩; simp [E]
    rw [Measure.map_apply (hφ_meas.prodMap hψ_meas) (measurableSet_singleton (i, j)), hpre]
    change κfun z (E i j) = Qfin z.down {(i, j)}
    rw [hκ_apply z (E i j) (hE_meas i j)]
    have hQsing : Qfin z.down {(i, j)} = (q z.down i j : ℝ≥0∞) := by
      rw [Measure.sum_apply _ (measurableSet_singleton _), tsum_eq_single (i, j)]
      · simp
      · intro xy hxy; simp [Measure.dirac_apply' _ (measurableSet_singleton _), hxy.symm]
    rw [hQsing, Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · rw [Set.inter_self, hq_cancel]
      · intro j' _ hj'
        have hemp : E i j ∩ E i j' = ∅ := by
          ext ⟨x, y⟩
          simp only [E, mem_inter_iff, mem_prod, Set.mem_preimage, mem_empty_iff_false, iff_false]
          rintro ⟨⟨_, hy⟩, ⟨_, hy'⟩⟩
          exact hj' ((Set.mem_singleton_iff.mp hy').symm.trans (Set.mem_singleton_iff.mp hy))
        simp [hemp]
      · intro h; exact absurd (Finset.mem_univ j) h
    · intro i' _ hi'
      refine Finset.sum_eq_zero fun j' _ => ?_
      have hemp : E i j ∩ E i' j' = ∅ := by
        ext ⟨x, y⟩
        simp only [E, mem_inter_iff, mem_prod, Set.mem_preimage, mem_empty_iff_false, iff_false]
        rintro ⟨⟨hx, _⟩, ⟨hx', _⟩⟩
        exact hi' ((Set.mem_singleton_iff.mp hx').symm.trans (Set.mem_singleton_iff.mp hx))
      simp [hemp]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hdpi : ∀ z : Z,
      klDiv (Qfin z.down) (((Qfin z.down).map Prod.fst).prod ((Qfin z.down).map Prod.snd)) ≤
        klDiv (κ z) (((κ z).map Prod.fst).prod ((κ z).map Prod.snd)) := by
    intro z
    have : IsProbabilityMeasure (κ z) := hκ_prob z
    have : IsProbabilityMeasure ((κ z).map Prod.fst) :=
      Measure.isProbabilityMeasure_map measurable_fst.aemeasurable
    have : IsProbabilityMeasure ((κ z).map Prod.snd) :=
      Measure.isProbabilityMeasure_map measurable_snd.aemeasurable
    have hprod_map :
        (((κ z).map Prod.fst).prod ((κ z).map Prod.snd)).map (Prod.map φ ψ) =
        ((Qfin z.down).map Prod.fst).prod ((Qfin z.down).map Prod.snd) := by
      rw [← Measure.map_prod_map _ _ hφ_meas hψ_meas]
      congr 1
      · rw [← hmap_eq z, Measure.map_map measurable_fst (hφ_meas.prodMap hψ_meas),
          Measure.map_map hφ_meas measurable_fst]; rfl
      · rw [← hmap_eq z, Measure.map_map measurable_snd (hφ_meas.prodMap hψ_meas),
          Measure.map_map hψ_meas measurable_snd]; rfl
    rw [← hprod_map, ← hmap_eq z]
    exact klDiv_map_le _ _ (hφ_meas.prodMap hψ_meas)
  refine ⟨Z, mZ, ν, κ, hν_prob, hκ_markov, hcomp, ?_⟩
  change ∫⁻ xy, negLogENN (u (φ xy.1) + v (ψ xy.2)) ∂P ≤
    ∫⁻ z, klDiv (κ z) (((κ z).map Prod.fst).prod ((κ z).map Prod.snd)) ∂ν
  have hLHS : ∫⁻ xy, negLogENN (u (φ xy.1) + v (ψ xy.2)) ∂P =
      ∑ i : ι₁, ∑ j : ι₂, P (E i j) * negLogENN (u i + v j) := by
    have hfun : (fun xy : X × Y => negLogENN (u (φ xy.1) + v (ψ xy.2))) =
        fun xy => ∑ ij : ι₁ × ι₂, (E ij.1 ij.2).indicator (fun _ => negLogENN (u ij.1 + v ij.2)) xy := by
      ext ⟨x, y⟩
      rw [Finset.sum_eq_single (φ x, ψ y)]
      · simp [E]
      · intro ⟨i, j⟩ _ hne
        apply indicator_of_notMem
        simp only [E, mem_prod, Set.mem_preimage, mem_singleton_iff]
        rintro ⟨hx, hy⟩; exact hne (Prod.ext hx.symm hy.symm)
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hfun, lintegral_finsetSum _ fun ij _ => measurable_const.indicator (hE_meas ij.1 ij.2),
      Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [lintegral_indicator (hE_meas i j), setLIntegral_const, mul_comm]
  rw [hLHS, lintegral_fintype]
  calc ∑ i : ι₁, ∑ j : ι₂, P (E i j) * negLogENN (u i + v j)
      = ∑ i : ι₁, ∑ j : ι₂, (∑ z : Z₀, (α z : ℝ≥0∞) * (q z i j : ℝ≥0∞)) * negLogENN (u i + v j) := by
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hmix i j]
    _ = ∑ z : Z₀, (α z : ℝ≥0∞) * (∑ i : ι₁, ∑ j : ι₂, (q z i j : ℝ≥0∞) * negLogENN (q z i j)) := by
        simp_rw [Finset.sum_mul]
        calc ∑ i : ι₁, ∑ j : ι₂, ∑ z : Z₀, (α z : ℝ≥0∞) * (q z i j : ℝ≥0∞) * negLogENN (u i + v j)
            = ∑ i : ι₁, ∑ z : Z₀, ∑ j : ι₂, (α z : ℝ≥0∞) * (q z i j : ℝ≥0∞) * negLogENN (u i + v j) :=
              sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ z : Z₀, ∑ i : ι₁, ∑ j : ι₂, (α z : ℝ≥0∞) * (q z i j : ℝ≥0∞) * negLogENN (u i + v j) :=
              Finset.sum_comm
          _ = ∑ z : Z₀, (α z : ℝ≥0∞) * (∑ i : ι₁, ∑ j : ι₂, (q z i j : ℝ≥0∞) * negLogENN (q z i j)) := by
              refine sum_congr rfl fun z _ => ?_
              rw [Finset.mul_sum]
              refine sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]
              refine sum_congr rfl fun j _ => ?_
              rw [mul_assoc]
              by_cases hq0 : q z i j = 0
              · simp [hq0]
              · rw [hval z i j hq0]
    _ = ∑ z : Z, klDiv (Qfin z.down) (((Qfin z.down).map Prod.fst).prod ((Qfin z.down).map Prod.snd)) * ν {z} := by
        symm
        calc ∑ z : Z, klDiv (Qfin z.down) (((Qfin z.down).map Prod.fst).prod ((Qfin z.down).map Prod.snd)) * ν {z}
            = ∑ z : Z, klDiv (Qfin z.down) (((Qfin z.down).map Prod.fst).prod ((Qfin z.down).map Prod.snd)) * (α z.down : ℝ≥0∞) :=
              sum_congr rfl fun z _ => by rw [hν_sing z]
          _ = ∑ z : Z₀, klDiv (Qfin z) (((Qfin z).map Prod.fst).prod ((Qfin z).map Prod.snd)) * (α z : ℝ≥0∞) :=
              Fintype.sum_equiv Equiv.ulift _ _ (fun _ => rfl)
          _ = ∑ z : Z₀, (α z : ℝ≥0∞) * (∑ i : ι₁, ∑ j : ι₂, (q z i j : ℝ≥0∞) * negLogENN (q z i j)) :=
              sum_congr rfl fun z _ => by rw [mul_comm, klDiv_matching (q z) (hq_sum z) (hrow z) (hcol z)]
    _ ≤ ∑ z : Z, klDiv (κ z) (((κ z).map Prod.fst).prod ((κ z).map Prod.snd)) * ν {z} := by
        refine Finset.sum_le_sum fun z _ => ?_
        gcongr
        exact hdpi z

lemma exists_budget_on_partition_le_sSup {X : Type u} {Y : Type v}
    [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure (X × Y)) [IsProbabilityMeasure P]
    {ι₁ ι₂ : Type} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (φ : X → ι₁) (ψ : Y → ι₂)
    (hφ : ∀ i, MeasurableSet (φ ⁻¹' {i})) (hψ : ∀ j, MeasurableSet (ψ ⁻¹' {j})) :
    ∃ (u : ι₁ → ℝ≥0) (v : ι₂ → ℝ≥0),
      (∑ i, u i) + (∑ j, v j) = 1 ∧
      ∫⁻ xy, negLogENN (u (φ xy.1) + v (ψ xy.2)) ∂P ≤
        sSup (OMA.S_mo_432767.auxiliaryValues.{u, v, w} P) := by
  let E : ι₁ → ι₂ → Set (X × Y) := fun i j => (φ ⁻¹' {i}) ×ˢ (ψ ⁻¹' {j})
  let p : ι₁ → ι₂ → ℝ≥0 := fun i j => (P (E i j)).toNNReal
  have hp_coe : ∀ i j, (p i j : ℝ≥0∞) = P (E i j) := fun i j =>
    ENNReal.coe_toNNReal (measure_ne_top P _)
  have hp_sum : ∑ i, ∑ j, p i j = 1 := by
    have h1 : ∑ i : ι₁, ∑ j : ι₂, (p i j : ℝ≥0∞) = 1 := by
      simp_rw [hp_coe]
      have hunion : (univ : Set (X × Y)) = ⋃ ij ∈ (Finset.univ : Finset (ι₁ × ι₂)), E ij.1 ij.2 := by
        ext ⟨x, y⟩
        simp only [mem_univ, mem_iUnion, Finset.mem_univ, exists_true_left, E, mem_prod,
          Set.mem_preimage, mem_singleton_iff, true_iff]
        exact ⟨(φ x, ψ y), rfl, rfl⟩
      have hdisj : ((Finset.univ : Finset (ι₁ × ι₂)) : Set (ι₁ × ι₂)).PairwiseDisjoint
          (fun ij => E ij.1 ij.2) := by
        intro a _ b _ hab
        refine Set.disjoint_left.mpr fun ⟨x, y⟩ ha hb => hab ?_
        exact Prod.ext (ha.1.symm.trans hb.1) (ha.2.symm.trans hb.2)
      have hsum_prod : (∑ i : ι₁, ∑ j : ι₂, P (E i j)) = ∑ ij : ι₁ × ι₂, P (E ij.1 ij.2) :=
        (Fintype.sum_prod_type (fun ij : ι₁ × ι₂ => P (E ij.1 ij.2))).symm
      rw [hsum_prod, ← measure_biUnion_finset hdisj (fun ij _ => (hφ ij.1).prod (hψ ij.2)),
        ← hunion, measure_univ]
    exact_mod_cast h1
  obtain ⟨u, v, Z₀, _, _, α, q, huv_sum, hα_pos, hα_sum, hq_sum, hmix, hrow, hcol, hval⟩ :=
    finite_duality p hp_sum
  have hmix_enn : ∀ i j, (∑ z : Z₀, (α z : ℝ≥0∞) * (q z i j : ℝ≥0∞)) = P (E i j) := by
    intro i j
    rw [← hp_coe i j]
    exact_mod_cast hmix i j
  obtain ⟨Z, mZ, ν, κ, hν, hκ, hcomp, hle⟩ :=
    lift_finite_decomposition.{u, v, w} P φ ψ hφ hψ u v Z₀ α q hα_pos hα_sum hq_sum hmix_enn hrow hcol hval
  refine ⟨u, v, huv_sum, hle.trans (le_sSup ?_)⟩
  exact ⟨Z, mZ, ν, κ, hν, hκ, hcomp, rfl⟩

lemma countable_atoms {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : Measure α) [IsFiniteMeasure μ] : {x | μ {x} ≠ 0}.Countable := by
  have hsub : {x | μ {x} ≠ 0} ⊆ ⋃ n : ℕ, {x | (((n + 1 : ℕ) : ℝ≥0∞)⁻¹) ≤ μ {x}} := by
    intro x hx
    simp only [mem_iUnion, mem_ofPred_eq]
    have hfin : μ {x} ≠ ∞ := measure_ne_top μ {x}
    have hpos : 0 < (μ {x}).toReal := ENNReal.toReal_pos hx hfin
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
    refine ⟨n, ?_⟩
    have h1 : (((n + 1 : ℕ) : ℝ≥0∞)⁻¹) = ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
      rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity), ← Nat.cast_add_one,
        ENNReal.ofReal_natCast]
    rw [h1, ← ENNReal.ofReal_toReal hfin]
    exact ENNReal.ofReal_le_ofReal hn.le
  refine (Set.countable_iUnion fun n => ?_).mono hsub
  set S : Set α := {x | (((n + 1 : ℕ) : ℝ≥0∞)⁻¹) ≤ μ {x}}
  by_contra hinf
  have hinf' : S.Infinite := fun hfin => hinf hfin.countable
  obtain ⟨N, hN⟩ := exists_nat_gt (((n + 1 : ℕ) : ℝ) * (μ univ).toReal)
  obtain ⟨F, hFS, hFcard⟩ := hinf'.exists_subset_card_eq N
  have hle1 : (F.card : ℝ≥0∞) * (((n + 1 : ℕ) : ℝ≥0∞)⁻¹) ≤ ∑ x ∈ F, μ {x} := by
    calc (F.card : ℝ≥0∞) * (((n + 1 : ℕ) : ℝ≥0∞)⁻¹)
        = ∑ _x ∈ F, (((n + 1 : ℕ) : ℝ≥0∞)⁻¹) := by simp
      _ ≤ ∑ x ∈ F, μ {x} := Finset.sum_le_sum fun x hx => hFS hx
  have hle2 : ∑ x ∈ F, μ {x} ≤ μ univ := by
    have hdisj : (F : Set α).PairwiseDisjoint (fun x => ({x} : Set α)) := fun x _ y _ hxy =>
      Set.disjoint_singleton.mpr hxy
    have hbi : μ (⋃ x ∈ F, ({x} : Set α)) = ∑ x ∈ F, μ {x} :=
      measure_biUnion_finset hdisj fun x _ => measurableSet_singleton x
    rw [← hbi]
    exact measure_mono (Set.subset_univ _)
  have hle3 : (N : ℝ≥0∞) ≤ ((n + 1 : ℕ) : ℝ≥0∞) * μ univ := by
    have hpos_n : ((n + 1 : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have htop_n : ((n + 1 : ℕ) : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
    calc (N : ℝ≥0∞)
        = ((n + 1 : ℕ) : ℝ≥0∞) * ((F.card : ℝ≥0∞) * (((n + 1 : ℕ) : ℝ≥0∞)⁻¹)) := by
          rw [hFcard, mul_left_comm, ENNReal.mul_inv_cancel hpos_n htop_n, mul_one]
      _ ≤ ((n + 1 : ℕ) : ℝ≥0∞) * μ univ := by gcongr; exact hle1.trans hle2
  have hle4 : (N : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * (μ univ).toReal := by
    have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (measure_ne_top μ _)) hle3
    rw [ENNReal.toReal_natCast, ENNReal.toReal_mul, ENNReal.toReal_natCast] at hto
    exact hto
  linarith

lemma measurable_of_countable_support {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {f : α → ℝ≥0} {S : Set α} (hS : S.Countable) (hsupp : ∀ x, x ∉ S → f x = 0) :
    Measurable f := by
  intro B _
  by_cases h0 : (0 : ℝ≥0) ∈ B
  · have hsub : (f ⁻¹' B)ᶜ ⊆ S := by
      intro x hx
      by_contra hxS
      exact hx (show f x ∈ B by rw [hsupp x hxS]; exact h0)
    exact ((hS.mono hsub).measurableSet).of_compl
  · have hsub : f ⁻¹' B ⊆ S := by
      intro x hx
      by_contra hxS
      exact h0 (by rw [← hsupp x hxS]; exact hx)
    exact (hS.mono hsub).measurableSet

lemma continuous_cdf_of_nullSingleton (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    [NullSingletonClass ρ] : Continuous (cdf ρ) := by
  rw [continuous_iff_continuousAt]
  intro x
  have hright : ContinuousWithinAt (cdf ρ) (Ici x) x := (cdf ρ).right_continuous x
  have hleft_eq : Function.leftLim (cdf ρ) x = cdf ρ x := by
    have hsing := (cdf ρ).measure_singleton x
    rw [measure_cdf ρ, measure_singleton] at hsing
    have hle : cdf ρ x - Function.leftLim (cdf ρ) x ≤ 0 :=
      ENNReal.ofReal_eq_zero.mp hsing.symm
    have hge : Function.leftLim (cdf ρ) x ≤ cdf ρ x :=
      (cdf ρ).mono.leftLim_le le_rfl
    linarith
  have hleft : Tendsto (cdf ρ) (𝓝[<] x) (𝓝 (cdf ρ x)) := by
    rw [← hleft_eq]
    exact (cdf ρ).mono.tendsto_leftLim x
  have hleft' : ContinuousWithinAt (cdf ρ) (Iic x) x := by
    have hIic : Iic x = Iio x ∪ {x} := Iio_union_right.symm
    rw [ContinuousWithinAt, hIic, nhdsWithin_union, nhdsWithin_singleton]
    exact hleft.sup (tendsto_pure_nhds (cdf ρ) x)
  exact continuousAt_iff_continuous_left_right.mpr ⟨hleft', hright⟩

lemma exists_partition_real_nullSingleton (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    [NullSingletonClass ρ] (k : ℕ) (hk : 0 < k) :
    ∃ g : ℝ → Fin k, Measurable g ∧ ∀ i : Fin k, ρ (g ⁻¹' {i}) ≤ (k : ℝ≥0∞)⁻¹ := by
  have hcont : Continuous (cdf ρ) := continuous_cdf_of_nullSingleton ρ
  have hbot : Tendsto (cdf ρ) atBot (𝓝 0) := tendsto_cdf_atBot ρ
  have htop : Tendsto (cdf ρ) atTop (𝓝 1) := tendsto_cdf_atTop ρ
  have hhit : ∀ y : ℝ, 0 < y → y < 1 → ∃ r : ℝ, cdf ρ r = y := by
    intro y hy0 hy1
    have h1 : ∀ᶠ a in atBot, cdf ρ a < y := hbot.eventually (gt_mem_nhds hy0)
    have h2 : ∀ᶠ b in atTop, y < cdf ρ b := htop.eventually (lt_mem_nhds hy1)
    obtain ⟨a, ha⟩ := h1.exists
    obtain ⟨b, hb⟩ := h2.exists
    have hab : a ≤ b := by
      by_contra hlt
      push Not at hlt
      have := monotone_cdf ρ hlt.le
      linarith
    obtain ⟨r, _, hr⟩ := intermediate_value_Icc hab hcont.continuousOn ⟨ha.le, hb.le⟩
    exact ⟨r, hr⟩
  have hcut : ∀ j : Fin (k - 1), ∃ r : ℝ, cdf ρ r = ((j.1 + 1 : ℕ) : ℝ) / (k : ℝ) := by
    intro j
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hj1 : 0 < ((j.1 + 1 : ℕ) : ℝ) / (k : ℝ) := by positivity
    have hj2 : ((j.1 + 1 : ℕ) : ℝ) / (k : ℝ) < 1 := by
      rw [div_lt_one hk_pos]
      have : j.1 + 1 < k := by omega
      exact_mod_cast this
    exact hhit _ hj1 hj2
  choose r hr using hcut
  have hr_strict : StrictMono r := by
    intro a b hab
    by_contra hle
    push Not at hle
    have hmono := monotone_cdf ρ hle
    rw [hr a, hr b] at hmono
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hlt : ((a.1 + 1 : ℕ) : ℝ) / (k : ℝ) < ((b.1 + 1 : ℕ) : ℝ) / (k : ℝ) := by
      apply div_lt_div_of_pos_right _ hk_pos
      exact_mod_cast Nat.succ_lt_succ hab
    linarith
  let idx : ℝ → ℕ := fun x => (Finset.univ.filter fun j : Fin (k - 1) => r j < x).card
  have hidx_lt : ∀ x, idx x < k := by
    intro x
    have hle : idx x ≤ Fintype.card (Fin (k - 1)) := Finset.card_le_univ _
    simp only [Fintype.card_fin] at hle
    omega
  let g : ℝ → Fin k := fun x => ⟨idx x, hidx_lt x⟩
  have hg_meas : Measurable g := by
    have hidx_meas : Measurable idx := by
      have heq : idx = fun x => ∑ j : Fin (k - 1), (Ioi (r j)).indicator (fun _ => (1 : ℕ)) x := by
        ext x
        simp only [idx, Finset.sum_boole, Set.indicator_apply, Set.mem_Ioi, Nat.cast_id]
      rw [heq]
      refine Finset.measurable_sum _ fun j _ => ?_
      exact measurable_const.indicator measurableSet_Ioi
    exact measurable_to_countable' fun (i : Fin k) => by
      have : g ⁻¹' ({i} : Set (Fin k)) = idx ⁻¹' ({i.1} : Set ℕ) := by
        ext x; simp [g, Fin.ext_iff]
      rw [this]
      exact hidx_meas (measurableSet_singleton i.1)
  refine ⟨g, hg_meas, fun i => ?_⟩
  have hinv_eq : (k : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / (k : ℝ)) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr hk), ENNReal.ofReal_natCast]
  by_cases hk1 : k = 1
  · subst hk1
    simp only [Nat.cast_one, inv_one]
    calc ρ (g ⁻¹' {i}) ≤ ρ univ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
  · have hlt_iff : ∀ (x : ℝ) (j : Fin (k - 1)), r j < x ↔ j.1 < idx x := by
      intro x j
      constructor
      · intro hrx
        have hsub : Finset.univ.filter (fun m : Fin (k - 1) => m.1 ≤ j.1) ⊆
            Finset.univ.filter (fun m : Fin (k - 1) => r m < x) := by
          intro m hm
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
          rcases eq_or_lt_of_le hm with heq | hlt
          · exact Fin.ext heq ▸ hrx
          · exact (hr_strict hlt).trans hrx
        have hcard1 : (Finset.univ.filter (fun m : Fin (k - 1) => m.1 ≤ j.1)).card = j.1 + 1 := by
          have : (Finset.univ.filter (fun m : Fin (k - 1) => m.1 ≤ j.1)) =
              (Finset.range (j.1 + 1)).attach.image (fun m => ⟨m.1, by have := Finset.mem_range.mp m.2; omega⟩) := by
            ext m
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
              Finset.mem_attach, Subtype.exists, Finset.mem_range]
            constructor
            · intro h; exact ⟨m.1, by omega, rfl⟩
            · rintro ⟨a, ha, hmeq⟩
              have : a = m.1 := congrArg Fin.val hmeq
              omega
          rw [this, Finset.card_image_of_injective]
          · simp
          · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)
        have hle := Finset.card_le_card hsub
        rw [hcard1] at hle
        dsimp only [idx]
        omega
      · intro hj
        by_contra hge
        push Not at hge
        have hsub : Finset.univ.filter (fun m : Fin (k - 1) => r m < x) ⊆
            Finset.univ.filter (fun m : Fin (k - 1) => m.1 < j.1) := by
          intro m hm
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
          by_contra hmj
          push Not at hmj
          have hrm : r j ≤ r m := hr_strict.monotone (show j ≤ m from hmj)
          linarith
        have hcard2 : (Finset.univ.filter (fun m : Fin (k - 1) => m.1 < j.1)).card = j.1 := by
          have : (Finset.univ.filter (fun m : Fin (k - 1) => m.1 < j.1)) =
              (Finset.range j.1).attach.image (fun m => ⟨m.1, by have := Finset.mem_range.mp m.2; omega⟩) := by
            ext m
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
              Finset.mem_attach, Subtype.exists, Finset.mem_range]
            constructor
            · intro h; exact ⟨m.1, h, rfl⟩
            · rintro ⟨a, ha, hmeq⟩
              have : a = m.1 := congrArg Fin.val hmeq
              omega
          rw [this, Finset.card_image_of_injective]
          · simp
          · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)
        have hle := Finset.card_le_card hsub
        rw [hcard2] at hle
        dsimp only [idx] at hj
        omega
    by_cases hi0 : i.1 = 0
    · have hsub : g ⁻¹' {i} ⊆ Iic (r ⟨0, by omega⟩) := by
        intro x hx
        simp only [Set.mem_preimage, mem_singleton_iff, g, Fin.ext_iff, hi0] at hx
        rw [Set.mem_Iic]
        by_contra hgt
        push Not at hgt
        have h0 := (hlt_iff x ⟨0, by omega⟩).mp hgt
        change 0 < idx x at h0
        omega
      calc ρ (g ⁻¹' {i}) ≤ ρ (Iic (r ⟨0, by omega⟩)) := measure_mono hsub
        _ = ENNReal.ofReal (cdf ρ (r ⟨0, by omega⟩)) := (ofReal_cdf ρ _).symm
        _ = (k : ℝ≥0∞)⁻¹ := by rw [hr, hinv_eq]; simp
    · by_cases hilast : i.1 = k - 1
      · have hsub : g ⁻¹' {i} ⊆ Ioi (r ⟨k - 2, by omega⟩) := by
          intro x hx
          simp only [Set.mem_preimage, mem_singleton_iff, g, Fin.ext_iff, hilast] at hx
          exact (hlt_iff x ⟨k - 2, by omega⟩).mpr (show k - 2 < idx x by omega)
        have hcompl : ρ (Ioi (r ⟨k - 2, by omega⟩)) = ENNReal.ofReal (1 - cdf ρ (r ⟨k - 2, by omega⟩)) := by
          have h1 : Ioi (r ⟨k - 2, by omega⟩) = (Iic (r ⟨k - 2, by omega⟩))ᶜ := by ext x; simp
          rw [h1, measure_compl measurableSet_Iic (measure_ne_top ρ _), measure_univ, ← ofReal_cdf ρ,
            ← ENNReal.ofReal_one, ENNReal.ofReal_sub _ (cdf_nonneg ρ _)]
        calc ρ (g ⁻¹' {i}) ≤ ρ (Ioi (r ⟨k - 2, by omega⟩)) := measure_mono hsub
          _ = ENNReal.ofReal (1 - cdf ρ (r ⟨k - 2, by omega⟩)) := hcompl
          _ = (k : ℝ≥0∞)⁻¹ := by
              rw [hr, hinv_eq]
              congr 1
              have hkpos : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
              have hcast : ((k - 2 + 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
                have : k - 2 + 1 = k - 1 := by omega
                rw [this, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
              rw [hcast]
              field_simp
              ring
      · have hsub : g ⁻¹' {i} ⊆ Ioc (r ⟨i.1 - 1, by omega⟩) (r ⟨i.1, by omega⟩) := by
          intro x hx
          simp only [Set.mem_preimage, mem_singleton_iff, g, Fin.ext_iff] at hx
          refine ⟨(hlt_iff x ⟨i.1 - 1, by omega⟩).mpr (show i.1 - 1 < idx x by omega), ?_⟩
          by_contra hgt
          push Not at hgt
          have h1 := (hlt_iff x ⟨i.1, by omega⟩).mp hgt
          change i.1 < idx x at h1
          omega
        have hioc : ρ (Ioc (r ⟨i.1 - 1, by omega⟩) (r ⟨i.1, by omega⟩)) =
            ENNReal.ofReal (cdf ρ (r ⟨i.1, by omega⟩) - cdf ρ (r ⟨i.1 - 1, by omega⟩)) := by
          have h := (cdf ρ).measure_Ioc (r ⟨i.1 - 1, by omega⟩) (r ⟨i.1, by omega⟩)
          rwa [measure_cdf ρ] at h
        calc ρ (g ⁻¹' {i}) ≤ ρ (Ioc (r ⟨i.1 - 1, by omega⟩) (r ⟨i.1, by omega⟩)) := measure_mono hsub
          _ = ENNReal.ofReal (cdf ρ (r ⟨i.1, by omega⟩) - cdf ρ (r ⟨i.1 - 1, by omega⟩)) := hioc
          _ = (k : ℝ≥0∞)⁻¹ := by
              rw [hr, hr, hinv_eq]
              congr 1
              have hcast : ((i.1 - 1 + 1 : ℕ) : ℝ) = (i.1 : ℝ) := by
                have : i.1 - 1 + 1 = i.1 := by omega
                rw [this]
              rw [hcast, Nat.cast_add_one]
              field_simp
              ring

lemma exists_partition_nullSingleton {α : Type*} [MeasurableSpace α] [StandardBorelSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] [NullSingletonClass μ] (k : ℕ) (hk : 0 < k) :
    ∃ f : α → Fin k, Measurable f ∧ ∀ i : Fin k, μ (f ⁻¹' {i}) ≤ μ univ / (k : ℝ≥0∞) := by
  by_cases hμ0 : μ univ = 0
  · refine ⟨fun _ => ⟨0, hk⟩, measurable_const, fun i => ?_⟩
    exact (measure_mono (Set.subset_univ _)).trans (by simp [hμ0])
  · set ν : Measure α := (μ univ)⁻¹ • μ
    have hν_prob : IsProbabilityMeasure ν := by
      refine ⟨?_⟩
      simp [ν, ENNReal.inv_mul_cancel hμ0 (measure_ne_top μ _)]
    have hν_null : NullSingletonClass ν := ⟨fun x => by simp [ν]⟩
    obtain ⟨s, _, ⟨e⟩⟩ := exists_subset_real_measurableEquiv α
    let emb : α → ℝ := Subtype.val ∘ e
    have hemb_meas : Measurable emb := measurable_subtype_coe.comp e.measurable
    have hemb_inj : Function.Injective emb := Subtype.val_injective.comp e.injective
    set ρ : Measure ℝ := ν.map emb
    have hρ_prob : IsProbabilityMeasure ρ := Measure.isProbabilityMeasure_map hemb_meas.aemeasurable
    have hρ_null : NullSingletonClass ρ := by
      refine ⟨fun r => ?_⟩
      rw [Measure.map_apply hemb_meas (measurableSet_singleton r)]
      have hsub : (emb ⁻¹' {r}).Subsingleton := fun a ha b hb => hemb_inj (by simpa using ha.trans hb.symm)
      exact hsub.measure_zero ν
    obtain ⟨g, hg_meas, hg_le⟩ := exists_partition_real_nullSingleton ρ k hk
    refine ⟨g ∘ emb, hg_meas.comp hemb_meas, fun i => ?_⟩
    have h1 : ν ((g ∘ emb) ⁻¹' {i}) ≤ (k : ℝ≥0∞)⁻¹ := by
      have hpre : (g ∘ emb) ⁻¹' {i} = emb ⁻¹' (g ⁻¹' {i}) := rfl
      rw [hpre, ← Measure.map_apply hemb_meas (hg_meas (measurableSet_singleton i))]
      exact hg_le i
    have h2 : μ ((g ∘ emb) ⁻¹' {i}) = μ univ * ν ((g ∘ emb) ⁻¹' {i}) := by
      simp [ν, ← mul_assoc, ENNReal.mul_inv_cancel hμ0 (measure_ne_top μ _)]
    rw [h2, div_eq_mul_inv]
    gcongr

lemma exists_finset_exhaustion {α : Type*} {S : Set α} (hS : S.Countable) :
    ∃ F : ℕ → Finset α, (∀ k, (F k : Set α) ⊆ S) ∧ (∀ x ∈ S, ∃ N, ∀ k ≥ N, x ∈ F k) := by
  classical
  by_cases hne : S.Nonempty
  · obtain ⟨e, he⟩ := hS.exists_eq_range hne
    refine ⟨fun k => (Finset.range k).image e, ?_, ?_⟩
    · intro k x hx
      simp only [Finset.coe_image, Finset.coe_range, mem_image, Set.mem_Iio] at hx
      rcases hx with ⟨n, _, rfl⟩
      rw [he]
      exact mem_range_self n
    · intro x hx
      rw [he] at hx
      rcases hx with ⟨m, rfl⟩
      refine ⟨m + 1, fun k hk => ?_⟩
      exact Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr (by omega), rfl⟩
  · have hemp : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    refine ⟨fun _ => ∅, fun _ => by simp [hemp], fun x hx => by simp [hemp] at hx⟩

lemma tsum_two_pow_inv_ne_top : (∑' k : ℕ, (((2 ^ k : ℕ) : ℝ≥0∞)⁻¹)) ≠ ∞ := by
  have heq : (fun k : ℕ => (((2 ^ k : ℕ) : ℝ≥0∞)⁻¹)) = fun k => ((2 : ℝ≥0∞)⁻¹) ^ k := by
    ext k
    rw [Nat.cast_pow, Nat.cast_ofNat, ENNReal.inv_pow]
  rw [heq, ENNReal.tsum_geometric]
  refine ENNReal.inv_ne_top.mpr ?_
  intro h
  have hle : (1 : ℝ≥0∞) ≤ (2 : ℝ≥0∞)⁻¹ := tsub_eq_zero_iff_le.mp h
  have hlt : (2 : ℝ≥0∞)⁻¹ < 1 := ENNReal.inv_lt_one.mpr (by norm_num)
  exact not_lt_of_ge hle hlt

lemma tendsto_nnreal_zero_of_tsum_ne_top {f : ℕ → ℝ≥0}
    (hf : (∑' k : ℕ, (f k : ℝ≥0∞)) ≠ ∞) : Tendsto f atTop (𝓝 0) := by
  have h1 : Tendsto (fun k => (f k : ℝ≥0∞)) atTop (𝓝 (0 : ℝ≥0∞)) :=
    ENNReal.tendsto_atTop_zero_of_tsum_ne_top hf
  exact ENNReal.tendsto_coe.mp (by simpa using h1)

theorem main_solution {X : Type u} {Y : Type v} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace X] [StandardBorelSpace Y]
    (P : Measure (X × Y)) [IsProbabilityMeasure P] :
    ∃ (row : X → ℝ≥0) (column : Y → ℝ≥0),
      OMA.S_mo_432767.admissibleBudget P row column ∧
      (∀ row' column', OMA.S_mo_432767.admissibleBudget P row' column' →
        OMA.S_mo_432767.budgetCost P row column ≤ OMA.S_mo_432767.budgetCost P row' column') ∧
      sSup (OMA.S_mo_432767.auxiliaryValues.{u, v, w} P) =
        OMA.S_mo_432767.budgetCost P row column := by
  classical
  have hweak_all : ∀ row' column', OMA.S_mo_432767.admissibleBudget P row' column' →
      sSup (OMA.S_mo_432767.auxiliaryValues.{u, v, w} P) ≤
        OMA.S_mo_432767.budgetCost P row' column' := by
    intro row' col' ⟨hrm, hcm, _, _, hsum⟩
    refine sSup_le ?_
    rintro r ⟨Z, mZ, ν, κ, hν, hκ, hcomp, rfl⟩
    let : MeasurableSpace Z := mZ
    have hmeas_g : Measurable (fun xy : X × Y => negLogENN (row' xy.1 + col' xy.2)) :=
      measurable_negLogENN.comp ((hrm.comp measurable_fst).add (hcm.comp measurable_snd))
    calc OMA.S_mo_432767.conditionalInformation ν κ
        = ∫⁻ z, OMA.S_mo_432767.jointInformation (κ z) ∂ν := rfl
      _ ≤ ∫⁻ z, ∫⁻ xy, negLogENN (row' xy.1 + col' xy.2) ∂(κ z) ∂ν := by
          refine lintegral_mono fun z => ?_
          have : IsProbabilityMeasure (κ z) := hκ.isProbabilityMeasure z
          exact jointInformation_le_budgetCost (κ z) row' col' hrm hcm hsum
      _ = ∫⁻ xy, negLogENN (row' xy.1 + col' xy.2) ∂(κ ∘ₘ ν) := by
          symm
          exact Measure.lintegral_bind κ.aemeasurable hmeas_g.aemeasurable
      _ = OMA.S_mo_432767.budgetCost P row' col' := by rw [hcomp]; rfl
  set Px : Measure X := P.map Prod.fst
  set Py : Measure Y := P.map Prod.snd
  have hPx_prob : IsProbabilityMeasure Px := Measure.isProbabilityMeasure_map measurable_fst.aemeasurable
  have hPy_prob : IsProbabilityMeasure Py := Measure.isProbabilityMeasure_map measurable_snd.aemeasurable
  set AX : Set X := {x | Px {x} ≠ 0}
  set AY : Set Y := {y | Py {y} ≠ 0}
  have hAX_count : AX.Countable := countable_atoms Px
  have hAY_count : AY.Countable := countable_atoms Py
  have hAX_meas : MeasurableSet AX := hAX_count.measurableSet
  have hAY_meas : MeasurableSet AY := hAY_count.measurableSet
  obtain ⟨Xk, hXk_sub, hXk_cov⟩ := exists_finset_exhaustion hAX_count
  obtain ⟨Yk, hYk_sub, hYk_cov⟩ := exists_finset_exhaustion hAY_count
  set μX : Measure X := Px.restrict AXᶜ
  set μY : Measure Y := Py.restrict AYᶜ
  have hμX_null : NullSingletonClass μX := by
    refine ⟨fun x => ?_⟩
    rw [Measure.restrict_apply (measurableSet_singleton x)]
    by_cases hx : x ∈ AX
    · have hemp : ({x} : Set X) ∩ AXᶜ = ∅ := by
        ext a; simp only [mem_inter_iff, mem_singleton_iff, mem_compl_iff, mem_empty_iff_false,
          iff_false, not_and]; rintro rfl; exact not_not.mpr hx
      simp [hemp]
    · exact measure_mono_null inter_subset_left (by simpa [AX] using hx)
  have hμY_null : NullSingletonClass μY := by
    refine ⟨fun y => ?_⟩
    rw [Measure.restrict_apply (measurableSet_singleton y)]
    by_cases hy : y ∈ AY
    · have hemp : ({y} : Set Y) ∩ AYᶜ = ∅ := by
        ext a; simp only [mem_inter_iff, mem_singleton_iff, mem_compl_iff, mem_empty_iff_false,
          iff_false, not_and]; rintro rfl; exact not_not.mpr hy
      simp [hemp]
    · exact measure_mono_null inter_subset_left (by simpa [AY] using hy)
  have hck_ex : ∀ k : ℕ, ∃ c : X → Fin (2 ^ k),
      Measurable c ∧ ∀ s : Fin (2 ^ k), μX (c ⁻¹' {s}) ≤ ((2 ^ k : ℕ) : ℝ≥0∞)⁻¹ := by
    intro k
    obtain ⟨c, hc_m, hc_le⟩ := exists_partition_nullSingleton μX (2 ^ k) (Nat.two_pow_pos k)
    refine ⟨c, hc_m, fun s => (hc_le s).trans ?_⟩
    rw [div_eq_mul_inv]
    calc μX univ * ((2 ^ k : ℕ) : ℝ≥0∞)⁻¹
        ≤ 1 * ((2 ^ k : ℕ) : ℝ≥0∞)⁻¹ := by
          gcongr
          calc μX univ = Px AXᶜ := by rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
            _ ≤ Px univ := measure_mono (Set.subset_univ _)
            _ = 1 := measure_univ
      _ = ((2 ^ k : ℕ) : ℝ≥0∞)⁻¹ := one_mul _
  have hbk_ex : ∀ k : ℕ, ∃ b : Y → Fin (2 ^ k),
      Measurable b ∧ ∀ r : Fin (2 ^ k), μY (b ⁻¹' {r}) ≤ ((2 ^ k : ℕ) : ℝ≥0∞)⁻¹ := by
    intro k
    obtain ⟨b, hb_m, hb_le⟩ := exists_partition_nullSingleton μY (2 ^ k) (Nat.two_pow_pos k)
    refine ⟨b, hb_m, fun r => (hb_le r).trans ?_⟩
    rw [div_eq_mul_inv]
    calc μY univ * ((2 ^ k : ℕ) : ℝ≥0∞)⁻¹
        ≤ 1 * ((2 ^ k : ℕ) : ℝ≥0∞)⁻¹ := by
          gcongr
          calc μY univ = Py AYᶜ := by rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
            _ ≤ Py univ := measure_mono (Set.subset_univ _)
            _ = 1 := measure_univ
      _ = ((2 ^ k : ℕ) : ℝ≥0∞)⁻¹ := one_mul _
  choose ck hck_meas hck_le using hck_ex
  choose bk hbk_meas hbk_le using hbk_ex
  let eX : ∀ k, {x // x ∈ Xk k} ≃ Fin (Xk k).card := fun k => (Xk k).equivFin
  let eY : ∀ k, {y // y ∈ Yk k} ≃ Fin (Yk k).card := fun k => (Yk k).equivFin
  let φ : ∀ k : ℕ, X → Fin (Xk k).card ⊕ Fin (2 ^ k) ⊕ Unit := fun k x =>
    if hx : x ∈ Xk k then Sum.inl (eX k ⟨x, hx⟩)
    else if x ∈ AX then Sum.inr (Sum.inr ())
    else Sum.inr (Sum.inl (ck k x))
  let ψ : ∀ k : ℕ, Y → Fin (Yk k).card ⊕ Fin (2 ^ k) ⊕ Unit := fun k y =>
    if hy : y ∈ Yk k then Sum.inl (eY k ⟨y, hy⟩)
    else if y ∈ AY then Sum.inr (Sum.inr ())
    else Sum.inr (Sum.inl (bk k y))
  have hφ_meas : ∀ k i, MeasurableSet (φ k ⁻¹' {i}) := by
    intro k i
    cases i with
    | inl a =>
      have heq : φ k ⁻¹' {Sum.inl a} = {((eX k).symm a).1} := by
        ext x
        simp only [Set.mem_preimage, mem_singleton_iff, φ]
        by_cases hx : x ∈ Xk k
        · simp only [hx, ↓reduceDIte, Sum.inl.injEq]
          constructor
          · intro h
            have h' : (⟨x, hx⟩ : {x // x ∈ Xk k}) = (eX k).symm a := (Equiv.eq_symm_apply _).mpr h
            exact congrArg Subtype.val h'
          · intro h
            have h' : (⟨x, hx⟩ : {x // x ∈ Xk k}) = (eX k).symm a := Subtype.ext h
            rw [h', Equiv.apply_symm_apply]
        · simp only [hx, ↓reduceDIte]
          split_ifs
          · simp only [false_iff]; intro h; exact hx (h ▸ ((eX k).symm a).2)
          · simp only [false_iff]; intro h; exact hx (h ▸ ((eX k).symm a).2)
      rw [heq]; exact measurableSet_singleton _
    | inr b =>
      cases b with
      | inl s =>
        have heq : φ k ⁻¹' {Sum.inr (Sum.inl s)} = AXᶜ ∩ ck k ⁻¹' {s} := by
          ext x
          simp only [Set.mem_preimage, mem_singleton_iff, mem_inter_iff, mem_compl_iff, φ]
          by_cases hx : x ∈ Xk k
          · have hxA : x ∈ AX := hXk_sub k hx
            simp [hx, hxA]
          · by_cases hxA : x ∈ AX <;> simp [hx, hxA]
        rw [heq]
        exact hAX_meas.compl.inter (hck_meas k (measurableSet_singleton s))
      | inr u0 =>
        cases u0
        have heq : φ k ⁻¹' {Sum.inr (Sum.inr ())} = AX \ (Xk k : Set X) := by
          ext x
          simp only [Set.mem_preimage, mem_singleton_iff, Set.mem_sdiff, Finset.mem_coe, φ]
          by_cases hx : x ∈ Xk k
          · simp [hx]
          · by_cases hxA : x ∈ AX <;> simp [hx, hxA]
        rw [heq]
        exact hAX_meas.diff (Xk k).finite_toSet.measurableSet
  have hψ_meas : ∀ k j, MeasurableSet (ψ k ⁻¹' {j}) := by
    intro k j
    cases j with
    | inl a =>
      have heq : ψ k ⁻¹' {Sum.inl a} = {((eY k).symm a).1} := by
        ext y
        simp only [Set.mem_preimage, mem_singleton_iff, ψ]
        by_cases hy : y ∈ Yk k
        · simp only [hy, ↓reduceDIte, Sum.inl.injEq]
          constructor
          · intro h
            have h' : (⟨y, hy⟩ : {y // y ∈ Yk k}) = (eY k).symm a := (Equiv.eq_symm_apply _).mpr h
            exact congrArg Subtype.val h'
          · intro h
            have h' : (⟨y, hy⟩ : {y // y ∈ Yk k}) = (eY k).symm a := Subtype.ext h
            rw [h', Equiv.apply_symm_apply]
        · simp only [hy, ↓reduceDIte]
          split_ifs
          · simp only [false_iff]; intro h; exact hy (h ▸ ((eY k).symm a).2)
          · simp only [false_iff]; intro h; exact hy (h ▸ ((eY k).symm a).2)
      rw [heq]; exact measurableSet_singleton _
    | inr b =>
      cases b with
      | inl r =>
        have heq : ψ k ⁻¹' {Sum.inr (Sum.inl r)} = AYᶜ ∩ bk k ⁻¹' {r} := by
          ext y
          simp only [Set.mem_preimage, mem_singleton_iff, mem_inter_iff, mem_compl_iff, ψ]
          by_cases hy : y ∈ Yk k
          · have hyA : y ∈ AY := hYk_sub k hy
            simp [hy, hyA]
          · by_cases hyA : y ∈ AY <;> simp [hy, hyA]
        rw [heq]
        exact hAY_meas.compl.inter (hbk_meas k (measurableSet_singleton r))
      | inr u0 =>
        cases u0
        have heq : ψ k ⁻¹' {Sum.inr (Sum.inr ())} = AY \ (Yk k : Set Y) := by
          ext y
          simp only [Set.mem_preimage, mem_singleton_iff, Set.mem_sdiff, Finset.mem_coe, ψ]
          by_cases hy : y ∈ Yk k
          · simp [hy]
          · by_cases hyA : y ∈ AY <;> simp [hy, hyA]
        rw [heq]
        exact hAY_meas.diff (Yk k).finite_toSet.measurableSet
  have hfin_k : ∀ k : ℕ, ∃ (uk : Fin (Xk k).card ⊕ Fin (2 ^ k) ⊕ Unit → ℝ≥0)
      (vk : Fin (Yk k).card ⊕ Fin (2 ^ k) ⊕ Unit → ℝ≥0),
      (∑ i, uk i) + (∑ j, vk j) = 1 ∧
      ∫⁻ xy, negLogENN (uk (φ k xy.1) + vk (ψ k xy.2)) ∂P ≤
        sSup (OMA.S_mo_432767.auxiliaryValues.{u, v, w} P) :=
    fun k => exists_budget_on_partition_le_sSup.{u, v, w} P (φ k) (ψ k) (hφ_meas k) (hψ_meas k)
  choose uk vk hukvk_sum hukvk_le using hfin_k
  let γ : ℕ → X → ℝ≥0 := fun k x => if x ∈ AX then 0 else uk k (Sum.inr (Sum.inl (ck k x)))
  let δ : ℕ → Y → ℝ≥0 := fun k y => if y ∈ AY then 0 else vk k (Sum.inr (Sum.inl (bk k y)))
  have hγ_meas : ∀ k, Measurable (fun x => (γ k x : ℝ≥0∞)) := by
    intro k
    have heq : (fun x => (γ k x : ℝ≥0∞)) =
        AXᶜ.indicator (fun x => (uk k (Sum.inr (Sum.inl (ck k x))) : ℝ≥0∞)) := by
      ext x; by_cases hx : x ∈ AX <;> simp [γ, hx]
    rw [heq]
    have hcomp : Measurable (fun x => (uk k (Sum.inr (Sum.inl (ck k x))) : ℝ≥0∞)) :=
      (measurable_of_countable (fun s : Fin (2 ^ k) => (uk k (Sum.inr (Sum.inl s)) : ℝ≥0∞))).comp (hck_meas k)
    exact hcomp.indicator hAX_meas.compl
  have hδ_meas : ∀ k, Measurable (fun y => (δ k y : ℝ≥0∞)) := by
    intro k
    have heq : (fun y => (δ k y : ℝ≥0∞)) =
        AYᶜ.indicator (fun y => (vk k (Sum.inr (Sum.inl (bk k y))) : ℝ≥0∞)) := by
      ext y; by_cases hy : y ∈ AY <;> simp [δ, hy]
    rw [heq]
    have hcomp : Measurable (fun y => (vk k (Sum.inr (Sum.inl (bk k y))) : ℝ≥0∞)) :=
      (measurable_of_countable (fun r : Fin (2 ^ k) => (vk k (Sum.inr (Sum.inl r)) : ℝ≥0∞))).comp (hbk_meas k)
    exact hcomp.indicator hAY_meas.compl
  have hγ_int : ∀ k, ∫⁻ x, (γ k x : ℝ≥0∞) ∂Px ≤ ((2 ^ k : ℕ) : ℝ≥0∞)⁻¹ := by
    intro k
    have heq : (fun x => (γ k x : ℝ≥0∞)) =
        fun x => ∑ s : Fin (2 ^ k),
          (AXᶜ ∩ ck k ⁻¹' {s}).indicator (fun _ => (uk k (Sum.inr (Sum.inl s)) : ℝ≥0∞)) x := by
      ext x
      by_cases hx : x ∈ AX
      · simp [γ, hx]
      · simp only [γ, hx, ↓reduceIte]
        rw [Finset.sum_eq_single (ck k x)]
        · simp [hx]
        · intro s _ hs
          apply indicator_of_notMem
          simp [hs.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
    rw [heq, lintegral_finsetSum _ fun s _ =>
      measurable_const.indicator (hAX_meas.compl.inter (hck_meas k (measurableSet_singleton s)))]
    calc ∑ s : Fin (2 ^ k), ∫⁻ x,
            (AXᶜ ∩ ck k ⁻¹' {s}).indicator (fun _ => (uk k (Sum.inr (Sum.inl s)) : ℝ≥0∞)) x ∂Px
        = ∑ s : Fin (2 ^ k), (uk k (Sum.inr (Sum.inl s)) : ℝ≥0∞) * μX (ck k ⁻¹' {s}) := by
          refine sum_congr rfl fun s _ => ?_
          rw [lintegral_indicator (hAX_meas.compl.inter (hck_meas k (measurableSet_singleton s))),
            setLIntegral_const, Measure.restrict_apply (hck_meas k (measurableSet_singleton s)),
            Set.inter_comm]
      _ ≤ ∑ s : Fin (2 ^ k), (uk k (Sum.inr (Sum.inl s)) : ℝ≥0∞) * ((2 ^ k : ℕ) : ℝ≥0∞)⁻¹ :=
          Finset.sum_le_sum fun s _ => by gcongr; exact hck_le k s
      _ = (∑ s : Fin (2 ^ k), (uk k (Sum.inr (Sum.inl s)) : ℝ≥0∞)) * ((2 ^ k : ℕ) : ℝ≥0∞)⁻¹ := by
          rw [Finset.sum_mul]
      _ ≤ 1 * ((2 ^ k : ℕ) : ℝ≥0∞)⁻¹ := by
          gcongr
          have h1 : (∑ s : Fin (2 ^ k), (uk k (Sum.inr (Sum.inl s)) : ℝ≥0∞)) ≤
              (∑ i, (uk k i : ℝ≥0∞)) + (∑ j, (vk k j : ℝ≥0∞)) := by
            have hsub : ∑ s : Fin (2 ^ k), (uk k (Sum.inr (Sum.inl s)) : ℝ≥0∞) ≤
                ∑ i, (uk k i : ℝ≥0∞) := by
              rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
              exact le_trans le_self_add le_add_self
            exact hsub.trans le_self_add
          have h2 : (∑ i, (uk k i : ℝ≥0∞)) + (∑ j, (vk k j : ℝ≥0∞)) = 1 := by
            exact_mod_cast hukvk_sum k
          exact h1.trans_eq h2
      _ = ((2 ^ k : ℕ) : ℝ≥0∞)⁻¹ := one_mul _
  have hδ_int : ∀ k, ∫⁻ y, (δ k y : ℝ≥0∞) ∂Py ≤ ((2 ^ k : ℕ) : ℝ≥0∞)⁻¹ := by
    intro k
    have heq : (fun y => (δ k y : ℝ≥0∞)) =
        fun y => ∑ r : Fin (2 ^ k),
          (AYᶜ ∩ bk k ⁻¹' {r}).indicator (fun _ => (vk k (Sum.inr (Sum.inl r)) : ℝ≥0∞)) y := by
      ext y
      by_cases hy : y ∈ AY
      · simp [δ, hy]
      · simp only [δ, hy, ↓reduceIte]
        rw [Finset.sum_eq_single (bk k y)]
        · simp [hy]
        · intro r _ hr
          apply indicator_of_notMem
          simp [hr.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
    rw [heq, lintegral_finsetSum _ fun r _ =>
      measurable_const.indicator (hAY_meas.compl.inter (hbk_meas k (measurableSet_singleton r)))]
    calc ∑ r : Fin (2 ^ k), ∫⁻ y,
            (AYᶜ ∩ bk k ⁻¹' {r}).indicator (fun _ => (vk k (Sum.inr (Sum.inl r)) : ℝ≥0∞)) y ∂Py
        = ∑ r : Fin (2 ^ k), (vk k (Sum.inr (Sum.inl r)) : ℝ≥0∞) * μY (bk k ⁻¹' {r}) := by
          refine sum_congr rfl fun r _ => ?_
          rw [lintegral_indicator (hAY_meas.compl.inter (hbk_meas k (measurableSet_singleton r))),
            setLIntegral_const, Measure.restrict_apply (hbk_meas k (measurableSet_singleton r)),
            Set.inter_comm]
      _ ≤ ∑ r : Fin (2 ^ k), (vk k (Sum.inr (Sum.inl r)) : ℝ≥0∞) * ((2 ^ k : ℕ) : ℝ≥0∞)⁻¹ :=
          Finset.sum_le_sum fun r _ => by gcongr; exact hbk_le k r
      _ = (∑ r : Fin (2 ^ k), (vk k (Sum.inr (Sum.inl r)) : ℝ≥0∞)) * ((2 ^ k : ℕ) : ℝ≥0∞)⁻¹ := by
          rw [Finset.sum_mul]
      _ ≤ 1 * ((2 ^ k : ℕ) : ℝ≥0∞)⁻¹ := by
          gcongr
          have h1 : (∑ r : Fin (2 ^ k), (vk k (Sum.inr (Sum.inl r)) : ℝ≥0∞)) ≤
              (∑ i, (uk k i : ℝ≥0∞)) + (∑ j, (vk k j : ℝ≥0∞)) := by
            have hsub : ∑ r : Fin (2 ^ k), (vk k (Sum.inr (Sum.inl r)) : ℝ≥0∞) ≤
                ∑ j, (vk k j : ℝ≥0∞) := by
              rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
              exact le_trans le_self_add le_add_self
            exact hsub.trans le_add_self
          have h2 : (∑ i, (uk k i : ℝ≥0∞)) + (∑ j, (vk k j : ℝ≥0∞)) = 1 := by
            exact_mod_cast hukvk_sum k
          exact h1.trans_eq h2
      _ = ((2 ^ k : ℕ) : ℝ≥0∞)⁻¹ := one_mul _
  have hγ_ae_Px : ∀ᵐ x ∂Px, Tendsto (fun k => γ k x) atTop (𝓝 0) := by
    have hsum_fin : ∫⁻ x, (∑' k : ℕ, (γ k x : ℝ≥0∞)) ∂Px ≠ ∞ := by
      rw [lintegral_tsum fun k => (hγ_meas k).aemeasurable]
      exact ne_top_of_le_ne_top tsum_two_pow_inv_ne_top (ENNReal.tsum_le_tsum hγ_int)
    have hmeas_sum : Measurable (fun x => ∑' k : ℕ, (γ k x : ℝ≥0∞)) :=
      Measurable.tsum hγ_meas
    filter_upwards [ae_lt_top hmeas_sum hsum_fin] with x hx
    exact tendsto_nnreal_zero_of_tsum_ne_top hx.ne
  have hδ_ae_Py : ∀ᵐ y ∂Py, Tendsto (fun k => δ k y) atTop (𝓝 0) := by
    have hsum_fin : ∫⁻ y, (∑' k : ℕ, (δ k y : ℝ≥0∞)) ∂Py ≠ ∞ := by
      rw [lintegral_tsum fun k => (hδ_meas k).aemeasurable]
      exact ne_top_of_le_ne_top tsum_two_pow_inv_ne_top (ENNReal.tsum_le_tsum hδ_int)
    have hmeas_sum : Measurable (fun y => ∑' k : ℕ, (δ k y : ℝ≥0∞)) :=
      Measurable.tsum hδ_meas
    filter_upwards [ae_lt_top hmeas_sum hsum_fin] with y hy
    exact tendsto_nnreal_zero_of_tsum_ne_top hy.ne
  have hγ_ae : ∀ᵐ xy ∂P, Tendsto (fun k => γ k xy.1) atTop (𝓝 0) :=
    ae_of_ae_map measurable_fst.aemeasurable hγ_ae_Px
  have hδ_ae : ∀ᵐ xy ∂P, Tendsto (fun k => δ k xy.2) atTop (𝓝 0) :=
    ae_of_ae_map measurable_snd.aemeasurable hδ_ae_Py
  let rowSeq : ℕ → X → ℝ≥0 := fun k x =>
    if hx : x ∈ Xk k then uk k (Sum.inl (eX k ⟨x, hx⟩)) else 0
  let colSeq : ℕ → Y → ℝ≥0 := fun k y =>
    if hy : y ∈ Yk k then vk k (Sum.inl (eY k ⟨y, hy⟩)) else 0
  have hrow_le_one : ∀ k x, rowSeq k x ≤ 1 := by
    intro k x
    dsimp [rowSeq]
    split_ifs with hx
    · have h1 : uk k (Sum.inl (eX k ⟨x, hx⟩)) ≤ ∑ i, uk k i :=
        single_le_sum (f := uk k) (fun _ _ => bot_le) (Finset.mem_univ _)
      exact (h1.trans le_self_add).trans_eq (hukvk_sum k)
    · exact bot_le
  have hcol_le_one : ∀ k y, colSeq k y ≤ 1 := by
    intro k y
    dsimp [colSeq]
    split_ifs with hy
    · have h1 : vk k (Sum.inl (eY k ⟨y, hy⟩)) ≤ ∑ j, vk k j :=
        single_le_sum (f := vk k) (fun _ _ => bot_le) (Finset.mem_univ _)
      exact (h1.trans le_add_self).trans_eq (hukvk_sum k)
    · exact bot_le
  let Idx := {x : X // x ∈ AX} ⊕ {y : Y // y ∈ AY}
  have : Countable {x : X // x ∈ AX} := hAX_count.to_subtype
  have : Countable {y : Y // y ∈ AY} := hAY_count.to_subtype
  have : Countable Idx := inferInstance
  have : CompactSpace (Set.Icc (0 : ℝ≥0) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  let seq : ℕ → (Idx → Set.Icc (0 : ℝ≥0) 1) := fun k idx =>
    match idx with
    | Sum.inl x => ⟨rowSeq k x.1, bot_le, hrow_le_one k x.1⟩
    | Sum.inr y => ⟨colSeq k y.1, bot_le, hcol_le_one k y.1⟩
  obtain ⟨lim, _, σ, hσ_mono, hσ_tendsto⟩ :=
    (isCompact_univ : IsCompact (univ : Set (Idx → Set.Icc (0 : ℝ≥0) 1))).isSeqCompact
      (fun k => mem_univ (seq k))
  let rowStar : X → ℝ≥0 := fun x => if hx : x ∈ AX then (lim (Sum.inl ⟨x, hx⟩)).1 else 0
  let colStar : Y → ℝ≥0 := fun y => if hy : y ∈ AY then (lim (Sum.inr ⟨y, hy⟩)).1 else 0
  have hrow_tendsto : ∀ x ∈ AX, Tendsto (fun j => rowSeq (σ j) x) atTop (𝓝 (rowStar x)) := by
    intro x hx
    have h1 := (tendsto_pi_nhds.mp hσ_tendsto) (Sum.inl ⟨x, hx⟩)
    have h2 : Tendsto (fun j => (seq (σ j) (Sum.inl ⟨x, hx⟩)).1) atTop (𝓝 (lim (Sum.inl ⟨x, hx⟩)).1) :=
      continuous_subtype_val.continuousAt.tendsto.comp h1
    simpa [seq, rowStar, hx] using h2
  have hcol_tendsto : ∀ y ∈ AY, Tendsto (fun j => colSeq (σ j) y) atTop (𝓝 (colStar y)) := by
    intro y hy
    have h1 := (tendsto_pi_nhds.mp hσ_tendsto) (Sum.inr ⟨y, hy⟩)
    have h2 : Tendsto (fun j => (seq (σ j) (Sum.inr ⟨y, hy⟩)).1) atTop (𝓝 (lim (Sum.inr ⟨y, hy⟩)).1) :=
      continuous_subtype_val.continuousAt.tendsto.comp h1
    simpa [seq, colStar, hy] using h2
  have hadm : OMA.S_mo_432767.admissibleBudget P rowStar colStar := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact measurable_of_countable_support hAX_count (fun x hx => by simp [rowStar, hx])
    · exact measurable_of_countable_support hAY_count (fun y hy => by simp [colStar, hy])
    · intro x hx
      have hnot : x ∉ AX := by simpa [AX, Px] using hx
      simp [rowStar, hnot]
    · intro y hy
      have hnot : y ∉ AY := by simpa [AY, Py] using hy
      simp [colStar, hnot]
    · rw [ENNReal.tsum_eq_iSup_sum, ENNReal.tsum_eq_iSup_sum]
      rw [ENNReal.iSup_add]
      refine iSup_le fun F => ?_
      rw [ENNReal.add_iSup]
      refine iSup_le fun G => ?_
      have hsum_F : ∑ x ∈ F, (rowStar x : ℝ≥0∞) = ∑ x ∈ F.filter (fun x => x ∈ AX), (rowStar x : ℝ≥0∞) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun x hx hnot => ?_
        simp only [Finset.mem_filter, hx, true_and] at hnot
        simp [rowStar, hnot]
      have hsum_G : ∑ y ∈ G, (colStar y : ℝ≥0∞) = ∑ y ∈ G.filter (fun y => y ∈ AY), (colStar y : ℝ≥0∞) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun y hy hnot => ?_
        simp only [Finset.mem_filter, hy, true_and] at hnot
        simp [colStar, hnot]
      rw [hsum_F, hsum_G]
      set F' := F.filter (fun x => x ∈ AX)
      set G' := G.filter (fun y => y ∈ AY)
      have htend_FG : Tendsto (fun j => (∑ x ∈ F', (rowSeq (σ j) x : ℝ≥0∞)) + (∑ y ∈ G', (colSeq (σ j) y : ℝ≥0∞)))
          atTop (𝓝 ((∑ x ∈ F', (rowStar x : ℝ≥0∞)) + (∑ y ∈ G', (colStar y : ℝ≥0∞)))) := by
        refine Tendsto.add ?_ ?_
        · exact tendsto_finsetSum _ fun x hx =>
            ENNReal.continuous_coe.continuousAt.tendsto.comp (hrow_tendsto x (Finset.mem_filter.mp hx).2)
        · exact tendsto_finsetSum _ fun y hy =>
            ENNReal.continuous_coe.continuousAt.tendsto.comp (hcol_tendsto y (Finset.mem_filter.mp hy).2)
      refine le_of_tendsto htend_FG (Eventually.of_forall fun j => ?_)
      have hrow_sum_le : ∑ x ∈ F', (rowSeq (σ j) x : ℝ≥0∞) ≤ ∑ i, (uk (σ j) i : ℝ≥0∞) := by
        calc ∑ x ∈ F', (rowSeq (σ j) x : ℝ≥0∞)
            = ∑ x ∈ F' ∩ Xk (σ j), (rowSeq (σ j) x : ℝ≥0∞) := by
              symm
              refine Finset.sum_subset Finset.inter_subset_left fun x hx hnot => ?_
              have hxnot : x ∉ Xk (σ j) := fun hm => hnot (Finset.mem_inter.mpr ⟨hx, hm⟩)
              simp [rowSeq, hxnot]
          _ ≤ ∑ x ∈ Xk (σ j), (rowSeq (σ j) x : ℝ≥0∞) :=
              Finset.sum_le_sum_of_subset Finset.inter_subset_right
          _ = ∑ x : {x // x ∈ Xk (σ j)}, (uk (σ j) (Sum.inl (eX (σ j) x)) : ℝ≥0∞) := by
              rw [← Finset.sum_coe_sort (Xk (σ j))]
              refine sum_congr rfl fun x _ => ?_
              simp [rowSeq, x.2]
          _ = ∑ a : Fin (Xk (σ j)).card, (uk (σ j) (Sum.inl a) : ℝ≥0∞) :=
              Fintype.sum_equiv (eX (σ j)) _ _ (fun _ => rfl)
          _ ≤ ∑ i, (uk (σ j) i : ℝ≥0∞) := by
              rw [Fintype.sum_sum_type]; exact le_self_add
      have hcol_sum_le : ∑ y ∈ G', (colSeq (σ j) y : ℝ≥0∞) ≤ ∑ l, (vk (σ j) l : ℝ≥0∞) := by
        calc ∑ y ∈ G', (colSeq (σ j) y : ℝ≥0∞)
            = ∑ y ∈ G' ∩ Yk (σ j), (colSeq (σ j) y : ℝ≥0∞) := by
              symm
              refine Finset.sum_subset Finset.inter_subset_left fun y hy hnot => ?_
              have hynot : y ∉ Yk (σ j) := fun hm => hnot (Finset.mem_inter.mpr ⟨hy, hm⟩)
              simp [colSeq, hynot]
          _ ≤ ∑ y ∈ Yk (σ j), (colSeq (σ j) y : ℝ≥0∞) :=
              Finset.sum_le_sum_of_subset Finset.inter_subset_right
          _ = ∑ y : {y // y ∈ Yk (σ j)}, (vk (σ j) (Sum.inl (eY (σ j) y)) : ℝ≥0∞) := by
              rw [← Finset.sum_coe_sort (Yk (σ j))]
              refine sum_congr rfl fun y _ => ?_
              simp [colSeq, y.2]
          _ = ∑ a : Fin (Yk (σ j)).card, (vk (σ j) (Sum.inl a) : ℝ≥0∞) :=
              Fintype.sum_equiv (eY (σ j)) _ _ (fun _ => rfl)
          _ ≤ ∑ l, (vk (σ j) l : ℝ≥0∞) := by
              rw [Fintype.sum_sum_type]; exact le_self_add
      have htot : (∑ i, (uk (σ j) i : ℝ≥0∞)) + (∑ l, (vk (σ j) l : ℝ≥0∞)) = 1 := by
        exact_mod_cast hukvk_sum (σ j)
      exact (add_le_add hrow_sum_le hcol_sum_le).trans_eq htot
  have hpt_ae : ∀ᵐ xy ∂P,
      Tendsto (fun j => negLogENN (uk (σ j) (φ (σ j) xy.1) + vk (σ j) (ψ (σ j) xy.2))) atTop
        (𝓝 (negLogENN (rowStar xy.1 + colStar xy.2))) := by
    filter_upwards [hγ_ae, hδ_ae] with ⟨x, y⟩ hγx hδy
    have hx_lim : Tendsto (fun j => uk (σ j) (φ (σ j) x)) atTop (𝓝 (rowStar x)) := by
      by_cases hxA : x ∈ AX
      · obtain ⟨N, hN⟩ := hXk_cov x hxA
        have hev : (fun j => uk (σ j) (φ (σ j) x)) =ᶠ[atTop] (fun j => rowSeq (σ j) x) := by
          filter_upwards [eventually_ge_atTop N] with j hj
          have hmem : x ∈ Xk (σ j) := hN (σ j) (le_trans hj (hσ_mono.id_le j))
          simp [φ, rowSeq, hmem]
        exact (hrow_tendsto x hxA).congr' hev.symm
      · have heq : (fun j => uk (σ j) (φ (σ j) x)) = fun j => γ (σ j) x := by
          ext j
          have hnot : x ∉ Xk (σ j) := fun hm => hxA (hXk_sub (σ j) hm)
          simp [φ, γ, hnot, hxA]
        rw [heq]
        have h0 : rowStar x = 0 := by simp [rowStar, hxA]
        rw [h0]
        exact hγx.comp hσ_mono.tendsto_atTop
    have hy_lim : Tendsto (fun j => vk (σ j) (ψ (σ j) y)) atTop (𝓝 (colStar y)) := by
      by_cases hyA : y ∈ AY
      · obtain ⟨N, hN⟩ := hYk_cov y hyA
        have hev : (fun j => vk (σ j) (ψ (σ j) y)) =ᶠ[atTop] (fun j => colSeq (σ j) y) := by
          filter_upwards [eventually_ge_atTop N] with j hj
          have hmem : y ∈ Yk (σ j) := hN (σ j) (le_trans hj (hσ_mono.id_le j))
          simp [ψ, colSeq, hmem]
        exact (hcol_tendsto y hyA).congr' hev.symm
      · have heq : (fun j => vk (σ j) (ψ (σ j) y)) = fun j => δ (σ j) y := by
          ext j
          have hnot : y ∉ Yk (σ j) := fun hm => hyA (hYk_sub (σ j) hm)
          simp [ψ, δ, hnot, hyA]
        rw [heq]
        have h0 : colStar y = 0 := by simp [colStar, hyA]
        rw [h0]
        exact hδy.comp hσ_mono.tendsto_atTop
    exact (continuous_negLogENN.continuousAt.tendsto).comp (hx_lim.add hy_lim)
  have hmeas_seq : ∀ j, Measurable (fun xy : X × Y => negLogENN (uk (σ j) (φ (σ j) xy.1) + vk (σ j) (ψ (σ j) xy.2))) := by
    intro j
    let : MeasurableSpace (Fin (Xk (σ j)).card ⊕ Fin (2 ^ (σ j)) ⊕ Unit) := ⊤
    let : MeasurableSpace (Fin (Yk (σ j)).card ⊕ Fin (2 ^ (σ j)) ⊕ Unit) := ⊤
    have : DiscreteMeasurableSpace (Fin (Xk (σ j)).card ⊕ Fin (2 ^ (σ j)) ⊕ Unit) := ⟨fun _ => trivial⟩
    have : DiscreteMeasurableSpace (Fin (Yk (σ j)).card ⊕ Fin (2 ^ (σ j)) ⊕ Unit) := ⟨fun _ => trivial⟩
    have hφm : Measurable (φ (σ j)) := measurable_to_countable' (hφ_meas (σ j))
    have hψm : Measurable (ψ (σ j)) := measurable_to_countable' (hψ_meas (σ j))
    have hum : Measurable (fun x => uk (σ j) (φ (σ j) x)) := Measurable.of_discrete.comp hφm
    have hvm : Measurable (fun y => vk (σ j) (ψ (σ j) y)) := Measurable.of_discrete.comp hψm
    exact measurable_negLogENN.comp ((hum.comp measurable_fst).add (hvm.comp measurable_snd))
  have hcost_le_sSup :
      OMA.S_mo_432767.budgetCost P rowStar colStar ≤
        sSup (OMA.S_mo_432767.auxiliaryValues.{u, v, w} P) := by
    change ∫⁻ xy, negLogENN (rowStar xy.1 + colStar xy.2) ∂P ≤ _
    have hae_liminf : (fun xy => negLogENN (rowStar xy.1 + colStar xy.2)) =ᵐ[P]
        fun xy => Filter.liminf (fun j => negLogENN (uk (σ j) (φ (σ j) xy.1) + vk (σ j) (ψ (σ j) xy.2))) atTop := by
      filter_upwards [hpt_ae] with xy hxy
      exact hxy.liminf_eq.symm
    rw [lintegral_congr_ae hae_liminf]
    calc ∫⁻ xy, Filter.liminf (fun j => negLogENN (uk (σ j) (φ (σ j) xy.1) + vk (σ j) (ψ (σ j) xy.2))) atTop ∂P
        ≤ Filter.liminf (fun j => ∫⁻ xy, negLogENN (uk (σ j) (φ (σ j) xy.1) + vk (σ j) (ψ (σ j) xy.2)) ∂P) atTop :=
          MeasureTheory.lintegral_liminf_le hmeas_seq
      _ ≤ sSup (OMA.S_mo_432767.auxiliaryValues.{u, v, w} P) :=
          Filter.liminf_le_of_frequently_le' (Eventually.frequently (Eventually.of_forall fun j => hukvk_le (σ j)))
  have hsSup_eq :
      sSup (OMA.S_mo_432767.auxiliaryValues.{u, v, w} P) =
        OMA.S_mo_432767.budgetCost P rowStar colStar :=
    le_antisymm (hweak_all rowStar colStar hadm) hcost_le_sSup
  refine ⟨rowStar, colStar, hadm, ?_, hsSup_eq⟩
  intro row' col' hadm'
  rw [← hsSup_eq]
  exact hweak_all row' col' hadm'

end OMAProof_mo_432767

theorem OMA.solution : type_of% @OMA.S_mo_432767.main :=
  fun {_ _ _ _ _ _} P _ => OMAProof_mo_432767.main_solution P
