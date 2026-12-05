import OMAStatements.S_mo_347081

namespace OMA.M_mo_347081

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal

private lemma measurable_sup' {ι Ω : Type*} [MeasurableSpace Ω] {s : Finset ι} (hs : s.Nonempty)
    {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun ω => s.sup' hs (fun i => f i ω)) := by
  classical
  induction s using Finset.induction with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert i s hi ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs'
    · simpa using hf i (Finset.mem_insert_self i ∅)
    · have heq : (fun ω => (insert i s).sup' hs (fun j => f j ω)) =
          fun ω => max (f i ω) (s.sup' hs' (fun j => f j ω)) := by
        ext ω
        exact Finset.sup'_insert hs' (fun j => f j ω)
      rw [heq]
      exact (hf i (Finset.mem_insert_self i s)).max
        (ih hs' fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma gaussian_map_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {m c : ℝ} (hX_meas : Measurable X) (hX : P.map X = gaussianReal m 1) :
    P.map (fun ω => X ω - c) = gaussianReal (m - c) 1 := by
  have hcomp : (fun ω => X ω - c) = (fun x => x - c) ∘ X := rfl
  rw [hcomp, ← Measure.map_map (by fun_prop) hX_meas, hX, gaussianReal_map_sub_const]

private lemma gaussian_hasSubgaussianMGF {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {m : ℝ} (hX_meas : Measurable X) (hX : P.map X = gaussianReal m 1) :
    HasSubgaussianMGF (fun ω => X ω - m) 1 P where
  integrable_exp_mul t := by
    have hsub : P.map (fun ω => X ω - m) = gaussianReal 0 1 := by
      simpa using gaussian_map_sub (c := m) hX_meas hX
    have hint : Integrable (fun x => Real.exp (t * x)) (P.map (fun ω => X ω - m)) := by
      rw [hsub]
      exact integrable_exp_mul_gaussianReal t
    exact (integrable_map_measure hint.aestronglyMeasurable
      (hX_meas.sub_const m).aemeasurable).mp hint
  mgf_le t := by
    have hsub : P.map (fun ω => X ω - m) = gaussianReal 0 1 := by
      simpa using gaussian_map_sub (c := m) hX_meas hX
    rw [mgf_gaussianReal hsub t]
    simp

private lemma gaussian_integrable_and_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {m : ℝ} (hX_meas : Measurable X)
    (hX : P.map X = gaussianReal m 1) :
    Integrable X P ∧ ∫ ω, X ω ∂P = m := by
  have hmgf := gaussian_hasSubgaussianMGF hX_meas hX
  have hsub_int : Integrable (fun ω => X ω - m) P := hmgf.integrable
  have hint : Integrable X P := by
    have h_eq : (fun ω => (X ω - m) + m) = X := by ext ω; ring
    rw [← h_eq]
    exact hsub_int.add (integrable_const m)
  refine ⟨hint, ?_⟩
  have hid : ∫ ω, X ω ∂P = ∫ x, x ∂(P.map X) :=
    (integral_map hX_meas.aemeasurable aestronglyMeasurable_id).symm
  rw [hid, hX, integral_id_gaussianReal]

private lemma sup'_integrable {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {s : Finset ι} (hs : s.Nonempty) {f : ι → Ω → ℝ}
    (hf_meas : ∀ i ∈ s, Measurable (f i)) (hf_int : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω => s.sup' hs (fun i => f i ω)) P := by
  refine Integrable.mono' (integrable_finsetSum s fun i hi => (hf_int i hi).norm)
    (measurable_sup' hs hf_meas).aestronglyMeasurable (ae_of_all P fun ω => ?_)
  obtain ⟨i₀, hi₀, hi₀_eq⟩ := Finset.exists_mem_eq_sup' hs (fun i => f i ω)
  rw [hi₀_eq]
  simpa using Finset.single_le_sum (fun i _ => norm_nonneg (f i ω)) hi₀

private lemma gaussian_tail_lower {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX_meas : Measurable X)
    (hX : P.map X = gaussianReal 0 1) {a : ℝ} (ha : 0 ≤ a) :
    (1 / 3 : ℝ) * Real.exp (-(a + 1) ^ 2 / 2) ≤ (P {ω | a < X ω}).toReal := by
  have hset : {ω | a < X ω} = X ⁻¹' Set.Ioi a := rfl
  rw [hset, ← Measure.map_apply hX_meas measurableSet_Ioi, hX,
    gaussianReal_apply_eq_integral _ one_ne_zero (Set.Ioi a),
    ENNReal.toReal_ofReal (integral_nonneg fun _ => gaussianPDFReal_nonneg _ _ _)]
  have hsqrt_lt : Real.sqrt (2 * Real.pi) < 3 := by
    rw [Real.sqrt_lt' (by norm_num)]
    linarith [Real.pi_lt_four]
  have hc_le : (1 / 3 : ℝ) * Real.exp (-(a + 1) ^ 2 / 2) ≤
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(a + 1) ^ 2 / 2) := by
    gcongr
    rw [one_div]
    exact inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) hsqrt_lt.le
  refine hc_le.trans ?_
  have hconst_int : ∫ x in Set.Ioc a (a + 1),
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(a + 1) ^ 2 / 2) =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(a + 1) ^ 2 / 2) := by
    rw [setIntegral_const, Real.volume_real_Ioc_of_le (by linarith)]
    simp
  rw [← hconst_int]
  have h_le_Ioc : ∫ x in Set.Ioc a (a + 1),
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(a + 1) ^ 2 / 2) ≤
      ∫ x in Set.Ioc a (a + 1), gaussianPDFReal 0 1 x := by
    refine setIntegral_mono_on ?_ (integrable_gaussianPDFReal 0 1).integrableOn measurableSet_Ioc ?_
    · exact integrableOn_const (by simp)
    · intro x hx
      simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
      have hx_nonneg : 0 ≤ x := ha.trans hx.1.le
      have hx_sq : x ^ 2 ≤ (a + 1) ^ 2 := by nlinarith [hx.1, hx.2]
      have hexp : -(a + 1) ^ 2 / 2 ≤ -x ^ 2 / 2 := by linarith
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by positivity)
  refine h_le_Ioc.trans ?_
  exact setIntegral_mono_set (integrable_gaussianPDFReal 0 1).integrableOn
    (ae_of_all _ (gaussianPDFReal_nonneg _ _))
    (Eventually.of_forall Set.Ioc_subset_Ioi_self)

end OMA.M_mo_347081

open MeasureTheory ProbabilityTheory Real Set Filter OMA.M_mo_347081
open scoped ENNReal NNReal

theorem OMA.solution : type_of% @OMA.S_mo_347081.main := by
  intro Ω _ P _ n hn μ X hX_meas hX_indep hX_law Z M
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hX_int : ∀ k, Integrable (X k) P := fun k =>
    (gaussian_integrable_and_integral (hX_meas k) (hX_law k)).1
  have hX_mean : ∀ k, ∫ ω, X k ω ∂P = μ k := fun k =>
    (gaussian_integrable_and_integral (hX_meas k) (hX_law k)).2
  have hZ_meas : Measurable Z := measurable_sup' hne fun k _ => hX_meas k
  have hZ_int : Integrable Z P := sup'_integrable hne (fun k _ => hX_meas k) (fun k _ => hX_int k)
  have h_lower : M ≤ ∫ ω, Z ω ∂P := by
    obtain ⟨k₀, _, hk₀⟩ := Finset.exists_mem_eq_sup' hne μ
    dsimp only [M]
    rw [hk₀, ← hX_mean k₀]
    exact integral_mono (hX_int k₀) hZ_int fun ω => Finset.le_sup' (fun k => X k ω) (Finset.mem_univ k₀)
  have h_pisier : ∀ lam : ℝ, 0 < lam →
      ∫ ω, Z ω ∂P ≤ Real.log (∑ k : Fin n, Real.exp (lam * μ k)) / lam + lam / 2 := by
    intro lam hlam
    have hexp_k_int : ∀ k : Fin n, Integrable (fun ω => Real.exp (lam * X k ω)) P := by
      intro k
      have hint : Integrable (fun x => Real.exp (lam * x)) (P.map (X k)) := by
        rw [hX_law k]
        exact integrable_exp_mul_gaussianReal lam
      exact (integrable_map_measure hint.aestronglyMeasurable
        (hX_meas k).aemeasurable).mp hint
    have hexp_Z_le : ∀ ω, Real.exp (lam * Z ω) ≤ ∑ k : Fin n, Real.exp (lam * X k ω) := by
      intro ω
      obtain ⟨k₀, _, hk₀⟩ := Finset.exists_mem_eq_sup' hne (fun k => X k ω)
      dsimp only [Z]
      rw [hk₀]
      exact Finset.single_le_sum (fun k _ => (Real.exp_pos (lam * X k ω)).le) (Finset.mem_univ k₀)
    have hexp_Z_int : Integrable (fun ω => Real.exp (lam * Z ω)) P := by
      refine Integrable.mono' (integrable_finsetSum Finset.univ fun k _ => hexp_k_int k)
        (hZ_meas.const_mul lam).exp.aestronglyMeasurable (ae_of_all P fun ω => ?_)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact hexp_Z_le ω
    have hjensen : Real.exp (∫ ω, lam * Z ω ∂P) ≤ ∫ ω, Real.exp (lam * Z ω) ∂P :=
      convexOn_exp.map_integral_le continuousOn_exp isClosed_univ (ae_of_all P fun _ => trivial)
        (hZ_int.const_mul lam) hexp_Z_int
    have hsum_int : ∫ ω, Real.exp (lam * Z ω) ∂P ≤
        (∑ k : Fin n, Real.exp (lam * μ k)) * Real.exp (lam ^ 2 / 2) := by
      calc ∫ ω, Real.exp (lam * Z ω) ∂P
        _ ≤ ∫ ω, ∑ k : Fin n, Real.exp (lam * X k ω) ∂P :=
            integral_mono hexp_Z_int (integrable_finsetSum Finset.univ fun k _ => hexp_k_int k)
              hexp_Z_le
        _ = ∑ k : Fin n, ∫ ω, Real.exp (lam * X k ω) ∂P :=
            integral_finsetSum Finset.univ fun k _ => hexp_k_int k
        _ = ∑ k : Fin n, Real.exp (lam * μ k + lam ^ 2 / 2) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            have hmgf := mgf_gaussianReal (hX_law k) lam
            simpa [mgf, mul_comm (μ k) lam] using hmgf
        _ = (∑ k : Fin n, Real.exp (lam * μ k)) * Real.exp (lam ^ 2 / 2) := by
            simp_rw [Real.exp_add, ← Finset.sum_mul]
    have h_pos_sum : 0 < ∑ k : Fin n, Real.exp (lam * μ k) :=
      Finset.sum_pos (fun k _ => Real.exp_pos _) hne
    have h_exp_le : Real.exp (lam * ∫ ω, Z ω ∂P) ≤
        (∑ k : Fin n, Real.exp (lam * μ k)) * Real.exp (lam ^ 2 / 2) := by
      rw [← integral_const_mul]
      exact hjensen.trans hsum_int
    have h_log_le := Real.log_le_log (Real.exp_pos _) h_exp_le
    rw [Real.log_exp, Real.log_mul h_pos_sum.ne' (Real.exp_pos _).ne', Real.log_exp] at h_log_le
    have h_div : ∫ ω, Z ω ∂P ≤ (Real.log (∑ k : Fin n, Real.exp (lam * μ k)) + lam ^ 2 / 2) / lam :=
      (le_div_iff₀ hlam).mpr (by linarith)
    refine h_div.trans_eq ?_
    field_simp [hlam.ne']
  have h_upper : ∫ ω, Z ω ∂P ≤ M + Real.sqrt (2 * Real.log n) := by
    by_cases hn1 : n = 1
    · subst hn1
      have hZ_eq : ∀ ω, Z ω = X ⟨0, hn⟩ ω := by
        intro ω
        apply le_antisymm
        · exact Finset.sup'_le hne _ fun k _ => by
            have : k = ⟨0, hn⟩ := Fin.ext (Nat.lt_one_iff.mp k.isLt)
            rw [this]
        · exact Finset.le_sup' (fun k => X k ω) (Finset.mem_univ ⟨0, hn⟩)
      have hM_eq : M = μ ⟨0, hn⟩ := by
        apply le_antisymm
        · exact Finset.sup'_le hne _ fun k _ => by
            have : k = ⟨0, hn⟩ := Fin.ext (Nat.lt_one_iff.mp k.isLt)
            rw [this]
        · exact Finset.le_sup' μ (Finset.mem_univ ⟨0, hn⟩)
      have hEZ : ∫ ω, Z ω ∂P = μ ⟨0, hn⟩ := by
        simp_rw [hZ_eq]
        exact hX_mean ⟨0, hn⟩
      rw [hEZ, hM_eq]
      simp
    · have hn2 : (1 : ℝ) < n := by
        exact_mod_cast (show 1 < n by omega)
      have hlog_pos : 0 < Real.log n := Real.log_pos hn2
      let lam : ℝ := Real.sqrt (2 * Real.log n)
      have hlam_pos : 0 < lam := Real.sqrt_pos.mpr (by positivity)
      have hp := h_pisier lam hlam_pos
      have hsum_le : ∑ k : Fin n, Real.exp (lam * μ k) ≤ (n : ℝ) * Real.exp (lam * M) := by
        calc ∑ k : Fin n, Real.exp (lam * μ k)
          _ ≤ ∑ _k : Fin n, Real.exp (lam * M) := by
              refine Finset.sum_le_sum fun k _ => Real.exp_le_exp.mpr ?_
              exact mul_le_mul_of_nonneg_left (Finset.le_sup' μ (Finset.mem_univ k)) hlam_pos.le
          _ = (n : ℝ) * Real.exp (lam * M) := by simp
      have h_pos_sum : 0 < ∑ k : Fin n, Real.exp (lam * μ k) :=
        Finset.sum_pos (fun k _ => Real.exp_pos _) hne
      have hlog_sum : Real.log (∑ k : Fin n, Real.exp (lam * μ k)) ≤
          Real.log n + lam * M := by
        calc Real.log (∑ k : Fin n, Real.exp (lam * μ k))
          _ ≤ Real.log ((n : ℝ) * Real.exp (lam * M)) := Real.log_le_log h_pos_sum hsum_le
          _ = Real.log n + lam * M := by
              rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
      have hlam_sq : lam ^ 2 = 2 * Real.log n := Real.sq_sqrt (by positivity)
      calc ∫ ω, Z ω ∂P
        _ ≤ Real.log (∑ k : Fin n, Real.exp (lam * μ k)) / lam + lam / 2 := hp
        _ ≤ (Real.log n + lam * M) / lam + lam / 2 := by gcongr
        _ = M + lam := by
            field_simp [hlam_pos.ne']
            linarith [hlam_sq]
  have h_upper_tail : ∀ t : ℝ, 0 ≤ t →
      (P {ω | M + Real.sqrt (2 * Real.log n) + t ≤ Z ω}).toReal ≤ Real.exp (-t ^ 2 / 2) := by
    intro t ht
    have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
    have hs_nn : 0 ≤ Real.sqrt (2 * Real.log n) + t := by positivity
    have h_sub : {ω | M + Real.sqrt (2 * Real.log n) + t ≤ Z ω} ⊆
        ⋃ k : Fin n, {ω | Real.sqrt (2 * Real.log n) + t ≤ X k ω - μ k} := by
      intro ω hω
      obtain ⟨k₀, _, hk₀⟩ := Finset.exists_mem_eq_sup' hne (fun k => X k ω)
      rw [Set.mem_iUnion]
      refine ⟨k₀, ?_⟩
      have hμ_le : μ k₀ ≤ M := Finset.le_sup' μ (Finset.mem_univ k₀)
      have hZ_eq : Z ω = X k₀ ω := hk₀
      change Real.sqrt (2 * Real.log n) + t ≤ X k₀ ω - μ k₀
      linarith [show M + Real.sqrt (2 * Real.log n) + t ≤ Z ω from hω]
    have h_union : P {ω | M + Real.sqrt (2 * Real.log n) + t ≤ Z ω} ≤
        ∑ k : Fin n, P {ω | Real.sqrt (2 * Real.log n) + t ≤ X k ω - μ k} :=
      (measure_mono h_sub).trans (measure_iUnion_fintype_le P _)
    have h_sum_ne_top : (∑ k : Fin n, P {ω | Real.sqrt (2 * Real.log n) + t ≤ X k ω - μ k}) ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr fun k _ => measure_ne_top P _
    have h_toReal_le : (P {ω | M + Real.sqrt (2 * Real.log n) + t ≤ Z ω}).toReal ≤
        ∑ k : Fin n, (P {ω | Real.sqrt (2 * Real.log n) + t ≤ X k ω - μ k}).toReal := by
      rw [← ENNReal.toReal_sum fun k _ => measure_ne_top P _]
      exact ENNReal.toReal_mono h_sum_ne_top h_union
    have h_each : ∀ k : Fin n,
        (P {ω | Real.sqrt (2 * Real.log n) + t ≤ X k ω - μ k}).toReal ≤
          (n : ℝ)⁻¹ * Real.exp (-t ^ 2 / 2) := by
      intro k
      have hch := (gaussian_hasSubgaussianMGF (hX_meas k) (hX_law k)).measure_ge_le hs_nn
      simp only [Measure.real, NNReal.coe_one, mul_one] at hch
      refine hch.trans ?_
      have hsq : Real.sqrt (2 * Real.log n) ^ 2 = 2 * Real.log n :=
        Real.sq_sqrt (by positivity)
      have h_exp_bound : -(Real.sqrt (2 * Real.log n) + t) ^ 2 / 2 ≤ -Real.log n - t ^ 2 / 2 := by
        have hcross : 0 ≤ Real.sqrt (2 * Real.log n) * t := mul_nonneg (Real.sqrt_nonneg _) ht
        nlinarith [hsq]
      calc Real.exp (-(Real.sqrt (2 * Real.log n) + t) ^ 2 / 2)
        _ ≤ Real.exp (-Real.log n - t ^ 2 / 2) := Real.exp_le_exp.mpr h_exp_bound
        _ = Real.exp (-Real.log n) * Real.exp (-t ^ 2 / 2) := by
            rw [sub_eq_add_neg, Real.exp_add, neg_div]
        _ = (n : ℝ)⁻¹ * Real.exp (-t ^ 2 / 2) := by
            rw [Real.exp_neg, Real.exp_log (by exact_mod_cast hn)]
    calc (P {ω | M + Real.sqrt (2 * Real.log n) + t ≤ Z ω}).toReal
      _ ≤ ∑ k : Fin n, (P {ω | Real.sqrt (2 * Real.log n) + t ≤ X k ω - μ k}).toReal := h_toReal_le
      _ ≤ ∑ _k : Fin n, (n : ℝ)⁻¹ * Real.exp (-t ^ 2 / 2) := Finset.sum_le_sum fun k _ => h_each k
      _ = Real.exp (-t ^ 2 / 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
            mul_inv_cancel₀ (by exact_mod_cast hn.ne'), one_mul]
  have h_lower_tail : ∀ t : ℝ, 0 ≤ t →
      (P {ω | Z ω ≤ M - t}).toReal ≤ Real.exp (-t ^ 2 / 2) := by
    intro t ht
    obtain ⟨k₀, _, hk₀⟩ := Finset.exists_mem_eq_sup' hne μ
    have h_sub : {ω | Z ω ≤ M - t} ⊆ {ω | t ≤ -(X k₀ ω - μ k₀)} := by
      intro ω hω
      have hk₀_le : X k₀ ω ≤ Z ω := Finset.le_sup' (fun k => X k ω) (Finset.mem_univ k₀)
      change t ≤ -(X k₀ ω - μ k₀)
      linarith [show Z ω ≤ M - t from hω, hk₀]
    have hch := (gaussian_hasSubgaussianMGF (hX_meas k₀) (hX_law k₀)).neg.measure_ge_le ht
    simp only [Measure.real, NNReal.coe_one, mul_one, Pi.neg_apply] at hch
    exact (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono h_sub)).trans hch
  refine ⟨hZ_int, h_lower, h_pisier, h_upper, h_upper_tail, h_lower_tail, ?_⟩
  intro μₙ hμₙ hn2 hμ_def Y Z₀
  have hY_meas : ∀ k, Measurable (Y k) := by
    intro k
    by_cases hk : k.val + 1 < n <;> simp [Y, hk]
    · exact hX_meas k
    · exact (hX_meas k).sub_const μₙ
  have hY_law : ∀ k, P.map (Y k) = gaussianReal 0 1 := by
    intro k
    by_cases hk : k.val + 1 < n
    · have hμk : μ k = 0 := by simp [hμ_def k, hk]
      have hYk : Y k = X k := by ext ω; simp [Y, hk]
      rw [hYk, hX_law k, hμk]
    · have hμk : μ k = μₙ := by simp [hμ_def k, hk]
      have hYk : Y k = fun ω => X k ω - μₙ := by ext ω; simp [Y, hk]
      rw [hYk]
      simpa [hμk] using gaussian_map_sub (c := μₙ) (hX_meas k) (hX_law k)
  have hY_int : ∀ k, Integrable (Y k) P := fun k =>
    (gaussian_integrable_and_integral (hY_meas k) (hY_law k)).1
  have hZ₀_int : Integrable Z₀ P := sup'_integrable hne (fun k _ => hY_meas k) (fun k _ => hY_int k)
  have hZ_diff_nn : ∀ ω, 0 ≤ Z ω - Z₀ ω := by
    intro ω
    have hle : Z₀ ω ≤ Z ω := by
      refine Finset.sup'_le hne _ fun k _ => ?_
      refine le_trans ?_ (Finset.le_sup' (fun j => X j ω) (Finset.mem_univ k))
      by_cases hk : k.val + 1 < n <;> simp [Y, hk, hμₙ]
    linarith
  have hZ_diff_le : ∀ ω, Z ω - Z₀ ω ≤ μₙ := by
    intro ω
    have hle : Z ω ≤ Z₀ ω + μₙ := by
      refine Finset.sup'_le hne _ fun k _ => ?_
      refine le_trans ?_ (add_le_add (Finset.le_sup' (fun j => Y j ω) (Finset.mem_univ k)) le_rfl)
      by_cases hk : k.val + 1 < n <;> simp [Y, hk, hμₙ]
    linarith
  have hgap_nn : 0 ≤ ∫ ω, Z ω ∂P - ∫ ω, Z₀ ω ∂P := by
    rw [← integral_sub hZ_int hZ₀_int]
    exact integral_nonneg hZ_diff_nn
  have hgap_le : ∫ ω, Z ω ∂P - ∫ ω, Z₀ ω ∂P ≤ μₙ := by
    rw [← integral_sub hZ_int hZ₀_int]
    calc ∫ ω, (Z ω - Z₀ ω) ∂P
      _ ≤ ∫ _ω, μₙ ∂P := integral_mono (hZ_int.sub hZ₀_int) (integrable_const μₙ) hZ_diff_le
      _ = μₙ := by simp
  refine ⟨hZ₀_int, hgap_nn, hgap_le, ?_⟩
  intro hμₙ_le
  let last : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  let S : Finset (Fin n) := Finset.univ.erase last
  have hS_card : S.card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ last), Finset.card_univ, Fintype.card_fin]
  have hS_ne : S.Nonempty := by
    rw [← Finset.card_pos, hS_card]
    omega
  have hk_lt_iff : ∀ k : Fin n, k.val + 1 < n ↔ k ≠ last := by
    intro k
    simp only [last, ne_eq, Fin.ext_iff]
    omega
  let W : Ω → ℝ := fun ω => S.sup' hS_ne (fun k => X k ω)
  have hW_meas : Measurable W := measurable_sup' hS_ne fun k _ => hX_meas k
  let a : ℝ := Real.sqrt (Real.log (n - 1 : ℝ) / 2)
  have ha_nn : 0 ≤ a := Real.sqrt_nonneg _
  let E₁ : Set Ω := {ω | a - μₙ ≤ Y last ω}
  let E₂ : Set Ω := {ω | W ω ≤ a}
  have hE₁_meas : MeasurableSet E₁ := (hY_meas last) measurableSet_Ici
  have hE₂_meas : MeasurableSet E₂ := hW_meas measurableSet_Iic
  have hpt_ind : ∀ ω, Z ω - Z₀ ω ≤ (E₁ ∪ E₂).indicator (fun _ => μₙ) ω := by
    intro ω
    by_cases hmem : ω ∈ E₁ ∪ E₂
    · rw [Set.indicator_of_mem hmem]
      exact hZ_diff_le ω
    · rw [Set.indicator_of_notMem hmem]
      have h1 : Y last ω < a - μₙ := by
        by_contra hc
        exact hmem (Or.inl (not_lt.mp hc))
      have h2 : a < W ω := by
        by_contra hc
        exact hmem (Or.inr (not_lt.mp hc))
      have hX_last_lt : X last ω < W ω := by
        have hnot : ¬ (last.val + 1 < n) := by simp [last]; omega
        have hY_last : Y last ω = X last ω - μₙ := by simp [Y, hnot]
        linarith
      have hW_le_Z₀ : W ω ≤ Z₀ ω := by
        refine Finset.sup'_le hS_ne _ fun k hk => ?_
        have hk_ne : k ≠ last := (Finset.mem_erase.mp hk).1
        have hk_lt : k.val + 1 < n := (hk_lt_iff k).mpr hk_ne
        have hYk : Y k ω = X k ω := by simp [Y, hk_lt]
        rw [← hYk]
        exact Finset.le_sup' (fun j => Y j ω) (Finset.mem_univ k)
      have hZ_le_W : Z ω ≤ W ω := by
        refine Finset.sup'_le hne _ fun k _ => ?_
        by_cases hk : k = last
        · subst hk; exact hX_last_lt.le
        · exact Finset.le_sup' (fun j => X j ω) (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)
      linarith
  have h_gap_int_le : ∫ ω, Z ω ∂P - ∫ ω, Z₀ ω ∂P ≤
      μₙ * ((P E₁).toReal + (P E₂).toReal) := by
    rw [← integral_sub hZ_int hZ₀_int]
    have hind_int : Integrable ((E₁ ∪ E₂).indicator (fun _ => μₙ)) P :=
      (integrable_const μₙ).indicator (hE₁_meas.union hE₂_meas)
    calc ∫ ω, (Z ω - Z₀ ω) ∂P
      _ ≤ ∫ ω, (E₁ ∪ E₂).indicator (fun _ => μₙ) ω ∂P :=
          integral_mono (hZ_int.sub hZ₀_int) hind_int hpt_ind
      _ = (P (E₁ ∪ E₂)).toReal * μₙ := by
          rw [integral_indicator (hE₁_meas.union hE₂_meas), setIntegral_const, smul_eq_mul,
            Measure.real_def]
      _ ≤ ((P E₁).toReal + (P E₂).toReal) * μₙ := by
          gcongr
          rw [← ENNReal.toReal_add (measure_ne_top P E₁) (measure_ne_top P E₂)]
          exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top P E₁, measure_ne_top P E₂⟩)
            (measure_union_le E₁ E₂)
      _ = μₙ * ((P E₁).toReal + (P E₂).toReal) := mul_comm _ _
  have hE₁_bound : (P E₁).toReal ≤ Real.exp (-(a - μₙ) ^ 2 / 2) := by
    have hch := (gaussian_hasSubgaussianMGF (hY_meas last) (hY_law last)).measure_ge_le
      (sub_nonneg.mpr hμₙ_le)
    simp only [Measure.real, NNReal.coe_one, mul_one, sub_zero] at hch
    exact hch
  have hE₂_eq : E₂ = ⋂ k ∈ S, X k ⁻¹' Set.Iic a := by
    ext ω
    simp [E₂, W, Finset.sup'_le_iff]
  have hE₂_prod : (P E₂).toReal = ∏ k ∈ S, (P (X k ⁻¹' Set.Iic a)).toReal := by
    rw [hE₂_eq, hX_indep.measure_inter_preimage_eq_mul S (fun _ _ => measurableSet_Iic),
      ENNReal.toReal_prod]
  have h_each_le : ∀ k ∈ S,
      (P (X k ⁻¹' Set.Iic a)).toReal ≤ Real.exp (-(1 / 3 : ℝ) * Real.exp (-(a + 1) ^ 2 / 2)) := by
    intro k hk
    have hk_ne : k ≠ last := (Finset.mem_erase.mp hk).1
    have hk_lt : k.val + 1 < n := (hk_lt_iff k).mpr hk_ne
    have hμk : μ k = 0 := by simp [hμ_def k, hk_lt]
    have hXk_law : P.map (X k) = gaussianReal 0 1 := by rw [hX_law k, hμk]
    have h_comp : P (X k ⁻¹' Set.Iic a) + P {ω | a < X k ω} = 1 := by
      have hcompl : {ω | a < X k ω} = (X k ⁻¹' Set.Iic a)ᶜ := by
        ext ω; simp [not_le]
      rw [hcompl, measure_compl ((hX_meas k) measurableSet_Iic) (measure_ne_top P _),
        measure_univ, add_tsub_cancel_of_le (prob_le_one)]
    have h_comp_real : (P (X k ⁻¹' Set.Iic a)).toReal = 1 - (P {ω | a < X k ω}).toReal := by
      have h1 : (P (X k ⁻¹' Set.Iic a)).toReal + (P {ω | a < X k ω}).toReal = 1 := by
        rw [← ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _), h_comp, ENNReal.toReal_one]
      linarith
    have h_tail := gaussian_tail_lower (hX_meas k) hXk_law ha_nn
    have h1_sub : 1 - (P {ω | a < X k ω}).toReal ≤ 1 - (1 / 3 : ℝ) * Real.exp (-(a + 1) ^ 2 / 2) := by
      linarith
    have h_exp : 1 - (1 / 3 : ℝ) * Real.exp (-(a + 1) ^ 2 / 2) ≤
        Real.exp (-(1 / 3 : ℝ) * Real.exp (-(a + 1) ^ 2 / 2)) := by
      linarith [Real.add_one_le_exp (-(1 / 3 : ℝ) * Real.exp (-(a + 1) ^ 2 / 2))]
    linarith
  have hE₂_bound : (P E₂).toReal ≤ Real.exp (-Real.sqrt (n - 1 : ℝ) / (3 * Real.exp 1)) := by
    have h_prod_le : (P E₂).toReal ≤
        (Real.exp (-(1 / 3 : ℝ) * Real.exp (-(a + 1) ^ 2 / 2))) ^ (n - 1) := by
      rw [hE₂_prod]
      calc ∏ k ∈ S, (P (X k ⁻¹' Set.Iic a)).toReal
        _ ≤ ∏ _k ∈ S, Real.exp (-(1 / 3 : ℝ) * Real.exp (-(a + 1) ^ 2 / 2)) :=
            Finset.prod_le_prod (fun k _ => ENNReal.toReal_nonneg) h_each_le
        _ = (Real.exp (-(1 / 3 : ℝ) * Real.exp (-(a + 1) ^ 2 / 2))) ^ (n - 1) := by
            rw [Finset.prod_const, hS_card]
    refine h_prod_le.trans ?_
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    have hm1 : (1 : ℝ) ≤ (n - 1 : ℝ) := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
      linarith
    have hlog_nn : 0 ≤ Real.log (n - 1 : ℝ) := Real.log_nonneg hm1
    have ha_sq : a ^ 2 = Real.log (n - 1 : ℝ) / 2 := Real.sq_sqrt (by positivity)
    have h_poly : (a + 1) ^ 2 / 2 ≤ Real.log (n - 1 : ℝ) / 2 + 1 := by
      have : 0 ≤ (a - 1) ^ 2 := sq_nonneg (a - 1)
      linarith [ha_sq]
    have h_exp_lower : (Real.exp 1)⁻¹ * (Real.sqrt (n - 1 : ℝ))⁻¹ ≤ Real.exp (-(a + 1) ^ 2 / 2) := by
      have h1 : Real.exp (-(Real.log (n - 1 : ℝ) / 2 + 1)) ≤ Real.exp (-(a + 1) ^ 2 / 2) :=
        Real.exp_le_exp.mpr (by linarith)
      have h_eq_sqrt : (Real.sqrt (n - 1 : ℝ))⁻¹ * (Real.exp 1)⁻¹ =
          Real.exp (-(Real.log (n - 1 : ℝ) / 2 + 1)) := by
        rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg]
        congr 2
        rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by linarith)]
        ring_nf
      rw [mul_comm, h_eq_sqrt]
      exact h1
    have hm_sub : ((n - 1 : ℕ) : ℝ) = (n - 1 : ℝ) := by
      have : 1 ≤ n := by omega
      simp [Nat.cast_sub this]
    rw [hm_sub]
    have h_mul : Real.sqrt (n - 1 : ℝ) / (3 * Real.exp 1) ≤
        (n - 1 : ℝ) * ((1 / 3 : ℝ) * Real.exp (-(a + 1) ^ 2 / 2)) := by
      have hsq_pos : 0 < Real.sqrt (n - 1 : ℝ) := Real.sqrt_pos.mpr (by linarith)
      have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
      calc Real.sqrt (n - 1 : ℝ) / (3 * Real.exp 1)
        _ = (n - 1 : ℝ) * ((1 / 3 : ℝ) * ((Real.exp 1)⁻¹ * (Real.sqrt (n - 1 : ℝ))⁻¹)) := by
            field_simp [hsq_pos.ne', hexp_pos.ne']
            rw [Real.sq_sqrt (by linarith)]
        _ ≤ (n - 1 : ℝ) * ((1 / 3 : ℝ) * Real.exp (-(a + 1) ^ 2 / 2)) := by
            gcongr
    have h_neg : (n - 1 : ℝ) * (-(1 / 3 : ℝ) * Real.exp (-(a + 1) ^ 2 / 2)) =
        -((n - 1 : ℝ) * ((1 / 3 : ℝ) * Real.exp (-(a + 1) ^ 2 / 2))) := by ring
    rw [h_neg]
    conv_rhs => rw [neg_div]
    rw [neg_le_neg_iff]
    exact h_mul
  calc ∫ ω, Z ω ∂P - ∫ ω, Z₀ ω ∂P
    _ ≤ μₙ * ((P E₁).toReal + (P E₂).toReal) := h_gap_int_le
    _ ≤ μₙ * (Real.exp (-(a - μₙ) ^ 2 / 2) + Real.exp (-Real.sqrt (n - 1 : ℝ) / (3 * Real.exp 1))) := by
        gcongr
    _ = μₙ * (Real.exp (-Real.sqrt (n - 1 : ℝ) / (3 * Real.exp 1)) +
          Real.exp (-(Real.sqrt (Real.log (n - 1 : ℝ) / 2) - μₙ) ^ 2 / 2)) := by
        rw [add_comm]
