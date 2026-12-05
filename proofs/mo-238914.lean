import OMAStatements.S_mo_238914

namespace OMA.P_mo_238914

open OMA.S_mo_238914

private abbrev H : Type := EuclideanSpace ℂ (Fin 2)

private noncomputable def shiftLin : H →ₗ[ℂ] H where
  toFun v := WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then v 1 else 0)
  map_add' u v := by
    ext i
    fin_cases i <;> simp
  map_smul' c v := by
    ext i
    fin_cases i <;> simp

private noncomputable def shiftOp : H →L[ℂ] H :=
  shiftLin.toContinuousLinearMap

private lemma shiftOp_apply_zero (v : H) : shiftOp v 0 = v 1 := by
  simp [shiftOp, shiftLin]

private lemma shiftOp_apply_one (v : H) : shiftOp v 1 = 0 := by
  simp [shiftOp, shiftLin]

private lemma shiftOp_ne_zero : shiftOp ≠ 0 := by
  intro h
  let e1 : H := WithLp.toLp 2 (fun i : Fin 2 => if i = 1 then (1 : ℂ) else 0)
  have h0 : shiftOp e1 0 = 0 := by rw [h]; rfl
  rw [shiftOp_apply_zero] at h0
  simp [e1] at h0

private lemma shiftOp_sq : shiftOp ^ 2 = 0 := by
  ext v i
  fin_cases i <;> simp [sq, shiftOp, shiftLin]

private lemma adjoint_shiftOp_ne : ContinuousLinearMap.adjoint shiftOp ≠ shiftOp := by
  intro h
  let e0 : H := WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then (1 : ℂ) else 0)
  let e1 : H := WithLp.toLp 2 (fun i : Fin 2 => if i = 1 then (1 : ℂ) else 0)
  have hTe1 : shiftOp e1 = e0 := by
    ext i
    fin_cases i <;> simp [shiftOp_apply_zero, shiftOp_apply_one, e0, e1]
  have hTe0 : shiftOp e0 = 0 := by
    ext i
    fin_cases i <;> simp [shiftOp_apply_zero, shiftOp_apply_one, e0]
  have h1 : inner ℂ (shiftOp e1) e0 = 1 := by
    rw [hTe1, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, e0]
  have h2 : inner ℂ (shiftOp e1) e0 = 0 := by
    rw [← ContinuousLinearMap.adjoint_inner_right, h, hTe0, inner_zero_right]
  rw [h1] at h2
  exact one_ne_zero h2

private def coordC (K : Set ℂ) : C(K, ℂ) :=
  ⟨fun z => (z : ℂ), continuous_subtype_val⟩

private noncomputable def approxFactor (K : Set ℂ) (n : ℕ) : C(K, ℂ) :=
  ⟨fun z => (z : ℂ) / (((‖(z : ℂ)‖ ^ 4 + ((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)), by
    refine continuous_subtype_val.div ?_ fun z => ?_
    · exact Complex.continuous_ofReal.comp
        (((continuous_norm.comp continuous_subtype_val).pow 4).add continuous_const)
    · exact Complex.ofReal_ne_zero.mpr (ne_of_gt (by positivity))⟩

private noncomputable def approxSeq (K : Set ℂ) (n : ℕ) : C(K, ℂ) :=
  coordC K ^ 2 * (star (coordC K) ^ 2 * approxFactor K n)

private lemma tendsto_approxSeq (K : Set ℂ) [CompactSpace K] :
    Filter.Tendsto (approxSeq K) Filter.atTop (nhds (coordC K)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (((ε / 2)⁻¹) ^ 4)
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_eq_norm]
  have hle : ‖approxSeq K n - coordC K‖ ≤ ε / 2 := by
    refine (ContinuousMap.norm_le _ (by linarith)).mpr fun z => ?_
    set r : ℝ := ‖(z : ℂ)‖
    set δ : ℝ := ((n : ℝ) + 1)⁻¹
    have hr_nn : 0 ≤ r := norm_nonneg _
    have hδ_pos : 0 < δ := by positivity
    have hden_pos : 0 < r ^ 4 + δ := by positivity
    have hden_ne : (((r ^ 4 + δ : ℝ) : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hden_pos)
    have hnorm4 : (z : ℂ) ^ 2 * star (z : ℂ) ^ 2 = ((r ^ 4 : ℝ) : ℂ) := by
      have hmul : (z : ℂ) * star (z : ℂ) = ((r ^ 2 : ℝ) : ℂ) := by
        rw [RCLike.star_def, Complex.mul_conj']
        push_cast
        rfl
      calc (z : ℂ) ^ 2 * star (z : ℂ) ^ 2
          = ((z : ℂ) * star (z : ℂ)) ^ 2 := by ring
        _ = (((r ^ 2 : ℝ) : ℂ)) ^ 2 := by rw [hmul]
        _ = ((r ^ 4 : ℝ) : ℂ) := by push_cast; ring
    have hdiff : (approxSeq K n - coordC K) z =
        -((z : ℂ) * (δ : ℂ) / ((r ^ 4 + δ : ℝ) : ℂ)) := by
      change (z : ℂ) ^ 2 * (star (z : ℂ) ^ 2 * ((z : ℂ) / ((r ^ 4 + δ : ℝ) : ℂ))) - (z : ℂ) = _
      rw [← mul_assoc, hnorm4]
      field_simp [hden_ne]
      push_cast
      ring
    rw [hdiff, norm_neg, norm_div, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hδ_pos.le, Real.norm_of_nonneg hden_pos.le]
    by_cases hr : r ≤ ε / 2
    · calc r * δ / (r ^ 4 + δ)
          ≤ r * δ / δ := by
            gcongr
            linarith [pow_nonneg hr_nn 4]
        _ = r := mul_div_cancel_right₀ r (ne_of_gt hδ_pos)
        _ ≤ ε / 2 := hr
    · push Not at hr
      have hr_pos : 0 < r := lt_trans (by linarith) hr
      have hδ_lt : δ < (ε / 2) ^ 4 := by
        have hN_le : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        have hgt : ((ε / 2)⁻¹) ^ 4 < (n : ℝ) + 1 := by linarith
        have hpos : 0 < (ε / 2) ^ 4 := by positivity
        have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        rw [inv_pow] at hgt
        exact (inv_lt_comm₀ hn_pos hpos).mpr hgt
      calc r * δ / (r ^ 4 + δ)
          ≤ r * δ / r ^ 4 := by
            gcongr
            linarith
        _ = δ / r ^ 3 := by field_simp [ne_of_gt hr_pos]
        _ ≤ (ε / 2) ^ 4 / (ε / 2) ^ 3 := by
            gcongr
        _ = ε / 2 := by field_simp [show ε / 2 ≠ 0 by linarith]
  linarith

private lemma no_continuous_fc (K : Set ℂ) [CompactSpace K]
    (Φ : C(K, ℂ) →ₐ[ℂ] (H →L[ℂ] H)) (hcont : Continuous Φ) :
    Φ (coordC K) ≠ shiftOp := by
  intro hΦ
  have hzero : ∀ n, Φ (approxSeq K n) = 0 := by
    intro n
    rw [approxSeq, map_mul, map_pow, hΦ, shiftOp_sq, zero_mul]
  have ht1 : Filter.Tendsto (fun n => Φ (approxSeq K n)) Filter.atTop (nhds shiftOp) := by
    rw [← hΦ]
    exact (hcont.tendsto (coordC K)).comp (tendsto_approxSeq K)
  have ht2 : Filter.Tendsto (fun n => Φ (approxSeq K n)) Filter.atTop (nhds 0) := by
    simp_rw [hzero]
    exact tendsto_const_nhds
  exact shiftOp_ne_zero (tendsto_nhds_unique ht1 ht2)

private noncomputable def continuousToBoundedMeasurable (K : Set ℂ) [CompactSpace K] :
    C(K, ℂ) →ₐ[ℂ] boundedMeasurableAlg K where
  toFun f := ⟨f, f.continuous.measurable, ⟨‖f‖, ContinuousMap.norm_coe_le_norm f⟩⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

private lemma no_bounded_measurable_fc (K : Set ℂ) [CompactSpace K]
    (Ψ : boundedMeasurableAlg K →ₐ[ℂ] (H →L[ℂ] H))
    (hseq : ∀ (u : ℕ → boundedMeasurableAlg K) (f : boundedMeasurableAlg K),
      (∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ z : K, ‖(u n).1 z - f.1 z‖ < ε) →
      Filter.Tendsto (fun n => Ψ (u n)) Filter.atTop (nhds (Ψ f))) :
    Ψ (coordBoundedMeasurable K) ≠ shiftOp := by
  intro hΨ
  let emb := continuousToBoundedMeasurable K
  have hemb_coord : emb (coordC K) = coordBoundedMeasurable K := rfl
  have hzero : ∀ n, Ψ (emb (approxSeq K n)) = 0 := by
    intro n
    rw [approxSeq, map_mul, map_pow, map_mul, map_pow, hemb_coord, hΨ, shiftOp_sq, zero_mul]
  have hunif : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ z : K,
      ‖(emb (approxSeq K n)).1 z - (coordBoundedMeasurable K).1 z‖ < ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (tendsto_approxSeq K) ε hε
    refine ⟨N, fun n hn z => ?_⟩
    have hd := hN n hn
    rw [dist_eq_norm] at hd
    exact lt_of_le_of_lt (ContinuousMap.norm_coe_le_norm (approxSeq K n - coordC K) z) hd
  have ht1 : Filter.Tendsto (fun n => Ψ (emb (approxSeq K n))) Filter.atTop (nhds shiftOp) := by
    rw [← hΨ]
    exact hseq (fun n => emb (approxSeq K n)) (coordBoundedMeasurable K) hunif
  have ht2 : Filter.Tendsto (fun n => Ψ (emb (approxSeq K n))) Filter.atTop (nhds 0) := by
    simp_rw [hzero]
    exact tendsto_const_nhds
  exact shiftOp_ne_zero (tendsto_nhds_unique ht1 ht2)

private lemma no_measurable_fc (S : Set ℂ)
    (Ψ : measurableAlg S →ₐ[ℂ] (H →L[ℂ] H)) :
    Ψ ⟨fun z => (z : ℂ), measurable_subtype_coe⟩ ≠ shiftOp := by
  intro hΨ
  let c : measurableAlg S := ⟨fun z => (z : ℂ), measurable_subtype_coe⟩
  let invC : measurableAlg S := ⟨fun z => (z : ℂ)⁻¹, measurable_inv.comp measurable_subtype_coe⟩
  have heq : c = c ^ 2 * invC := by
    apply Subtype.ext
    funext z
    change (z : ℂ) = (z : ℂ) ^ 2 * (z : ℂ)⁻¹
    by_cases hz : (z : ℂ) = 0
    · simp [hz]
    · field_simp [hz]
  have h0 : shiftOp = 0 := by
    calc shiftOp = Ψ c := hΨ.symm
      _ = Ψ (c ^ 2 * invC) := by rw [← heq]
      _ = Ψ c ^ 2 * Ψ invC := by rw [map_mul, map_pow]
      _ = shiftOp ^ 2 * Ψ invC := by rw [hΨ]
      _ = 0 := by rw [shiftOp_sq, zero_mul]
  exact shiftOp_ne_zero h0

private lemma main_aux :
    ∃ T : H →L[ℂ] H,
      ContinuousLinearMap.adjoint T ≠ T ∧
      (∀ (K : Set ℂ) [CompactSpace K] (Φ : C(K, ℂ) →ₐ[ℂ] (H →L[ℂ] H)),
        Continuous Φ → Φ ⟨fun z => (z : ℂ), continuous_subtype_val⟩ ≠ T) ∧
      (∀ (K : Set ℂ) [CompactSpace K] (Ψ : boundedMeasurableAlg K →ₐ[ℂ] (H →L[ℂ] H)),
        (∀ (u : ℕ → boundedMeasurableAlg K) (f : boundedMeasurableAlg K),
          (∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ z : K, ‖(u n).1 z - f.1 z‖ < ε) →
          Filter.Tendsto (fun n => Ψ (u n)) Filter.atTop (nhds (Ψ f))) →
        Ψ (coordBoundedMeasurable K) ≠ T) ∧
      (∀ (S : Set ℂ) (Ψ : measurableAlg S →ₐ[ℂ] (H →L[ℂ] H)),
        Ψ ⟨fun z => (z : ℂ), measurable_subtype_coe⟩ ≠ T) :=
  ⟨shiftOp, adjoint_shiftOp_ne, no_continuous_fc, no_bounded_measurable_fc, no_measurable_fc⟩

end OMA.P_mo_238914

theorem OMA.solution : type_of% @OMA.S_mo_238914.main :=
  OMA.P_mo_238914.main_aux
