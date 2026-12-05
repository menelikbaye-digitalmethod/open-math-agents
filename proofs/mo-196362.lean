import OMAStatements.S_mo_196362

open MeasureTheory Set Filter Topology Complex
open scoped BigOperators Real

namespace OMA.P_mo_196362

open OMA.S_mo_196362

/-! ### Part 1: Universal Peetre K-method, J-method, and spectral H^{1/2} norm -/

 lemma q0 {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => 1 / (1 + t ^ 2 * a ^ 2)) (Ioi (0 : ℝ)) volume ∧
    ∫ t in Ioi (0 : ℝ), 1 / (1 + t ^ 2 * a ^ 2) = π / (2 * a) := by
  let g : ℝ → ℝ := fun t => Real.arctan (a * t) / a
  have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt g (1 / (1 + t ^ 2 * a ^ 2)) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ => a * s) a t := by
      simpa using (hasDerivAt_id t).const_mul a
    have h2 : HasDerivAt (fun s : ℝ => Real.arctan (a * s)) (1 / (1 + (a * t) ^ 2) * a) t :=
      (Real.hasDerivAt_arctan (a * t)).comp t h1
    have h3 : HasDerivAt g (1 / (1 + (a * t) ^ 2) * a / a) t := h2.div_const a
    have heq : 1 / (1 + (a * t) ^ 2) * a / a = 1 / (1 + t ^ 2 * a ^ 2) := by
      have ha0 : a ≠ 0 := ha.ne'
      rw [mul_div_cancel_right₀ _ ha0]
      congr 2; ring
    exact heq ▸ h3
  have hnonneg : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ 1 / (1 + t ^ 2 * a ^ 2) := fun t _ => by positivity
  have htend : Tendsto g atTop (𝓝 (π / (2 * a))) := by
    have h1 : Tendsto (fun t : ℝ => a * t) atTop atTop :=
      tendsto_id.const_mul_atTop ha
    have h2 : Tendsto (fun t : ℝ => Real.arctan (a * t)) atTop (𝓝 (π / 2)) :=
      (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp h1
    have h3 := h2.div_const a
    have hval : π / 2 / a = π / (2 * a) := by rw [div_div]
    rwa [hval] at h3
  have hint := integrableOn_Ioi_deriv_of_nonneg' hderiv hnonneg htend
  have heval := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg htend
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0, sub_zero] at heval
  exact ⟨hint, heval⟩

 lemma q1 (w : ℝ) (hw : 0 ≤ w) (a b : ℂ) :
    (w / (1 + w)) * ‖a + b‖ ^ 2 ≤ ‖a‖ ^ 2 + w * ‖b‖ ^ 2 := by
  have h1w : 0 < 1 + w := by linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ h1w]
  have hnorm : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
    rw [← normSq_eq_norm_sq, normSq_apply]; ring
  rw [hnorm (a + b), hnorm a, hnorm b]
  simp only [add_re, add_im]
  have hdiff : (‖a‖ ^ 2 + w * ‖b‖ ^ 2) * (1 + w) - w * ‖a + b‖ ^ 2 =
      (a.re - w * b.re) ^ 2 + (a.im - w * b.im) ^ 2 := by
    rw [hnorm a, hnorm b, hnorm (a + b)]
    simp only [add_re, add_im]
    ring
  nlinarith [sq_nonneg (a.re - w * b.re), sq_nonneg (a.im - w * b.im)]

 lemma part1_universal (s : Finset ℤ) (μ : ℤ → ℝ) (hμ : ∀ k ∈ s, 0 ≤ μ k) (c : ℤ → ℂ) :
    (∀ (t : ℝ) (a b : ℤ → ℂ), (∀ k ∈ s, a k + b k = c k) →
      peetreKSq s μ t c ≤ l2NormSq s a + t ^ 2 * h1NormSq s μ b) ∧
    (∀ t : ℝ, ∃ a b : ℤ → ℂ, (∀ k ∈ s, a k + b k = c k) ∧
      l2NormSq s a + t ^ 2 * h1NormSq s μ b = peetreKSq s μ t c) ∧
    (∫ t in Ioi (0 : ℝ), t ^ (-2 : ℤ) * peetreKSq s μ t c =
      (π / 2) * hHalfSpecNormSq s μ c) ∧
    (∀ v : ℝ → ℤ → ℂ,
      (∀ k ∈ s, IntegrableOn (fun t : ℝ => (1 + t ^ 2 * (1 + μ k)) * ‖v t k‖ ^ 2 / t ^ 2)
        (Ioi (0 : ℝ)) volume) →
      (∀ k ∈ s, ∫ t in Ioi (0 : ℝ), v t k / (t : ℂ) = c k) →
      (2 / π) * hHalfSpecNormSq s μ c ≤
        ∫ t in Ioi (0 : ℝ), t ^ (-2 : ℤ) * peetreJSq s μ t (v t)) ∧
    (∃ v : ℝ → ℤ → ℂ,
      (∀ k ∈ s, ∫ t in Ioi (0 : ℝ), v t k / (t : ℂ) = c k) ∧
      ∫ t in Ioi (0 : ℝ), t ^ (-2 : ℤ) * peetreJSq s μ t (v t) =
        (2 / π) * hHalfSpecNormSq s μ c) := by
  -- 1a: K-functional lower bound
  have hK_le : ∀ (t : ℝ) (a b : ℤ → ℂ), (∀ k ∈ s, a k + b k = c k) →
      peetreKSq s μ t c ≤ l2NormSq s a + t ^ 2 * h1NormSq s μ b := by
    intro t a b hab
    unfold peetreKSq l2NormSq h1NormSq
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k hk => ?_
    have hw : 0 ≤ t ^ 2 * (1 + μ k) := mul_nonneg (sq_nonneg t) (by linarith [hμ k hk])
    have hq := q1 (t ^ 2 * (1 + μ k)) hw (a k) (b k)
    rw [hab k hk] at hq
    linarith
  -- 1b: K-functional attainment
  have hK_eq : ∀ t : ℝ, ∃ a b : ℤ → ℂ, (∀ k ∈ s, a k + b k = c k) ∧
      l2NormSq s a + t ^ 2 * h1NormSq s μ b = peetreKSq s μ t c := by
    intro t
    let a : ℤ → ℂ := fun k => ((t ^ 2 * (1 + μ k) / (1 + t ^ 2 * (1 + μ k)) : ℝ) : ℂ) * c k
    let b : ℤ → ℂ := fun k => ((1 / (1 + t ^ 2 * (1 + μ k)) : ℝ) : ℂ) * c k
    refine ⟨a, b, ?_, ?_⟩
    · intro k hk
      have hpos : (0 : ℝ) < 1 + t ^ 2 * (1 + μ k) := by
        have : 0 ≤ t ^ 2 * (1 + μ k) := mul_nonneg (sq_nonneg t) (by linarith [hμ k hk])
        linarith
      simp only [a, b, ← add_mul]
      have h1 : (t ^ 2 * (1 + μ k) / (1 + t ^ 2 * (1 + μ k)) : ℝ) +
          1 / (1 + t ^ 2 * (1 + μ k)) = 1 := by
        field_simp [hpos.ne']; ring
      have h1c : ((t ^ 2 * (1 + μ k) / (1 + t ^ 2 * (1 + μ k)) : ℝ) : ℂ) +
          ((1 / (1 + t ^ 2 * (1 + μ k)) : ℝ) : ℂ) = 1 := by
        exact_mod_cast h1
      rw [h1c, one_mul]
    · unfold peetreKSq l2NormSq h1NormSq
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hw : 0 ≤ t ^ 2 * (1 + μ k) := mul_nonneg (sq_nonneg t) (by linarith [hμ k hk])
      have hpos : (0 : ℝ) < 1 + t ^ 2 * (1 + μ k) := by linarith
      simp only [a, b, norm_mul, norm_real, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg hw hpos.le), abs_of_nonneg (div_nonneg zero_le_one hpos.le)]
      field_simp [hpos.ne']
      ring
  -- 1c: Continuous K-interpolation norm = (π / 2) * hHalfSpecNormSq
  have hK_int : ∫ t in Ioi (0 : ℝ), t ^ (-2 : ℤ) * peetreKSq s μ t c =
      (π / 2) * hHalfSpecNormSq s μ c := by
    have hmode_int : ∀ k ∈ s,
        IntegrableOn (fun t : ℝ => t ^ (-2 : ℤ) *
          ((t ^ 2 * (1 + μ k) / (1 + t ^ 2 * (1 + μ k))) * ‖c k‖ ^ 2)) (Ioi (0 : ℝ)) volume ∧
        ∫ t in Ioi (0 : ℝ), t ^ (-2 : ℤ) *
          ((t ^ 2 * (1 + μ k) / (1 + t ^ 2 * (1 + μ k))) * ‖c k‖ ^ 2) =
          (π / 2) * (Real.sqrt (1 + μ k) * ‖c k‖ ^ 2) := by
      intro k hk
      have h1μ : 0 < 1 + μ k := by linarith [hμ k hk]
      have ha_pos : 0 < Real.sqrt (1 + μ k) := Real.sqrt_pos.mpr h1μ
      have ha_sq : Real.sqrt (1 + μ k) ^ 2 = 1 + μ k := Real.sq_sqrt h1μ.le
      obtain ⟨hint0, heval0⟩ := q0 ha_pos
      have hcongr : EqOn
          (fun t : ℝ => t ^ (-2 : ℤ) * ((t ^ 2 * (1 + μ k) / (1 + t ^ 2 * (1 + μ k))) * ‖c k‖ ^ 2))
          (fun t : ℝ => ((1 + μ k) * ‖c k‖ ^ 2) * (1 / (1 + t ^ 2 * Real.sqrt (1 + μ k) ^ 2)))
          (Ioi (0 : ℝ)) := by
        intro t ht
        dsimp only
        have ht0 : t ≠ 0 := ne_of_gt ht
        rw [ha_sq, zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast]
        field_simp [ht0]
      have hint1 : IntegrableOn
          (fun t : ℝ => t ^ (-2 : ℤ) * ((t ^ 2 * (1 + μ k) / (1 + t ^ 2 * (1 + μ k))) * ‖c k‖ ^ 2))
          (Ioi (0 : ℝ)) volume :=
        IntegrableOn.congr_fun (hint0.const_mul ((1 + μ k) * ‖c k‖ ^ 2))
          (fun t ht => (hcongr ht).symm) measurableSet_Ioi
      refine ⟨hint1, ?_⟩
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul, heval0]
      have hdiv_sq : (1 + μ k) / Real.sqrt (1 + μ k) = Real.sqrt (1 + μ k) := by
        rw [div_eq_iff ha_pos.ne', Real.mul_self_sqrt h1μ.le]
      calc (1 + μ k) * ‖c k‖ ^ 2 * (π / (2 * Real.sqrt (1 + μ k)))
          = (π / 2) * (((1 + μ k) / Real.sqrt (1 + μ k)) * ‖c k‖ ^ 2) := by ring
        _ = (π / 2) * (Real.sqrt (1 + μ k) * ‖c k‖ ^ 2) := by rw [hdiv_sq]
    have hrew : (fun t : ℝ => t ^ (-2 : ℤ) * peetreKSq s μ t c) =
        fun t => ∑ k ∈ s, t ^ (-2 : ℤ) * ((t ^ 2 * (1 + μ k) / (1 + t ^ 2 * (1 + μ k))) * ‖c k‖ ^ 2) := by
      ext t; unfold peetreKSq; rw [Finset.mul_sum]
    rw [hrew, integral_finsetSum s (fun k hk => (hmode_int k hk).1)]
    unfold hHalfSpecNormSq
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k hk => (hmode_int k hk).2
  -- 1d: J-method lower bound for ALL representations
  have hJ_le : ∀ v : ℝ → ℤ → ℂ,
      (∀ k ∈ s, IntegrableOn (fun t : ℝ => (1 + t ^ 2 * (1 + μ k)) * ‖v t k‖ ^ 2 / t ^ 2)
        (Ioi (0 : ℝ)) volume) →
      (∀ k ∈ s, ∫ t in Ioi (0 : ℝ), v t k / (t : ℂ) = c k) →
      (2 / π) * hHalfSpecNormSq s μ c ≤
        ∫ t in Ioi (0 : ℝ), t ^ (-2 : ℤ) * peetreJSq s μ t (v t) := by
    intro v hv_int hv_rep
    have hmode_le : ∀ k ∈ s,
        (2 / π) * (Real.sqrt (1 + μ k) * ‖c k‖ ^ 2) ≤
          ∫ t in Ioi (0 : ℝ), (1 + t ^ 2 * (1 + μ k)) * ‖v t k‖ ^ 2 / t ^ 2 := by
      intro k hk
      have h1μ : 0 < 1 + μ k := by linarith [hμ k hk]
      have ha_pos : 0 < Real.sqrt (1 + μ k) := Real.sqrt_pos.mpr h1μ
      have ha_sq : Real.sqrt (1 + μ k) ^ 2 = 1 + μ k := Real.sq_sqrt h1μ.le
      let B : ℝ := ∫ t in Ioi (0 : ℝ), (1 + t ^ 2 * (1 + μ k)) * ‖v t k‖ ^ 2 / t ^ 2
      have hB_nn : 0 ≤ B := setIntegral_nonneg measurableSet_Ioi fun t _ => by positivity
      by_cases hint_v : IntegrableOn (fun t : ℝ => v t k / (t : ℂ)) (Ioi (0 : ℝ)) volume
      · obtain ⟨hintA, hevalA⟩ := q0 ha_pos
        let A : ℝ := π / (2 * Real.sqrt (1 + μ k))
        have hA_pos : 0 < A := by positivity
        have hAMGM : ∀ lam : ℝ, 0 < lam → ‖c k‖ ≤ (lam / 2) * A + (1 / (2 * lam)) * B := by
          intro lam hlam
          rw [← hv_rep k hk]
          have hpt : ∀ t ∈ Ioi (0 : ℝ),
              ‖v t k / (t : ℂ)‖ ≤
                (lam / 2) * (1 / (1 + t ^ 2 * Real.sqrt (1 + μ k) ^ 2)) +
                (1 / (2 * lam)) * ((1 + t ^ 2 * (1 + μ k)) * ‖v t k‖ ^ 2 / t ^ 2) := by
            intro t ht
            have ht_pos : 0 < t := ht
            have hden_pos : 0 < 1 + t ^ 2 * (1 + μ k) := by positivity
            rw [ha_sq, norm_div, norm_real, Real.norm_eq_abs, abs_of_pos ht_pos]
            have hsq_nn : 0 ≤ (lam / Real.sqrt (1 + t ^ 2 * (1 + μ k)) -
                Real.sqrt (1 + t ^ 2 * (1 + μ k)) * ‖v t k‖ / t) ^ 2 := sq_nonneg _
            have hsq_exp :
                (lam / Real.sqrt (1 + t ^ 2 * (1 + μ k)) -
                  Real.sqrt (1 + t ^ 2 * (1 + μ k)) * ‖v t k‖ / t) ^ 2 =
                lam ^ 2 / (1 + t ^ 2 * (1 + μ k)) +
                  (1 + t ^ 2 * (1 + μ k)) * ‖v t k‖ ^ 2 / t ^ 2 -
                  2 * lam * (‖v t k‖ / t) := by
              have hs_ne : Real.sqrt (1 + t ^ 2 * (1 + μ k)) ≠ 0 := (Real.sqrt_pos.mpr hden_pos).ne'
              have hsq_s : Real.sqrt (1 + t ^ 2 * (1 + μ k)) ^ 2 = 1 + t ^ 2 * (1 + μ k) :=
                Real.sq_sqrt hden_pos.le
              field_simp [hs_ne, ht_pos.ne']
              rw [hsq_s]; ring
            have h2lam : 0 < 2 * lam := by positivity
            rw [hsq_exp] at hsq_nn
            have hineq : 2 * lam * (‖v t k‖ / t) ≤
                lam ^ 2 / (1 + t ^ 2 * (1 + μ k)) + (1 + t ^ 2 * (1 + μ k)) * ‖v t k‖ ^ 2 / t ^ 2 := by
              linarith
            have hdiv := div_le_div_of_nonneg_right hineq h2lam.le
            rw [mul_div_cancel_left₀ _ h2lam.ne'] at hdiv
            refine hdiv.trans_eq ?_
            field_simp [hlam.ne']
          calc ‖∫ t in Ioi (0 : ℝ), v t k / (t : ℂ)‖
              ≤ ∫ t in Ioi (0 : ℝ), ‖v t k / (t : ℂ)‖ := norm_integral_le_integral_norm _
            _ ≤ ∫ t in Ioi (0 : ℝ),
                  ((lam / 2) * (1 / (1 + t ^ 2 * Real.sqrt (1 + μ k) ^ 2)) +
                   (1 / (2 * lam)) * ((1 + t ^ 2 * (1 + μ k)) * ‖v t k‖ ^ 2 / t ^ 2)) := by
                refine setIntegral_mono_on hint_v.norm
                  ((hintA.const_mul _).add ((hv_int k hk).const_mul _)) measurableSet_Ioi hpt
            _ = (lam / 2) * A + (1 / (2 * lam)) * B := by
                rw [integral_add (hintA.const_mul _) ((hv_int k hk).const_mul _),
                  integral_const_mul, integral_const_mul, hevalA]
        have hck_sq : ‖c k‖ ^ 2 ≤ A * B := by
          rcases eq_or_lt_of_le hB_nn with hB0 | hB_pos
          · have hc0 : ‖c k‖ ≤ 0 := by
              by_contra hpos
              push Not at hpos
              have h1 := hAMGM (‖c k‖ / A) (div_pos hpos hA_pos)
              rw [← hB0, mul_zero, add_zero] at h1
              have h2 : ‖c k‖ / A / 2 * A = ‖c k‖ / 2 := by field_simp [hA_pos.ne']
              linarith
            have hc_eq : ‖c k‖ = 0 := le_antisymm hc0 (norm_nonneg _)
            rw [hc_eq, ← hB0]; simp
          · let lam : ℝ := Real.sqrt (B / A)
            have hlam_pos : 0 < lam := Real.sqrt_pos.mpr (div_pos hB_pos hA_pos)
            have h1 := hAMGM lam hlam_pos
            have hval : (lam / 2) * A + (1 / (2 * lam)) * B = Real.sqrt (A * B) := by
              have hprod : lam * A = Real.sqrt (A * B) := by
                have hA_sq : A = Real.sqrt (A ^ 2) := (Real.sqrt_sq hA_pos.le).symm
                calc lam * A = Real.sqrt (B / A) * Real.sqrt (A ^ 2) := by rw [← hA_sq]
                  _ = Real.sqrt (B / A * A ^ 2) := (Real.sqrt_mul (div_pos hB_pos hA_pos).le _).symm
                  _ = Real.sqrt (A * B) := by congr 1; field_simp [hA_pos.ne']
              have hinv : B / lam = Real.sqrt (A * B) := by
                rw [div_eq_iff hlam_pos.ne']
                symm
                rw [← Real.sqrt_mul (mul_nonneg hA_pos.le hB_pos.le)]
                have h2 : A * B * (B / A) = B ^ 2 := by field_simp [hA_pos.ne']
                rw [h2, Real.sqrt_sq hB_pos.le]
              calc (lam / 2) * A + (1 / (2 * lam)) * B
                  = (lam * A) / 2 + (B / lam) / 2 := by ring
                _ = Real.sqrt (A * B) / 2 + Real.sqrt (A * B) / 2 := by rw [hprod, hinv]
                _ = Real.sqrt (A * B) := by ring
            rw [hval] at h1
            calc ‖c k‖ ^ 2 ≤ Real.sqrt (A * B) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
              _ = A * B := Real.sq_sqrt (mul_nonneg hA_pos.le hB_pos.le)
        calc (2 / π) * (Real.sqrt (1 + μ k) * ‖c k‖ ^ 2)
            ≤ (2 / π) * (Real.sqrt (1 + μ k) * (A * B)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hck_sq ha_pos.le) (by positivity)
          _ = B := by
              simp only [A]
              have hpi : π ≠ 0 := Real.pi_pos.ne'
              field_simp [hpi, ha_pos.ne']
      · have hc0 : c k = 0 := by
          rw [← hv_rep k hk]
          exact integral_undef hint_v
        rw [hc0, norm_zero, zero_pow two_ne_zero, mul_zero, mul_zero]
        exact hB_nn
    have hrew : EqOn (fun t : ℝ => t ^ (-2 : ℤ) * peetreJSq s μ t (v t))
        (fun t : ℝ => ∑ k ∈ s, (1 + t ^ 2 * (1 + μ k)) * ‖v t k‖ ^ 2 / t ^ 2) (Ioi (0 : ℝ)) := by
      intro t ht
      dsimp only
      have ht0 : t ≠ 0 := ne_of_gt ht
      unfold peetreJSq l2NormSq h1NormSq
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast]
      field_simp [ht0]
    rw [setIntegral_congr_fun measurableSet_Ioi hrew, integral_finsetSum s hv_int]
    unfold hHalfSpecNormSq
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hmode_le
  -- 1e: Explicit optimal J-representation achieving equality
  have hJ_eq : ∃ v : ℝ → ℤ → ℂ,
      (∀ k ∈ s, ∫ t in Ioi (0 : ℝ), v t k / (t : ℂ) = c k) ∧
      ∫ t in Ioi (0 : ℝ), t ^ (-2 : ℤ) * peetreJSq s μ t (v t) =
        (2 / π) * hHalfSpecNormSq s μ c := by
    let v : ℝ → ℤ → ℂ := fun t k =>
      ((2 / π * (t * Real.sqrt (1 + μ k) / (1 + t ^ 2 * (1 + μ k))) : ℝ) : ℂ) * c k
    refine ⟨v, ?_, ?_⟩
    · intro k hk
      have h1μ : 0 < 1 + μ k := by linarith [hμ k hk]
      have ha_pos : 0 < Real.sqrt (1 + μ k) := Real.sqrt_pos.mpr h1μ
      have ha_sq : Real.sqrt (1 + μ k) ^ 2 = 1 + μ k := Real.sq_sqrt h1μ.le
      obtain ⟨hint0, heval0⟩ := q0 ha_pos
      have hcongr : EqOn (fun t : ℝ => v t k / (t : ℂ))
          (fun t : ℝ => ((1 / (1 + t ^ 2 * Real.sqrt (1 + μ k) ^ 2) : ℝ) : ℂ) *
            (((2 / π * Real.sqrt (1 + μ k) : ℝ) : ℂ) * c k)) (Ioi (0 : ℝ)) := by
        intro t ht
        dsimp only
        have ht0 : t ≠ 0 := ne_of_gt ht
        have htc : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht0
        simp only [v]
        rw [ha_sq]
        push_cast
        field_simp [htc]
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_mul_const]
      have hof : ∫ t in Ioi (0 : ℝ), ((1 / (1 + t ^ 2 * Real.sqrt (1 + μ k) ^ 2) : ℝ) : ℂ) =
          ofReal (∫ t in Ioi (0 : ℝ), (1 / (1 + t ^ 2 * Real.sqrt (1 + μ k) ^ 2) : ℝ)) :=
        ofRealCLM.integral_comp_comm hint0
      rw [hof, heval0, ← mul_assoc]
      have h1 : (π / (2 * Real.sqrt (1 + μ k))) * (2 / π * Real.sqrt (1 + μ k)) = 1 := by
        field_simp [Real.pi_pos.ne', ha_pos.ne']
      have h1c : ofReal (π / (2 * Real.sqrt (1 + μ k))) *
          ofReal (2 / π * Real.sqrt (1 + μ k)) = 1 := by
        rw [← ofReal_mul, h1, ofReal_one]
      rw [h1c, one_mul]
    · have hmode_int : ∀ k ∈ s,
          IntegrableOn (fun t : ℝ => (1 + t ^ 2 * (1 + μ k)) * ‖v t k‖ ^ 2 / t ^ 2) (Ioi (0 : ℝ)) volume ∧
          ∫ t in Ioi (0 : ℝ), (1 + t ^ 2 * (1 + μ k)) * ‖v t k‖ ^ 2 / t ^ 2 =
            (2 / π) * (Real.sqrt (1 + μ k) * ‖c k‖ ^ 2) := by
        intro k hk
        have h1μ : 0 < 1 + μ k := by linarith [hμ k hk]
        have ha_pos : 0 < Real.sqrt (1 + μ k) := Real.sqrt_pos.mpr h1μ
        have ha_sq : Real.sqrt (1 + μ k) ^ 2 = 1 + μ k := Real.sq_sqrt h1μ.le
        obtain ⟨hint0, heval0⟩ := q0 ha_pos
        have hcongr : EqOn (fun t : ℝ => (1 + t ^ 2 * (1 + μ k)) * ‖v t k‖ ^ 2 / t ^ 2)
            (fun t : ℝ => ((4 / π ^ 2) * (1 + μ k) * ‖c k‖ ^ 2) *
              (1 / (1 + t ^ 2 * Real.sqrt (1 + μ k) ^ 2))) (Ioi (0 : ℝ)) := by
          intro t ht
          dsimp only
          have ht0 : 0 < t := ht
          have hden : 0 < 1 + t ^ 2 * (1 + μ k) := by positivity
          have hv_norm : ‖v t k‖ = 2 / π * (t * Real.sqrt (1 + μ k) / (1 + t ^ 2 * (1 + μ k))) * ‖c k‖ := by
            simp only [v, norm_mul, norm_real, Real.norm_eq_abs]
            rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
          rw [hv_norm, ha_sq]
          have hpi : π ≠ 0 := Real.pi_pos.ne'
          field_simp [ht0.ne', hden.ne', hpi]
          rw [ha_sq]; ring
        have hint1 : IntegrableOn (fun t : ℝ => (1 + t ^ 2 * (1 + μ k)) * ‖v t k‖ ^ 2 / t ^ 2)
            (Ioi (0 : ℝ)) volume :=
          IntegrableOn.congr_fun (hint0.const_mul _) (fun t ht => (hcongr ht).symm) measurableSet_Ioi
        refine ⟨hint1, ?_⟩
        rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul, heval0]
        have hdiv_sq : (1 + μ k) / Real.sqrt (1 + μ k) = Real.sqrt (1 + μ k) := by
          rw [div_eq_iff ha_pos.ne', Real.mul_self_sqrt h1μ.le]
        have hpi : π ≠ 0 := Real.pi_pos.ne'
        calc (4 / π ^ 2) * (1 + μ k) * ‖c k‖ ^ 2 * (π / (2 * Real.sqrt (1 + μ k)))
            = (2 / π) * (((1 + μ k) / Real.sqrt (1 + μ k)) * ‖c k‖ ^ 2) := by
              field_simp [hpi, ha_pos.ne']
              ring
          _ = (2 / π) * (Real.sqrt (1 + μ k) * ‖c k‖ ^ 2) := by rw [hdiv_sq]
      have hrew : EqOn (fun t : ℝ => t ^ (-2 : ℤ) * peetreJSq s μ t (v t))
          (fun t : ℝ => ∑ k ∈ s, (1 + t ^ 2 * (1 + μ k)) * ‖v t k‖ ^ 2 / t ^ 2) (Ioi (0 : ℝ)) := by
        intro t ht
        dsimp only
        have ht0 : t ≠ 0 := ne_of_gt ht
        unfold peetreJSq l2NormSq h1NormSq
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast]
        field_simp [ht0]
      rw [setIntegral_congr_fun measurableSet_Ioi hrew,
        integral_finsetSum s (fun k hk => (hmode_int k hk).1)]
      unfold hHalfSpecNormSq
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k hk => (hmode_int k hk).2
  exact ⟨hK_le, hK_eq, hK_int, hJ_le, hJ_eq⟩

/-! ### Part 2: Exact Fourier diagonalization on the circle S¹_R -/

 lemma q2 (m : ℤ) :
    ∫ θ in (-π)..Real.pi, exp ((m : ℂ) * I * (θ : ℂ)) =
      if m = 0 then (2 * π : ℂ) else 0 := by
  split_ifs with hm
  · subst hm
    simp only [Int.cast_zero, zero_mul, exp_zero, intervalIntegral.integral_const,
      real_smul, mul_one]
    push_cast; ring
  · have hc : (m : ℂ) * I ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hm) I_ne_zero
    have hderiv : ∀ θ ∈ uIcc (-π) π,
        HasDerivAt (fun s : ℝ => exp ((m : ℂ) * I * (s : ℂ)) / ((m : ℂ) * I))
          (exp ((m : ℂ) * I * (θ : ℂ))) θ := by
      intro θ _
      have h1 : HasDerivAt (fun s : ℝ => (m : ℂ) * I * (s : ℂ)) ((m : ℂ) * I) θ := by
        simpa using (ofRealCLM.hasDerivAt (x := θ)).const_mul ((m : ℂ) * I)
      have h2 := (h1.cexp).div_const ((m : ℂ) * I)
      have heq : exp ((m : ℂ) * I * (θ : ℂ)) * ((m : ℂ) * I) /
          ((m : ℂ) * I) = exp ((m : ℂ) * I * (θ : ℂ)) :=
        mul_div_cancel_right₀ _ hc
      exact heq ▸ h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun θ : ℝ => exp ((m : ℂ) * I * (θ : ℂ))).intervalIntegrable _ _)]
    have heq : exp ((m : ℂ) * I * (π : ℂ)) =
        exp ((m : ℂ) * I * ((-π : ℝ) : ℂ)) := by
      have hdiff : (m : ℂ) * I * (π : ℂ) =
          (m : ℂ) * I * ((-π : ℝ) : ℂ) + (m : ℂ) * (2 * π * I) := by
        push_cast; ring
      rw [hdiff, exp_add, exp_int_mul_two_pi_mul_I, mul_one]
    rw [heq, sub_self]

 lemma q3 (s : Finset ℤ) (c : ℤ → ℂ) :
    ∫ θ in (-π)..Real.pi, ‖trigPoly s c θ‖ ^ 2 = 2 * π * l2NormSq s c := by
  have hcast : ((∫ θ in (-π)..Real.pi, ‖trigPoly s c θ‖ ^ 2 : ℝ) : ℂ) =
      ((2 * π * l2NormSq s c : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    have hexpand : ∀ θ : ℝ, ((‖trigPoly s c θ‖ ^ 2 : ℝ) : ℂ) =
        ∑ j ∈ s, ∑ k ∈ s, c j * starRingEnd ℂ (c k) *
          exp (((j - k : ℤ) : ℂ) * I * (θ : ℂ)) := by
      intro θ
      rw [ofReal_pow, ← mul_conj', trigPoly, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, ← exp_conj]
      have hconj : (starRingEnd ℂ) ((k : ℂ) * I * (θ : ℂ)) =
          -((k : ℂ) * I * (θ : ℂ)) := by
        simp [conj_ofReal]
      rw [hconj, mul_mul_mul_comm, ← exp_add]
      congr 2; push_cast; ring
    simp_rw [hexpand]
    rw [intervalIntegral.integral_finsetSum]
    · have hinner : ∀ j ∈ s,
          ∫ θ in (-π)..Real.pi,
            ∑ k ∈ s, c j * starRingEnd ℂ (c k) * exp (((j - k : ℤ) : ℂ) * I * (θ : ℂ)) =
          (2 * π : ℂ) * ((‖c j‖ ^ 2 : ℝ) : ℂ) := by
        intro j hj
        rw [intervalIntegral.integral_finsetSum]
        · have hterm : ∀ k ∈ s,
              ∫ θ in (-π)..Real.pi,
                c j * starRingEnd ℂ (c k) * exp (((j - k : ℤ) : ℂ) * I * (θ : ℂ)) =
              if k = j then (2 * π : ℂ) * ((‖c j‖ ^ 2 : ℝ) : ℂ) else 0 := by
            intro k _
            rw [intervalIntegral.integral_const_mul, q2]
            by_cases hkj : k = j
            · subst hkj
              simp [mul_conj', mul_comm]
            · have hne : j - k ≠ 0 := sub_ne_zero.mpr (Ne.symm hkj)
              simp [hkj, hne]
          rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' s j, if_pos hj]
        · intro k _
          exact (by fun_prop : Continuous fun θ : ℝ =>
            c j * starRingEnd ℂ (c k) * exp (((j - k : ℤ) : ℂ) * I * (θ : ℂ))).intervalIntegrable _ _
      rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
      unfold l2NormSq
      push_cast
      rfl
    · intro j _
      exact (by fun_prop : Continuous fun θ : ℝ =>
        ∑ k ∈ s, c j * starRingEnd ℂ (c k) * exp (((j - k : ℤ) : ℂ) * I * (θ : ℂ))).intervalIntegrable _ _
  exact ofReal_injective hcast

 noncomputable def q4 (k : ℤ) (t : ℝ) : ℂ :=
  if 0 ≤ k then
    ∑ j ∈ Finset.range k.toNat, exp ((j : ℂ) * I * (t : ℂ))
  else
    -∑ j ∈ Finset.range (-k).toNat, exp ((-((j + 1 : ℕ) : ℂ)) * I * (t : ℂ))

 lemma q5 (k : ℤ) : Continuous (q4 k) := by
  unfold q4
  split_ifs <;> fun_prop

 lemma q6 (k : ℤ) : Function.Periodic (q4 k) (2 * π) := by
  intro t
  unfold q4
  have hexp_per : ∀ m : ℤ, exp ((m : ℂ) * I * ((t + 2 * π : ℝ) : ℂ)) =
      exp ((m : ℂ) * I * (t : ℂ)) := fun m => by
    have h : (m : ℂ) * I * ((t + 2 * π : ℝ) : ℂ) =
        (m : ℂ) * I * (t : ℂ) + (m : ℂ) * (2 * π * I) := by push_cast; ring
    rw [h, exp_add, exp_int_mul_two_pi_mul_I, mul_one]
  split_ifs
  · refine Finset.sum_congr rfl fun j _ => ?_
    simpa using hexp_per (j : ℤ)
  · congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simpa using hexp_per (-(j + 1 : ℕ) : ℤ)

 lemma q7 (k : ℤ) (t : ℝ) :
    (exp (I * (t : ℂ)) - 1) * q4 k t =
      exp ((k : ℂ) * I * (t : ℂ)) - 1 := by
  unfold q4
  split_ifs with hk
  · rw [Finset.mul_sum]
    have htel : ∀ m : ℕ,
        ∑ j ∈ Finset.range m,
          (exp (I * (t : ℂ)) - 1) * exp ((j : ℂ) * I * (t : ℂ)) =
        exp ((m : ℂ) * I * (t : ℂ)) - 1 := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        have hstep : (exp (I * (t : ℂ)) - 1) * exp ((m : ℂ) * I * (t : ℂ)) =
            exp (((m + 1 : ℕ) : ℂ) * I * (t : ℂ)) - exp ((m : ℂ) * I * (t : ℂ)) := by
          rw [sub_mul, one_mul, ← exp_add]
          congr 2; push_cast; ring
        rw [hstep]; ring
    rw [htel k.toNat]
    have hk_eq : (k.toNat : ℂ) = (k : ℂ) := by
      have : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk
      exact_mod_cast this
    rw [hk_eq]
  · rw [mul_neg, Finset.mul_sum]
    have htel : ∀ m : ℕ,
        ∑ j ∈ Finset.range m,
          (exp (I * (t : ℂ)) - 1) *
            exp ((-((j + 1 : ℕ) : ℂ)) * I * (t : ℂ)) =
        1 - exp ((-(m : ℂ)) * I * (t : ℂ)) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        have hstep : (exp (I * (t : ℂ)) - 1) *
            exp ((-((m + 1 : ℕ) : ℂ)) * I * (t : ℂ)) =
            exp ((-(m : ℂ)) * I * (t : ℂ)) -
            exp ((-((m + 1 : ℕ) : ℂ)) * I * (t : ℂ)) := by
          rw [sub_mul, one_mul, ← exp_add]
          congr 2; push_cast; ring
        rw [hstep]; ring
    rw [htel (-k).toNat, neg_sub]
    have hkn : 0 ≤ -k := by omega
    have hk_eq : -((-k).toNat : ℂ) = (k : ℂ) := by
      have : ((-k).toNat : ℤ) = -k := Int.toNat_of_nonneg hkn
      have : -((-k).toNat : ℤ) = k := by omega
      exact_mod_cast this
    rw [hk_eq]

 lemma q8 (k : ℤ) :
    ∫ t in (-π)..Real.pi, ‖q4 k t‖ ^ 2 = 2 * π * |(k : ℝ)| := by
  unfold q4
  split_ifs with hk
  · let s : Finset ℤ := (Finset.range k.toNat).image (Nat.cast : ℕ → ℤ)
    have hrew : (fun t : ℝ => ‖∑ j ∈ Finset.range k.toNat, exp ((j : ℂ) * I * (t : ℂ))‖ ^ 2) =
        fun t : ℝ => ‖trigPoly s (fun _ => 1) t‖ ^ 2 := by
      ext t
      congr 2
      unfold trigPoly
      rw [Finset.sum_image (fun a _ b _ h => Nat.cast_injective h)]
      simp
    rw [hrew, q3]
    unfold l2NormSq
    simp only [s, norm_one, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    have hka : (k.toNat : ℝ) = |(k : ℝ)| := by
      have h1 : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk
      rw [abs_of_nonneg (show (0 : ℝ) ≤ k by exact_mod_cast hk)]
      exact_mod_cast h1
    rw [hka]
  · let s : Finset ℤ := (Finset.range (-k).toNat).image (fun j : ℕ => -((j + 1 : ℕ) : ℤ))
    have hinj : Function.Injective (fun j : ℕ => -((j + 1 : ℕ) : ℤ)) := fun a b h => by
      dsimp only at h; omega
    have hrew : (fun t : ℝ => ‖-∑ j ∈ Finset.range (-k).toNat,
        exp ((-((j + 1 : ℕ) : ℂ)) * I * (t : ℂ))‖ ^ 2) =
        fun t : ℝ => ‖trigPoly s (fun _ => 1) t‖ ^ 2 := by
      ext t
      rw [norm_neg]
      congr 2
      unfold trigPoly
      rw [Finset.sum_image (fun a _ b _ h => hinj h)]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp
    rw [hrew, q3]
    unfold l2NormSq
    simp only [s, norm_one, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.card_image_of_injective _ hinj, Finset.card_range]
    have hka : ((-k).toNat : ℝ) = |(k : ℝ)| := by
      have hkn : 0 ≤ -k := by omega
      have h1 : ((-k).toNat : ℤ) = -k := Int.toNat_of_nonneg hkn
      have hk_neg : (k : ℝ) ≤ 0 := by exact_mod_cast (show k ≤ 0 by omega)
      rw [abs_of_nonpos hk_neg]
      exact_mod_cast h1
    rw [hka]

 lemma q9 (R : ℝ) (hR : 0 < R) (s : Finset ℤ) (c : ℤ → ℂ)
    {θ φ : ℝ} (hne : exp (I * ((θ - φ : ℝ) : ℂ)) ≠ 1) :
    (‖trigPoly s c θ - trigPoly s c φ‖ ^ 2 / ‖circleCurve R θ - circleCurve R φ‖ ^ 2) * R * R =
      ‖∑ k ∈ s, (c k * q4 k (θ - φ)) * exp ((k : ℂ) * I * (φ : ℂ))‖ ^ 2 := by
  have hden : circleCurve R θ - circleCurve R φ =
      (R : ℂ) * exp (I * (φ : ℂ)) * (exp (I * ((θ - φ : ℝ) : ℂ)) - 1) := by
    unfold circleCurve
    rw [mul_sub, mul_one, mul_assoc, ← exp_add]
    have h1 : I * (φ : ℂ) + I * ((θ - φ : ℝ) : ℂ) = I * (θ : ℂ) := by
      push_cast; ring
    rw [h1]
  have hnum : trigPoly s c θ - trigPoly s c φ =
      (exp (I * ((θ - φ : ℝ) : ℂ)) - 1) *
        ∑ k ∈ s, (c k * q4 k (θ - φ)) * exp ((k : ℂ) * I * (φ : ℂ)) := by
    unfold trigPoly
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h1 : exp ((k : ℂ) * I * (θ : ℂ)) - exp ((k : ℂ) * I * (φ : ℂ)) =
        (exp ((k : ℂ) * I * ((θ - φ : ℝ) : ℂ)) - 1) *
          exp ((k : ℂ) * I * (φ : ℂ)) := by
      rw [sub_mul, one_mul, ← exp_add]
      congr 2; push_cast; ring
    rw [← mul_sub, h1, ← q7 k (θ - φ)]
    ring
  have hnorm_exp : ‖exp (I * (φ : ℂ))‖ = 1 := by
    have : I * (φ : ℂ) = (φ : ℂ) * I := mul_comm _ _
    rw [this, norm_exp_ofReal_mul_I]
  have hne0 : ‖exp (I * ((θ - φ : ℝ) : ℂ)) - 1‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
  rw [hnum, hden, norm_mul, norm_mul, norm_mul, norm_real, Real.norm_eq_abs,
    abs_of_pos hR, hnorm_exp, mul_one, mul_pow, mul_pow]
  generalize ‖∑ k ∈ s, c k * q4 k (θ - φ) * exp ((k : ℂ) * I * (φ : ℂ))‖ = A
  field_simp [hR.ne', hne0]

 lemma q10 (t : ℝ) :
    exp (I * (t : ℂ)) = 1 ↔ ∃ n : ℤ, t = n * (2 * π) := by
  have h : I * (t : ℂ) = (t : ℂ) * I := mul_comm _ _
  rw [h, exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have h1 : (t : ℂ) = ((n * (2 * π) : ℝ) : ℂ) := by
      have hi : I ≠ 0 := I_ne_zero
      apply mul_right_cancel₀ hi
      simpa [mul_assoc] using hn
    exact ofReal_injective h1
  · rintro ⟨n, rfl⟩
    refine ⟨n, ?_⟩
    push_cast; ring

 lemma q11 (θ : ℝ) :
    ∀ᵐ φ : ℝ, exp (I * ((θ - φ : ℝ) : ℂ)) ≠ 1 := by
  have hcount : ({φ : ℝ | exp (I * ((θ - φ : ℝ) : ℂ)) = 1}).Countable := by
    have hsub : {φ : ℝ | exp (I * ((θ - φ : ℝ) : ℂ)) = 1} ⊆
        Set.range (fun n : ℤ => θ - n * (2 * π)) := by
      intro φ hφ
      obtain ⟨n, hn⟩ := (q10 (θ - φ)).mp hφ
      exact ⟨n, by linarith⟩
    exact (Set.countable_range _).mono hsub
  rw [ae_iff]
  simpa using hcount.measure_zero volume

 lemma q12 {F : ℝ → ℝ → ℝ} (hF : Continuous (Function.uncurry F)) :
    ∫ θ in (-π)..Real.pi, ∫ φ in (-π)..Real.pi, F θ φ =
      ∫ φ in (-π)..Real.pi, ∫ θ in (-π)..Real.pi, F θ φ := by
  have hle : -π ≤ π := by linarith [Real.pi_pos]
  simp_rw [intervalIntegral.integral_of_le hle]
  refine MeasureTheory.integral_integral_swap ?_
  have hcomp : IsCompact (Icc (-π) π ×ˢ Icc (-π) π) :=
    isCompact_Icc.prod isCompact_Icc
  have hint_icc : IntegrableOn (Function.uncurry F)
      (Icc (-π) π ×ˢ Icc (-π) π) (volume.prod volume) :=
    hF.continuousOn.integrableOn_compact hcomp
  rw [Measure.prod_restrict]
  exact hint_icc.mono_set (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

 lemma q13 (R : ℝ) (hR : 0 < R) (s : Finset ℤ) (c : ℤ → ℂ) :
    curveGagliardoSq (circleCurve R) (fun _ => R) (trigPoly s c) =
      4 * π ^ 2 * ∑ k ∈ s, |(k : ℝ)| * ‖c k‖ ^ 2 := by
  let F : ℝ → ℝ → ℝ := fun θ φ =>
    ‖∑ k ∈ s, (c k * q4 k (θ - φ)) * exp ((k : ℂ) * I * (φ : ℂ))‖ ^ 2
  have hF_cont : Continuous (Function.uncurry F) := by
    have h1 : Continuous (fun p : ℝ × ℝ =>
        ∑ k ∈ s, (c k * q4 k (p.1 - p.2)) * exp ((k : ℂ) * I * (p.2 : ℂ))) := by
      refine continuous_finsetSum s fun k _ => ?_
      have hc1 : Continuous (fun p : ℝ × ℝ => q4 k (p.1 - p.2)) :=
        (q5 k).comp (continuous_fst.sub continuous_snd)
      fun_prop
    exact (h1.norm).pow 2
  have hinner_eq : ∀ θ : ℝ,
      (∫ φ in (-π)..Real.pi,
        (‖trigPoly s c θ - trigPoly s c φ‖ ^ 2 / ‖circleCurve R θ - circleCurve R φ‖ ^ 2) * R) * R =
      ∫ φ in (-π)..Real.pi, F θ φ := by
    intro θ
    rw [← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [q11 θ] with φ hφ _
    exact q9 R hR s c hφ
  unfold curveGagliardoSq
  simp_rw [hinner_eq]
  rw [q12 hF_cont]
  let G : ℝ → ℝ → ℝ := fun φ t => F (t + φ) φ
  have hG_cont : Continuous (Function.uncurry G) := by
    have h1 : Continuous (fun p : ℝ × ℝ =>
        ∑ k ∈ s, (c k * q4 k p.2) * exp ((k : ℂ) * I * (p.1 : ℂ))) := by
      refine continuous_finsetSum s fun k _ => ?_
      have hc1 : Continuous (fun p : ℝ × ℝ => q4 k p.2) :=
        (q5 k).comp continuous_snd
      fun_prop
    have heq : Function.uncurry G = fun p : ℝ × ℝ =>
        ‖∑ k ∈ s, (c k * q4 k p.2) * exp ((k : ℂ) * I * (p.1 : ℂ))‖ ^ 2 := by
      ext ⟨φ, t⟩
      simp only [Function.uncurry, G, F, add_sub_cancel_right]
    rw [heq]
    exact (h1.norm).pow 2
  have hshift : ∀ φ : ℝ, ∫ θ in (-π)..Real.pi, F θ φ =
      ∫ t in (-π)..Real.pi, G φ t := by
    intro φ
    have hcomp := intervalIntegral.integral_comp_add_right (fun θ => F θ φ) φ
      (a := -π - φ) (b := π - φ)
    simp only [sub_add_cancel] at hcomp
    rw [← hcomp]
    have hper_t : Function.Periodic (fun t => F (t + φ) φ) (2 * π) := by
      intro t
      simp only [F, add_sub_cancel_right]
      congr 2
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [q6 k t]
    have hper_eq := hper_t.intervalIntegral_add_eq (-π - φ) (-π)
    have ha : -π - φ + 2 * π = π - φ := by ring
    have hb : -π + 2 * π = π := by ring
    rw [ha, hb] at hper_eq
    exact hper_eq
  simp_rw [hshift]
  rw [q12 hG_cont]
  have hphi : ∀ t : ℝ, ∫ φ in (-π)..Real.pi, G φ t =
      2 * π * ∑ k ∈ s, ‖c k‖ ^ 2 * ‖q4 k t‖ ^ 2 := by
    intro t
    have heq : (fun φ : ℝ => G φ t) = fun φ => ‖trigPoly s (fun k => c k * q4 k t) φ‖ ^ 2 := by
      ext φ; simp only [G, F, trigPoly, add_sub_cancel_right]
    rw [heq, q3]
    unfold l2NormSq
    congr 1
    refine Finset.sum_congr rfl fun k _ => by rw [norm_mul, mul_pow]
  simp_rw [hphi]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
  · simp_rw [intervalIntegral.integral_const_mul, q8]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  · intro k _
    exact (continuous_const.mul ((q5 k).norm.pow 2)).intervalIntegrable _ _

 lemma part2_circle_diagonalization (R : ℝ) (hR : 0 < R) (s : Finset ℤ) (c : ℤ → ℂ) :
    curveL2Sq (fun _ => R) (trigPoly s c) = 2 * π * R * l2NormSq s c ∧
    curveH1Sq (fun _ => R) (trigPoly s c) (trigPolyDeriv s c) =
      2 * π * R * h1NormSq s (circleEig R) c ∧
    curveGagliardoSq (circleCurve R) (fun _ => R) (trigPoly s c) =
      4 * π ^ 2 * ∑ k ∈ s, |(k : ℝ)| * ‖c k‖ ^ 2 := by
  have hL2 : curveL2Sq (fun _ => R) (trigPoly s c) = 2 * π * R * l2NormSq s c := by
    unfold curveL2Sq
    rw [intervalIntegral.integral_mul_const, q3]
    ring
  have hH1 : curveH1Sq (fun _ => R) (trigPoly s c) (trigPolyDeriv s c) =
      2 * π * R * h1NormSq s (circleEig R) c := by
    unfold curveH1Sq
    have hrew : (fun θ : ℝ => (‖trigPoly s c θ‖ ^ 2 + ‖trigPolyDeriv s c θ‖ ^ 2 / R ^ 2) * R) =
        fun θ => ‖trigPoly s c θ‖ ^ 2 * R + ‖trigPolyDeriv s c θ‖ ^ 2 * (1 / R) := by
      ext θ; field_simp [hR.ne']
    rw [hrew, intervalIntegral.integral_add
      ((by unfold trigPoly; fun_prop : Continuous fun θ : ℝ => ‖trigPoly s c θ‖ ^ 2 * R).intervalIntegrable _ _)
      ((by unfold trigPolyDeriv; fun_prop : Continuous fun θ : ℝ => ‖trigPolyDeriv s c θ‖ ^ 2 * (1 / R)).intervalIntegrable _ _),
      intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
      q3]
    have hderiv_eq : trigPolyDeriv s c = trigPoly s (fun k => (k : ℂ) * I * c k) := by
      ext θ; unfold trigPolyDeriv trigPoly; rfl
    rw [hderiv_eq, q3]
    unfold l2NormSq h1NormSq circleEig
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [norm_mul, norm_mul, norm_intCast, norm_I, mul_one, mul_pow, sq_abs]
    field_simp [hR.ne']
  exact ⟨hL2, hH1, q13 R hR s c⟩

/-! ### Part 3: Exact sharp R-independent equivalence constants on S¹_R -/

 lemma q14 (R : ℝ) (hR : 0 < R) (s : Finset ℤ) (c : ℤ → ℂ) :
    curveXNormSq (circleCurve R) (fun _ => R) (trigPoly s c) =
      2 * π * R * ∑ k ∈ s, (1 + 2 * π * |(k : ℝ)| / R) * ‖c k‖ ^ 2 := by
  obtain ⟨hL2, _, hGag⟩ := part2_circle_diagonalization R hR s c
  unfold curveXNormSq
  rw [hL2, hGag]
  unfold l2NormSq
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  field_simp [hR.ne']
  ring

 lemma part3_sharp_equiv (R : ℝ) (hR : 0 < R) (s : Finset ℤ) (c : ℤ → ℂ) :
    (2 / (π * Real.sqrt (1 + 4 * π ^ 2))) *
        curveXNormSq (circleCurve R) (fun _ => R) (trigPoly s c) ≤
      circleYNormSq R s c ∧
    circleYNormSq R s c ≤
      (2 / π) * curveXNormSq (circleCurve R) (fun _ => R) (trigPoly s c) := by
  rw [q14 R hR s c]
  unfold circleYNormSq circleHHalfSpecSq hHalfSpecNormSq circleEig
  have hsqrt_pos : 0 < Real.sqrt (1 + 4 * π ^ 2) := Real.sqrt_pos.mpr (by positivity)
  constructor
  · have hmul : (2 / (π * Real.sqrt (1 + 4 * π ^ 2))) *
        (2 * π * R * ∑ k ∈ s, (1 + 2 * π * |(k : ℝ)| / R) * ‖c k‖ ^ 2) =
        (2 / π) * (2 * π * R * ∑ k ∈ s,
          ((1 + 2 * π * |(k : ℝ)| / R) / Real.sqrt (1 + 4 * π ^ 2)) * ‖c k‖ ^ 2) := by
      simp_rw [div_mul_eq_mul_div]
      rw [← Finset.sum_div]
      have hpi : π ≠ 0 := Real.pi_pos.ne'
      field_simp [hpi, hsqrt_pos.ne']
    rw [hmul]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (by positivity)) (by positivity)
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [div_le_iff₀ hsqrt_pos]
    let x : ℝ := |(k : ℝ)| / R
    have hx : 0 ≤ x := by positivity
    have hx_sq : x ^ 2 = (k : ℝ) ^ 2 / R ^ 2 := by
      simp only [x, div_pow, sq_abs]
    have hcs : (1 + 2 * π * x) ^ 2 ≤ (1 + 4 * π ^ 2) * (1 + x ^ 2) := by
      nlinarith [sq_nonneg (x - 2 * π)]
    have hsqrt_le := Real.sqrt_le_sqrt hcs
    rw [Real.sqrt_sq (by positivity), Real.sqrt_mul (by positivity), hx_sq] at hsqrt_le
    have hrew : 2 * π * |(k : ℝ)| / R = 2 * π * x := by simp only [x]; ring
    rw [hrew]
    exact hsqrt_le.trans_eq (mul_comm _ _)
  · refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (by positivity)) (by positivity)
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    let x : ℝ := |(k : ℝ)| / R
    have hx : 0 ≤ x := by positivity
    have hx_sq : x ^ 2 = (k : ℝ) ^ 2 / R ^ 2 := by simp only [x, div_pow, sq_abs]
    have hpi1 : (1 : ℝ) ≤ 2 * π := by linarith [Real.pi_gt_three]
    have h2px : x ≤ 2 * π * x := by nlinarith
    have hsq : 1 + (k : ℝ) ^ 2 / R ^ 2 ≤ (1 + 2 * π * x) ^ 2 := by
      rw [← hx_sq]
      nlinarith [hx, h2px]
    have h1 := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (by positivity)] at h1
    have hrew : 2 * π * |(k : ℝ)| / R = 2 * π * x := by simp only [x]; ring
    rwa [hrew]

 lemma part3_sharp_upper (R : ℝ) (hR : 0 < R) :
    circleYNormSq R {0} (fun _ => 1) =
      (2 / π) * curveXNormSq (circleCurve R) (fun _ => R) (trigPoly {0} (fun _ => 1)) := by
  rw [q14 R hR]
  unfold circleYNormSq circleHHalfSpecSq hHalfSpecNormSq circleEig
  simp

 lemma part3_sharp_lower :
    circleYNormSq (1 / (2 * π)) {1} (fun _ => 1) =
      (2 / (π * Real.sqrt (1 + 4 * π ^ 2))) *
        curveXNormSq (circleCurve (1 / (2 * π))) (fun _ => 1 / (2 * π))
          (trigPoly {1} (fun _ => 1)) := by
  have hR : (0 : ℝ) < 1 / (2 * π) := by positivity
  rw [q14 _ hR]
  unfold circleYNormSq circleHHalfSpecSq hHalfSpecNormSq circleEig
  simp only [Finset.sum_singleton, Int.cast_one, one_pow, abs_one, norm_one, mul_one]
  have h1 : (1 : ℝ) / (1 / (2 * π)) ^ 2 = 4 * π ^ 2 := by
    field_simp [Real.pi_pos.ne']; ring
  have h2 : 2 * π / (1 / (2 * π)) = 4 * π ^ 2 := by
    field_simp [Real.pi_pos.ne']; ring
  rw [h1, h2]
  have hs_ne : Real.sqrt (1 + 4 * π ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hpi : π ≠ 0 := Real.pi_pos.ne'
  field_simp [hpi, hs_ne]
  exact Real.sq_sqrt (by positivity)

 lemma part3_high_freq_limit (R : ℝ) (hR : 0 < R) :
    Tendsto (fun n : ℕ =>
      circleYNormSq R {(n : ℤ)} (fun _ => 1) /
        curveXNormSq (circleCurve R) (fun _ => R) (trigPoly {(n : ℤ)} (fun _ => 1)))
      atTop (𝓝 (1 / π ^ 2)) := by
  have hformula : ∀ n : ℕ, 1 ≤ n →
      circleYNormSq R {(n : ℤ)} (fun _ => 1) /
        curveXNormSq (circleCurve R) (fun _ => R) (trigPoly {(n : ℤ)} (fun _ => 1)) =
      (2 / π) * (Real.sqrt ((R / (n : ℝ)) ^ 2 + 1) / (R / (n : ℝ) + 2 * π)) := by
    intro n hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
    rw [q14 R hR]
    unfold circleYNormSq circleHHalfSpecSq hHalfSpecNormSq circleEig
    simp only [Finset.sum_singleton, norm_one, one_pow, mul_one, Int.cast_natCast,
      abs_of_pos hn_pos]
    have h2piR : 2 * π * R ≠ 0 := by positivity
    have hden1 : 1 + 2 * π * (n : ℝ) / R ≠ 0 := by positivity
    have hsqrt_eq : Real.sqrt (1 + (n : ℝ) ^ 2 / R ^ 2) =
        ((n : ℝ) / R) * Real.sqrt ((R / (n : ℝ)) ^ 2 + 1) := by
      have hpos : 0 ≤ (n : ℝ) / R := by positivity
      rw [← Real.sqrt_sq hpos, ← Real.sqrt_mul (sq_nonneg _)]
      congr 1; field_simp [hR.ne', hn_pos.ne']
    rw [hsqrt_eq]
    have hden2 : R / (n : ℝ) + 2 * π ≠ 0 := by positivity
    field_simp [hR.ne', hn_pos.ne', Real.pi_pos.ne', hden1, hden2]
  have hRn : Tendsto (fun n : ℕ => R / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hnum : Tendsto (fun n : ℕ => Real.sqrt ((R / (n : ℝ)) ^ 2 + 1)) atTop (𝓝 (Real.sqrt (0 ^ 2 + 1))) :=
    ((hRn.pow 2).add tendsto_const_nhds).sqrt
  have hden : Tendsto (fun n : ℕ => R / (n : ℝ) + 2 * π) atTop (𝓝 (0 + 2 * π)) :=
    hRn.add tendsto_const_nhds
  have hlim : Tendsto (fun n : ℕ =>
      (2 / π) * (Real.sqrt ((R / (n : ℝ)) ^ 2 + 1) / (R / (n : ℝ) + 2 * π)))
      atTop (𝓝 ((2 / π) * (Real.sqrt (0 ^ 2 + 1) / (0 + 2 * π)))) :=
    (hnum.div hden (by positivity)).const_mul (2 / π)
  have hval : (2 / π) * (Real.sqrt (0 ^ 2 + 1) / (0 + 2 * π)) = 1 / π ^ 2 := by
    simp only [zero_pow two_ne_zero, zero_add, Real.sqrt_one]
    field_simp [Real.pi_pos.ne']
  rw [hval] at hlim
  exact hlim.congr' (Filter.eventually_atTop.mpr ⟨1, fun n hn => (hformula n hn).symm⟩)

/-! ### Part 4a: Explicit bi-Lipschitz / chord-arc distortion bounds on general curves -/

 lemma part4a_geometric_distortion
    (γ : ℝ → ℂ) (J : ℝ → ℝ) (jmin jmax α β : ℝ)
    (hjmin : 0 < jmin) (hjle : jmin ≤ jmax) (hα : 0 < α) (hαβ : α ≤ β)
    (hγ_cont : Continuous γ) (q24 : Continuous J)
    (q22 : ∀ θ ∈ Icc (-π) π, jmin ≤ J θ ∧ J θ ≤ jmax)
    (hdist : ∀ θ ∈ Icc (-π) π, ∀ φ ∈ Icc (-π) π,
      α * ‖circleCurve 1 θ - circleCurve 1 φ‖ ≤ ‖γ θ - γ φ‖ ∧
      ‖γ θ - γ φ‖ ≤ β * ‖circleCurve 1 θ - circleCurve 1 φ‖)
    (s : Finset ℤ) (c : ℤ → ℂ) :
    (jmin / β) ^ 2 * curveGagliardoSq (circleCurve 1) (fun _ => 1) (trigPoly s c) ≤
      curveGagliardoSq γ J (trigPoly s c) ∧
    curveGagliardoSq γ J (trigPoly s c) ≤
      (jmax / α) ^ 2 * curveGagliardoSq (circleCurve 1) (fun _ => 1) (trigPoly s c) ∧
    min jmin ((jmin / β) ^ 2) * curveXNormSq (circleCurve 1) (fun _ => 1) (trigPoly s c) ≤
      curveXNormSq γ J (trigPoly s c) ∧
    curveXNormSq γ J (trigPoly s c) ≤
      max jmax ((jmax / α) ^ 2) * curveXNormSq (circleCurve 1) (fun _ => 1) (trigPoly s c) ∧
    jmin * curveL2Sq (fun _ => 1) (trigPoly s c) ≤ curveL2Sq J (trigPoly s c) ∧
    curveL2Sq J (trigPoly s c) ≤ jmax * curveL2Sq (fun _ => 1) (trigPoly s c) ∧
    min jmin jmax⁻¹ * curveH1Sq (fun _ => 1) (trigPoly s c) (trigPolyDeriv s c) ≤
      curveH1Sq J (trigPoly s c) (trigPolyDeriv s c) ∧
    curveH1Sq J (trigPoly s c) (trigPolyDeriv s c) ≤
      max jmax jmin⁻¹ * curveH1Sq (fun _ => 1) (trigPoly s c) (trigPolyDeriv s c) := by
  have q23 : -π ≤ π := by linarith [Real.pi_pos]
  have hjmax : 0 < jmax := hjmin.trans_le hjle
  have hβ : 0 < β := hα.trans_le hαβ
  have hu_cont : Continuous (trigPoly s c) := by unfold trigPoly; fun_prop
  have hu'_cont : Continuous (trigPolyDeriv s c) := by unfold trigPolyDeriv; fun_prop
  -- L2 bounds
  have hL2_lo : jmin * curveL2Sq (fun _ => 1) (trigPoly s c) ≤ curveL2Sq J (trigPoly s c) := by
    unfold curveL2Sq
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on q23
      ((continuous_const.mul ((hu_cont.norm.pow 2).mul continuous_const)).intervalIntegrable _ _)
      (((hu_cont.norm.pow 2).mul q24).intervalIntegrable _ _) fun θ hθ => ?_
    rw [mul_one, mul_comm jmin]
    exact mul_le_mul_of_nonneg_left (q22 θ hθ).1 (sq_nonneg _)
  have hL2_hi : curveL2Sq J (trigPoly s c) ≤ jmax * curveL2Sq (fun _ => 1) (trigPoly s c) := by
    unfold curveL2Sq
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on q23
      (((hu_cont.norm.pow 2).mul q24).intervalIntegrable _ _)
      ((continuous_const.mul ((hu_cont.norm.pow 2).mul continuous_const)).intervalIntegrable _ _) fun θ hθ => ?_
    rw [mul_one, mul_comm jmax]
    exact mul_le_mul_of_nonneg_left (q22 θ hθ).2 (sq_nonneg _)
  -- H1 bounds
  have hH1_int_J : IntervalIntegrable
      (fun θ => (‖trigPoly s c θ‖ ^ 2 + ‖trigPolyDeriv s c θ‖ ^ 2 / (J θ) ^ 2) * J θ)
      volume (-π) π := by
    refine ContinuousOn.intervalIntegrable ?_
    refine ((hu_cont.norm.pow 2).continuousOn.add
      ((hu'_cont.norm.pow 2).continuousOn.div (q24.pow 2).continuousOn fun θ hθ => ?_)).mul
      q24.continuousOn
    rw [uIcc_of_le q23] at hθ
    exact pow_ne_zero 2 (hjmin.trans_le (q22 θ hθ).1).ne'
  have hH1_int_1 : IntervalIntegrable
      (fun θ => (‖trigPoly s c θ‖ ^ 2 + ‖trigPolyDeriv s c θ‖ ^ 2 / (1 : ℝ) ^ 2) * 1)
      volume (-π) π := by
    have : Continuous (fun θ => (‖trigPoly s c θ‖ ^ 2 + ‖trigPolyDeriv s c θ‖ ^ 2 / (1 : ℝ) ^ 2) * 1) := by
      fun_prop
    exact this.intervalIntegrable _ _
  have hH1_lo : min jmin jmax⁻¹ * curveH1Sq (fun _ => 1) (trigPoly s c) (trigPolyDeriv s c) ≤
      curveH1Sq J (trigPoly s c) (trigPolyDeriv s c) := by
    unfold curveH1Sq
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on q23 (hH1_int_1.const_mul _) hH1_int_J fun θ hθ => ?_
    have hJpos : 0 < J θ := hjmin.trans_le (q22 θ hθ).1
    have hJinv : jmax⁻¹ ≤ (J θ)⁻¹ := inv_anti₀ hJpos (q22 θ hθ).2
    have hrew : (‖trigPoly s c θ‖ ^ 2 + ‖trigPolyDeriv s c θ‖ ^ 2 / (J θ) ^ 2) * J θ =
        ‖trigPoly s c θ‖ ^ 2 * J θ + ‖trigPolyDeriv s c θ‖ ^ 2 * (J θ)⁻¹ := by
      field_simp [hJpos.ne']
    rw [hrew]
    simp only [one_pow, div_one, mul_one, mul_add]
    exact add_le_add
      (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (q22 θ hθ).1) (sq_nonneg _))
      (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left ((min_le_right _ _).trans hJinv) (sq_nonneg _))
  have hH1_hi : curveH1Sq J (trigPoly s c) (trigPolyDeriv s c) ≤
      max jmax jmin⁻¹ * curveH1Sq (fun _ => 1) (trigPoly s c) (trigPolyDeriv s c) := by
    unfold curveH1Sq
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on q23 hH1_int_J (hH1_int_1.const_mul _) fun θ hθ => ?_
    have hJpos : 0 < J θ := hjmin.trans_le (q22 θ hθ).1
    have hJinv : (J θ)⁻¹ ≤ jmin⁻¹ := inv_anti₀ hjmin (q22 θ hθ).1
    have hrew : (‖trigPoly s c θ‖ ^ 2 + ‖trigPolyDeriv s c θ‖ ^ 2 / (J θ) ^ 2) * J θ =
        ‖trigPoly s c θ‖ ^ 2 * J θ + ‖trigPolyDeriv s c θ‖ ^ 2 * (J θ)⁻¹ := by
      field_simp [hJpos.ne']
    rw [hrew]
    simp only [one_pow, div_one, mul_one, mul_add]
    exact add_le_add
      (by rw [mul_comm (max _ _)]; exact mul_le_mul_of_nonneg_left ((q22 θ hθ).2.trans (le_max_left _ _)) (sq_nonneg _))
      (by rw [mul_comm (max _ _)]; exact mul_le_mul_of_nonneg_left (hJinv.trans (le_max_right _ _)) (sq_nonneg _))
  -- Gagliardo bounds: use continuous upper bound F_circle(θ, φ) = ‖∑ c_k fejerPoly_k(θ - φ) e^{ikφ}‖²
  let F1 : ℝ → ℝ → ℝ := fun θ φ =>
    ‖∑ k ∈ s, (c k * q4 k (θ - φ)) * exp ((k : ℂ) * I * (φ : ℂ))‖ ^ 2
  have hF1_cont : Continuous (Function.uncurry F1) := by
    have h1 : Continuous (fun p : ℝ × ℝ =>
        ∑ k ∈ s, (c k * q4 k (p.1 - p.2)) * exp ((k : ℂ) * I * (p.2 : ℂ))) := by
      refine continuous_finsetSum s fun k _ => ?_
      have hc1 : Continuous (fun p : ℝ × ℝ => q4 k (p.1 - p.2)) :=
        (q5 k).comp (continuous_fst.sub continuous_snd)
      fun_prop
    exact (h1.norm).pow 2
  have hF1_eq_ae : ∀ θ : ℝ, ∀ᵐ φ : ℝ,
      ‖trigPoly s c θ - trigPoly s c φ‖ ^ 2 / ‖circleCurve 1 θ - circleCurve 1 φ‖ ^ 2 = F1 θ φ := by
    intro θ
    filter_upwards [q11 θ] with φ hφ
    simpa [F1] using q9 1 zero_lt_one s c hφ
  -- Pointwise comparison on [-π, π] × [-π, π]
  have hpt_cmp : ∀ θ ∈ Icc (-π) π, ∀ φ ∈ Icc (-π) π,
      (jmin / β) ^ 2 * (‖trigPoly s c θ - trigPoly s c φ‖ ^ 2 / ‖circleCurve 1 θ - circleCurve 1 φ‖ ^ 2) ≤
        ((‖trigPoly s c θ - trigPoly s c φ‖ ^ 2 / ‖γ θ - γ φ‖ ^ 2) * J φ) * J θ ∧
      ((‖trigPoly s c θ - trigPoly s c φ‖ ^ 2 / ‖γ θ - γ φ‖ ^ 2) * J φ) * J θ ≤
        (jmax / α) ^ 2 * (‖trigPoly s c θ - trigPoly s c φ‖ ^ 2 / ‖circleCurve 1 θ - circleCurve 1 φ‖ ^ 2) := by
    intro θ hθ φ hφ
    have hd := hdist θ hθ φ hφ
    have hJθ := q22 θ hθ
    have hJφ := q22 φ hφ
    by_cases h0 : ‖circleCurve 1 θ - circleCurve 1 φ‖ = 0
    · have hγ0 : ‖γ θ - γ φ‖ = 0 := le_antisymm (hd.2.trans (by rw [h0, mul_zero])) (norm_nonneg _)
      simp [h0, hγ0]
    · have hc_pos : 0 < ‖circleCurve 1 θ - circleCurve 1 φ‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      have hγ_pos : 0 < ‖γ θ - γ φ‖ := (mul_pos hα hc_pos).trans_le hd.1
      have hsq_lo : α ^ 2 * ‖circleCurve 1 θ - circleCurve 1 φ‖ ^ 2 ≤ ‖γ θ - γ φ‖ ^ 2 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hd.1 2
      have hsq_hi : ‖γ θ - γ φ‖ ^ 2 ≤ β ^ 2 * ‖circleCurve 1 θ - circleCurve 1 φ‖ ^ 2 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hd.2 2
      have hJ_lo : jmin ^ 2 ≤ J φ * J θ := by nlinarith [hJφ.1, hJθ.1]
      have hJ_hi : J φ * J θ ≤ jmax ^ 2 := by nlinarith [hJφ.2, hJθ.2, hJφ.1, hJθ.1]
      constructor
      · have hdiv : 1 / (β ^ 2 * ‖circleCurve 1 θ - circleCurve 1 φ‖ ^ 2) ≤ 1 / ‖γ θ - γ φ‖ ^ 2 :=
          one_div_le_one_div_of_le (sq_pos_of_pos hγ_pos) hsq_hi
        have h1 : (jmin / β) ^ 2 * (‖trigPoly s c θ - trigPoly s c φ‖ ^ 2 / ‖circleCurve 1 θ - circleCurve 1 φ‖ ^ 2) =
            ‖trigPoly s c θ - trigPoly s c φ‖ ^ 2 * (1 / (β ^ 2 * ‖circleCurve 1 θ - circleCurve 1 φ‖ ^ 2)) * jmin ^ 2 := by
          field_simp [hβ.ne', hc_pos.ne']
        rw [h1]
        calc ‖trigPoly s c θ - trigPoly s c φ‖ ^ 2 * (1 / (β ^ 2 * ‖circleCurve 1 θ - circleCurve 1 φ‖ ^ 2)) * jmin ^ 2
            ≤ ‖trigPoly s c θ - trigPoly s c φ‖ ^ 2 * (1 / ‖γ θ - γ φ‖ ^ 2) * (J φ * J θ) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left hdiv (sq_nonneg _)) hJ_lo (by positivity) (by positivity)
          _ = ((‖trigPoly s c θ - trigPoly s c φ‖ ^ 2 / ‖γ θ - γ φ‖ ^ 2) * J φ) * J θ := by ring
      · have hdiv : 1 / ‖γ θ - γ φ‖ ^ 2 ≤ 1 / (α ^ 2 * ‖circleCurve 1 θ - circleCurve 1 φ‖ ^ 2) :=
          one_div_le_one_div_of_le (mul_pos (sq_pos_of_pos hα) (sq_pos_of_pos hc_pos)) hsq_lo
        have h1 : (jmax / α) ^ 2 * (‖trigPoly s c θ - trigPoly s c φ‖ ^ 2 / ‖circleCurve 1 θ - circleCurve 1 φ‖ ^ 2) =
            ‖trigPoly s c θ - trigPoly s c φ‖ ^ 2 * (1 / (α ^ 2 * ‖circleCurve 1 θ - circleCurve 1 φ‖ ^ 2)) * jmax ^ 2 := by
          field_simp [hα.ne', hc_pos.ne']
        rw [h1]
        calc ((‖trigPoly s c θ - trigPoly s c φ‖ ^ 2 / ‖γ θ - γ φ‖ ^ 2) * J φ) * J θ
            = ‖trigPoly s c θ - trigPoly s c φ‖ ^ 2 * (1 / ‖γ θ - γ φ‖ ^ 2) * (J φ * J θ) := by ring
          _ ≤ ‖trigPoly s c θ - trigPoly s c φ‖ ^ 2 * (1 / (α ^ 2 * ‖circleCurve 1 θ - circleCurve 1 φ‖ ^ 2)) * jmax ^ 2 := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left hdiv (sq_nonneg _)) hJ_hi
                (mul_nonneg (hjmin.trans_le hJφ.1).le (hjmin.trans_le hJθ.1).le) (by positivity)
  -- Integrability of inner and outer integrals for γ
  have hinner_int_1 : ∀ θ : ℝ,
      IntervalIntegrable (fun φ => (‖trigPoly s c θ - trigPoly s c φ‖ ^ 2 / ‖circleCurve 1 θ - circleCurve 1 φ‖ ^ 2) * 1)
        volume (-π) π := by
    intro θ
    have hc : IntervalIntegrable (fun φ => F1 θ φ) volume (-π) π :=
      (hF1_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
    refine hc.congr_ae ?_
    filter_upwards [ae_restrict_of_ae (hF1_eq_ae θ)] with φ hφ
    rw [mul_one, hφ]
  have hinner_int_γ : ∀ θ ∈ Icc (-π) π,
      IntervalIntegrable (fun φ => (‖trigPoly s c θ - trigPoly s c φ‖ ^ 2 / ‖γ θ - γ φ‖ ^ 2) * J φ)
        volume (-π) π := by
    intro θ hθ
    have hmeas : AEStronglyMeasurable
        (fun φ => (‖trigPoly s c θ - trigPoly s c φ‖ ^ 2 / ‖γ θ - γ φ‖ ^ 2) * J φ)
        (volume.restrict (uIoc (-π) π)) := by
      have hm : Measurable (fun φ => (‖trigPoly s c θ - trigPoly s c φ‖ ^ 2 / ‖γ θ - γ φ‖ ^ 2) * J φ) := by
        have h1 : Measurable (fun φ => ‖trigPoly s c θ - trigPoly s c φ‖ ^ 2) :=
          ((continuous_const.sub hu_cont).norm.pow 2).measurable
        have h2 : Measurable (fun φ => ‖γ θ - γ φ‖ ^ 2) :=
          ((continuous_const.sub hγ_cont).norm.pow 2).measurable
        exact (h1.div h2).mul q24.measurable
      exact hm.aestronglyMeasurable
    have hdom : IntervalIntegrable (fun φ => ((jmax / α) ^ 2 / jmin) * F1 θ φ) volume (-π) π :=
      ((hF1_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _).const_mul _
    rw [intervalIntegrable_iff] at hdom ⊢
    refine hdom.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc, ae_restrict_of_ae (hF1_eq_ae θ)] with φ hφ hF1_eq
    rw [uIoc_of_le q23] at hφ
    have hφ_icc : φ ∈ Icc (-π) π := ⟨hφ.1.le, hφ.2⟩
    have hJθ_pos : 0 < J θ := hjmin.trans_le (q22 θ hθ).1
    have hJφ_pos : 0 < J φ := hjmin.trans_le (q22 φ hφ_icc).1
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hup := (hpt_cmp θ hθ φ hφ_icc).2
    rw [hF1_eq] at hup
    have h1 : (‖trigPoly s c θ - trigPoly s c φ‖ ^ 2 / ‖γ θ - γ φ‖ ^ 2) * J φ * jmin ≤
        (jmax / α) ^ 2 * F1 θ φ := by
      calc (‖trigPoly s c θ - trigPoly s c φ‖ ^ 2 / ‖γ θ - γ φ‖ ^ 2) * J φ * jmin
          ≤ (‖trigPoly s c θ - trigPoly s c φ‖ ^ 2 / ‖γ θ - γ φ‖ ^ 2) * J φ * J θ :=
            mul_le_mul_of_nonneg_left (q22 θ hθ).1 (by positivity)
        _ ≤ (jmax / α) ^ 2 * F1 θ φ := hup
    have hdiv_le : (‖trigPoly s c θ - trigPoly s c φ‖ ^ 2 / ‖γ θ - γ φ‖ ^ 2) * J φ ≤
        ((jmax / α) ^ 2 / jmin) * F1 θ φ := by
      have h2 := div_le_div_of_nonneg_right h1 hjmin.le
      rw [mul_div_cancel_right₀ _ hjmin.ne'] at h2
      exact h2.trans_eq (by ring)
    exact hdiv_le
  -- Inner integral inequality for each θ ∈ [-π, π]
  have hinner_bounds : ∀ θ ∈ Icc (-π) π,
      (jmin / β) ^ 2 * ((∫ φ in (-π)..Real.pi,
          (‖trigPoly s c θ - trigPoly s c φ‖ ^ 2 / ‖circleCurve 1 θ - circleCurve 1 φ‖ ^ 2) * 1) * 1) ≤
        (∫ φ in (-π)..Real.pi, (‖trigPoly s c θ - trigPoly s c φ‖ ^ 2 / ‖γ θ - γ φ‖ ^ 2) * J φ) * J θ ∧
      (∫ φ in (-π)..Real.pi, (‖trigPoly s c θ - trigPoly s c φ‖ ^ 2 / ‖γ θ - γ φ‖ ^ 2) * J φ) * J θ ≤
        (jmax / α) ^ 2 * ((∫ φ in (-π)..Real.pi,
          (‖trigPoly s c θ - trigPoly s c φ‖ ^ 2 / ‖circleCurve 1 θ - circleCurve 1 φ‖ ^ 2) * 1) * 1) := by
    intro θ hθ
    rw [mul_one, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_mul_const]
    constructor
    · refine intervalIntegral.integral_mono_on q23
        ((hinner_int_1 θ).const_mul _) ((hinner_int_γ θ hθ).mul_const _) fun φ hφ => ?_
      rw [mul_one]; exact (hpt_cmp θ hθ φ hφ).1
    · refine intervalIntegral.integral_mono_on q23
        ((hinner_int_γ θ hθ).mul_const _) ((hinner_int_1 θ).const_mul _) fun φ hφ => ?_
      rw [mul_one]; exact (hpt_cmp θ hθ φ hφ).2
  -- Outer integrability for circle 1 and γ
  have houter_1_eq : ∀ θ : ℝ,
      (∫ φ in (-π)..Real.pi,
        (‖trigPoly s c θ - trigPoly s c φ‖ ^ 2 / ‖circleCurve 1 θ - circleCurve 1 φ‖ ^ 2) * 1) * 1 =
      ∫ φ in (-π)..Real.pi, F1 θ φ := by
    intro θ
    rw [mul_one]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hF1_eq_ae θ] with φ hφ _
    rw [mul_one, hφ]
  have houter_F1_cont : Continuous (fun θ : ℝ => ∫ φ in (-π)..Real.pi, F1 θ φ) := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF1_cont _ _
  have houter_int_1 : IntervalIntegrable (fun θ : ℝ =>
      (∫ φ in (-π)..Real.pi,
        (‖trigPoly s c θ - trigPoly s c φ‖ ^ 2 / ‖circleCurve 1 θ - circleCurve 1 φ‖ ^ 2) * 1) * 1)
      volume (-π) π := by
    simp_rw [houter_1_eq]
    exact houter_F1_cont.intervalIntegrable _ _
  have houter_int_γ : IntervalIntegrable (fun θ : ℝ =>
      (∫ φ in (-π)..Real.pi,
        (‖trigPoly s c θ - trigPoly s c φ‖ ^ 2 / ‖γ θ - γ φ‖ ^ 2) * J φ) * J θ)
      volume (-π) π := by
    have hmeas_2d : Measurable (fun p : ℝ × ℝ =>
        (‖trigPoly s c p.1 - trigPoly s c p.2‖ ^ 2 / ‖γ p.1 - γ p.2‖ ^ 2) * J p.2) := by
      have h1 : Measurable (fun p : ℝ × ℝ => ‖trigPoly s c p.1 - trigPoly s c p.2‖ ^ 2) :=
        (((hu_cont.comp continuous_fst).sub (hu_cont.comp continuous_snd)).norm.pow 2).measurable
      have h2 : Measurable (fun p : ℝ × ℝ => ‖γ p.1 - γ p.2‖ ^ 2) :=
        (((hγ_cont.comp continuous_fst).sub (hγ_cont.comp continuous_snd)).norm.pow 2).measurable
      exact (h1.div h2).mul (q24.comp continuous_snd).measurable
    have hmeas_int : StronglyMeasurable (fun θ : ℝ =>
        ∫ φ in Ioc (-π) π, (‖trigPoly s c θ - trigPoly s c φ‖ ^ 2 / ‖γ θ - γ φ‖ ^ 2) * J φ) :=
      hmeas_2d.stronglyMeasurable.integral_prod_right'
    have hmeas_outer : AEStronglyMeasurable (fun θ : ℝ =>
        (∫ φ in (-π)..Real.pi, (‖trigPoly s c θ - trigPoly s c φ‖ ^ 2 / ‖γ θ - γ φ‖ ^ 2) * J φ) * J θ)
        (volume.restrict (uIoc (-π) π)) := by
      simp_rw [intervalIntegral.integral_of_le q23]
      exact (hmeas_int.mul q24.stronglyMeasurable).aestronglyMeasurable
    have hdom := houter_int_1.const_mul ((jmax / α) ^ 2)
    rw [intervalIntegrable_iff] at hdom ⊢
    refine hdom.mono' hmeas_outer ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with θ hθ
    rw [uIoc_of_le q23] at hθ
    have hθ_icc : θ ∈ Icc (-π) π := ⟨hθ.1.le, hθ.2⟩
    have hnn : 0 ≤ (∫ φ in (-π)..Real.pi,
        (‖trigPoly s c θ - trigPoly s c φ‖ ^ 2 / ‖γ θ - γ φ‖ ^ 2) * J φ) * J θ := by
      refine mul_nonneg (intervalIntegral.integral_nonneg q23 fun φ hφ => ?_)
        (hjmin.trans_le (q22 θ hθ_icc).1).le
      exact mul_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _)) (hjmin.trans_le (q22 φ hφ).1).le
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact (hinner_bounds θ hθ_icc).2
  have hGag_lo : (jmin / β) ^ 2 * curveGagliardoSq (circleCurve 1) (fun _ => 1) (trigPoly s c) ≤
      curveGagliardoSq γ J (trigPoly s c) := by
    unfold curveGagliardoSq
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on q23 (houter_int_1.const_mul _) houter_int_γ
      fun θ hθ => (hinner_bounds θ hθ).1
  have hGag_hi : curveGagliardoSq γ J (trigPoly s c) ≤
      (jmax / α) ^ 2 * curveGagliardoSq (circleCurve 1) (fun _ => 1) (trigPoly s c) := by
    unfold curveGagliardoSq
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on q23 houter_int_γ (houter_int_1.const_mul _)
      fun θ hθ => (hinner_bounds θ hθ).2
  have hL2_1_nn : 0 ≤ curveL2Sq (fun _ => 1) (trigPoly s c) := by
    unfold curveL2Sq
    exact intervalIntegral.integral_nonneg q23 fun _ _ => by positivity
  have hGag_1_nn : 0 ≤ curveGagliardoSq (circleCurve 1) (fun _ => 1) (trigPoly s c) := by
    rw [(part2_circle_diagonalization 1 zero_lt_one s c).2.2]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (sq_nonneg _))
  have hX_lo : min jmin ((jmin / β) ^ 2) * curveXNormSq (circleCurve 1) (fun _ => 1) (trigPoly s c) ≤
      curveXNormSq γ J (trigPoly s c) := by
    unfold curveXNormSq
    rw [mul_add]
    exact add_le_add
      ((mul_le_mul_of_nonneg_right (min_le_left _ _) hL2_1_nn).trans hL2_lo)
      ((mul_le_mul_of_nonneg_right (min_le_right _ _) hGag_1_nn).trans hGag_lo)
  have hX_hi : curveXNormSq γ J (trigPoly s c) ≤
      max jmax ((jmax / α) ^ 2) * curveXNormSq (circleCurve 1) (fun _ => 1) (trigPoly s c) := by
    unfold curveXNormSq
    rw [mul_add]
    exact add_le_add
      (hL2_hi.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hL2_1_nn))
      (hGag_hi.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hGag_1_nn))
  exact ⟨hGag_lo, hGag_hi, hX_lo, hX_hi, hL2_lo, hL2_hi, hH1_lo, hH1_hi⟩

/-! ### Part 4b: Explicit smooth pinched simple closed curve blow-up counterexample -/

 lemma q15 (ε θ : ℝ) :
    HasDerivAt (pinchedCurve ε) (pinchedCurveDeriv ε θ) θ := by
  have hre : HasDerivAt (fun t : ℝ => (Real.cos t : ℂ)) ((-Real.sin θ : ℝ) : ℂ) θ :=
    (Real.hasDerivAt_cos θ).ofReal_comp
  have him_r : HasDerivAt (fun t : ℝ => Real.sin t * (ε + Real.cos t ^ 2))
      (Real.cos θ * (ε + 1 - 3 * Real.sin θ ^ 2)) θ := by
    have h1 := Real.hasDerivAt_sin θ
    have h2 : HasDerivAt (fun t : ℝ => ε + Real.cos t ^ 2)
        (0 + 2 * Real.cos θ ^ 1 * (-Real.sin θ)) θ :=
      (hasDerivAt_const θ ε).add ((Real.hasDerivAt_cos θ).pow 2)
    have hprod := h1.mul h2
    have heq : Real.cos θ * (ε + Real.cos θ ^ 2) +
        Real.sin θ * (0 + 2 * Real.cos θ ^ 1 * (-Real.sin θ)) =
        Real.cos θ * (ε + 1 - 3 * Real.sin θ ^ 2) := by
      have hsc : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq θ]
      rw [pow_one, hsc]; ring
    exact heq ▸ hprod
  have him : HasDerivAt (fun t : ℝ => ((Real.sin t * (ε + Real.cos t ^ 2) : ℝ) : ℂ) * I)
      (((Real.cos θ * (ε + 1 - 3 * Real.sin θ ^ 2) : ℝ) : ℂ) * I) θ :=
    (him_r.ofReal_comp).mul_const I
  exact hre.add him

 lemma q16 (ε θ : ℝ) :
    HasDerivAt (pinchedCurveDeriv ε) (pinchedCurveDeriv2 ε θ) θ := by
  have hre_r : HasDerivAt (fun t : ℝ => -Real.sin t) (-Real.cos θ) θ :=
    (Real.hasDerivAt_sin θ).neg
  have hre : HasDerivAt (fun t : ℝ => ((-Real.sin t : ℝ) : ℂ)) ((-Real.cos θ : ℝ) : ℂ) θ :=
    hre_r.ofReal_comp
  have him_r : HasDerivAt (fun t : ℝ => Real.cos t * (ε + 1 - 3 * Real.sin t ^ 2))
      (-Real.sin θ * (ε + 7 * Real.cos θ ^ 2 - 2 * Real.sin θ ^ 2)) θ := by
    have h1 := Real.hasDerivAt_cos θ
    have h2 : HasDerivAt (fun t : ℝ => ε + 1 - 3 * Real.sin t ^ 2)
        (0 - 3 * (2 * Real.sin θ ^ 1 * Real.cos θ)) θ :=
      (hasDerivAt_const θ (ε + 1)).sub (((Real.hasDerivAt_sin θ).pow 2).const_mul 3)
    have hprod := h1.mul h2
    have heq : -Real.sin θ * (ε + 1 - 3 * Real.sin θ ^ 2) +
        Real.cos θ * (0 - 3 * (2 * Real.sin θ ^ 1 * Real.cos θ)) =
        -Real.sin θ * (ε + 7 * Real.cos θ ^ 2 - 2 * Real.sin θ ^ 2) := by
      have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
      rw [pow_one]
      linear_combination Real.sin θ * hsc
    exact heq ▸ hprod
  have him : HasDerivAt (fun t : ℝ => ((Real.cos t * (ε + 1 - 3 * Real.sin t ^ 2) : ℝ) : ℂ) * I)
      (((-Real.sin θ * (ε + 7 * Real.cos θ ^ 2 - 2 * Real.sin θ ^ 2) : ℝ) : ℂ) * I) θ :=
    (him_r.ofReal_comp).mul_const I
  exact hre.add him

 lemma q17 {ε : ℝ} (hε : 0 < ε) :
    Set.InjOn (pinchedCurve ε) (Ico (-π) π) := by
  intro θ hθ φ hφ heq
  have hre : Real.cos θ = Real.cos φ := by
    have := congr_arg re heq
    simp only [pinchedCurve, add_re, ofReal_re, mul_re, I_re,
      mul_zero, ofReal_im, I_im, mul_one, sub_zero, add_zero] at this
    exact this
  have him : Real.sin θ * (ε + Real.cos θ ^ 2) = Real.sin φ * (ε + Real.cos φ ^ 2) := by
    have := congr_arg im heq
    simp only [pinchedCurve, add_im, ofReal_im, mul_im, ofReal_re,
      I_im, mul_one, I_re, mul_zero, add_zero, zero_add] at this
    exact this
  rw [hre] at him
  have hpos : 0 < ε + Real.cos φ ^ 2 := by positivity
  have hsin : Real.sin θ = Real.sin φ := mul_right_cancel₀ hpos.ne' him
  have hexp : exp ((θ : ℂ) * I) = exp ((φ : ℂ) * I) := by
    rw [exp_mul_I, exp_mul_I, ← ofReal_cos, ← ofReal_sin,
      ← ofReal_cos, ← ofReal_sin, hre, hsin]
  have hdiv : exp (((θ - φ : ℝ) : ℂ) * I) = 1 := by
    have : ((θ - φ : ℝ) : ℂ) * I = (θ : ℂ) * I - (φ : ℂ) * I := by push_cast; ring
    rw [this, exp_sub, hexp, div_self (exp_ne_zero _)]
  obtain ⟨k, hk⟩ := (q10 (θ - φ)).mp (by rwa [mul_comm])
  have hlt1 : -2 * π < θ - φ := by linarith [hθ.1, hφ.2]
  have hlt2 : θ - φ < 2 * π := by linarith [hθ.2, hφ.1]
  have hk0 : k = 0 := by
    have h1 : (-1 : ℝ) < (k : ℝ) := by nlinarith [Real.pi_pos]
    have h2 : (k : ℝ) < 1 := by nlinarith [Real.pi_pos]
    have h1z : (-1 : ℤ) < k := by exact_mod_cast h1
    have h2z : k < 1 := by exact_mod_cast h2
    omega
  rw [hk0, Int.cast_zero, zero_mul] at hk
  linarith

 lemma q18 {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) (θ : ℝ) :
    1 / 3 ≤ ‖pinchedCurveDeriv ε θ‖ ∧ ‖pinchedCurveDeriv ε θ‖ ≤ 3 := by
  have hnsq : ‖pinchedCurveDeriv ε θ‖ ^ 2 =
      Real.sin θ ^ 2 + (Real.cos θ * (ε + 1 - 3 * Real.sin θ ^ 2)) ^ 2 := by
    rw [← normSq_eq_norm_sq, normSq_apply]
    simp only [pinchedCurveDeriv, add_re, ofReal_re, mul_re, I_re,
      mul_zero, ofReal_im, I_im, mul_one, sub_zero, add_zero, add_im,
      mul_im, zero_add]
    ring
  have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  constructor
  · have hlo : (1 / 3 : ℝ) ^ 2 ≤ ‖pinchedCurveDeriv ε θ‖ ^ 2 := by
      rw [hnsq]
      rcases le_or_gt (1 / 6 : ℝ) (Real.sin θ ^ 2) with hs | hs
      · nlinarith [sq_nonneg (Real.cos θ * (ε + 1 - 3 * Real.sin θ ^ 2))]
      · have hc : 5 / 6 ≤ Real.cos θ ^ 2 := by linarith
        have hf : 1 / 2 ≤ ε + 1 - 3 * Real.sin θ ^ 2 := by linarith
        have hf2 : 1 / 4 ≤ (ε + 1 - 3 * Real.sin θ ^ 2) ^ 2 := by nlinarith
        nlinarith [sq_nonneg (Real.sin θ)]
    have h := Real.sqrt_le_sqrt hlo
    rwa [Real.sqrt_sq (by norm_num), Real.sqrt_sq (norm_nonneg _)] at h
  · have hhi : ‖pinchedCurveDeriv ε θ‖ ^ 2 ≤ 3 ^ 2 := by
      rw [hnsq]
      have hs1 : Real.sin θ ^ 2 ≤ 1 := by nlinarith [sq_nonneg (Real.cos θ)]
      have hc1 : Real.cos θ ^ 2 ≤ 1 := by nlinarith [sq_nonneg (Real.sin θ)]
      have hf_lo : -2 ≤ ε + 1 - 3 * Real.sin θ ^ 2 := by linarith
      have hf_hi : ε + 1 - 3 * Real.sin θ ^ 2 ≤ 2 := by linarith [sq_nonneg (Real.sin θ)]
      have hf2 : (ε + 1 - 3 * Real.sin θ ^ 2) ^ 2 ≤ 4 := by nlinarith
      nlinarith [sq_nonneg (Real.cos θ)]
    have h := Real.sqrt_le_sqrt hhi
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by norm_num)] at h

 lemma q19 {ε : ℝ} (hε : 0 < ε) (θ φ : ℝ) :
    ‖(Real.sin θ : ℂ) - (Real.sin φ : ℂ)‖ ^ 2 / ‖pinchedCurve ε θ - pinchedCurve ε φ‖ ^ 2 ≤
      5 / ε ^ 2 := by
  by_cases h0 : ‖pinchedCurve ε θ - pinchedCurve ε φ‖ = 0
  · rw [h0, zero_pow two_ne_zero, div_zero]; positivity
  · have hpos : 0 < ‖pinchedCurve ε θ - pinchedCurve ε φ‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    rw [div_le_iff₀ (sq_pos_of_pos hpos)]
    have hnsq : ‖pinchedCurve ε θ - pinchedCurve ε φ‖ ^ 2 =
        (Real.cos θ - Real.cos φ) ^ 2 +
          (Real.sin θ * (ε + Real.cos θ ^ 2) - Real.sin φ * (ε + Real.cos φ ^ 2)) ^ 2 := by
      rw [← normSq_eq_norm_sq, normSq_apply]
      simp only [pinchedCurve, sub_re, add_re, ofReal_re, mul_re,
        I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero, add_zero,
        sub_im, add_im, mul_im, zero_add]
      ring
    have hsin_sq : ‖(Real.sin θ : ℂ) - (Real.sin φ : ℂ)‖ ^ 2 = (Real.sin θ - Real.sin φ) ^ 2 := by
      rw [← ofReal_sub, norm_real, Real.norm_eq_abs, sq_abs]
    rw [hnsq, hsin_sq]
    let a := Real.cos θ
    let b := Real.cos φ
    let s := Real.sin θ
    let t := Real.sin φ
    let X := a - b
    let Y := s * (ε + a ^ 2) - t * (ε + b ^ 2)
    have hdecomp : (s - t) * (ε + a ^ 2) = Y - t * (a + b) * X := by
      simp only [X, Y]; ring
    have htab : |t * (a + b)| ≤ 2 := by
      rw [abs_mul]
      have ht1 : |t| ≤ 1 := Real.abs_sin_le_one φ
      have hab2 : |a + b| ≤ 2 := (abs_add_le a b).trans (by linarith [Real.abs_cos_le_one θ, Real.abs_cos_le_one φ])
      nlinarith [abs_nonneg t, abs_nonneg (a + b)]
    have h1 : ε * |s - t| ≤ |Y| + 2 * |X| := by
      have hεa : ε ≤ ε + a ^ 2 := by linarith [sq_nonneg a]
      have hεa_pos : 0 < ε + a ^ 2 := add_pos_of_pos_of_nonneg hε (sq_nonneg a)
      calc ε * |s - t|
          ≤ (ε + a ^ 2) * |s - t| := mul_le_mul_of_nonneg_right hεa (abs_nonneg _)
        _ = |(s - t) * (ε + a ^ 2)| := by rw [abs_mul, abs_of_pos hεa_pos, mul_comm]
        _ = |Y - t * (a + b) * X| := by rw [hdecomp]
        _ ≤ |Y| + |t * (a + b) * X| := abs_sub Y _
        _ = |Y| + |t * (a + b)| * |X| := by rw [abs_mul]
        _ ≤ |Y| + 2 * |X| := add_le_add le_rfl (mul_le_mul_of_nonneg_right htab (abs_nonneg _))
    have h2 : (ε * |s - t|) ^ 2 ≤ 5 * (X ^ 2 + Y ^ 2) := by
      have hsq := pow_le_pow_left₀ (by positivity) h1 2
      have hcs : (|Y| + 2 * |X|) ^ 2 ≤ 5 * (X ^ 2 + Y ^ 2) := by
        nlinarith [sq_nonneg (2 * |Y| - |X|), sq_abs X, sq_abs Y]
      exact hsq.trans hcs
    rw [mul_pow, sq_abs] at h2
    have hdiv := div_le_div_of_nonneg_right h2 (sq_pos_of_pos hε).le
    rw [mul_div_cancel_left₀ _ (pow_ne_zero 2 hε.ne')] at hdiv
    exact hdiv.trans_eq (by simp only [X, Y, a, b, s, t]; ring)

 lemma q20 :
    ∫ θ in (-π)..Real.pi, Real.sin θ ^ 2 = π := by
  have hderiv : ∀ θ ∈ uIcc (-π) π,
      HasDerivAt (fun t : ℝ => t / 2 - Real.sin (2 * t) / 4) (Real.sin θ ^ 2) θ := by
    intro θ _
    have h1 : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) θ := (hasDerivAt_id θ).div_const 2
    have h2 : HasDerivAt (fun t : ℝ => Real.sin (2 * t) / 4) (Real.cos (2 * θ) * 2 / 4) θ :=
      ((Real.hasDerivAt_sin (2 * θ)).comp θ (by simpa using (hasDerivAt_id θ).const_mul 2)).div_const 4
    have h3 : HasDerivAt (fun t : ℝ => t / 2 - Real.sin (2 * t) / 4)
        (1 / 2 - Real.cos (2 * θ) * 2 / 4) θ := h1.sub h2
    have heq : 1 / 2 - Real.cos (2 * θ) * 2 / 4 = Real.sin θ ^ 2 := by
      have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
      rw [Real.cos_two_mul']
      linarith
    exact heq ▸ h3
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun θ : ℝ => Real.sin θ ^ 2).intervalIntegrable _ _)]
  have hs1 : Real.sin (2 * π) = 0 := Real.sin_two_pi
  have hs2 : Real.sin (2 * -π) = 0 := by rw [mul_neg, Real.sin_neg, Real.sin_two_pi, neg_zero]
  rw [hs1, hs2]
  ring

 lemma q21 :
    ∫ θ in (-π)..Real.pi, Real.cos θ ^ 2 = π := by
  have hsum : (∫ θ in (-π)..Real.pi, Real.sin θ ^ 2) +
      (∫ θ in (-π)..Real.pi, Real.cos θ ^ 2) = 2 * π := by
    rw [← intervalIntegral.integral_add
      ((by fun_prop : Continuous fun θ : ℝ => Real.sin θ ^ 2).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun θ : ℝ => Real.cos θ ^ 2).intervalIntegrable _ _)]
    simp_rw [Real.sin_sq_add_cos_sq]
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]
    ring
  linarith [q20]

 lemma part4b_pinched_counterexample (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) :
    (∀ θ : ℝ, HasDerivAt (pinchedCurve ε) (pinchedCurveDeriv ε θ) θ) ∧
    (∀ θ : ℝ, HasDerivAt (pinchedCurveDeriv ε) (pinchedCurveDeriv2 ε θ) θ) ∧
    Set.InjOn (pinchedCurve ε) (Ico (-π) π) ∧
    (∀ θ φ : ℝ, ‖pinchedCurve ε θ - pinchedCurve ε φ‖ ≤ 4) ∧
    (∀ θ : ℝ, 1 / 3 ≤ ‖pinchedCurveDeriv ε θ‖ ∧ ‖pinchedCurveDeriv ε θ‖ ≤ 3) ∧
    (∀ θ : ℝ, ‖pinchedCurveDeriv2 ε θ‖ ≤ 15) ∧
    curveL2Sq (fun θ => ‖pinchedCurveDeriv ε θ‖) (fun θ => (Real.sin θ : ℂ)) ≤ 3 * π ∧
    curveH1Sq (fun θ => ‖pinchedCurveDeriv ε θ‖) (fun θ => (Real.sin θ : ℂ))
      (fun θ => (Real.cos θ : ℂ)) ≤ 6 * π ∧
    (2 / 153 : ℝ) * ε ^ (-1 / 2 : ℝ) ≤
      curveGagliardoSq (pinchedCurve ε) (fun θ => ‖pinchedCurveDeriv ε θ‖)
        (fun θ => (Real.sin θ : ℂ)) := by
  have q23 : -π ≤ π := by linarith [Real.pi_pos]
  let J : ℝ → ℝ := fun θ => ‖pinchedCurveDeriv ε θ‖
  have q24 : Continuous J := by
    have h1 : Continuous (pinchedCurveDeriv ε) := by unfold pinchedCurveDeriv; fun_prop
    exact h1.norm
  have hγ_cont : Continuous (pinchedCurve ε) := by unfold pinchedCurve; fun_prop
  have q22 : ∀ θ : ℝ, 1 / 3 ≤ J θ ∧ J θ ≤ 3 := fun θ => q18 hε0 hε1 θ
  -- Diameter bound ≤ 4
  have hdiam : ∀ θ φ : ℝ, ‖pinchedCurve ε θ - pinchedCurve ε φ‖ ≤ 4 := by
    intro θ φ
    have hpt : ∀ t : ℝ, ‖pinchedCurve ε t‖ ≤ 2 := fun t => by
      have hsq : ‖pinchedCurve ε t‖ ^ 2 ≤ 2 ^ 2 := by
        rw [← normSq_eq_norm_sq, normSq_apply]
        simp only [pinchedCurve, add_re, ofReal_re, mul_re, I_re,
          mul_zero, ofReal_im, I_im, mul_one, sub_zero, add_zero, add_im,
          mul_im, zero_add]
        have hc2 : Real.cos t ^ 2 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq t, sq_nonneg (Real.sin t)]
        have hs2 : Real.sin t ^ 2 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq t, sq_nonneg (Real.cos t)]
        have hf : (ε + Real.cos t ^ 2) ^ 2 ≤ (5 / 4 : ℝ) ^ 2 := by
          have : 0 ≤ ε + Real.cos t ^ 2 := by positivity
          have : ε + Real.cos t ^ 2 ≤ 5 / 4 := by linarith
          nlinarith
        nlinarith [sq_nonneg (Real.sin t), sq_nonneg (ε + Real.cos t ^ 2)]
      have h := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by norm_num)] at h
    exact (norm_sub_le _ _).trans (by linarith [hpt θ, hpt φ])
  -- Second derivative bound ≤ 15
  have hd2 : ∀ θ : ℝ, ‖pinchedCurveDeriv2 ε θ‖ ≤ 15 := by
    intro θ
    unfold pinchedCurveDeriv2
    calc ‖((-Real.cos θ : ℝ) : ℂ) +
            ((-Real.sin θ * (ε + 7 * Real.cos θ ^ 2 - 2 * Real.sin θ ^ 2) : ℝ) : ℂ) * I‖
        ≤ ‖((-Real.cos θ : ℝ) : ℂ)‖ +
          ‖((-Real.sin θ * (ε + 7 * Real.cos θ ^ 2 - 2 * Real.sin θ ^ 2) : ℝ) : ℂ) * I‖ :=
          norm_add_le _ _
      _ = |Real.cos θ| + |Real.sin θ| * |ε + 7 * Real.cos θ ^ 2 - 2 * Real.sin θ ^ 2| := by
          rw [norm_mul, norm_I, mul_one, norm_real, norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs, abs_neg, abs_mul, abs_neg]
      _ ≤ 1 + 1 * 10 := by
          refine add_le_add (Real.abs_cos_le_one θ) ?_
          have hc2 : Real.cos θ ^ 2 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq θ, sq_nonneg (Real.sin θ)]
          have hs2 : Real.sin θ ^ 2 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq θ, sq_nonneg (Real.cos θ)]
          have habs : |ε + 7 * Real.cos θ ^ 2 - 2 * Real.sin θ ^ 2| ≤ 10 :=
            abs_le.mpr ⟨by linarith [sq_nonneg (Real.cos θ)], by linarith [sq_nonneg (Real.sin θ)]⟩
          exact mul_le_mul (Real.abs_sin_le_one θ) habs (abs_nonneg _) zero_le_one
      _ ≤ 15 := by norm_num
  -- L2 bound ≤ 3π
  have hL2 : curveL2Sq J (fun θ => (Real.sin θ : ℂ)) ≤ 3 * π := by
    unfold curveL2Sq
    calc ∫ θ in (-π)..Real.pi, ‖(Real.sin θ : ℂ)‖ ^ 2 * J θ
        ≤ ∫ θ in (-π)..Real.pi, 3 * Real.sin θ ^ 2 := by
          refine intervalIntegral.integral_mono_on q23
            (((continuous_ofReal.comp Real.continuous_sin).norm.pow 2 |>.mul q24).intervalIntegrable _ _)
            ((continuous_const.mul (Real.continuous_sin.pow 2)).intervalIntegrable _ _) fun θ _ => ?_
          rw [norm_real, Real.norm_eq_abs, sq_abs, mul_comm 3]
          exact mul_le_mul_of_nonneg_left (q22 θ).2 (sq_nonneg _)
      _ = 3 * π := by rw [intervalIntegral.integral_const_mul, q20]
  -- H1 bound ≤ 6π
  have hH1 : curveH1Sq J (fun θ => (Real.sin θ : ℂ)) (fun θ => (Real.cos θ : ℂ)) ≤ 6 * π := by
    unfold curveH1Sq
    have hi_lhs : IntervalIntegrable
        (fun θ => (‖(Real.sin θ : ℂ)‖ ^ 2 + ‖(Real.cos θ : ℂ)‖ ^ 2 / (J θ) ^ 2) * J θ)
        volume (-π) π := by
      refine ContinuousOn.intervalIntegrable ?_
      refine ((((continuous_ofReal.comp Real.continuous_sin).norm.pow 2).continuousOn).add
        ((((continuous_ofReal.comp Real.continuous_cos).norm.pow 2).continuousOn).div
          (q24.pow 2).continuousOn fun θ _ => pow_ne_zero 2 (by linarith [(q22 θ).1]))).mul
        q24.continuousOn
    calc ∫ θ in (-π)..Real.pi, (‖(Real.sin θ : ℂ)‖ ^ 2 + ‖(Real.cos θ : ℂ)‖ ^ 2 / (J θ) ^ 2) * J θ
        ≤ ∫ θ in (-π)..Real.pi, (3 * Real.sin θ ^ 2 + 3 * Real.cos θ ^ 2) := by
          refine intervalIntegral.integral_mono_on q23 hi_lhs
            (((continuous_const.mul (Real.continuous_sin.pow 2)).add
              (continuous_const.mul (Real.continuous_cos.pow 2))).intervalIntegrable _ _) fun θ _ => ?_
          have hJpos : 0 < J θ := by linarith [(q22 θ).1]
          have hJinv : (J θ)⁻¹ ≤ 3 := by
            rw [inv_le_comm₀ hJpos (by norm_num)]
            simpa only [one_div] using (q22 θ).1
          rw [norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
          have hrew : (Real.sin θ ^ 2 + Real.cos θ ^ 2 / (J θ) ^ 2) * J θ =
              Real.sin θ ^ 2 * J θ + Real.cos θ ^ 2 * (J θ)⁻¹ := by field_simp [hJpos.ne']
          rw [hrew]
          exact add_le_add
            (by rw [mul_comm 3]; exact mul_le_mul_of_nonneg_left (q22 θ).2 (sq_nonneg _))
            (by rw [mul_comm 3]; exact mul_le_mul_of_nonneg_left hJinv (sq_nonneg _))
      _ = 6 * π := by
          rw [intervalIntegral.integral_add
            ((by fun_prop : Continuous fun θ : ℝ => 3 * Real.sin θ ^ 2).intervalIntegrable _ _)
            ((by fun_prop : Continuous fun θ : ℝ => 3 * Real.cos θ ^ 2).intervalIntegrable _ _),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
            q20, q21]
          ring
  -- Gagliardo lower bound ≥ (2 / 153) * ε^(-1/2)
  have hGag : (2 / 153 : ℝ) * ε ^ (-1 / 2 : ℝ) ≤
      curveGagliardoSq (pinchedCurve ε) J (fun θ => (Real.sin θ : ℂ)) := by
    let K : ℝ → ℝ → ℝ := fun θ φ =>
      (‖(Real.sin θ : ℂ) - (Real.sin φ : ℂ)‖ ^ 2 / ‖pinchedCurve ε θ - pinchedCurve ε φ‖ ^ 2) * J φ
    have hK_nn : ∀ θ φ : ℝ, 0 ≤ K θ φ := fun θ φ =>
      mul_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _)) (by linarith [(q22 φ).1])
    have hK_bdd : ∀ θ φ : ℝ, K θ φ ≤ (5 / ε ^ 2) * 3 := fun θ φ =>
      mul_le_mul (q19 hε0 θ φ) (q22 φ).2
        (by linarith [(q22 φ).1]) (by positivity)
    have hK_int : ∀ θ a b : ℝ, IntervalIntegrable (fun φ => K θ φ) volume a b := by
      intro θ a b
      have hmeas : Measurable (fun φ => K θ φ) := by
        have h1 : Measurable (fun φ => ‖(Real.sin θ : ℂ) - (Real.sin φ : ℂ)‖ ^ 2) :=
          ((continuous_const.sub (continuous_ofReal.comp Real.continuous_sin)).norm.pow 2).measurable
        have h2 : Measurable (fun φ => ‖pinchedCurve ε θ - pinchedCurve ε φ‖ ^ 2) :=
          ((continuous_const.sub hγ_cont).norm.pow 2).measurable
        exact (h1.div h2).mul q24.measurable
      have hdom : IntervalIntegrable (fun _ : ℝ => (5 / ε ^ 2) * 3) volume a b := intervalIntegrable_const
      rw [intervalIntegrable_iff] at hdom ⊢
      refine hdom.mono' hmeas.aestronglyMeasurable ?_
      filter_upwards with φ
      rw [Real.norm_eq_abs, abs_of_nonneg (hK_nn θ φ)]
      exact hK_bdd θ φ
    have houter_int : ∀ a b : ℝ, IntervalIntegrable (fun θ => (∫ φ in (-π)..Real.pi, K θ φ) * J θ)
        volume a b := by
      intro a b
      have hmeas2 : Measurable (fun p : ℝ × ℝ => K p.1 p.2) := by
        have h1 : Measurable (fun p : ℝ × ℝ => ‖(Real.sin p.1 : ℂ) - (Real.sin p.2 : ℂ)‖ ^ 2) :=
          (((continuous_ofReal.comp (Real.continuous_sin.comp continuous_fst)).sub
            (continuous_ofReal.comp (Real.continuous_sin.comp continuous_snd))).norm.pow 2).measurable
        have h2 : Measurable (fun p : ℝ × ℝ => ‖pinchedCurve ε p.1 - pinchedCurve ε p.2‖ ^ 2) :=
          (((hγ_cont.comp continuous_fst).sub (hγ_cont.comp continuous_snd)).norm.pow 2).measurable
        exact (h1.div h2).mul (q24.comp continuous_snd).measurable
      have hmeas_int : StronglyMeasurable (fun θ : ℝ => ∫ φ in Ioc (-π) π, K θ φ) :=
        hmeas2.stronglyMeasurable.integral_prod_right'
      have hmeas_outer : StronglyMeasurable (fun θ : ℝ => (∫ φ in (-π)..Real.pi, K θ φ) * J θ) := by
        simp_rw [intervalIntegral.integral_of_le q23]
        exact hmeas_int.mul q24.stronglyMeasurable
      have hdom : IntervalIntegrable (fun _ : ℝ => ((5 / ε ^ 2) * 3 * (2 * π)) * 3) volume a b :=
        intervalIntegrable_const
      rw [intervalIntegrable_iff] at hdom ⊢
      refine hdom.mono' hmeas_outer.aestronglyMeasurable ?_
      filter_upwards with θ
      have hi_nn : 0 ≤ ∫ φ in (-π)..Real.pi, K θ φ :=
        intervalIntegral.integral_nonneg q23 fun φ _ => hK_nn θ φ
      have hi_le : ∫ φ in (-π)..Real.pi, K θ φ ≤ (5 / ε ^ 2) * 3 * (2 * π) := by
        calc ∫ φ in (-π)..Real.pi, K θ φ
            ≤ ∫ _φ in (-π)..Real.pi, (5 / ε ^ 2) * 3 :=
              intervalIntegral.integral_mono_on q23 (hK_int θ _ _) intervalIntegrable_const
                fun φ _ => hK_bdd θ φ
          _ = (5 / ε ^ 2) * 3 * (2 * π) := by
              rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hi_nn (by linarith [(q22 θ).1]))]
      exact mul_le_mul hi_le (q22 θ).2 (by linarith [(q22 θ).1]) (by positivity)
    -- Subinterval lower bound helper: for a ≤ c ≤ d ≤ b and f ≥ 0, ∫_c^d f ≤ ∫_a^b f
    have hint_sub_le : ∀ (f : ℝ → ℝ) (a c d b : ℝ), a ≤ c → c ≤ d → d ≤ b →
        (∀ x ∈ Icc a b, 0 ≤ f x) →
        (∀ x y : ℝ, IntervalIntegrable f volume x y) →
        ∫ x in c..d, f x ≤ ∫ x in a..b, f x := by
      intro f a c d b hac hcd hdb hf_nn hf_int
      have h1 := intervalIntegral.integral_add_adjacent_intervals (hf_int a c) (hf_int c b)
      have h2 := intervalIntegral.integral_add_adjacent_intervals (hf_int c d) (hf_int d b)
      have hnn1 : 0 ≤ ∫ x in a..c, f x :=
        intervalIntegral.integral_nonneg hac fun x hx => hf_nn x ⟨hx.1, hx.2.trans (hcd.trans hdb)⟩
      have hnn2 : 0 ≤ ∫ x in d..b, f x :=
        intervalIntegral.integral_nonneg hdb fun x hx => hf_nn x ⟨(hac.trans hcd).trans hx.1, hx.2⟩
      linarith
    -- Define the pinching strip parameters
    let δ : ℝ := Real.sqrt ε / 2
    have hsqε : Real.sqrt ε ≤ 1 / 2 := by
      have := Real.sqrt_le_sqrt hε1
      have h14 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      linarith
    have hδ_pos : 0 < δ := div_pos (Real.sqrt_pos.mpr hε0) two_pos
    have hδ_le : δ ≤ 1 / 4 := by dsimp only [δ]; linarith
    have hε_le_sq : ε ≤ Real.sqrt ε / 2 := by
      have : ε = Real.sqrt ε * Real.sqrt ε := (Real.mul_self_sqrt hε0.le).symm
      nlinarith [Real.sqrt_pos.mpr hε0]
    -- Pointwise lower bound on the strip: θ = π/2 + s with |s| ≤ δ, φ = -π/2 + t with |t + s| ≤ ε
    have hstrip_inner : ∀ θ ∈ Icc (π / 2 - δ) (π / 2 + δ),
        (2 / (51 * ε)) ≤ ∫ φ in (-π)..Real.pi, K θ φ := by
      intro θ hθ
      let s : ℝ := θ - π / 2
      have hs_abs : |s| ≤ δ := abs_le.mpr ⟨by dsimp only [s]; linarith [hθ.1], by dsimp only [s]; linarith [hθ.2]⟩
      have hθ_eq : θ = π / 2 + s := by dsimp only [s]; ring
      let c_lo : ℝ := -π / 2 - s - ε
      let c_hi : ℝ := -π / 2 - s + ε
      have hc1 : -π ≤ c_lo := by dsimp only [c_lo]; linarith [Real.pi_gt_three, (abs_le.mp hs_abs).2]
      have hc2 : c_lo ≤ c_hi := by dsimp only [c_lo, c_hi]; linarith
      have hc3 : c_hi < π := by dsimp only [c_hi]; linarith [Real.pi_gt_three, (abs_le.mp hs_abs).1]
      have hpt : ∀ φ ∈ Icc c_lo c_hi, (1 / (51 * ε ^ 2)) ≤ K θ φ := by
        intro φ hφ
        let t : ℝ := φ + π / 2
        have hφ_eq : φ = -π / 2 + t := by dsimp only [t]; ring
        have hts : |t + s| ≤ ε := abs_le.mpr ⟨by dsimp only [t, c_lo] at hφ ⊢; linarith [hφ.1],
          by dsimp only [t, c_hi] at hφ ⊢; linarith [hφ.2]⟩
        have ht_abs : |t| ≤ Real.sqrt ε := by
          have htri : |t| ≤ |t + s| + |s| := by
            simpa [add_sub_cancel_right] using abs_sub (t + s) s
          have hδ_eq : δ = Real.sqrt ε / 2 := rfl
          linarith
        have hs_sq : s ^ 2 ≤ ε := by
          have h1 : s ^ 2 ≤ δ ^ 2 := by rw [← sq_abs s]; exact pow_le_pow_left₀ (abs_nonneg s) hs_abs 2
          have h2 : δ ^ 2 = ε / 4 := by dsimp only [δ]; rw [div_pow, Real.sq_sqrt hε0.le]; norm_num
          linarith
        have ht_sq : t ^ 2 ≤ ε := by
          have h1 : t ^ 2 ≤ Real.sqrt ε ^ 2 := by rw [← sq_abs t]; exact pow_le_pow_left₀ (abs_nonneg t) ht_abs 2
          rwa [Real.sq_sqrt hε0.le] at h1
        -- Lower bound on |sin θ - sin φ| ≥ 1
        have hsin_diff : 1 ≤ ‖(Real.sin θ : ℂ) - (Real.sin φ : ℂ)‖ ^ 2 := by
          rw [← ofReal_sub, norm_real, Real.norm_eq_abs, sq_abs]
          have hsinθ : Real.sin θ = Real.cos s := by rw [hθ_eq, add_comm, Real.sin_add_pi_div_two]
          have hsinφ : Real.sin φ = -Real.cos t := by
            rw [hφ_eq, show -π / 2 + t = t - π / 2 by ring, Real.sin_sub_pi_div_two]
          have hcos_ge : ∀ u : ℝ, |u| ≤ 1 / 2 → 1 / 2 ≤ Real.cos u := fun u hu => by
            have h1 := Real.one_sub_sq_div_two_le_cos (x := u)
            have h2 : u ^ 2 ≤ 1 / 4 := by
              rw [← sq_abs u]
              have := pow_le_pow_left₀ (abs_nonneg u) hu 2
              linarith
            linarith
          have hcs : 1 / 2 ≤ Real.cos s := hcos_ge s (by linarith)
          have hct : 1 / 2 ≤ Real.cos t := hcos_ge t (by linarith)
          rw [hsinθ, hsinφ, sub_neg_eq_add]
          nlinarith
        -- Upper bound on ‖pinchedCurve ε θ - pinchedCurve ε φ‖² ≤ 17 ε²
        have hdist_sq : ‖pinchedCurve ε θ - pinchedCurve ε φ‖ ^ 2 ≤ 17 * ε ^ 2 := by
          rw [← normSq_eq_norm_sq, normSq_apply]
          simp only [pinchedCurve, sub_re, add_re, ofReal_re, mul_re,
            I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero, add_zero,
            sub_im, add_im, mul_im, zero_add]
          have hcosθ : Real.cos θ = -Real.sin s := by rw [hθ_eq, add_comm, Real.cos_add_pi_div_two]
          have hcosφ : Real.cos φ = Real.sin t := by
            rw [hφ_eq, show -π / 2 + t = t - π / 2 by ring, Real.cos_sub_pi_div_two]
          have hre_bd : |Real.cos θ - Real.cos φ| ≤ ε := by
            rw [hcosθ, hcosφ, show -Real.sin s - Real.sin t = -(Real.sin s + Real.sin t) by ring,
              abs_neg, Real.sin_add_sin, abs_mul, abs_mul, abs_two]
            have h1 : |Real.sin ((s + t) / 2)| ≤ |(s + t) / 2| := Real.abs_sin_le_abs
            have h2 : |Real.cos ((s - t) / 2)| ≤ 1 := Real.abs_cos_le_one _
            have h3 : 2 * |(s + t) / 2| = |t + s| := by
              rw [abs_div, abs_two, mul_div_cancel₀ _ two_ne_zero, add_comm]
            calc 2 * |Real.sin ((s + t) / 2)| * |Real.cos ((s - t) / 2)|
                ≤ 2 * |(s + t) / 2| * 1 :=
                  mul_le_mul (mul_le_mul_of_nonneg_left h1 zero_le_two) h2 (abs_nonneg _) (by positivity)
              _ = |t + s| := by rw [mul_one, h3]
              _ ≤ ε := hts
          have him_bd : |Real.sin θ * (ε + Real.cos θ ^ 2) - Real.sin φ * (ε + Real.cos φ ^ 2)| ≤ 4 * ε := by
            have hcθ2 : Real.cos θ ^ 2 ≤ ε := by
              rw [hcosθ, neg_sq]
              have h1 : Real.sin s ^ 2 ≤ s ^ 2 := by
                rw [← sq_abs (Real.sin s), ← sq_abs s]
                exact pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
              linarith
            have hcφ2 : Real.cos φ ^ 2 ≤ ε := by
              rw [hcosφ]
              have h1 : Real.sin t ^ 2 ≤ t ^ 2 := by
                rw [← sq_abs (Real.sin t), ← sq_abs t]
                exact pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
              linarith
            have hp1 : 0 < ε + Real.cos θ ^ 2 := add_pos_of_pos_of_nonneg hε0 (sq_nonneg _)
            have hp2 : 0 < ε + Real.cos φ ^ 2 := add_pos_of_pos_of_nonneg hε0 (sq_nonneg _)
            calc |Real.sin θ * (ε + Real.cos θ ^ 2) - Real.sin φ * (ε + Real.cos φ ^ 2)|
                ≤ |Real.sin θ * (ε + Real.cos θ ^ 2)| + |Real.sin φ * (ε + Real.cos φ ^ 2)| := abs_sub _ _
              _ = |Real.sin θ| * (ε + Real.cos θ ^ 2) + |Real.sin φ| * (ε + Real.cos φ ^ 2) := by
                  rw [abs_mul, abs_mul, abs_of_pos hp1, abs_of_pos hp2]
              _ ≤ 1 * (2 * ε) + 1 * (2 * ε) :=
                  add_le_add (mul_le_mul (Real.abs_sin_le_one θ) (by linarith) hp1.le zero_le_one)
                    (mul_le_mul (Real.abs_sin_le_one φ) (by linarith) hp2.le zero_le_one)
              _ = 4 * ε := by ring
          have hre_sq : (Real.cos θ - Real.cos φ) ^ 2 ≤ ε ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hre_bd 2
          have him_sq : (Real.sin θ * (ε + Real.cos θ ^ 2) - Real.sin φ * (ε + Real.cos φ ^ 2)) ^ 2 ≤
              (4 * ε) ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) him_bd 2
          nlinarith
        have hdist_pos : 0 < ‖pinchedCurve ε θ - pinchedCurve ε φ‖ ^ 2 := by
          have hne : pinchedCurve ε θ ≠ pinchedCurve ε φ := by
            intro heq
            have hθ_ico : θ ∈ Ico (-π) π := ⟨by linarith [Real.pi_gt_three, hθ.1], by linarith [Real.pi_gt_three, hθ.2]⟩
            have hφ_ico : φ ∈ Ico (-π) π := ⟨hc1.trans hφ.1, hφ.2.trans_lt hc3⟩
            have hEq := q17 hε0 hθ_ico hφ_ico heq
            have hφ_hi : φ ≤ -π / 2 + 1 / 2 := by
              have : φ ≤ -π / 2 - s + ε := hφ.2
              linarith [(abs_le.mp hs_abs).1]
            linarith [Real.pi_gt_three, hθ.1]
          exact sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
        have hquot : 1 / (17 * ε ^ 2) ≤
            ‖(Real.sin θ : ℂ) - (Real.sin φ : ℂ)‖ ^ 2 / ‖pinchedCurve ε θ - pinchedCurve ε φ‖ ^ 2 :=
          div_le_div₀ (by positivity) hsin_diff hdist_pos hdist_sq
        calc 1 / (51 * ε ^ 2) = (1 / (17 * ε ^ 2)) * (1 / 3) := by ring
          _ ≤ K θ φ := mul_le_mul hquot (q22 φ).1 (by norm_num) (by positivity)
      calc 2 / (51 * ε)
          = ∫ _φ in c_lo..c_hi, (1 / (51 * ε ^ 2)) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]
            have hlen : c_hi - c_lo = 2 * ε := by simp only [c_hi, c_lo]; ring
            rw [hlen]; field_simp [hε0.ne']
        _ ≤ ∫ φ in c_lo..c_hi, K θ φ :=
            intervalIntegral.integral_mono_on hc2 intervalIntegrable_const (hK_int θ _ _) hpt
        _ ≤ ∫ φ in (-π)..Real.pi, K θ φ :=
            hint_sub_le (K θ) (-π) c_lo c_hi π hc1 hc2 hc3.le (fun φ _ => hK_nn θ φ) (hK_int θ)
    -- Integrate the outer integral over [π/2 - δ, π/2 + δ] ⊆ [-π, π]
    have hd1 : -π ≤ π / 2 - δ := by linarith [Real.pi_gt_three]
    have hd2 : π / 2 - δ ≤ π / 2 + δ := by linarith
    have hd3 : π / 2 + δ ≤ π := by linarith [Real.pi_gt_three]
    have hpow : ε ^ (-1 / 2 : ℝ) = 1 / Real.sqrt ε := by
      rw [Real.sqrt_eq_rpow, show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg hε0.le, ← one_div]
    unfold curveGagliardoSq
    calc (2 / 153 : ℝ) * ε ^ (-1 / 2 : ℝ)
        = (2 / (51 * ε)) * (1 / 3) * (2 * δ) := by
          rw [hpow]
          have hsq : Real.sqrt ε * Real.sqrt ε = ε := Real.mul_self_sqrt hε0.le
          have hs_ne : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε0).ne'
          simp only [δ]
          field_simp [hε0.ne', hs_ne]
          nlinarith [hsq]
      _ = ∫ _θ in (π / 2 - δ)..(π / 2 + δ), ((2 / (51 * ε)) * (1 / 3)) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
          have : π / 2 + δ - (π / 2 - δ) = 2 * δ := by ring
          rw [this]; ring
      _ ≤ ∫ θ in (π / 2 - δ)..(π / 2 + δ), (∫ φ in (-π)..Real.pi, K θ φ) * J θ := by
          refine intervalIntegral.integral_mono_on hd2 intervalIntegrable_const (houter_int _ _) fun θ hθ => ?_
          exact mul_le_mul (hstrip_inner θ hθ) (q22 θ).1 (by norm_num)
            (intervalIntegral.integral_nonneg q23 fun φ _ => hK_nn θ φ)
      _ ≤ ∫ θ in (-π)..Real.pi, (∫ φ in (-π)..Real.pi, K θ φ) * J θ := by
          refine hint_sub_le _ (-π) (π / 2 - δ) (π / 2 + δ) π hd1 hd2 hd3
            (fun θ _ => mul_nonneg (intervalIntegral.integral_nonneg q23 fun φ _ => hK_nn θ φ)
              (by linarith [(q22 θ).1])) houter_int
  exact ⟨q15 ε, q16 ε, q17 hε0,
    hdiam, q22, hd2, hL2, hH1, hGag⟩

end OMA.P_mo_196362

theorem OMA.solution : type_of% @OMA.S_mo_196362.main :=
  ⟨OMA.P_mo_196362.part1_universal,
   OMA.P_mo_196362.part2_circle_diagonalization,
   OMA.P_mo_196362.part3_sharp_equiv,
   OMA.P_mo_196362.part3_sharp_upper,
   OMA.P_mo_196362.part3_sharp_lower,
   OMA.P_mo_196362.part3_high_freq_limit,
   OMA.P_mo_196362.part4a_geometric_distortion,
   OMA.P_mo_196362.part4b_pinched_counterexample⟩
