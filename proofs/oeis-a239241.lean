import OMAStatements.S_oeis_a239241

namespace OMA.S_oeis_a239241

open Asymptotics Filter Topology MeasureTheory
open scoped BigOperators

/-! ### Section 1: Finite-product Fourier representation of `a n` -/

private noncomputable def P (n : ℕ) (q z : ℂ) : ℂ :=
  ∏ k ∈ Finset.Icc 1 (2 * n), (1 + (if Odd k then z else z⁻¹) * q ^ k)

private def oddCount (S : Finset ℕ) : ℕ := (S.filter Odd).card
private def evenCount (S : Finset ℕ) : ℕ := (S.filter Even).card

private lemma a_eq_powerset_card (n : ℕ) :
    a n = ((Finset.Icc 1 (2 * n)).powerset.filter (fun S =>
      (∑ k ∈ S, k) = n ∧ oddCount S = evenCount S)).card := by
  unfold a oddCount evenCount
  refine Finset.card_bij (fun p _ => p.parts.toFinset) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rcases hp with ⟨hnodup, hcard⟩
    simp only [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨?_, ?_, ?_⟩
    · intro k hk
      rw [Multiset.mem_toFinset] at hk
      have hpos : 0 < k := p.parts_pos hk
      have hsum := p.parts_sum
      have hle : k ≤ p.parts.sum := Multiset.le_sum_of_mem hk
      exact Finset.mem_Icc.mpr ⟨hpos, by omega⟩
    · have hsum : p.parts.toFinset.val.sum = p.parts.sum := by
        rw [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnodup]
      simpa [Finset.sum] using hsum.trans p.parts_sum
    · have h1 : (p.parts.toFinset.filter Odd).val = p.parts.filter Odd := by
        rw [Finset.filter_val, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnodup]
      have h2 : (p.parts.toFinset.filter Even).val = p.parts.filter Even := by
        rw [Finset.filter_val, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnodup]
      change (p.parts.toFinset.filter Odd).val.card = (p.parts.toFinset.filter Even).val.card
      rw [h1, h2]
      exact hcard
  · intro p₁ hp₁ p₂ hp₂ hEq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    ext
    have h1 : p₁.parts.toFinset.val = p₁.parts := by
      rw [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hp₁.1]
    have h2 : p₂.parts.toFinset.val = p₂.parts := by
      rw [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hp₂.1]
    rw [← h1, ← h2, hEq]
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_powerset] at hS
    rcases hS with ⟨hsub, hsum, hcard⟩
    refine ⟨⟨S.val, ?_, ?_⟩, ?_, ?_⟩
    · intro k hk
      have hk' : k ∈ S := hk
      exact (Finset.mem_Icc.mp (hsub hk')).1
    · have hsum' : S.val.sum = ∑ k ∈ S, k := by
        change S.val.sum = (S.val.map id).sum
        simp
      rw [hsum']; exact hsum
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨S.nodup, ?_⟩
      have h1 : (S.filter Odd).val = S.val.filter Odd := Finset.filter_val _ _
      have h2 : (S.filter Even).val = S.val.filter Even := Finset.filter_val _ _
      change (S.val.filter Odd).card = (S.val.filter Even).card
      rw [← h1, ← h2]
      exact hcard
    · ext k
      exact Multiset.mem_toFinset

private lemma integral_exp_int_mul_I (m : ℤ) :
    ∫ t in (-Real.pi)..Real.pi, Complex.exp (Complex.I * (m : ℂ) * (t : ℂ)) =
      if m = 0 then (2 * Real.pi : ℂ) else 0 := by
  by_cases hm : m = 0
  · subst hm
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, ↓reduceIte]
    rw [intervalIntegral.integral_const, Complex.real_smul, mul_one]
    push_cast
    ring
  · simp only [hm, ↓reduceIte]
    have hmC : (m : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hm
    have hIm : Complex.I * (m : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero hmC
    let F : ℝ → ℂ := fun t => Complex.exp (Complex.I * (m : ℂ) * (t : ℂ)) / (Complex.I * (m : ℂ))
    have hderiv : ∀ t ∈ Set.uIcc (-Real.pi) Real.pi,
        HasDerivAt F (Complex.exp (Complex.I * (m : ℂ) * (t : ℂ))) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ => Complex.I * (m : ℂ) * (x : ℂ)) (Complex.I * (m : ℂ)) t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (Complex.I * (m : ℂ))
      have h2 := h1.cexp.div_const (Complex.I * (m : ℂ))
      simpa [F, mul_div_cancel_right₀ _ hIm] using h2
    have hint : IntervalIntegrable (fun t : ℝ => Complex.exp (Complex.I * (m : ℂ) * (t : ℂ)))
        volume (-Real.pi) Real.pi := by
      refine Continuous.intervalIntegrable ?_ _ _
      exact Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hdiff : Complex.exp (Complex.I * (m : ℂ) * (Real.pi : ℂ)) =
        Complex.exp (Complex.I * (m : ℂ) * ((-Real.pi : ℝ) : ℂ)) := by
      rw [← sub_eq_zero]
      have hper : Complex.I * (m : ℂ) * (Real.pi : ℂ) =
          Complex.I * (m : ℂ) * ((-Real.pi : ℝ) : ℂ) + (m : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [hper, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, sub_self]
    simp [F, hdiff]

private lemma P_expand (n : ℕ) (ε θ φ : ℝ) :
    P n (Complex.exp (-(ε : ℂ) + Complex.I * (θ : ℂ))) (Complex.exp (Complex.I * (φ : ℂ))) *
        Complex.exp ((n : ℂ) * ((ε : ℂ) - Complex.I * (θ : ℂ))) =
      ∑ S ∈ (Finset.Icc 1 (2 * n)).powerset,
        Complex.exp (((n : ℤ) - ((∑ k ∈ S, k : ℕ) : ℤ) : ℂ) * (ε : ℂ)) *
        Complex.exp (Complex.I * ((((∑ k ∈ S, k : ℕ) : ℤ) - (n : ℤ) : ℤ) : ℂ) * (θ : ℂ)) *
        Complex.exp (Complex.I * (((oddCount S : ℤ) - (evenCount S : ℤ) : ℤ) : ℂ) * (φ : ℂ)) := by
  unfold P
  rw [Finset.prod_one_add, Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro S _
  have hprod : ∏ k ∈ S,
      (if Odd k then Complex.exp (Complex.I * (φ : ℂ)) else (Complex.exp (Complex.I * (φ : ℂ)))⁻¹) *
        (Complex.exp (-(ε : ℂ) + Complex.I * (θ : ℂ))) ^ k =
      Complex.exp (Complex.I * (((oddCount S : ℤ) - (evenCount S : ℤ) : ℤ) : ℂ) * (φ : ℂ)) *
        Complex.exp (((∑ k ∈ S, k : ℕ) : ℂ) * (-(ε : ℂ) + Complex.I * (θ : ℂ))) := by
    rw [Finset.prod_mul_distrib]
    congr 1
    · have h1 : ∀ k ∈ S,
          (if Odd k then Complex.exp (Complex.I * (φ : ℂ)) else (Complex.exp (Complex.I * (φ : ℂ)))⁻¹) =
          Complex.exp ((if Odd k then (1 : ℂ) else -1) * (Complex.I * (φ : ℂ))) := by
        intro k _
        split_ifs <;> simp [Complex.exp_neg]
      rw [Finset.prod_congr rfl h1, ← Complex.exp_sum, ← Finset.sum_mul]
      congr 1
      have hsplit : ∑ k ∈ S, (if Odd k then (1 : ℂ) else -1) =
          ((oddCount S : ℤ) - (evenCount S : ℤ) : ℂ) := by
        have heq : ∑ k ∈ S, (if Odd k then (1 : ℂ) else -1) =
            ∑ k ∈ S.filter Odd, (1 : ℂ) + ∑ k ∈ S.filter (fun k => ¬ Odd k), (-1 : ℂ) := by
          rw [← Finset.sum_filter_add_sum_filter_not S Odd]
          congr 1
          · exact Finset.sum_congr rfl fun k hk => by simp [(Finset.mem_filter.mp hk).2]
          · exact Finset.sum_congr rfl fun k hk => by simp [(Finset.mem_filter.mp hk).2]
        rw [heq]
        have hnot : S.filter (fun k => ¬ Odd k) = S.filter Even := by
          ext k
          simp [Nat.not_odd_iff_even]
        rw [hnot, Finset.sum_const, Finset.sum_const]
        simp [oddCount, evenCount, sub_eq_add_neg]
      rw [hsplit]
      push_cast
      ring
    · have h2 : ∀ k ∈ S, (Complex.exp (-(ε : ℂ) + Complex.I * (θ : ℂ))) ^ k =
          Complex.exp ((k : ℂ) * (-(ε : ℂ) + Complex.I * (θ : ℂ))) := by
        intro k _
        rw [← Complex.exp_nat_mul]
      rw [Finset.prod_congr rfl h2, ← Complex.exp_sum, ← Finset.sum_mul]
      congr 1
      simp [Nat.cast_sum]
  rw [hprod]
  simp only [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma a_eq_double_integral (n : ℕ) (ε : ℝ) :
    ((a n : ℝ) : ℂ) =
      (1 / ((2 * Real.pi : ℂ) ^ 2)) *
        ∫ θ in (-Real.pi)..Real.pi,
          ∫ φ in (-Real.pi)..Real.pi,
            P n (Complex.exp (-(ε : ℂ) + Complex.I * (θ : ℂ))) (Complex.exp (Complex.I * (φ : ℂ))) *
              Complex.exp ((n : ℂ) * ((ε : ℂ) - Complex.I * (θ : ℂ))) := by
  have hinner : ∀ θ : ℝ,
      ∫ φ in (-Real.pi)..Real.pi,
        P n (Complex.exp (-(ε : ℂ) + Complex.I * (θ : ℂ))) (Complex.exp (Complex.I * (φ : ℂ))) *
          Complex.exp ((n : ℂ) * ((ε : ℂ) - Complex.I * (θ : ℂ))) =
      ∑ S ∈ (Finset.Icc 1 (2 * n)).powerset,
        Complex.exp (((n : ℤ) - ((∑ k ∈ S, k : ℕ) : ℤ) : ℂ) * (ε : ℂ)) *
        Complex.exp (Complex.I * ((((∑ k ∈ S, k : ℕ) : ℤ) - (n : ℤ) : ℤ) : ℂ) * (θ : ℂ)) *
        (if (oddCount S : ℤ) - (evenCount S : ℤ) = 0 then (2 * Real.pi : ℂ) else 0) := by
    intro θ
    simp_rw [P_expand]
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun S _ => ?_
      rw [intervalIntegral.integral_const_mul, integral_exp_int_mul_I]
    · intro S _
      refine Continuous.intervalIntegrable ?_ _ _
      exact continuous_const.mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  simp_rw [hinner]
  rw [intervalIntegral.integral_finsetSum]
  · have hsum :
        (∑ S ∈ (Finset.Icc 1 (2 * n)).powerset,
          ∫ θ in (-Real.pi)..Real.pi,
            Complex.exp (((n : ℤ) - ((∑ k ∈ S, k : ℕ) : ℤ) : ℂ) * (ε : ℂ)) *
            Complex.exp (Complex.I * ((((∑ k ∈ S, k : ℕ) : ℤ) - (n : ℤ) : ℤ) : ℂ) * (θ : ℂ)) *
            (if (oddCount S : ℤ) - (evenCount S : ℤ) = 0 then (2 * Real.pi : ℂ) else 0)) =
        ((a n : ℝ) : ℂ) * (2 * Real.pi : ℂ) ^ 2 := by
      have hterm : ∀ S ∈ (Finset.Icc 1 (2 * n)).powerset,
          (∫ θ in (-Real.pi)..Real.pi,
            Complex.exp (((n : ℤ) - ((∑ k ∈ S, k : ℕ) : ℤ) : ℂ) * (ε : ℂ)) *
            Complex.exp (Complex.I * ((((∑ k ∈ S, k : ℕ) : ℤ) - (n : ℤ) : ℤ) : ℂ) * (θ : ℂ)) *
            (if (oddCount S : ℤ) - (evenCount S : ℤ) = 0 then (2 * Real.pi : ℂ) else 0)) =
          if (∑ k ∈ S, k) = n ∧ oddCount S = evenCount S then (2 * Real.pi : ℂ) ^ 2 else 0 := by
        intro S _
        rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
          integral_exp_int_mul_I]
        by_cases h1 : (∑ k ∈ S, k) = n
        · by_cases h2 : oddCount S = evenCount S
          · have h1z : ((∑ k ∈ S, k : ℕ) : ℤ) - (n : ℤ) = 0 := by omega
            have h2z : (oddCount S : ℤ) - (evenCount S : ℤ) = 0 := by omega
            have h1c : ((n : ℤ) - ((∑ k ∈ S, k : ℕ) : ℤ) : ℂ) = 0 := by
              have : (n : ℤ) - ((∑ k ∈ S, k : ℕ) : ℤ) = 0 := by omega
              exact_mod_cast this
            rw [if_pos h1z, if_pos h2z, h1c]
            simp [h1, h2, sq]
          · have h2z : (oddCount S : ℤ) - (evenCount S : ℤ) ≠ 0 := by omega
            rw [if_neg h2z]
            simp [h2]
        · have h1z : ((∑ k ∈ S, k : ℕ) : ℤ) - (n : ℤ) ≠ 0 := by omega
          rw [if_neg h1z]
          simp [h1]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
        ← a_eq_powerset_card]
      simp
    rw [hsum]
    have hpi : (2 * Real.pi : ℂ) ^ 2 ≠ 0 := by
      exact pow_ne_zero 2 (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    field_simp [hpi]
  · intro S _
    refine Continuous.intervalIntegrable ?_ _ _
    exact (continuous_const.mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).mul
      continuous_const

/-! ### Section 2: Exact evaluation of `∫_0^∞ (log(1 + e^{-tw+iφ}) + log(1 + e^{-tw-iφ})) dt` -/

private lemma hasSum_alt_zeta_two :
    HasSum (fun m : ℕ => -((-1 : ℝ) ^ m) / ((m : ℝ) ^ 2)) (Real.pi ^ 2 / 12) := by
  let f : ℕ → ℝ := fun m => 1 / (m : ℝ) ^ 2
  have hz : HasSum f (Real.pi ^ 2 / 6) := hasSum_zeta_two
  have hsum : Summable f := hz.summable
  have h_even_fn : (fun k : ℕ => f (2 * k)) = (fun k : ℕ => (1 / 4 : ℝ) * f k) := by
    ext k
    simp only [f, Nat.cast_mul, Nat.cast_ofNat]
    by_cases hk : k = 0
    · subst hk; simp
    · have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
      field_simp [hk']
      ring
  have h_even : HasSum (fun k : ℕ => f (2 * k)) (Real.pi ^ 2 / 24) := by
    rw [h_even_fn]
    have h1 := hz.mul_left (1 / 4 : ℝ)
    have h2 : (1 / 4 : ℝ) * (Real.pi ^ 2 / 6) = Real.pi ^ 2 / 24 := by ring
    rwa [h2] at h1
  have h_odd_sum : Summable (fun k : ℕ => f (2 * k + 1)) :=
    hsum.comp_injective (fun a b h => by omega)
  have h_split : (∑' m : ℕ, f m) = (∑' k : ℕ, f (2 * k)) + (∑' k : ℕ, f (2 * k + 1)) :=
    (tsum_even_add_odd h_even.summable h_odd_sum).symm
  have h_odd_tsum : (∑' k : ℕ, f (2 * k + 1)) = Real.pi ^ 2 / 8 := by
    linarith [hz.tsum_eq, h_even.tsum_eq, h_split]
  let g : ℕ → ℝ := fun m => -((-1 : ℝ) ^ m) / ((m : ℝ) ^ 2)
  have halt_sum : Summable g := by
    refine Summable.of_norm_bounded (g := f) hsum fun m => ?_
    simp only [g, f, Real.norm_eq_abs, abs_div, abs_neg, abs_pow, abs_one, one_pow,
      abs_of_nonneg (sq_nonneg (m : ℝ))]
    exact le_rfl
  have halt_even : Summable (fun k : ℕ => g (2 * k)) :=
    halt_sum.comp_injective (fun a b h => by omega)
  have halt_odd : Summable (fun k : ℕ => g (2 * k + 1)) :=
    halt_sum.comp_injective (fun a b h => by omega)
  have h_alt_split := (tsum_even_add_odd halt_even halt_odd).symm
  have h1 : (∑' k : ℕ, g (2 * k)) = -(Real.pi ^ 2 / 24) := by
    have : (fun k : ℕ => g (2 * k)) = (fun k : ℕ => -f (2 * k)) := by
      ext k; simp [g, f, pow_mul, neg_div]
    rw [this, tsum_neg, h_even.tsum_eq]
  have h2 : (∑' k : ℕ, g (2 * k + 1)) = Real.pi ^ 2 / 8 := by
    have : (fun k : ℕ => g (2 * k + 1)) = (fun k : ℕ => f (2 * k + 1)) := by
      ext k; simp [g, f, pow_succ, pow_mul]
    rw [this, h_odd_tsum]
  have hval : (∑' m : ℕ, g m) = Real.pi ^ 2 / 12 := by
    rw [h_alt_split, h1, h2]; ring
  rw [← hval]
  exact halt_sum.hasSum

private lemma integral_Ioi_cexp_neg_mul {a : ℂ} (ha : 0 < a.re) :
    ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-(t : ℂ) * a) = a⁻¹ := by
  have ha0 : a ≠ 0 := by
    intro h; rw [h] at ha; simp at ha
  have hcont : ContinuousWithinAt (fun t : ℝ => -Complex.exp (-(t : ℂ) * a) / a) (Set.Ici 0) 0 :=
    ((Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.neg).mul continuous_const)).neg.div_const a).continuousWithinAt
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun x : ℝ => -Complex.exp (-(x : ℂ) * a) / a)
        (Complex.exp (-(t : ℂ) * a)) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ => -(x : ℂ) * a) (-a) t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).neg.mul_const a
    have h2 := h1.cexp.neg.div_const a
    have hval : -(Complex.exp (-(t : ℂ) * a) * -a) / a = Complex.exp (-(t : ℂ) * a) := by
      rw [mul_neg, neg_neg, mul_div_cancel_right₀ _ ha0]
    exact h2.congr_deriv hval
  have hint : IntegrableOn (fun t : ℝ => Complex.exp (-(t : ℂ) * a)) (Set.Ioi 0) volume := by
    have hbase : IntegrableOn (fun t : ℝ => Real.exp (-a.re * t)) (Set.Ioi 0) volume :=
      integrableOn_exp_mul_Ioi (by linarith) 0
    refine hbase.mono' ?_ ?_
    · exact (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.neg).mul continuous_const)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
      rw [Complex.norm_exp]
      have : (-(t : ℂ) * a).re = -a.re * t := by simp [mul_comm]
      rw [this]
  have htend : Tendsto (fun t : ℝ => -Complex.exp (-(t : ℂ) * a) / a) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : (fun t : ℝ => ‖-Complex.exp (-(t : ℂ) * a) / a‖) =
        (fun t : ℝ => Real.exp (-a.re * t) / ‖a‖) := by
      ext t
      rw [norm_div, norm_neg, Complex.norm_exp]
      have : (-(t : ℂ) * a).re = -a.re * t := by simp [mul_comm]
      rw [this]
    rw [hnorm]
    have h0 : Tendsto (fun t : ℝ => Real.exp (-a.re * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
    simpa using h0.div_const ‖a‖
  have hres := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint htend
  simp only [Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero, zero_sub,
    neg_div, neg_neg, one_div] at hres
  exact hres

private lemma integral_Ioi_log_one_add_exp {w : ℂ} (hw : 0 < w.re) (φ : ℝ) :
    ∫ t in Set.Ioi (0 : ℝ), Complex.log (1 + Complex.exp (-(t : ℂ) * w + Complex.I * (φ : ℂ))) =
      w⁻¹ * ∑' m : ℕ, -((-1 : ℂ) ^ m) * Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ)) / ((m : ℂ) ^ 2) := by
  let f : ℕ → ℝ → ℂ := fun m t =>
    -((-Complex.exp (-(t : ℂ) * w + Complex.I * (φ : ℂ))) ^ m / (m : ℂ))
  have hpoint : ∀ t ∈ Set.Ioi (0 : ℝ),
      Complex.log (1 + Complex.exp (-(t : ℂ) * w + Complex.I * (φ : ℂ))) = ∑' m : ℕ, f m t := by
    intro t ht
    have htpos : 0 < t := ht
    let z : ℂ := -Complex.exp (-(t : ℂ) * w + Complex.I * (φ : ℂ))
    have hz : ‖z‖ < 1 := by
      simp only [z, norm_neg, Complex.norm_exp]
      have hre : (-(t : ℂ) * w + Complex.I * (φ : ℂ)).re = -t * w.re := by simp
      rw [hre]
      exact Real.exp_lt_one_iff.mpr (by nlinarith)
    have hs := (Complex.hasSum_taylorSeries_neg_log hz).neg
    have heq : 1 - z = 1 + Complex.exp (-(t : ℂ) * w + Complex.I * (φ : ℂ)) := by
      simp [z, sub_neg_eq_add]
    rw [heq, neg_neg] at hs
    exact hs.tsum_eq.symm
  have hEq : ∫ t in Set.Ioi (0 : ℝ),
      Complex.log (1 + Complex.exp (-(t : ℂ) * w + Complex.I * (φ : ℂ))) =
      ∫ t in Set.Ioi (0 : ℝ), ∑' m : ℕ, f m t :=
    setIntegral_congr_fun measurableSet_Ioi fun t ht => hpoint t ht
  rw [hEq]
  have hmeas : ∀ m : ℕ, AEStronglyMeasurable (f m) (volume.restrict (Set.Ioi 0)) := by
    intro m
    refine Continuous.aestronglyMeasurable ?_
    exact (((Complex.continuous_exp.comp
      (((Complex.continuous_ofReal.neg).mul continuous_const).add continuous_const)).neg.pow m).div_const
      (m : ℂ)).neg
  have htsum_ne_top : (∑' m : ℕ, ∫⁻ t in Set.Ioi (0 : ℝ), ‖f m t‖ₑ) ≠ ⊤ := by
    have hterm : ∀ m : ℕ, ∫⁻ t in Set.Ioi (0 : ℝ), ‖f m t‖ₑ =
        ENNReal.ofReal ((1 / ((m : ℝ) ^ 2)) / w.re) := by
      intro m
      by_cases hm : m = 0
      · subst hm
        simp [f]
      · have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
        have hfn : ∀ t : ℝ, ‖f m t‖ = Real.exp (-((m : ℝ) * w.re) * t) / (m : ℝ) := by
          intro t
          simp only [f, norm_neg, norm_div, norm_pow, Complex.norm_exp, Complex.norm_natCast]
          have hre : (-(t : ℂ) * w + Complex.I * (φ : ℂ)).re = -t * w.re := by simp
          rw [hre, ← Real.exp_nat_mul]
          congr 1; ring
        have hnn : ∀ t : ℝ, 0 ≤ Real.exp (-((m : ℝ) * w.re) * t) / (m : ℝ) :=
          fun t => div_nonneg (Real.exp_nonneg _) hmpos.le
        have hint : IntegrableOn (fun t : ℝ => Real.exp (-((m : ℝ) * w.re) * t) / (m : ℝ))
            (Set.Ioi 0) volume :=
          (integrableOn_exp_mul_Ioi (by nlinarith) 0).div_const (m : ℝ)
        have hl : ∫⁻ t in Set.Ioi (0 : ℝ), ‖f m t‖ₑ =
            ENNReal.ofReal (∫ t in Set.Ioi (0 : ℝ), Real.exp (-((m : ℝ) * w.re) * t) / (m : ℝ)) := by
          calc ∫⁻ t in Set.Ioi (0 : ℝ), ‖f m t‖ₑ
              = ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-((m : ℝ) * w.re) * t) / (m : ℝ)) :=
                  lintegral_congr fun t => by rw [← ofReal_norm, hfn t]
            _ = ENNReal.ofReal (∫ t in Set.Ioi (0 : ℝ), Real.exp (-((m : ℝ) * w.re) * t) / (m : ℝ)) :=
                  (ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hnn)).symm
        rw [hl, integral_div, integral_exp_mul_Ioi (by nlinarith)]
        congr 1
        simp only [mul_zero, Real.exp_zero, neg_div_neg_eq]
        field_simp [hmpos.ne', hw.ne']
    simp_rw [hterm]
    have hsumR : Summable (fun m : ℕ => (1 / ((m : ℝ) ^ 2)) / w.re) :=
      hasSum_zeta_two.summable.div_const w.re
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun m => div_nonneg (by positivity) hw.le) hsumR]
    exact ENNReal.ofReal_ne_top
  rw [MeasureTheory.integral_tsum hmeas htsum_ne_top]
  have hterm_int : ∀ m : ℕ, ∫ t in Set.Ioi (0 : ℝ), f m t =
      w⁻¹ * (-((-1 : ℂ) ^ m) * Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ)) / ((m : ℂ) ^ 2)) := by
    intro m
    by_cases hm : m = 0
    · subst hm; simp [f]
    · have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm
      have hrewrite : (fun t : ℝ => f m t) =
          (fun t : ℝ => (-((-1 : ℂ) ^ m) * Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ)) / (m : ℂ)) *
            Complex.exp (-(t : ℂ) * ((m : ℂ) * w))) := by
        ext t
        simp only [f]
        rw [neg_pow, ← Complex.exp_nat_mul]
        have hexp : (m : ℂ) * (-(t : ℂ) * w + Complex.I * (φ : ℂ)) =
            Complex.I * (m : ℂ) * (φ : ℂ) + -(t : ℂ) * ((m : ℂ) * w) := by ring
        rw [hexp, Complex.exp_add]
        ring
      rw [hrewrite, integral_const_mul]
      have hre : 0 < ((m : ℂ) * w).re := by
        have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
        simpa using mul_pos hmpos hw
      rw [integral_Ioi_cexp_neg_mul hre]
      field_simp [hmC]
  simp_rw [hterm_int, tsum_mul_left]

private noncomputable def I_fn (φ : ℝ) : ℂ :=
  ∫ x in Set.Ioi (0 : ℝ),
    (Complex.log (1 + Complex.exp (-(x : ℂ) + Complex.I * (φ : ℂ))) +
     Complex.log (1 + Complex.exp (-(x : ℂ) - Complex.I * (φ : ℂ))))

private lemma one_add_exp_re_pos {x φ : ℝ} (hφ : |φ| < Real.pi / 2) :
    1 ≤ (1 + Complex.exp (-(x : ℂ) + Complex.I * (φ : ℂ))).re := by
  have hcos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo (abs_lt.mp hφ)
  have hre : (1 + Complex.exp (-(x : ℂ) + Complex.I * (φ : ℂ))).re =
      1 + Real.exp (-x) * Real.cos φ := by
    rw [Complex.add_re, Complex.one_re, Complex.exp_re]
    simp
  rw [hre]
  linarith [mul_pos (Real.exp_pos (-x)) hcos]

private lemma log_one_add_exp_I_sub {φ : ℝ} (hφ : |φ| < Real.pi / 2) :
    Complex.log (1 + Complex.exp (Complex.I * (φ : ℂ))) -
      Complex.log (1 + Complex.exp (-(Complex.I * (φ : ℂ)))) = Complex.I * (φ : ℂ) := by
  have h1 : 1 + Complex.exp (Complex.I * (φ : ℂ)) =
      Complex.exp (Complex.I * (φ : ℂ)) * (1 + Complex.exp (-(Complex.I * (φ : ℂ)))) := by
    rw [mul_add, mul_one, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, add_comm]
  have hre_neg : 0 < (1 + Complex.exp (-(Complex.I * (φ : ℂ)))).re := by
    have := one_add_exp_re_pos (x := 0) (φ := -φ) (by simpa using hφ)
    simp only [Complex.ofReal_zero, neg_zero, zero_add, Complex.ofReal_neg, mul_neg] at this
    linarith
  have hne : 1 + Complex.exp (-(Complex.I * (φ : ℂ))) ≠ 0 := by
    intro h; rw [h] at hre_neg; simp at hre_neg
  have harg : |(1 + Complex.exp (-(Complex.I * (φ : ℂ)))).arg| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre_neg)
  have him_lo : -Real.pi < (Complex.I * (φ : ℂ) + Complex.log (1 + Complex.exp (-(Complex.I * (φ : ℂ))))).im := by
    rw [Complex.add_im, Complex.log_im]
    have h1im : (Complex.I * (φ : ℂ)).im = φ := by simp
    rw [h1im]
    linarith [(abs_lt.mp hφ).1, (abs_lt.mp harg).1]
  have him_hi : (Complex.I * (φ : ℂ) + Complex.log (1 + Complex.exp (-(Complex.I * (φ : ℂ))))).im ≤ Real.pi := by
    rw [Complex.add_im, Complex.log_im]
    have h1im : (Complex.I * (φ : ℂ)).im = φ := by simp
    rw [h1im]
    linarith [(abs_lt.mp hφ).2, (abs_lt.mp harg).2]
  have hlog : Complex.log (1 + Complex.exp (Complex.I * (φ : ℂ))) =
      Complex.I * (φ : ℂ) + Complex.log (1 + Complex.exp (-(Complex.I * (φ : ℂ)))) := by
    conv_lhs => rw [h1, ← Complex.exp_log hne, ← Complex.exp_add]
    exact Complex.log_exp him_lo him_hi
  rw [hlog, add_sub_cancel_right]

private lemma norm_log_one_add_le_two_mul {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    ‖Complex.log (1 + z)‖ ≤ 2 * ‖z‖ := by
  have hz1 : ‖z‖ < 1 := by linarith
  have h1 := Complex.norm_log_one_add_le hz1
  have hinv : (1 - ‖z‖)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have hsq : ‖z‖ ^ 2 * (1 - ‖z‖)⁻¹ / 2 ≤ ‖z‖ := by
    have hnn : 0 ≤ ‖z‖ := norm_nonneg z
    have h2 : ‖z‖ ^ 2 * (1 - ‖z‖)⁻¹ ≤ ‖z‖ ^ 2 * 2 :=
      mul_le_mul_of_nonneg_left hinv (sq_nonneg _)
    nlinarith
  linarith

private lemma hasDerivAt_clog_real {f : ℝ → ℂ} {f' : ℂ} {x : ℝ}
    (hf : HasDerivAt f f' x) (hslit : f x ∈ Complex.slitPlane) :
    HasDerivAt (fun t => Complex.log (f t)) (f' / f x) x := by
  have hlog := (Complex.hasDerivAt_log hslit).hasFDerivAt.restrictScalars ℝ
  have hcomp := (hlog.comp x hf.hasFDerivAt).hasDerivAt
  have hval : f' * (f x)⁻¹ = f' / f x := by rw [div_eq_mul_inv]
  exact (by simpa [Function.comp_def] using hcomp : HasDerivAt (fun t => Complex.log (f t)) (f' * (f x)⁻¹) x).congr_deriv hval

private lemma integrableOn_log_one_add_exp_w {w : ℂ} (hw : 0 < w.re) {φ : ℝ}
    (hφ : |φ| < Real.pi / 2)
    (hslit : ∀ x ∈ Set.Ioi (0 : ℝ), 1 + Complex.exp (-(x : ℂ) * w + Complex.I * (φ : ℂ)) ∈ Complex.slitPlane) :
    IntegrableOn (fun x : ℝ => Complex.log (1 + Complex.exp (-(x : ℂ) * w + Complex.I * (φ : ℂ))))
      (Set.Ioi 0) volume := by
  let a : ℝ := 1 / w.re
  have ha : 0 < a := one_div_pos.mpr hw
  have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 a ∪ Set.Ioi a := (Set.Ioc_union_Ioi_eq_Ioi ha.le).symm
  rw [hsplit, integrableOn_union]
  constructor
  · have hcont : ContinuousOn (fun x : ℝ =>
        Complex.log (1 + Complex.exp (-(x : ℂ) * w + Complex.I * (φ : ℂ)))) (Set.Icc 0 a) := by
      intro x hx
      refine ContinuousAt.continuousWithinAt ?_
      have harg_slit : 1 + Complex.exp (-(x : ℂ) * w + Complex.I * (φ : ℂ)) ∈ Complex.slitPlane := by
        by_cases hx0 : x = 0
        · subst hx0
          have := one_add_exp_re_pos (x := 0) hφ
          simp only [Complex.ofReal_zero, neg_zero, zero_mul, zero_add] at this ⊢
          exact Or.inl (by linarith)
        · exact hslit x (lt_of_le_of_ne hx.1 (Ne.symm hx0))
      exact (continuousAt_const.add
        (Complex.continuous_exp.continuousAt.comp
          (((Complex.continuous_ofReal.continuousAt.neg).mul continuousAt_const).add continuousAt_const))).clog
        harg_slit
    exact (hcont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  · have hbase : IntegrableOn (fun x : ℝ => 2 * Real.exp (-w.re * x)) (Set.Ioi a) volume :=
      (integrableOn_exp_mul_Ioi (by linarith) a).const_mul 2
    refine hbase.mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      intro x hx
      refine ContinuousAt.continuousWithinAt ?_
      exact (continuousAt_const.add
        (Complex.continuous_exp.continuousAt.comp
          (((Complex.continuous_ofReal.continuousAt.neg).mul continuousAt_const).add continuousAt_const))).clog
        (hslit x (lt_trans ha hx))
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hxa : a < x := hx
      have hnorm : ‖Complex.exp (-(x : ℂ) * w + Complex.I * (φ : ℂ))‖ = Real.exp (-w.re * x) := by
        rw [Complex.norm_exp]
        have : (-(x : ℂ) * w + Complex.I * (φ : ℂ)).re = -w.re * x := by simp [mul_comm]
        rw [this]
      have hle : ‖Complex.exp (-(x : ℂ) * w + Complex.I * (φ : ℂ))‖ ≤ 1 / 2 := by
        rw [hnorm]
        have h1 : -w.re * x ≤ -1 := by
          have : 1 < w.re * x := by
            have hxa' : 1 / w.re < x := hxa
            rwa [div_lt_iff₀ hw, mul_comm] at hxa'
          linarith
        have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        calc Real.exp (-w.re * x) ≤ Real.exp (-1) := Real.exp_le_exp.mpr h1
          _ = (Real.exp 1)⁻¹ := Real.exp_neg 1
          _ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ (by norm_num) he
      calc ‖Complex.log (1 + Complex.exp (-(x : ℂ) * w + Complex.I * (φ : ℂ)))‖
          ≤ 2 * ‖Complex.exp (-(x : ℂ) * w + Complex.I * (φ : ℂ))‖ :=
            norm_log_one_add_le_two_mul hle
        _ = 2 * Real.exp (-w.re * x) := by rw [hnorm]

private lemma hasDerivAt_I_fn {φ : ℝ} (hφ : |φ| < Real.pi / 2) :
    HasDerivAt I_fn (-(φ : ℂ)) φ := by
  let F : ℝ → ℝ → ℂ := fun y x =>
    Complex.log (1 + Complex.exp (-(x : ℂ) + Complex.I * (y : ℂ))) +
    Complex.log (1 + Complex.exp (-(x : ℂ) - Complex.I * (y : ℂ)))
  let F' : ℝ → ℝ → ℂ := fun y x =>
    Complex.I * Complex.exp (-(x : ℂ) + Complex.I * (y : ℂ)) /
      (1 + Complex.exp (-(x : ℂ) + Complex.I * (y : ℂ))) -
    Complex.I * Complex.exp (-(x : ℂ) - Complex.I * (y : ℂ)) /
      (1 + Complex.exp (-(x : ℂ) - Complex.I * (y : ℂ)))
  have hslit_plus : ∀ (y : ℝ), |y| < Real.pi / 2 → ∀ x : ℝ,
      1 + Complex.exp (-(x : ℂ) + Complex.I * (y : ℂ)) ∈ Complex.slitPlane :=
    fun y hy x => Or.inl (by linarith [one_add_exp_re_pos (x := x) hy])
  have hslit_minus : ∀ (y : ℝ), |y| < Real.pi / 2 → ∀ x : ℝ,
      1 + Complex.exp (-(x : ℂ) - Complex.I * (y : ℂ)) ∈ Complex.slitPlane := by
    intro y hy x
    have := one_add_exp_re_pos (x := x) (φ := -y) (by simpa using hy)
    have heq : -(x : ℂ) + Complex.I * ((-y : ℝ) : ℂ) = -(x : ℂ) - Complex.I * (y : ℂ) := by
      push_cast; ring
    rw [heq] at this
    exact Or.inl (by linarith)
  have hnorm_plus : ∀ (y : ℝ), |y| < Real.pi / 2 → ∀ x : ℝ,
      1 ≤ ‖1 + Complex.exp (-(x : ℂ) + Complex.I * (y : ℂ))‖ := fun y hy x =>
    le_trans (one_add_exp_re_pos (x := x) hy) (Complex.re_le_norm _)
  have hnorm_minus : ∀ (y : ℝ), |y| < Real.pi / 2 → ∀ x : ℝ,
      1 ≤ ‖1 + Complex.exp (-(x : ℂ) - Complex.I * (y : ℂ))‖ := by
    intro y hy x
    have := one_add_exp_re_pos (x := x) (φ := -y) (by simpa using hy)
    have heq : -(x : ℂ) + Complex.I * ((-y : ℝ) : ℂ) = -(x : ℂ) - Complex.I * (y : ℂ) := by
      push_cast; ring
    rw [heq] at this
    exact le_trans this (Complex.re_le_norm _)
  let s : Set ℝ := Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)
  have hs : s ∈ 𝓝 φ := IsOpen.mem_nhds isOpen_Ioo (abs_lt.mp hφ)
  have hF_meas : ∀ᶠ y in 𝓝 φ, AEStronglyMeasurable (F y) (volume.restrict (Set.Ioi 0)) := by
    filter_upwards [hs] with y hy
    have hy' : |y| < Real.pi / 2 := abs_lt.mpr hy
    refine Continuous.aestronglyMeasurable ?_
    refine (Continuous.clog ?_ (hslit_plus y hy')).add (Continuous.clog ?_ (hslit_minus y hy'))
    · exact continuous_const.add
        (Complex.continuous_exp.comp ((Complex.continuous_ofReal.neg).add continuous_const))
    · exact continuous_const.add
        (Complex.continuous_exp.comp ((Complex.continuous_ofReal.neg).sub continuous_const))
  have hF_int : Integrable (F φ) (volume.restrict (Set.Ioi 0)) := by
    have h1 := integrableOn_log_one_add_exp_w (w := 1) (by simp) hφ
      (fun x _ => by simpa using hslit_plus φ hφ x)
    have h2 := integrableOn_log_one_add_exp_w (w := 1) (by simp) (φ := -φ) (by simpa using hφ)
      (fun x _ => by
        have := hslit_minus φ hφ x
        convert this using 2
        push_cast; ring)
    have h2' : IntegrableOn (fun x : ℝ => Complex.log (1 + Complex.exp (-(x : ℂ) - Complex.I * (φ : ℂ))))
        (Set.Ioi 0) volume := by
      convert h2 using 1
      ext x; congr 2; push_cast; ring
    have h1' : IntegrableOn (fun x : ℝ => Complex.log (1 + Complex.exp (-(x : ℂ) + Complex.I * (φ : ℂ))))
        (Set.Ioi 0) volume := by
      convert h1 using 1
      ext x; congr 2; ring
    exact h1'.add h2'
  have hF'_meas : AEStronglyMeasurable (F' φ) (volume.restrict (Set.Ioi 0)) := by
    refine Continuous.aestronglyMeasurable ?_
    have hne1 : ∀ x : ℝ, 1 + Complex.exp (-(x : ℂ) + Complex.I * (φ : ℂ)) ≠ 0 :=
      fun x => Complex.slitPlane_ne_zero (hslit_plus φ hφ x)
    have hne2 : ∀ x : ℝ, 1 + Complex.exp (-(x : ℂ) - Complex.I * (φ : ℂ)) ≠ 0 :=
      fun x => Complex.slitPlane_ne_zero (hslit_minus φ hφ x)
    refine ((continuous_const.mul (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.neg).add continuous_const))).div
      (continuous_const.add (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.neg).add continuous_const))) hne1).sub
      ((continuous_const.mul (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.neg).sub continuous_const))).div
      (continuous_const.add (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.neg).sub continuous_const))) hne2)
  have h_bound : ∀ᵐ x ∂(volume.restrict (Set.Ioi (0 : ℝ))), ∀ y ∈ s,
      ‖F' y x‖ ≤ 2 * Real.exp (-x) := by
    filter_upwards with x y hy
    have hy' : |y| < Real.pi / 2 := abs_lt.mpr hy
    have h1 : ‖Complex.I * Complex.exp (-(x : ℂ) + Complex.I * (y : ℂ)) /
        (1 + Complex.exp (-(x : ℂ) + Complex.I * (y : ℂ)))‖ ≤ Real.exp (-x) := by
      rw [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_exp]
      have hre : (-(x : ℂ) + Complex.I * (y : ℂ)).re = -x := by simp
      rw [hre]
      exact div_le_self (Real.exp_nonneg _) (hnorm_plus y hy' x)
    have h2 : ‖Complex.I * Complex.exp (-(x : ℂ) - Complex.I * (y : ℂ)) /
        (1 + Complex.exp (-(x : ℂ) - Complex.I * (y : ℂ)))‖ ≤ Real.exp (-x) := by
      rw [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_exp]
      have hre : (-(x : ℂ) - Complex.I * (y : ℂ)).re = -x := by simp
      rw [hre]
      exact div_le_self (Real.exp_nonneg _) (hnorm_minus y hy' x)
    calc ‖F' y x‖ ≤ _ + _ := norm_sub_le _ _
      _ ≤ Real.exp (-x) + Real.exp (-x) := add_le_add h1 h2
      _ = 2 * Real.exp (-x) := by ring
  have hbound_int : Integrable (fun x : ℝ => 2 * Real.exp (-x)) (volume.restrict (Set.Ioi 0)) := by
    have := (integrableOn_exp_mul_Ioi (a := -1) (by linarith) 0).const_mul 2
    convert this using 1
    ext x; simp
  have h_diff : ∀ᵐ x ∂(volume.restrict (Set.Ioi (0 : ℝ))), ∀ y ∈ s,
      HasDerivAt (fun z => F z x) (F' y x) y := by
    filter_upwards with x y hy
    have hy' : |y| < Real.pi / 2 := abs_lt.mpr hy
    have hd1 : HasDerivAt (fun z : ℝ => 1 + Complex.exp (-(x : ℂ) + Complex.I * (z : ℂ)))
        (Complex.exp (-(x : ℂ) + Complex.I * (y : ℂ)) * Complex.I) y := by
      have ha : HasDerivAt (fun z : ℝ => -(x : ℂ) + Complex.I * (z : ℂ)) Complex.I y := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := y)).const_mul Complex.I).const_add (-(x : ℂ))
      simpa using ha.cexp.const_add (1 : ℂ)
    have hd2 : HasDerivAt (fun z : ℝ => 1 + Complex.exp (-(x : ℂ) - Complex.I * (z : ℂ)))
        (Complex.exp (-(x : ℂ) - Complex.I * (y : ℂ)) * (-Complex.I)) y := by
      have ha : HasDerivAt (fun z : ℝ => -(x : ℂ) - Complex.I * (z : ℂ)) (-Complex.I) y := by
        have h := ((Complex.ofRealCLM.hasDerivAt (x := y)).const_mul Complex.I).const_sub (-(x : ℂ))
        simpa using h
      simpa using ha.cexp.const_add (1 : ℂ)
    have hlog1 := hasDerivAt_clog_real hd1 (hslit_plus y hy' x)
    have hlog2 := hasDerivAt_clog_real hd2 (hslit_minus y hy' x)
    have hval : Complex.exp (-(x : ℂ) + Complex.I * (y : ℂ)) * Complex.I /
        (1 + Complex.exp (-(x : ℂ) + Complex.I * (y : ℂ))) +
        Complex.exp (-(x : ℂ) - Complex.I * (y : ℂ)) * -Complex.I /
        (1 + Complex.exp (-(x : ℂ) - Complex.I * (y : ℂ))) = F' y x := by
      simp only [F']; ring
    exact (hlog1.add hlog2).congr_deriv hval
  have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF_int
    hF'_meas h_bound hbound_int h_diff).2
  -- Now evaluate ∫_{Ioi 0} F' φ x dx = -(φ : ℂ) via FTC on Ioi 0!
  let G : ℝ → ℂ := fun x =>
    -Complex.I * (Complex.log (1 + Complex.exp (-(x : ℂ) + Complex.I * (φ : ℂ))) -
      Complex.log (1 + Complex.exp (-(x : ℂ) - Complex.I * (φ : ℂ))))
  have hG_cont : ContinuousWithinAt G (Set.Ici 0) 0 := by
    refine Continuous.continuousWithinAt ?_
    refine continuous_const.mul ((Continuous.clog ?_ (hslit_plus φ hφ)).sub
      (Continuous.clog ?_ (hslit_minus φ hφ)))
    · exact continuous_const.add
        (Complex.continuous_exp.comp ((Complex.continuous_ofReal.neg).add continuous_const))
    · exact continuous_const.add
        (Complex.continuous_exp.comp ((Complex.continuous_ofReal.neg).sub continuous_const))
  have hG_deriv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt G (F' φ x) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => 1 + Complex.exp (-(t : ℂ) + Complex.I * (φ : ℂ)))
        (Complex.exp (-(x : ℂ) + Complex.I * (φ : ℂ)) * (-1)) x := by
      have ha : HasDerivAt (fun t : ℝ => -(t : ℂ) + Complex.I * (φ : ℂ)) (-1) x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).neg.add_const (Complex.I * (φ : ℂ))
      simpa using ha.cexp.const_add (1 : ℂ)
    have h2 : HasDerivAt (fun t : ℝ => 1 + Complex.exp (-(t : ℂ) - Complex.I * (φ : ℂ)))
        (Complex.exp (-(x : ℂ) - Complex.I * (φ : ℂ)) * (-1)) x := by
      have ha : HasDerivAt (fun t : ℝ => -(t : ℂ) - Complex.I * (φ : ℂ)) (-1) x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).neg.sub_const (Complex.I * (φ : ℂ))
      simpa using ha.cexp.const_add (1 : ℂ)
    have hd := ((hasDerivAt_clog_real h1 (hslit_plus φ hφ x)).sub
      (hasDerivAt_clog_real h2 (hslit_minus φ hφ x))).const_mul (-Complex.I)
    have hval : -Complex.I *
        (Complex.exp (-(x : ℂ) + Complex.I * (φ : ℂ)) * -1 /
          (1 + Complex.exp (-(x : ℂ) + Complex.I * (φ : ℂ))) -
         Complex.exp (-(x : ℂ) - Complex.I * (φ : ℂ)) * -1 /
          (1 + Complex.exp (-(x : ℂ) - Complex.I * (φ : ℂ)))) = F' φ x := by
      simp only [F']; ring
    exact hd.congr_deriv hval
  have hF'_int : IntegrableOn (F' φ) (Set.Ioi 0) volume :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF_int
      hF'_meas h_bound hbound_int h_diff).1
  have hG_tend : Tendsto G atTop (𝓝 0) := by
    have hexp0 : Tendsto (fun x : ℝ => Complex.exp (-(x : ℂ) + Complex.I * (φ : ℂ))) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have : (fun x : ℝ => ‖Complex.exp (-(x : ℂ) + Complex.I * (φ : ℂ))‖) =
          (fun x : ℝ => Real.exp (-x)) := by
        ext x; rw [Complex.norm_exp]; simp
      rw [this]
      exact Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    have hexp1 : Tendsto (fun x : ℝ => Complex.exp (-(x : ℂ) - Complex.I * (φ : ℂ))) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have : (fun x : ℝ => ‖Complex.exp (-(x : ℂ) - Complex.I * (φ : ℂ))‖) =
          (fun x : ℝ => Real.exp (-x)) := by
        ext x; rw [Complex.norm_exp]; simp
      rw [this]
      exact Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    have hlog1 : Tendsto (fun x : ℝ => Complex.log (1 + Complex.exp (-(x : ℂ) + Complex.I * (φ : ℂ))))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ => 1 + Complex.exp (-(x : ℂ) + Complex.I * (φ : ℂ))) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.add hexp0
      have hcont : ContinuousAt Complex.log 1 := continuousAt_id.clog (by simp)
      simpa [Function.comp_def] using hcont.tendsto.comp h1
    have hlog2 : Tendsto (fun x : ℝ => Complex.log (1 + Complex.exp (-(x : ℂ) - Complex.I * (φ : ℂ))))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ => 1 + Complex.exp (-(x : ℂ) - Complex.I * (φ : ℂ))) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.add hexp1
      have hcont : ContinuousAt Complex.log 1 := continuousAt_id.clog (by simp)
      simpa [Function.comp_def] using hcont.tendsto.comp h1
    simpa [G] using (hlog1.sub hlog2).const_mul (-Complex.I)
  have hint_eval := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hG_cont hG_deriv hF'_int hG_tend
  have hG0 : 0 - G 0 = -(φ : ℂ) := by
    simp only [G, Complex.ofReal_zero, neg_zero, zero_add, zero_sub]
    rw [log_one_add_exp_I_sub hφ, neg_mul, neg_neg]
    calc Complex.I * (Complex.I * (φ : ℂ)) = Complex.I ^ 2 * (φ : ℂ) := by ring
      _ = -(φ : ℂ) := by rw [Complex.I_sq]; ring
  rw [hG0] at hint_eval
  rw [hint_eval] at hderiv
  exact hderiv

private lemma I_fn_eq {φ : ℝ} (hφ : |φ| < Real.pi / 2) :
    I_fn φ = ((Real.pi ^ 2 / 6 - φ ^ 2 / 2 : ℝ) : ℂ) := by
  let H : ℝ → ℂ := fun y => I_fn y + ((y : ℂ) ^ 2 / 2)
  have hH_deriv : ∀ y ∈ Set.uIcc 0 φ, HasDerivAt H 0 y := by
    intro y hy
    have hy' : |y| < Real.pi / 2 := by
      rw [Set.mem_uIcc] at hy
      rcases abs_lt.mp hφ with ⟨hlo, hhi⟩
      rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact abs_lt.mpr ⟨by linarith [Real.pi_pos], by linarith⟩
      · exact abs_lt.mpr ⟨by linarith, by linarith [Real.pi_pos]⟩
    have h1 := hasDerivAt_I_fn hy'
    have h2 : HasDerivAt (fun z : ℝ => (z : ℂ) ^ 2 / 2) (y : ℂ) y := by
      have hp := (Complex.ofRealCLM.hasDerivAt (x := y)).pow 2
      have hd := hp.div_const (2 : ℂ)
      have hval : (2 : ℕ) * ((y : ℂ) ^ (2 - 1)) * (1 : ℂ) / 2 = (y : ℂ) := by push_cast; ring
      exact (by simpa using hd : HasDerivAt (fun z : ℝ => (z : ℂ) ^ 2 / 2)
        ((2 : ℕ) * ((y : ℂ) ^ (2 - 1)) * (1 : ℂ) / 2) y).congr_deriv hval
    exact (h1.add h2).congr_deriv (by ring)
  have hH_const : H φ = H 0 := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hH_deriv
      (intervalIntegrable_const (c := (0 : ℂ)))
    simp only [intervalIntegral.integral_zero] at h
    exact (sub_eq_zero.mp h.symm)
  have hI0 : I_fn 0 = ((Real.pi ^ 2 / 6 : ℝ) : ℂ) := by
    unfold I_fn
    have h0 : IntegrableOn (fun x : ℝ => Complex.log (1 + Complex.exp (-(x : ℂ))))
        (Set.Ioi 0) volume := by
      have := integrableOn_log_one_add_exp_w (w := 1) (φ := 0) (by simp)
        (by simp [Real.pi_pos]) (fun x _ => by
          have h := one_add_exp_re_pos (x := x) (φ := 0) (by simp [Real.pi_pos])
          simp only [Complex.ofReal_zero, mul_zero, add_zero] at h
          exact Or.inl (by simpa using (by linarith : (0 : ℝ) < (1 + Complex.exp (-(x : ℂ))).re)))
      simpa using this
    have hpair : (fun x : ℝ =>
        Complex.log (1 + Complex.exp (-(x : ℂ) + Complex.I * (0 : ℂ))) +
        Complex.log (1 + Complex.exp (-(x : ℂ) - Complex.I * (0 : ℂ)))) =
      (fun x : ℝ => Complex.log (1 + Complex.exp (-(x : ℂ))) +
        Complex.log (1 + Complex.exp (-(x : ℂ)))) := by
      ext x; simp
    rw [show ((0 : ℝ) : ℂ) = 0 from Complex.ofReal_zero, hpair, integral_add h0 h0]
    have hsingle := integral_Ioi_log_one_add_exp (w := 1) (by simp) 0
    simp only [mul_one, Complex.ofReal_zero, mul_zero, add_zero, inv_one, one_mul,
      Complex.exp_zero] at hsingle
    rw [hsingle]
    have htsum : (∑' m : ℕ, -((-1 : ℂ) ^ m) / ((m : ℂ) ^ 2)) = ((Real.pi ^ 2 / 12 : ℝ) : ℂ) := by
      have hR := hasSum_alt_zeta_two
      have hC : HasSum (fun m : ℕ => ((-((-1 : ℝ) ^ m) / ((m : ℝ) ^ 2) : ℝ) : ℂ))
          ((Real.pi ^ 2 / 12 : ℝ) : ℂ) :=
        hR.map Complex.ofRealCLM Complex.continuous_ofReal
      have heq : (fun m : ℕ => ((-((-1 : ℝ) ^ m) / ((m : ℝ) ^ 2) : ℝ) : ℂ)) =
          (fun m : ℕ => -((-1 : ℂ) ^ m) / ((m : ℂ) ^ 2)) := by
        ext m; push_cast; ring
      rw [heq] at hC
      exact hC.tsum_eq
    rw [htsum]
    push_cast; ring
  have hsub : I_fn φ = I_fn 0 - ((φ : ℂ) ^ 2 / 2) := by
    have : I_fn φ + (φ : ℂ) ^ 2 / 2 = I_fn 0 + (0 : ℂ) ^ 2 / 2 := hH_const
    linear_combination this
  rw [hsub, hI0]
  push_cast; ring

private lemma integral_Ioi_log_pair {w : ℂ} (hw : 0 < w.re) {φ : ℝ} (hφ : |φ| < Real.pi / 2) :
    (∫ t in Set.Ioi (0 : ℝ), Complex.log (1 + Complex.exp (-(t : ℂ) * w + Complex.I * (φ : ℂ)))) +
    (∫ t in Set.Ioi (0 : ℝ), Complex.log (1 + Complex.exp (-(t : ℂ) * w - Complex.I * (φ : ℂ)))) =
      ((Real.pi ^ 2 / 6 - φ ^ 2 / 2 : ℝ) : ℂ) / w := by
  have h1 := integral_Ioi_log_one_add_exp hw φ
  have h2 := integral_Ioi_log_one_add_exp hw (-φ)
  have h2' : ∫ t in Set.Ioi (0 : ℝ), Complex.log (1 + Complex.exp (-(t : ℂ) * w - Complex.I * (φ : ℂ))) =
      w⁻¹ * ∑' m : ℕ, -((-1 : ℂ) ^ m) * Complex.exp (Complex.I * (m : ℂ) * ((-φ : ℝ) : ℂ)) / ((m : ℂ) ^ 2) := by
    convert h2 using 2
    ext t; congr 2; push_cast; ring
  rw [h1, h2', ← mul_add]
  have h1_one := integral_Ioi_log_one_add_exp (w := 1) (by simp) φ
  have h2_one := integral_Ioi_log_one_add_exp (w := 1) (by simp) (-φ)
  have hI_split : I_fn φ =
      (∫ x in Set.Ioi (0 : ℝ), Complex.log (1 + Complex.exp (-(x : ℂ) + Complex.I * (φ : ℂ)))) +
      (∫ x in Set.Ioi (0 : ℝ), Complex.log (1 + Complex.exp (-(x : ℂ) - Complex.I * (φ : ℂ)))) := by
    unfold I_fn
    have hint1 : IntegrableOn (fun x : ℝ => Complex.log (1 + Complex.exp (-(x : ℂ) + Complex.I * (φ : ℂ))))
        (Set.Ioi 0) volume := by
      have := integrableOn_log_one_add_exp_w (w := 1) (by simp) hφ
        (fun x _ => Or.inl (by
          have := one_add_exp_re_pos (x := x) hφ
          simp only [mul_one] at *
          linarith))
      simpa using this
    have hint2 : IntegrableOn (fun x : ℝ => Complex.log (1 + Complex.exp (-(x : ℂ) - Complex.I * (φ : ℂ))))
        (Set.Ioi 0) volume := by
      have hneg := integrableOn_log_one_add_exp_w (w := 1) (by simp) (φ := -φ) (by simpa using hφ)
        (fun x _ => Or.inl (by
          have := one_add_exp_re_pos (x := x) (φ := -φ) (by simpa using hφ)
          simp only [mul_one] at *
          linarith))
      convert hneg using 1
      ext x; congr 2; push_cast; ring
    exact integral_add hint1 hint2
  have hsum_eq :
      (∑' m : ℕ, -((-1 : ℂ) ^ m) * Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ)) / ((m : ℂ) ^ 2)) +
      (∑' m : ℕ, -((-1 : ℂ) ^ m) * Complex.exp (Complex.I * (m : ℂ) * ((-φ : ℝ) : ℂ)) / ((m : ℂ) ^ 2)) =
      ((Real.pi ^ 2 / 6 - φ ^ 2 / 2 : ℝ) : ℂ) := by
    rw [← I_fn_eq hφ, hI_split]
    have h1o : ∫ x in Set.Ioi (0 : ℝ), Complex.log (1 + Complex.exp (-(x : ℂ) + Complex.I * (φ : ℂ))) =
        ∑' m : ℕ, -((-1 : ℂ) ^ m) * Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ)) / ((m : ℂ) ^ 2) := by
      simpa using h1_one
    have h2o : ∫ x in Set.Ioi (0 : ℝ), Complex.log (1 + Complex.exp (-(x : ℂ) - Complex.I * (φ : ℂ))) =
        ∑' m : ℕ, -((-1 : ℂ) ^ m) * Complex.exp (Complex.I * (m : ℂ) * ((-φ : ℝ) : ℂ)) / ((m : ℂ) ^ 2) := by
      have : (fun x : ℝ => Complex.log (1 + Complex.exp (-(x : ℂ) - Complex.I * (φ : ℂ)))) =
          (fun x : ℝ => Complex.log (1 + Complex.exp (-(x : ℂ) * 1 + Complex.I * ((-φ : ℝ) : ℂ)))) := by
        ext x; congr 2; push_cast; ring
      rw [this]
      simpa using h2_one
    rw [h1o, h2o]
  rw [hsum_eq, mul_comm, ← div_eq_mul_inv]

/-! ### Section 3: Midpoint & trapezoidal Euler-Maclaurin bounds and local expansion -/

private lemma norm_sub_linear_le_of_second_deriv_le {f f' f'' : ℝ → ℂ} {a b c M : ℝ}
    (hc : c ∈ Set.Icc a b) (hM : 0 ≤ M)
    (hf : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Set.Icc a b, HasDerivAt f' (f'' x) x)
    (hbd : ∀ x ∈ Set.Icc a b, ‖f'' x‖ ≤ M) :
    ∀ x ∈ Set.Icc a b, ‖f x - f c - f' c * ((x - c : ℝ) : ℂ)‖ ≤ M * |x - c| ^ 2 := by
  have hf'_lip : ∀ t ∈ Set.Icc a b, ‖f' t - f' c‖ ≤ M * |t - c| := by
    intro t ht
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun y hy => (hf' y hy).hasDerivWithinAt) hbd (convex_Icc a b) hc ht
    simpa [Real.norm_eq_abs] using h
  intro x hx
  let g : ℝ → ℂ := fun t => f t - f' c * (t : ℂ)
  have hg_sub : Set.uIcc c x ⊆ Set.Icc a b := by
    intro t ht
    rw [Set.mem_uIcc] at ht
    rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨le_trans hc.1 h1, le_trans h2 hx.2⟩
    · exact ⟨le_trans hx.1 h1, le_trans h2 hc.2⟩
  have hg_deriv : ∀ t ∈ Set.uIcc c x, HasDerivWithinAt g (f' t - f' c) (Set.uIcc c x) t := by
    intro t ht
    have h1 := hf t (hg_sub ht)
    have h2 : HasDerivAt (fun y : ℝ => f' c * (y : ℂ)) (f' c) t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (f' c)
    exact (h1.sub h2).hasDerivWithinAt
  have hg_bd : ∀ t ∈ Set.uIcc c x, ‖f' t - f' c‖ ≤ M * |x - c| := by
    intro t ht
    have h1 := hf'_lip t (hg_sub ht)
    have htc : |t - c| ≤ |x - c| := by
      rw [Set.mem_uIcc] at ht
      rcases ht with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
      · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
    exact le_trans h1 (mul_le_mul_of_nonneg_left htc hM)
  have hres := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    hg_deriv hg_bd (convex_uIcc c x) Set.left_mem_uIcc Set.right_mem_uIcc
  have hg_eq : g x - g c = f x - f c - f' c * ((x - c : ℝ) : ℂ) := by
    simp only [g, Complex.ofReal_sub]; ring
  rw [hg_eq, Real.norm_eq_abs] at hres
  calc ‖f x - f c - f' c * ((x - c : ℝ) : ℂ)‖ ≤ M * |x - c| * |x - c| := hres
    _ = M * |x - c| ^ 2 := by ring

private lemma norm_integral_sub_midpoint_le {f f' f'' : ℝ → ℂ} {a b M : ℝ}
    (hab : a ≤ b) (hM : 0 ≤ M)
    (hf : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Set.Icc a b, HasDerivAt f' (f'' x) x)
    (hbd : ∀ x ∈ Set.Icc a b, ‖f'' x‖ ≤ M) :
    ‖(∫ x in a..b, f x) - ((b - a : ℝ) : ℂ) * f ((a + b) / 2)‖ ≤ M * (b - a) ^ 3 := by
  let c : ℝ := (a + b) / 2
  have hc : c ∈ Set.Icc a b := ⟨by simp only [c]; linarith, by simp only [c]; linarith⟩
  have hcont : ContinuousOn f (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    exact fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have hf_int : IntervalIntegrable f volume a b := hcont.intervalIntegrable
  have hlin2_int : IntervalIntegrable (fun x : ℝ => f' c * ((x - c : ℝ) : ℂ)) volume a b := by
    refine Continuous.intervalIntegrable ?_ a b
    exact continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.sub continuous_const))
  have hlin_int : IntervalIntegrable (fun x : ℝ => f c + f' c * ((x - c : ℝ) : ℂ)) volume a b :=
    intervalIntegrable_const.add hlin2_int
  have hlin_eval : ∫ x in a..b, (f c + f' c * ((x - c : ℝ) : ℂ)) = ((b - a : ℝ) : ℂ) * f c := by
    have h0 : ∫ x in a..b, ((x - c : ℝ) : ℂ) = 0 := by
      have hd : ∀ x ∈ Set.uIcc a b,
          HasDerivAt (fun t : ℝ => ((t - c : ℝ) : ℂ) ^ 2 / 2) ((x - c : ℝ) : ℂ) x := by
        intro x _
        have h1 : HasDerivAt (fun t : ℝ => ((t - c : ℝ) : ℂ)) 1 x := by
          have := (Complex.ofRealCLM.hasDerivAt (x := x)).sub_const (c : ℂ)
          simpa [Complex.ofReal_sub] using this
        have h2 := (h1.pow 2).div_const (2 : ℂ)
        exact h2.congr_deriv (by push_cast; ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (Continuous.intervalIntegrable
          (Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)) a b)]
      have hsq : ((b - c : ℝ) : ℂ) ^ 2 = ((a - c : ℝ) : ℂ) ^ 2 := by
        have : (b - c : ℝ) = -(a - c : ℝ) := by simp only [c]; ring
        rw [this, Complex.ofReal_neg, neg_sq]
      rw [hsq, sub_self]
    rw [intervalIntegral.integral_add intervalIntegrable_const hlin2_int,
      intervalIntegral.integral_const, Complex.real_smul,
      intervalIntegral.integral_const_mul, h0, mul_zero, add_zero]
  have hdiff : (∫ x in a..b, f x) - ((b - a : ℝ) : ℂ) * f c =
      ∫ x in a..b, (f x - (f c + f' c * ((x - c : ℝ) : ℂ))) := by
    rw [← hlin_eval, ← intervalIntegral.integral_sub hf_int hlin_int]
  rw [hdiff]
  have hquad := norm_sub_linear_le_of_second_deriv_le hc hM hf hf' hbd
  have hpt : ∀ x ∈ Set.uIoc a b,
      ‖f x - (f c + f' c * ((x - c : ℝ) : ℂ))‖ ≤ M * (b - a) ^ 2 := by
    intro x hx
    rw [Set.uIoc_of_le hab] at hx
    have hxIcc : x ∈ Set.Icc a b := ⟨hx.1.le, hx.2⟩
    have h1 := hquad x hxIcc
    have hxc : |x - c| ≤ b - a := by
      rw [abs_le]
      exact ⟨by simp only [c]; linarith [hxIcc.1], by simp only [c]; linarith [hxIcc.2]⟩
    have heq : f x - (f c + f' c * ((x - c : ℝ) : ℂ)) = f x - f c - f' c * ((x - c : ℝ) : ℂ) := by
      ring
    rw [heq]
    have hsq : |x - c| ^ 2 ≤ (b - a) ^ 2 := by nlinarith [abs_nonneg (x - c), hxc]
    calc ‖f x - f c - f' c * ((x - c : ℝ) : ℂ)‖ ≤ M * |x - c| ^ 2 := h1
      _ ≤ M * (b - a) ^ 2 := mul_le_mul_of_nonneg_left hsq hM
  have hint_bd := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [abs_of_nonneg (by linarith : 0 ≤ b - a)] at hint_bd
  calc ‖∫ x in a..b, (f x - (f c + f' c * ((x - c : ℝ) : ℂ)))‖
      ≤ M * (b - a) ^ 2 * (b - a) := hint_bd
    _ = M * (b - a) ^ 3 := by ring

private lemma norm_integral_sub_trapezoid_le {f f' f'' : ℝ → ℂ} {a b M : ℝ}
    (hab : a ≤ b) (hM : 0 ≤ M)
    (hf : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Set.Icc a b, HasDerivAt f' (f'' x) x)
    (hbd : ∀ x ∈ Set.Icc a b, ‖f'' x‖ ≤ M) :
    ‖(∫ x in a..b, f x) - (((b - a : ℝ) : ℂ) / 2) * (f a + f b)‖ ≤ 2 * M * (b - a) ^ 3 := by
  let c : ℝ := (a + b) / 2
  have hc : c ∈ Set.Icc a b := ⟨by simp only [c]; linarith, by simp only [c]; linarith⟩
  have hmid := norm_integral_sub_midpoint_le hab hM hf hf' hbd
  have hquad := norm_sub_linear_le_of_second_deriv_le hc hM hf hf' hbd
  have hqa := hquad a ⟨le_rfl, hab⟩
  have hqb := hquad b ⟨hab, le_rfl⟩
  have hac : |a - c| ≤ b - a := by
    rw [abs_le]; exact ⟨by simp only [c]; linarith, by simp only [c]; linarith⟩
  have hbc : |b - c| ≤ b - a := by
    rw [abs_le]; exact ⟨by simp only [c]; linarith, by simp only [c]; linarith⟩
  have hqa' : ‖f a - f c - f' c * ((a - c : ℝ) : ℂ)‖ ≤ M * (b - a) ^ 2 :=
    le_trans hqa (mul_le_mul_of_nonneg_left (by nlinarith [abs_nonneg (a - c), hac]) hM)
  have hqb' : ‖f b - f c - f' c * ((b - c : ℝ) : ℂ)‖ ≤ M * (b - a) ^ 2 :=
    le_trans hqb (mul_le_mul_of_nonneg_left (by nlinarith [abs_nonneg (b - c), hbc]) hM)
  have halg : ((b - a : ℝ) : ℂ) * f c - (((b - a : ℝ) : ℂ) / 2) * (f a + f b) =
      -((((b - a : ℝ) : ℂ) / 2) *
        ((f a - f c - f' c * ((a - c : ℝ) : ℂ)) + (f b - f c - f' c * ((b - c : ℝ) : ℂ)))) := by
    have hsum : ((a - c : ℝ) : ℂ) + ((b - c : ℝ) : ℂ) = 0 := by
      have : (a - c : ℝ) + (b - c : ℝ) = 0 := by simp only [c]; ring
      exact_mod_cast this
    linear_combination -(((b - a : ℝ) : ℂ) / 2 * f' c) * hsum
  have hdiff_bd : ‖((b - a : ℝ) : ℂ) * f c - (((b - a : ℝ) : ℂ) / 2) * (f a + f b)‖ ≤
      M * (b - a) ^ 3 := by
    rw [halg, norm_neg, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by linarith : 0 ≤ b - a), show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]
    have htri := norm_add_le
      (f a - f c - f' c * ((a - c : ℝ) : ℂ)) (f b - f c - f' c * ((b - c : ℝ) : ℂ))
    have h2 : ‖(f a - f c - f' c * ((a - c : ℝ) : ℂ)) +
        (f b - f c - f' c * ((b - c : ℝ) : ℂ))‖ ≤ 2 * M * (b - a) ^ 2 := by
      linarith
    have hmul := mul_le_mul_of_nonneg_left h2 (div_nonneg (by linarith : 0 ≤ b - a) (by norm_num : (0 : ℝ) ≤ 2))
    linarith
  have hsplit : (∫ x in a..b, f x) - (((b - a : ℝ) : ℂ) / 2) * (f a + f b) =
      ((∫ x in a..b, f x) - ((b - a : ℝ) : ℂ) * f c) +
      (((b - a : ℝ) : ℂ) * f c - (((b - a : ℝ) : ℂ) / 2) * (f a + f b)) := by ring
  rw [hsplit]
  exact le_trans (norm_add_le _ _) (by linarith)

private lemma local_slit_and_norm {ε θ φ t : ℝ} (hε : 0 < ε) (ht : 0 ≤ t)
    (hθ : |θ| ≤ ε * (Real.pi / 8)) (hφ : |φ| ≤ Real.pi / 8) :
    let w : ℂ := (ε : ℂ) - Complex.I * (θ : ℂ)
    (1 + Complex.exp (-(t : ℂ) * w + Complex.I * (φ : ℂ)) ∈ Complex.slitPlane) ∧
    (1 / 2 : ℝ) ≤ ‖1 + Complex.exp (-(t : ℂ) * w + Complex.I * (φ : ℂ))‖ := by
  intro w
  by_cases hte : t * ε ≤ 1
  · have hang : |t * θ + φ| < Real.pi / 2 := by
      have h1 : |t * θ| ≤ Real.pi / 8 := by
        rw [abs_mul, abs_of_nonneg ht]
        have h2 : t * |θ| ≤ t * (ε * (Real.pi / 8)) := mul_le_mul_of_nonneg_left hθ ht
        have h3 : t * (ε * (Real.pi / 8)) = (t * ε) * (Real.pi / 8) := by ring
        nlinarith [Real.pi_pos]
      calc |t * θ + φ| ≤ |t * θ| + |φ| := abs_add_le _ _
        _ ≤ Real.pi / 8 + Real.pi / 8 := add_le_add h1 hφ
        _ < Real.pi / 2 := by linarith [Real.pi_pos]
    have hre : (1 + Complex.exp (-(t : ℂ) * w + Complex.I * (φ : ℂ))).re =
        1 + Real.exp (-t * ε) * Real.cos (t * θ + φ) := by
      rw [Complex.add_re, Complex.one_re, Complex.exp_re]
      have hr : (-(t : ℂ) * w + Complex.I * (φ : ℂ)).re = -t * ε := by simp [w]
      have hi : (-(t : ℂ) * w + Complex.I * (φ : ℂ)).im = t * θ + φ := by simp [w]
      rw [hr, hi]
    have hcos : 0 < Real.cos (t * θ + φ) := Real.cos_pos_of_mem_Ioo (abs_lt.mp hang)
    have hre1 : (1 : ℝ) ≤ (1 + Complex.exp (-(t : ℂ) * w + Complex.I * (φ : ℂ))).re := by
      rw [hre]; linarith [mul_pos (Real.exp_pos (-t * ε)) hcos]
    exact ⟨Or.inl (by linarith), le_trans (by norm_num) (le_trans hre1 (Complex.re_le_norm _))⟩
  · have hte' : 1 < t * ε := lt_of_not_ge hte
    have hnorm_e : ‖Complex.exp (-(t : ℂ) * w + Complex.I * (φ : ℂ))‖ ≤ 1 / 2 := by
      rw [Complex.norm_exp]
      have hre : (-(t : ℂ) * w + Complex.I * (φ : ℂ)).re = -t * ε := by
        simp [w]
      rw [hre]
      have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      calc Real.exp (-t * ε) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
        _ = (Real.exp 1)⁻¹ := Real.exp_neg 1
        _ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ (by norm_num) he
    have hre_e : -(1 / 2 : ℝ) ≤ (Complex.exp (-(t : ℂ) * w + Complex.I * (φ : ℂ))).re := by
      have := Complex.abs_re_le_norm (Complex.exp (-(t : ℂ) * w + Complex.I * (φ : ℂ)))
      linarith [(abs_le.mp (le_trans this hnorm_e)).1]
    have hre : (1 / 2 : ℝ) ≤ (1 + Complex.exp (-(t : ℂ) * w + Complex.I * (φ : ℂ))).re := by
      rw [Complex.add_re, Complex.one_re]; linarith
    exact ⟨Or.inl (by linarith), le_trans hre (Complex.re_le_norm _)⟩

private lemma local_g_derivs {ε θ φ : ℝ} (hε : 0 < ε)
    (hθ : |θ| ≤ ε * (Real.pi / 8)) (hφ : |φ| ≤ Real.pi / 8) :
    let w : ℂ := (ε : ℂ) - Complex.I * (θ : ℂ)
    let g : ℝ → ℂ := fun t => Complex.log (1 + Complex.exp (-(t : ℂ) * w + Complex.I * (φ : ℂ)))
    let g' : ℝ → ℂ := fun t =>
      -w * Complex.exp (-(t : ℂ) * w + Complex.I * (φ : ℂ)) /
        (1 + Complex.exp (-(t : ℂ) * w + Complex.I * (φ : ℂ)))
    let g'' : ℝ → ℂ := fun t =>
      w ^ 2 * Complex.exp (-(t : ℂ) * w + Complex.I * (φ : ℂ)) /
        (1 + Complex.exp (-(t : ℂ) * w + Complex.I * (φ : ℂ))) ^ 2
    (∀ t : ℝ, 0 ≤ t → HasDerivAt g (g' t) t) ∧
    (∀ t : ℝ, 0 ≤ t → HasDerivAt g' (g'' t) t) ∧
    (∀ t : ℝ, 0 ≤ t → ‖g'' t‖ ≤ 16 * ε ^ 2 * Real.exp (-t * ε)) := by
  intro w g g' g''
  have hw_norm : ‖w‖ ≤ 2 * ε := by
    have h1 : ‖w‖ ≤ ‖(ε : ℂ)‖ + ‖Complex.I * (θ : ℂ)‖ := norm_sub_le _ _
    have h2 : ‖(ε : ℂ)‖ = ε := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε]
    have h3 : ‖Complex.I * (θ : ℂ)‖ = |θ| := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have hpi : Real.pi / 8 ≤ 1 := by linarith [Real.pi_lt_four]
    nlinarith
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    have hsn := local_slit_and_norm hε ht hθ hφ
    have ha : HasDerivAt (fun x : ℝ => -(x : ℂ) * w + Complex.I * (φ : ℂ)) (-w) t := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).neg.mul_const w).add_const (Complex.I * (φ : ℂ))
    have he : HasDerivAt (fun x : ℝ => 1 + Complex.exp (-(x : ℂ) * w + Complex.I * (φ : ℂ)))
        (Complex.exp (-(t : ℂ) * w + Complex.I * (φ : ℂ)) * (-w)) t := by
      simpa using ha.cexp.const_add (1 : ℂ)
    exact (hasDerivAt_clog_real he hsn.1).congr_deriv (by simp only [g']; ring)
  · intro t ht
    have hsn := local_slit_and_norm hε ht hθ hφ
    have hne : 1 + Complex.exp (-(t : ℂ) * w + Complex.I * (φ : ℂ)) ≠ 0 :=
      Complex.slitPlane_ne_zero hsn.1
    have ha : HasDerivAt (fun x : ℝ => -(x : ℂ) * w + Complex.I * (φ : ℂ)) (-w) t := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).neg.mul_const w).add_const (Complex.I * (φ : ℂ))
    have hnum : HasDerivAt (fun x : ℝ => -w * Complex.exp (-(x : ℂ) * w + Complex.I * (φ : ℂ)))
        (-w * (Complex.exp (-(t : ℂ) * w + Complex.I * (φ : ℂ)) * (-w))) t :=
      ha.cexp.const_mul (-w)
    have hden : HasDerivAt (fun x : ℝ => 1 + Complex.exp (-(x : ℂ) * w + Complex.I * (φ : ℂ)))
        (Complex.exp (-(t : ℂ) * w + Complex.I * (φ : ℂ)) * (-w)) t := by
      simpa using ha.cexp.const_add (1 : ℂ)
    exact (hnum.div hden hne).congr_deriv (by simp only [g'']; ring)
  · intro t ht
    have hsn := local_slit_and_norm hε ht hθ hφ
    simp only [g'', norm_div, norm_mul, norm_pow, Complex.norm_exp]
    have hre : (-(t : ℂ) * w + Complex.I * (φ : ℂ)).re = -t * ε := by simp [w]
    rw [hre]
    have hden_ge : (1 / 4 : ℝ) ≤ ‖1 + Complex.exp (-(t : ℂ) * w + Complex.I * (φ : ℂ))‖ ^ 2 := by
      nlinarith [hsn.2]
    have hnum_le : ‖w‖ ^ 2 * Real.exp (-t * ε) ≤ 4 * ε ^ 2 * Real.exp (-t * ε) := by
      have : ‖w‖ ^ 2 ≤ 4 * ε ^ 2 := by nlinarith [norm_nonneg w]
      exact mul_le_mul_of_nonneg_right this (Real.exp_nonneg _)
    calc ‖w‖ ^ 2 * Real.exp (-t * ε) / ‖1 + Complex.exp (-(t : ℂ) * w + Complex.I * (φ : ℂ))‖ ^ 2
        ≤ (4 * ε ^ 2 * Real.exp (-t * ε)) / (1 / 4 : ℝ) :=
          div_le_div₀ (by positivity) hnum_le (by norm_num) hden_ge
      _ = 16 * ε ^ 2 * Real.exp (-t * ε) := by ring

private lemma geom_sum_exp_le {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 2) (n : ℕ) :
    ∑ j ∈ Finset.range n, Real.exp (-(2 * (j : ℝ)) * ε) ≤ 1 / ε := by
  have hr_pos : 0 < Real.exp (-2 * ε) := Real.exp_pos _
  have hr_lt : Real.exp (-2 * ε) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hsum : ∑ j ∈ Finset.range n, Real.exp (-(2 * (j : ℝ)) * ε) =
      ∑ j ∈ Finset.range n, (Real.exp (-2 * ε)) ^ j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [hsum, geom_sum_eq hr_lt.ne]
  have h1 : 1 + 2 * ε ≤ Real.exp (2 * ε) := by linarith [Real.add_one_le_exp (2 * ε)]
  have hexp_le : Real.exp (-2 * ε) ≤ 1 / (1 + 2 * ε) := by
    rw [neg_mul, Real.exp_neg, one_div]
    exact inv_anti₀ (by linarith) h1
  have hden : ε ≤ 1 - Real.exp (-2 * ε) := by
    have h2 : 1 - 1 / (1 + 2 * ε) = 2 * ε / (1 + 2 * ε) := by
      field_simp [show (1 : ℝ) + 2 * ε ≠ 0 by linarith]; ring
    have h3 : ε ≤ 2 * ε / (1 + 2 * ε) := by
      rw [le_div_iff₀ (by linarith)]
      nlinarith
    linarith
  have hrew : ((Real.exp (-2 * ε)) ^ n - 1) / (Real.exp (-2 * ε) - 1) =
      (1 - (Real.exp (-2 * ε)) ^ n) / (1 - Real.exp (-2 * ε)) := by
    rw [← neg_div_neg_eq]; congr 1 <;> ring
  rw [hrew]
  calc (1 - (Real.exp (-2 * ε)) ^ n) / (1 - Real.exp (-2 * ε))
      ≤ 1 / (1 - Real.exp (-2 * ε)) :=
        div_le_div_of_nonneg_right (by linarith [pow_nonneg hr_pos.le n]) (by linarith)
    _ ≤ 1 / ε := one_div_le_one_div_of_le hε hden

private lemma norm_log_one_add_exp_neg_I_sub_log_two {φ : ℝ} (hφ : |φ| ≤ Real.pi / 8) :
    ‖Complex.log (1 + Complex.exp (-(Complex.I * (φ : ℂ)))) - Complex.log 2‖ ≤ |φ| := by
  let f : ℝ → ℂ := fun y => Complex.log (1 + Complex.exp (-(Complex.I * (y : ℂ))))
  let f' : ℝ → ℂ := fun y =>
    (-Complex.I * Complex.exp (-(Complex.I * (y : ℂ)))) /
      (1 + Complex.exp (-(Complex.I * (y : ℂ))))
  have hderiv : ∀ y ∈ Set.Icc (-(Real.pi / 8)) (Real.pi / 8),
      HasDerivWithinAt f (f' y) (Set.Icc (-(Real.pi / 8)) (Real.pi / 8)) y := by
    intro y hy
    have hy' : |y| < Real.pi / 2 := lt_of_le_of_lt (abs_le.mpr hy) (by linarith [Real.pi_pos])
    have hslit : 1 + Complex.exp (-(Complex.I * (y : ℂ))) ∈ Complex.slitPlane := by
      have h := one_add_exp_re_pos (x := 0) (φ := -y) (by simpa using hy')
      simp only [Complex.ofReal_zero, neg_zero, zero_add, Complex.ofReal_neg, mul_neg] at h
      exact Or.inl (by linarith)
    have ha : HasDerivAt (fun z : ℝ => -(Complex.I * (z : ℂ))) (-Complex.I) y := by
      have h1 : HasDerivAt (fun z : ℝ => (-Complex.I) * (z : ℂ)) (-Complex.I) y := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := y)).const_mul (-Complex.I)
      exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => by ring)
    have he : HasDerivAt (fun z : ℝ => 1 + Complex.exp (-(Complex.I * (z : ℂ))))
        (Complex.exp (-(Complex.I * (y : ℂ))) * (-Complex.I)) y := by
      simpa using ha.cexp.const_add (1 : ℂ)
    exact ((hasDerivAt_clog_real he hslit).congr_deriv (by simp only [f']; ring)).hasDerivWithinAt
  have hbd : ∀ y ∈ Set.Icc (-(Real.pi / 8)) (Real.pi / 8), ‖f' y‖ ≤ 1 := by
    intro y hy
    have hy' : |y| < Real.pi / 2 := lt_of_le_of_lt (abs_le.mpr hy) (by linarith [Real.pi_pos])
    have hre := one_add_exp_re_pos (x := 0) (φ := -y) (by simpa using hy')
    simp only [Complex.ofReal_zero, neg_zero, zero_add, Complex.ofReal_neg, mul_neg] at hre
    have hden : 1 ≤ ‖1 + Complex.exp (-(Complex.I * (y : ℂ)))‖ := le_trans hre (Complex.re_le_norm _)
    have hnum : ‖-Complex.I * Complex.exp (-(Complex.I * (y : ℂ)))‖ = 1 := by
      rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_exp]
      simp
    simp only [f', norm_div, hnum]
    exact div_le_one_of_le₀ hden (norm_nonneg _)
  have h0mem : (0 : ℝ) ∈ Set.Icc (-(Real.pi / 8)) (Real.pi / 8) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hres := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    hderiv hbd (convex_Icc _ _) h0mem (abs_le.mp hφ)
  have hf0 : f 0 = Complex.log 2 := by
    simp only [f, Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero]
    norm_num
  rw [hf0, sub_zero, Real.norm_eq_abs, one_mul] at hres
  exact hres

private lemma sum_Icc_two_mul (n : ℕ) (f : ℕ → ℂ) :
    ∑ k ∈ Finset.Icc 1 (2 * n), f k =
      (∑ j ∈ Finset.range n, f (2 * j + 1)) + (∑ j ∈ Finset.range n, f (2 * j + 2)) := by
  induction n with
  | zero => simp
  | succ m ih =>
    have h1 : Finset.Icc 1 (2 * (m + 1)) =
        insert (2 * m + 2) (insert (2 * m + 1) (Finset.Icc 1 (2 * m))) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h1, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      ih, Finset.sum_range_succ, Finset.sum_range_succ]
    ring

private lemma sum_trap_telescope (g : ℝ → ℂ) (n : ℕ) :
    ∑ j ∈ Finset.range n, (g (2 * (j : ℝ)) + g (2 * (j : ℝ) + 2)) =
      g 0 - g (2 * (n : ℝ)) + 2 * ∑ j ∈ Finset.range n, g (2 * (j : ℝ) + 2) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have h1 : (2 * ((m + 1 : ℕ) : ℝ)) = 2 * (m : ℝ) + 2 := by push_cast; ring
    rw [h1]; ring

private lemma local_sum_log_approx {n : ℕ} {ε θ φ : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1 / 2) (hnε : 1 ≤ 2 * (n : ℝ) * ε)
    (hθ : |θ| ≤ ε * (Real.pi / 8)) (hφ : |φ| ≤ Real.pi / 8) :
    let w : ℂ := (ε : ℂ) - Complex.I * (θ : ℂ)
    P n (Complex.exp (-(ε : ℂ) + Complex.I * (θ : ℂ))) (Complex.exp (Complex.I * (φ : ℂ))) =
      Complex.exp (
        ((Real.pi ^ 2 / 12 - φ ^ 2 / 4 : ℝ) : ℂ) / w - Complex.log 2 / 2 +
        (∑ k ∈ Finset.Icc 1 (2 * n),
          Complex.log (1 + (if Odd k then Complex.exp (Complex.I * (φ : ℂ))
            else (Complex.exp (Complex.I * (φ : ℂ)))⁻¹) *
            (Complex.exp (-(ε : ℂ) + Complex.I * (θ : ℂ))) ^ k) -
         (((Real.pi ^ 2 / 12 - φ ^ 2 / 4 : ℝ) : ℂ) / w - Complex.log 2 / 2))) ∧
    ‖(∑ k ∈ Finset.Icc 1 (2 * n),
        Complex.log (1 + (if Odd k then Complex.exp (Complex.I * (φ : ℂ))
          else (Complex.exp (Complex.I * (φ : ℂ)))⁻¹) *
          (Complex.exp (-(ε : ℂ) + Complex.I * (θ : ℂ))) ^ k)) -
      (((Real.pi ^ 2 / 12 - φ ^ 2 / 4 : ℝ) : ℂ) / w - Complex.log 2 / 2)‖ ≤
      192 * ε + |φ| / 2 + 2 * Real.exp (-2 * (n : ℝ) * ε) / ε + Real.exp (-2 * (n : ℝ) * ε) := by
  intro w
  let gp : ℝ → ℂ := fun t => Complex.log (1 + Complex.exp (-(t : ℂ) * w + Complex.I * (φ : ℂ)))
  let gm : ℝ → ℂ := fun t => Complex.log (1 + Complex.exp (-(t : ℂ) * w - Complex.I * (φ : ℂ)))
  have hw_re : 0 < w.re := by simp [w, hε]
  have hφ_lt : |φ| < Real.pi / 2 := lt_of_le_of_lt hφ (by linarith [Real.pi_pos])
  have hterm_eq : ∀ k ∈ Finset.Icc 1 (2 * n),
      1 + (if Odd k then Complex.exp (Complex.I * (φ : ℂ))
        else (Complex.exp (Complex.I * (φ : ℂ)))⁻¹) *
        (Complex.exp (-(ε : ℂ) + Complex.I * (θ : ℂ))) ^ k =
      if Odd k then 1 + Complex.exp (-((k : ℝ) : ℂ) * w + Complex.I * (φ : ℂ))
      else 1 + Complex.exp (-((k : ℝ) : ℂ) * w - Complex.I * (φ : ℂ)) := by
    intro k _
    rw [← Complex.exp_nat_mul]
    split_ifs
    · rw [← Complex.exp_add]
      congr 2
      simp only [w, Complex.ofReal_natCast]
      ring
    · rw [← Complex.exp_neg, ← Complex.exp_add]
      congr 2
      simp only [w, Complex.ofReal_natCast]
      ring
  have hP_exp : P n (Complex.exp (-(ε : ℂ) + Complex.I * (θ : ℂ))) (Complex.exp (Complex.I * (φ : ℂ))) =
      Complex.exp (∑ k ∈ Finset.Icc 1 (2 * n),
        Complex.log (1 + (if Odd k then Complex.exp (Complex.I * (φ : ℂ))
          else (Complex.exp (Complex.I * (φ : ℂ)))⁻¹) *
          (Complex.exp (-(ε : ℂ) + Complex.I * (θ : ℂ))) ^ k)) := by
    unfold P
    rw [Complex.exp_sum]
    refine Finset.prod_congr rfl fun k hk => ?_
    rw [Complex.exp_log]
    rw [hterm_eq k hk]
    split_ifs
    · exact Complex.slitPlane_ne_zero (local_slit_and_norm hε (Nat.cast_nonneg k) hθ hφ).1
    · have hsn := (local_slit_and_norm hε (Nat.cast_nonneg k) hθ (φ := -φ) (by simpa using hφ)).1
      have heq : -((k : ℝ) : ℂ) * w + Complex.I * ((-φ : ℝ) : ℂ) =
          -((k : ℝ) : ℂ) * w - Complex.I * (φ : ℂ) := by push_cast; ring
      exact Complex.slitPlane_ne_zero (heq ▸ hsn)
  constructor
  · rw [add_sub_cancel, hP_exp]
  -- Now bound the sum minus ((π^2/12 - φ^2/4)/w - log 2 / 2)
  have hsum_split :
      (∑ k ∈ Finset.Icc 1 (2 * n),
        Complex.log (1 + (if Odd k then Complex.exp (Complex.I * (φ : ℂ))
          else (Complex.exp (Complex.I * (φ : ℂ)))⁻¹) *
          (Complex.exp (-(ε : ℂ) + Complex.I * (θ : ℂ))) ^ k)) =
      (∑ j ∈ Finset.range n, gp (2 * (j : ℝ) + 1)) +
      (∑ j ∈ Finset.range n, gm (2 * (j : ℝ) + 2)) := by
    rw [Finset.sum_congr rfl fun k hk => by rw [hterm_eq k hk], sum_Icc_two_mul]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      have hodd : Odd (2 * j + 1) := ⟨j, rfl⟩
      simp only [hodd, ↓reduceIte, gp, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    · refine Finset.sum_congr rfl fun j _ => ?_
      have heven : ¬ Odd (2 * j + 2) := by
        rw [Nat.not_odd_iff_even]; exact ⟨j + 1, by ring⟩
      simp only [heven, ↓reduceIte, gm, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  rw [hsum_split]
  -- Apply midpoint rule to gp and trapezoidal rule to gm on [2j, 2j+2]
  have hgp_d := local_g_derivs hε hθ hφ
  have hgm_d := local_g_derivs hε hθ (φ := -φ) (by simpa using hφ)
  have hgm_eq : ∀ t : ℝ, gm t = Complex.log (1 + Complex.exp (-(t : ℂ) * w + Complex.I * ((-φ : ℝ) : ℂ))) := by
    intro t; simp only [gm]; congr 2; push_cast; ring
  have hmid_step : ∀ j : ℕ,
      ‖(∫ t in (2 * (j : ℝ))..(2 * (j : ℝ) + 2), gp t) - 2 * gp (2 * (j : ℝ) + 1)‖ ≤
        128 * ε ^ 2 * Real.exp (-(2 * (j : ℝ)) * ε) := by
    intro j
    have ha0 : (0 : ℝ) ≤ 2 * (j : ℝ) := by positivity
    have hab : (2 * (j : ℝ)) ≤ 2 * (j : ℝ) + 2 := by linarith
    have hbd : ∀ t ∈ Set.Icc (2 * (j : ℝ)) (2 * (j : ℝ) + 2),
        ‖w ^ 2 * Complex.exp (-(t : ℂ) * w + Complex.I * (φ : ℂ)) /
          (1 + Complex.exp (-(t : ℂ) * w + Complex.I * (φ : ℂ))) ^ 2‖ ≤
        16 * ε ^ 2 * Real.exp (-(2 * (j : ℝ)) * ε) := by
      intro t ht
      have h1 := hgp_d.2.2 t (le_trans ha0 ht.1)
      have h2 : Real.exp (-t * ε) ≤ Real.exp (-(2 * (j : ℝ)) * ε) :=
        Real.exp_le_exp.mpr (by nlinarith [ht.1])
      exact le_trans h1 (mul_le_mul_of_nonneg_left h2 (by positivity))
    have hres := norm_integral_sub_midpoint_le hab (by positivity)
      (fun t ht => hgp_d.1 t (le_trans ha0 ht.1))
      (fun t ht => hgp_d.2.1 t (le_trans ha0 ht.1)) hbd
    have hmid_pt : (2 * (j : ℝ) + (2 * (j : ℝ) + 2)) / 2 = 2 * (j : ℝ) + 1 := by ring
    have hlen : (2 * (j : ℝ) + 2) - 2 * (j : ℝ) = 2 := by ring
    rw [hmid_pt, hlen] at hres
    have htwo : ((2 : ℝ) : ℂ) = 2 := by norm_num
    rw [htwo] at hres
    linarith
  have htrap_step : ∀ j : ℕ,
      ‖(∫ t in (2 * (j : ℝ))..(2 * (j : ℝ) + 2), gm t) - (gm (2 * (j : ℝ)) + gm (2 * (j : ℝ) + 2))‖ ≤
        256 * ε ^ 2 * Real.exp (-(2 * (j : ℝ)) * ε) := by
    intro j
    have ha0 : (0 : ℝ) ≤ 2 * (j : ℝ) := by positivity
    have hab : (2 * (j : ℝ)) ≤ 2 * (j : ℝ) + 2 := by linarith
    have hbd : ∀ t ∈ Set.Icc (2 * (j : ℝ)) (2 * (j : ℝ) + 2),
        ‖w ^ 2 * Complex.exp (-(t : ℂ) * w + Complex.I * ((-φ : ℝ) : ℂ)) /
          (1 + Complex.exp (-(t : ℂ) * w + Complex.I * ((-φ : ℝ) : ℂ))) ^ 2‖ ≤
        16 * ε ^ 2 * Real.exp (-(2 * (j : ℝ)) * ε) := by
      intro t ht
      have h1 := hgm_d.2.2 t (le_trans ha0 ht.1)
      have h2 : Real.exp (-t * ε) ≤ Real.exp (-(2 * (j : ℝ)) * ε) :=
        Real.exp_le_exp.mpr (by nlinarith [ht.1])
      exact le_trans h1 (mul_le_mul_of_nonneg_left h2 (by positivity))
    have hres := norm_integral_sub_trapezoid_le hab (by positivity)
      (fun t ht => by
        have := hgm_d.1 t (le_trans ha0 ht.1)
        exact this.congr_of_eventuallyEq (Filter.Eventually.of_forall hgm_eq))
      (fun t ht => hgm_d.2.1 t (le_trans ha0 ht.1)) hbd
    have hlen : (2 * (j : ℝ) + 2) - 2 * (j : ℝ) = 2 := by ring
    rw [hlen] at hres
    have hdiv : ((2 : ℝ) : ℂ) / 2 = 1 := by norm_num
    rw [hdiv, one_mul] at hres
    linarith
  -- Sum over j ∈ range n using integral_sum_adjacent_intervals
  have hgp_int : ∀ a b : ℝ, 0 ≤ a → a ≤ b → IntervalIntegrable gp volume a b := by
    intro a b ha hab
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hab]
    exact fun t ht => (hgp_d.1 t (le_trans ha ht.1)).continuousAt.continuousWithinAt
  have hgm_int : ∀ a b : ℝ, 0 ≤ a → a ≤ b → IntervalIntegrable gm volume a b := by
    intro a b ha hab
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hab]
    exact fun t ht => ((hgm_d.1 t (le_trans ha ht.1)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall hgm_eq)).continuousAt.continuousWithinAt
  have hgp_sum_int :
      ∑ j ∈ Finset.range n, (∫ t in (2 * (j : ℝ))..(2 * (j : ℝ) + 2), gp t) =
        ∫ t in (0 : ℝ)..(2 * (n : ℝ)), gp t := by
    have h := intervalIntegral.sum_integral_adjacent_intervals (f := gp)
      (a := fun j : ℕ => 2 * (j : ℝ)) (n := n) (fun j _ => by
        have hstep : 2 * ((j + 1 : ℕ) : ℝ) = 2 * (j : ℝ) + 2 := by push_cast; ring
        rw [hstep]
        exact hgp_int (2 * (j : ℝ)) (2 * (j : ℝ) + 2) (by positivity) (by linarith))
    simp only [Nat.cast_zero, mul_zero] at h
    rw [← h]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hstep : 2 * ((j + 1 : ℕ) : ℝ) = 2 * (j : ℝ) + 2 := by push_cast; ring
    rw [hstep]
  have hgm_sum_int :
      ∑ j ∈ Finset.range n, (∫ t in (2 * (j : ℝ))..(2 * (j : ℝ) + 2), gm t) =
        ∫ t in (0 : ℝ)..(2 * (n : ℝ)), gm t := by
    have h := intervalIntegral.sum_integral_adjacent_intervals (f := gm)
      (a := fun j : ℕ => 2 * (j : ℝ)) (n := n) (fun j _ => by
        have hstep : 2 * ((j + 1 : ℕ) : ℝ) = 2 * (j : ℝ) + 2 := by push_cast; ring
        rw [hstep]
        exact hgm_int (2 * (j : ℝ)) (2 * (j : ℝ) + 2) (by positivity) (by linarith))
    simp only [Nat.cast_zero, mul_zero] at h
    rw [← h]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hstep : 2 * ((j + 1 : ℕ) : ℝ) = 2 * (j : ℝ) + 2 := by push_cast; ring
    rw [hstep]
  have htrap_alg := sum_trap_telescope gm n
  have hmid_tot :
      ‖(∫ t in (0 : ℝ)..(2 * (n : ℝ)), gp t) - 2 * ∑ j ∈ Finset.range n, gp (2 * (j : ℝ) + 1)‖ ≤
        128 * ε := by
    rw [← hgp_sum_int, Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc ‖∑ j ∈ Finset.range n, ((∫ t in (2 * (j : ℝ))..(2 * (j : ℝ) + 2), gp t) - 2 * gp (2 * (j : ℝ) + 1))‖
        ≤ ∑ j ∈ Finset.range n, ‖(∫ t in (2 * (j : ℝ))..(2 * (j : ℝ) + 2), gp t) - 2 * gp (2 * (j : ℝ) + 1)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range n, (128 * ε ^ 2 * Real.exp (-(2 * (j : ℝ)) * ε)) :=
          Finset.sum_le_sum fun j _ => hmid_step j
      _ = 128 * ε ^ 2 * ∑ j ∈ Finset.range n, Real.exp (-(2 * (j : ℝ)) * ε) := by
          rw [← Finset.mul_sum]
      _ ≤ 128 * ε ^ 2 * (1 / ε) :=
          mul_le_mul_of_nonneg_left (geom_sum_exp_le hε hε1 n) (by positivity)
      _ = 128 * ε := by field_simp [hε.ne']
  have htrap_tot :
      ‖(∫ t in (0 : ℝ)..(2 * (n : ℝ)), gm t) -
        (gm 0 - gm (2 * (n : ℝ)) + 2 * ∑ j ∈ Finset.range n, gm (2 * (j : ℝ) + 2))‖ ≤
        256 * ε := by
    rw [← hgm_sum_int, ← htrap_alg, ← Finset.sum_sub_distrib]
    calc ‖∑ j ∈ Finset.range n, ((∫ t in (2 * (j : ℝ))..(2 * (j : ℝ) + 2), gm t) -
          (gm (2 * (j : ℝ)) + gm (2 * (j : ℝ) + 2)))‖
        ≤ ∑ j ∈ Finset.range n, ‖(∫ t in (2 * (j : ℝ))..(2 * (j : ℝ) + 2), gm t) -
          (gm (2 * (j : ℝ)) + gm (2 * (j : ℝ) + 2))‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range n, (256 * ε ^ 2 * Real.exp (-(2 * (j : ℝ)) * ε)) :=
          Finset.sum_le_sum fun j _ => htrap_step j
      _ = 256 * ε ^ 2 * ∑ j ∈ Finset.range n, Real.exp (-(2 * (j : ℝ)) * ε) := by
          rw [← Finset.mul_sum]
      _ ≤ 256 * ε ^ 2 * (1 / ε) :=
          mul_le_mul_of_nonneg_left (geom_sum_exp_le hε hε1 n) (by positivity)
      _ = 256 * ε := by field_simp [hε.ne']
  -- Split ∫_{Ioi 0} = ∫_0^{2n} + ∫_{Ioi (2n)}
  have hgp_Ioi : IntegrableOn gp (Set.Ioi 0) volume :=
    integrableOn_log_one_add_exp_w hw_re hφ_lt fun t ht =>
      (local_slit_and_norm hε (le_of_lt ht) hθ hφ).1
  have hgm_Ioi : IntegrableOn gm (Set.Ioi 0) volume := by
    have h := integrableOn_log_one_add_exp_w hw_re (φ := -φ) (by simpa using hφ_lt) fun t ht =>
      (local_slit_and_norm hε (le_of_lt ht) hθ (φ := -φ) (by simpa using hφ)).1
    exact h.congr_fun (fun t _ => (hgm_eq t).symm) measurableSet_Ioi
  have hgp_split : (∫ t in Set.Ioi (0 : ℝ), gp t) =
      (∫ t in (0 : ℝ)..(2 * (n : ℝ)), gp t) + (∫ t in Set.Ioi (2 * (n : ℝ)), gp t) := by
    rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ)),
      ← setIntegral_union (Set.Ioc_disjoint_Ioi_same) measurableSet_Ioi
        (hgp_Ioi.mono_set Set.Ioc_subset_Ioi_self)
        (hgp_Ioi.mono_set (Set.Ioi_subset_Ioi (by positivity))),
      Set.Ioc_union_Ioi_eq_Ioi (by positivity)]
  have hgm_split : (∫ t in Set.Ioi (0 : ℝ), gm t) =
      (∫ t in (0 : ℝ)..(2 * (n : ℝ)), gm t) + (∫ t in Set.Ioi (2 * (n : ℝ)), gm t) := by
    rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ)),
      ← setIntegral_union (Set.Ioc_disjoint_Ioi_same) measurableSet_Ioi
        (hgm_Ioi.mono_set Set.Ioc_subset_Ioi_self)
        (hgm_Ioi.mono_set (Set.Ioi_subset_Ioi (by positivity))),
      Set.Ioc_union_Ioi_eq_Ioi (by positivity)]
  -- Bound tails ∫_{Ioi (2n)} gp and gm
  have htail_bd : ∀ (ψ : ℝ),
      ‖∫ t in Set.Ioi (2 * (n : ℝ)),
          Complex.log (1 + Complex.exp (-(t : ℂ) * w + Complex.I * (ψ : ℂ)))‖ ≤
        2 * Real.exp (-2 * (n : ℝ) * ε) / ε := by
    intro ψ
    have hint_exp : IntegrableOn (fun t : ℝ => 2 * Real.exp (-ε * t)) (Set.Ioi (2 * (n : ℝ))) volume :=
      (integrableOn_exp_mul_Ioi (by linarith) (2 * (n : ℝ))).const_mul 2
    have hpt : ∀ t ∈ Set.Ioi (2 * (n : ℝ)),
        ‖Complex.log (1 + Complex.exp (-(t : ℂ) * w + Complex.I * (ψ : ℂ)))‖ ≤ 2 * Real.exp (-ε * t) := by
      intro t ht
      have hnorm : ‖Complex.exp (-(t : ℂ) * w + Complex.I * (ψ : ℂ))‖ = Real.exp (-ε * t) := by
        rw [Complex.norm_exp]
        have : (-(t : ℂ) * w + Complex.I * (ψ : ℂ)).re = -ε * t := by simp [w, mul_comm]
        rw [this]
      have hle : ‖Complex.exp (-(t : ℂ) * w + Complex.I * (ψ : ℂ))‖ ≤ 1 / 2 := by
        rw [hnorm]
        have h1 : -ε * t ≤ -1 := by nlinarith [ht.out]
        have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        calc Real.exp (-ε * t) ≤ Real.exp (-1) := Real.exp_le_exp.mpr h1
          _ = (Real.exp 1)⁻¹ := Real.exp_neg 1
          _ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ (by norm_num) he
      calc ‖Complex.log (1 + Complex.exp (-(t : ℂ) * w + Complex.I * (ψ : ℂ)))‖
          ≤ 2 * ‖Complex.exp (-(t : ℂ) * w + Complex.I * (ψ : ℂ))‖ := norm_log_one_add_le_two_mul hle
        _ = 2 * Real.exp (-ε * t) := by rw [hnorm]
    have h1 := norm_integral_le_of_norm_le hint_exp.integrable
      ((ae_restrict_mem measurableSet_Ioi).mono hpt)
    rw [integral_const_mul, integral_exp_mul_Ioi (by linarith)] at h1
    have hval : 2 * (-Real.exp (-ε * (2 * (n : ℝ))) / -ε) = 2 * Real.exp (-2 * (n : ℝ) * ε) / ε := by
      rw [neg_div_neg_eq, mul_div_assoc]
      have harg : -ε * (2 * (n : ℝ)) = -2 * (n : ℝ) * ε := by ring
      rw [harg]
    linarith
  have htail_p : ‖∫ t in Set.Ioi (2 * (n : ℝ)), gp t‖ ≤ 2 * Real.exp (-2 * (n : ℝ) * ε) / ε :=
    htail_bd φ
  have htail_m : ‖∫ t in Set.Ioi (2 * (n : ℝ)), gm t‖ ≤ 2 * Real.exp (-2 * (n : ℝ) * ε) / ε := by
    have h := htail_bd (-φ)
    have hEq : (∫ t in Set.Ioi (2 * (n : ℝ)), gm t) =
        ∫ t in Set.Ioi (2 * (n : ℝ)),
          Complex.log (1 + Complex.exp (-(t : ℂ) * w + Complex.I * ((-φ : ℝ) : ℂ))) :=
      setIntegral_congr_fun measurableSet_Ioi fun t _ => hgm_eq t
    rwa [hEq]
  have hgm_end : ‖gm (2 * (n : ℝ))‖ ≤ 2 * Real.exp (-2 * (n : ℝ) * ε) := by
    have hnorm : ‖Complex.exp (-((2 * (n : ℝ) : ℝ) : ℂ) * w - Complex.I * (φ : ℂ))‖ =
        Real.exp (-2 * (n : ℝ) * ε) := by
      rw [Complex.norm_exp]
      have : (-((2 * (n : ℝ) : ℝ) : ℂ) * w - Complex.I * (φ : ℂ)).re = -2 * (n : ℝ) * ε := by
        simp [w]
      rw [this]
    have hle : ‖Complex.exp (-((2 * (n : ℝ) : ℝ) : ℂ) * w - Complex.I * (φ : ℂ))‖ ≤ 1 / 2 := by
      rw [hnorm]
      have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      calc Real.exp (-2 * (n : ℝ) * ε) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
        _ = (Real.exp 1)⁻¹ := Real.exp_neg 1
        _ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ (by norm_num) he
    have h1 := norm_log_one_add_le_two_mul hle
    rw [hnorm] at h1
    exact h1
  have hgm0 : ‖gm 0 - Complex.log 2‖ ≤ |φ| := by
    simpa [gm] using norm_log_one_add_exp_neg_I_sub_log_two hφ
  have hpair := integral_Ioi_log_pair hw_re hφ_lt
  have hpair' : (∫ t in Set.Ioi (0 : ℝ), gp t) + (∫ t in Set.Ioi (0 : ℝ), gm t) =
      2 * (((Real.pi ^ 2 / 12 - φ ^ 2 / 4 : ℝ) : ℂ) / w) := by
    rw [hpair]
    have h2 : ((Real.pi ^ 2 / 6 - φ ^ 2 / 2 : ℝ) : ℂ) =
        2 * ((Real.pi ^ 2 / 12 - φ ^ 2 / 4 : ℝ) : ℂ) := by
      push_cast; ring
    rw [h2, mul_div_assoc]
  have hcomb :
      2 * (((∑ j ∈ Finset.range n, gp (2 * (j : ℝ) + 1)) +
            (∑ j ∈ Finset.range n, gm (2 * (j : ℝ) + 2))) -
           (((Real.pi ^ 2 / 12 - φ ^ 2 / 4 : ℝ) : ℂ) / w - Complex.log 2 / 2)) =
      -((∫ t in (0 : ℝ)..(2 * (n : ℝ)), gp t) - 2 * ∑ j ∈ Finset.range n, gp (2 * (j : ℝ) + 1)) -
      ((∫ t in (0 : ℝ)..(2 * (n : ℝ)), gm t) -
        (gm 0 - gm (2 * (n : ℝ)) + 2 * ∑ j ∈ Finset.range n, gm (2 * (j : ℝ) + 2))) -
      (∫ t in Set.Ioi (2 * (n : ℝ)), gp t) -
      (∫ t in Set.Ioi (2 * (n : ℝ)), gm t) -
      (gm 0 - Complex.log 2) + gm (2 * (n : ℝ)) := by
    linear_combination -(hgp_split + hgm_split - hpair')
  have hnorm2 :
      ‖2 * (((∑ j ∈ Finset.range n, gp (2 * (j : ℝ) + 1)) +
            (∑ j ∈ Finset.range n, gm (2 * (j : ℝ) + 2))) -
           (((Real.pi ^ 2 / 12 - φ ^ 2 / 4 : ℝ) : ℂ) / w - Complex.log 2 / 2))‖ ≤
        384 * ε + |φ| + 2 * (2 * Real.exp (-2 * (n : ℝ) * ε) / ε) + 2 * Real.exp (-2 * (n : ℝ) * ε) := by
    rw [hcomb]
    have t1 := norm_add_le
      (-((∫ t in (0 : ℝ)..(2 * (n : ℝ)), gp t) - 2 * ∑ j ∈ Finset.range n, gp (2 * (j : ℝ) + 1)) -
      ((∫ t in (0 : ℝ)..(2 * (n : ℝ)), gm t) -
        (gm 0 - gm (2 * (n : ℝ)) + 2 * ∑ j ∈ Finset.range n, gm (2 * (j : ℝ) + 2))) -
      (∫ t in Set.Ioi (2 * (n : ℝ)), gp t) -
      (∫ t in Set.Ioi (2 * (n : ℝ)), gm t) -
      (gm 0 - Complex.log 2)) (gm (2 * (n : ℝ)))
    have t2 := norm_sub_le
      (-((∫ t in (0 : ℝ)..(2 * (n : ℝ)), gp t) - 2 * ∑ j ∈ Finset.range n, gp (2 * (j : ℝ) + 1)) -
      ((∫ t in (0 : ℝ)..(2 * (n : ℝ)), gm t) -
        (gm 0 - gm (2 * (n : ℝ)) + 2 * ∑ j ∈ Finset.range n, gm (2 * (j : ℝ) + 2))) -
      (∫ t in Set.Ioi (2 * (n : ℝ)), gp t) -
      (∫ t in Set.Ioi (2 * (n : ℝ)), gm t)) (gm 0 - Complex.log 2)
    have t3 := norm_sub_le
      (-((∫ t in (0 : ℝ)..(2 * (n : ℝ)), gp t) - 2 * ∑ j ∈ Finset.range n, gp (2 * (j : ℝ) + 1)) -
      ((∫ t in (0 : ℝ)..(2 * (n : ℝ)), gm t) -
        (gm 0 - gm (2 * (n : ℝ)) + 2 * ∑ j ∈ Finset.range n, gm (2 * (j : ℝ) + 2))) -
      (∫ t in Set.Ioi (2 * (n : ℝ)), gp t)) (∫ t in Set.Ioi (2 * (n : ℝ)), gm t)
    have t4 := norm_sub_le
      (-((∫ t in (0 : ℝ)..(2 * (n : ℝ)), gp t) - 2 * ∑ j ∈ Finset.range n, gp (2 * (j : ℝ) + 1)) -
      ((∫ t in (0 : ℝ)..(2 * (n : ℝ)), gm t) -
        (gm 0 - gm (2 * (n : ℝ)) + 2 * ∑ j ∈ Finset.range n, gm (2 * (j : ℝ) + 2))))
      (∫ t in Set.Ioi (2 * (n : ℝ)), gp t)
    have t5 := norm_sub_le
      (-((∫ t in (0 : ℝ)..(2 * (n : ℝ)), gp t) - 2 * ∑ j ∈ Finset.range n, gp (2 * (j : ℝ) + 1)))
      ((∫ t in (0 : ℝ)..(2 * (n : ℝ)), gm t) -
        (gm 0 - gm (2 * (n : ℝ)) + 2 * ∑ j ∈ Finset.range n, gm (2 * (j : ℝ) + 2)))
    rw [norm_neg] at t5
    linarith
  rw [norm_mul, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num] at hnorm2
  linarith

/-! ### Section 4: Saddle-point scales and local Gaussian integral -/

private noncomputable def epsN (n : ℕ) : ℝ := Real.pi / (2 * Real.sqrt (3 * (n : ℝ)))
private noncomputable def sN (n : ℕ) : ℝ := (epsN n) ^ ((1 : ℝ) / 12)
private noncomputable def deltaT (n : ℕ) : ℝ := (sN n) ^ 17
private noncomputable def deltaP (n : ℕ) : ℝ := (sN n) ^ 4

private noncomputable def mainTerm (n : ℕ) : ℝ :=
  1 / ((2 : ℝ) ^ ((5 : ℝ) / 2) * Real.sqrt 3) *
    Real.exp (Real.pi * Real.sqrt ((n : ℝ) / 3)) / (n : ℝ)

private noncomputable def integrand (n : ℕ) (θ φ : ℝ) : ℂ :=
  P n (Complex.exp (-(epsN n : ℂ) + Complex.I * (θ : ℂ))) (Complex.exp (Complex.I * (φ : ℂ))) *
    Complex.exp ((n : ℂ) * ((epsN n : ℂ) - Complex.I * (θ : ℂ)))

private lemma epsN_pos {n : ℕ} (hn : 0 < n) : 0 < epsN n := by
  unfold epsN
  have h1 : (0 : ℝ) < 3 * (n : ℝ) := by positivity
  exact div_pos Real.pi_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr h1))

private lemma sN_pos {n : ℕ} (hn : 0 < n) : 0 < sN n :=
  Real.rpow_pos_of_pos (epsN_pos hn) _

private lemma sN_pow_twelve {n : ℕ} (hn : 0 < n) : (sN n) ^ 12 = epsN n := by
  unfold sN
  rw [← Real.rpow_natCast, ← Real.rpow_mul (epsN_pos hn).le]
  norm_num

private lemma twelve_mul_n_mul_epsN_sq {n : ℕ} (hn : 0 < n) :
    12 * (n : ℝ) * (epsN n) ^ 2 = Real.pi ^ 2 := by
  unfold epsN
  have hnn : (0 : ℝ) ≤ 3 * (n : ℝ) := by positivity
  have hne : Real.sqrt (3 * (n : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [div_pow, mul_pow, Real.sq_sqrt hnn]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp [hn0]
  ring

private lemma two_mul_n_mul_epsN {n : ℕ} (hn : 0 < n) :
    2 * (n : ℝ) * epsN n = Real.pi * Real.sqrt ((n : ℝ) / 3) := by
  have hsq1 : (2 * (n : ℝ) * epsN n) ^ 2 = (Real.pi * Real.sqrt ((n : ℝ) / 3)) ^ 2 := by
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (n : ℝ) / 3)]
    have h1 := twelve_mul_n_mul_epsN_sq hn
    calc (2 : ℝ) ^ 2 * (n : ℝ) ^ 2 * (epsN n) ^ 2 = (n : ℝ) / 3 * (12 * (n : ℝ) * (epsN n) ^ 2) := by ring
      _ = (n : ℝ) / 3 * Real.pi ^ 2 := by rw [h1]
      _ = Real.pi ^ 2 * ((n : ℝ) / 3) := by ring
  have hpos1 : 0 ≤ 2 * (n : ℝ) * epsN n := by positivity [epsN_pos hn]
  have hpos2 : 0 ≤ Real.pi * Real.sqrt ((n : ℝ) / 3) := by positivity [Real.pi_pos]
  nlinarith [sq_nonneg (2 * (n : ℝ) * epsN n - Real.pi * Real.sqrt ((n : ℝ) / 3))]

private lemma tendsto_epsN : Tendsto epsN atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => 3 * (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  have h2 : Tendsto (fun n : ℕ => 2 * Real.sqrt (3 * (n : ℝ))) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp h1).const_mul_atTop (by norm_num)
  exact tendsto_const_nhds.div_atTop h2

private lemma tendsto_sN : Tendsto sN atTop (𝓝 0) := by
  have hcont : ContinuousAt (fun x : ℝ => x ^ ((1 : ℝ) / 12)) 0 :=
    Real.continuousAt_rpow_const 0 ((1 : ℝ) / 12) (Or.inr (by norm_num))
  have h0 : ((0 : ℝ) ^ ((1 : ℝ) / 12)) = 0 := Real.zero_rpow (by norm_num)
  have hcomp := hcont.tendsto.comp tendsto_epsN
  rw [h0] at hcomp
  exact hcomp

private lemma two_rpow_five_div_two : (2 : ℝ) ^ ((5 : ℝ) / 2) = 4 * Real.sqrt 2 := by
  have h1 : ((2 : ℝ) ^ ((5 : ℝ) / 2)) ^ 2 = (4 * Real.sqrt 2) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hpos1 : 0 ≤ (2 : ℝ) ^ ((5 : ℝ) / 2) := by positivity
  have hpos2 : 0 ≤ 4 * Real.sqrt 2 := by positivity
  nlinarith [sq_nonneg ((2 : ℝ) ^ ((5 : ℝ) / 2) - 4 * Real.sqrt 2)]

private lemma mainTerm_pos {n : ℕ} (hn : 0 < n) : 0 < mainTerm n := by
  unfold mainTerm
  have h1 : 0 < (2 : ℝ) ^ ((5 : ℝ) / 2) := by positivity
  have h2 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h3 : 0 < Real.exp (Real.pi * Real.sqrt ((n : ℝ) / 3)) := Real.exp_pos _
  have h4 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  positivity

private lemma cexp_neg_log_two_div_two :
    Complex.exp (-(Complex.log 2 / 2)) = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
  have hlog2 : Complex.log 2 = ((Real.log 2 : ℝ) : ℂ) := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hlog2]
  have hrew : -(((Real.log 2 : ℝ) : ℂ) / 2) = ((-(Real.log 2 / 2) : ℝ) : ℂ) := by
    push_cast; ring
  rw [hrew, ← Complex.ofReal_exp]
  congr 1
  have hsq : (Real.exp (-(Real.log 2 / 2))) ^ 2 = (1 / Real.sqrt 2) ^ 2 := by
    rw [← Real.exp_nat_mul]
    have hmul : (2 : ℕ) * -(Real.log 2 / 2) = -Real.log 2 := by push_cast; ring
    rw [hmul, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2),
      div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), inv_eq_one_div]
  have hp1 : 0 ≤ Real.exp (-(Real.log 2 / 2)) := Real.exp_nonneg _
  have hp2 : 0 ≤ 1 / Real.sqrt 2 := by positivity
  nlinarith [sq_nonneg (Real.exp (-(Real.log 2 / 2)) - 1 / Real.sqrt 2)]

private lemma local_integrand_factor {n : ℕ} (hn : 0 < n) (hs : sN n ≤ 1 / 100)
    {θ φ : ℝ} (hθ : |θ| ≤ deltaT n) (hφ : |φ| ≤ deltaP n) :
    ∃ err : ℂ, ‖err‖ ≤ 3 * sN n ∧
      integrand n θ φ =
        ((1 / Real.sqrt 2 * Real.exp (Real.pi * Real.sqrt ((n : ℝ) / 3)) : ℝ) : ℂ) *
        ((Real.exp (-(Real.pi ^ 2 / (12 * (epsN n) ^ 3)) * θ ^ 2) *
          Real.exp (-(1 / (4 * epsN n)) * φ ^ 2) : ℝ) : ℂ) *
        Complex.exp err := by
  let ε : ℝ := epsN n
  let s : ℝ := sN n
  have hs_pos : 0 < s := sN_pos hn
  have hs1 : s ≤ 1 := by linarith
  have hε_pos : 0 < ε := epsN_pos hn
  have hs12 : s ^ 12 = ε := sN_pow_twelve hn
  have hε_le_s : ε ≤ s := by
    rw [← hs12]
    have : s ^ 12 ≤ s ^ 1 := pow_le_pow_of_le_one hs_pos.le hs1 (by norm_num)
    simpa using this
  have hε_small : ε ≤ 1 / 1000000 := by
    rw [← hs12]
    have : s ^ 12 ≤ (1 / 100 : ℝ) ^ 12 := pow_le_pow_left₀ hs_pos.le hs 12
    linarith [show (1 / 100 : ℝ) ^ 12 ≤ 1 / 1000000 by norm_num]
  have hε1 : ε ≤ 1 / 2 := by linarith
  have hnε_eq : 2 * (n : ℝ) * ε = Real.pi ^ 2 / (6 * ε) := by
    have h1 := twelve_mul_n_mul_epsN_sq hn
    field_simp [hε_pos.ne']
    linarith
  have hnε_ge_inv : 1 / ε ≤ 2 * (n : ℝ) * ε := by
    rw [hnε_eq]
    have hpi : (9 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    rw [div_le_div_iff₀ hε_pos (by positivity)]
    nlinarith
  have hnε : 1 ≤ 2 * (n : ℝ) * ε := by
    have : (1 : ℝ) ≤ 1 / ε := (one_le_div hε_pos).mpr (by linarith)
    linarith
  have hθ_loc : |θ| ≤ ε * (Real.pi / 8) := by
    have h1 : deltaT n = ε * s ^ 5 := by simp only [deltaT, s, ← hs12]; ring
    have hs5 : s ^ 5 ≤ 1 / 8 := by
      have : s ^ 5 ≤ (1 / 100 : ℝ) ^ 5 := pow_le_pow_left₀ hs_pos.le hs 5
      linarith [show (1 / 100 : ℝ) ^ 5 ≤ 1 / 8 by norm_num]
    have hpi : (1 / 8 : ℝ) ≤ Real.pi / 8 := by linarith [Real.pi_gt_three]
    nlinarith [hθ, h1, hε_pos]
  have hφ_loc : |φ| ≤ Real.pi / 8 := by
    have hs4 : s ^ 4 ≤ 1 / 8 := by
      have : s ^ 4 ≤ (1 / 100 : ℝ) ^ 4 := pow_le_pow_left₀ hs_pos.le hs 4
      linarith [show (1 / 100 : ℝ) ^ 4 ≤ 1 / 8 by norm_num]
    have hpi : (1 / 8 : ℝ) ≤ Real.pi / 8 := by linarith [Real.pi_gt_three]
    exact le_trans hφ (le_trans hs4 hpi)
  have hloc := local_sum_log_approx hε_pos hε1 hnε hθ_loc hφ_loc
  rcases hloc with ⟨hPeq, hEM_bd⟩
  let w : ℂ := (ε : ℂ) - Complex.I * (θ : ℂ)
  have hw_re : w.re = ε := by simp [w]
  have hw_norm_ge : ε ≤ ‖w‖ := by
    rw [← hw_re]; exact Complex.re_le_norm w
  have hw_ne : w ≠ 0 := by
    intro h; rw [h] at hw_re; simp at hw_re; linarith
  have hεC_ne : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε_pos.ne'
  let E_em : ℂ :=
    (∑ k ∈ Finset.Icc 1 (2 * n),
      Complex.log (1 + (if Odd k then Complex.exp (Complex.I * (φ : ℂ))
        else (Complex.exp (Complex.I * (φ : ℂ)))⁻¹) *
        (Complex.exp (-(ε : ℂ) + Complex.I * (θ : ℂ))) ^ k)) -
    (((Real.pi ^ 2 / 12 - φ ^ 2 / 4 : ℝ) : ℂ) / w - Complex.log 2 / 2)
  let E_t : ℂ := -(((Real.pi ^ 2 / 12 : ℝ) : ℂ) * Complex.I * (θ : ℂ) ^ 3) / ((ε : ℂ) ^ 3 * w)
  let E_p : ℂ := -(Complex.I * (φ : ℂ) ^ 2 * (θ : ℂ)) / (4 * (ε : ℂ) * w)
  have halg :
      ((Real.pi ^ 2 / 12 - φ ^ 2 / 4 : ℝ) : ℂ) / w + (n : ℂ) * w =
      ((Real.pi * Real.sqrt ((n : ℝ) / 3) : ℝ) : ℂ) +
      ((-(Real.pi ^ 2 / (12 * ε ^ 3)) * θ ^ 2 + -(1 / (4 * ε)) * φ ^ 2 : ℝ) : ℂ) +
      E_t + E_p := by
    have hnC : (n : ℂ) = ((Real.pi ^ 2 / 12 : ℝ) : ℂ) / (ε : ℂ) ^ 2 := by
      have h1 : (n : ℝ) = Real.pi ^ 2 / (12 * ε ^ 2) := by
        have := twelve_mul_n_mul_epsN_sq hn
        field_simp [hε_pos.ne']; linarith
      have h2 : ((n : ℝ) : ℂ) = ((Real.pi ^ 2 / (12 * ε ^ 2) : ℝ) : ℂ) := by rw [h1]
      simpa only [Complex.ofReal_natCast, Complex.ofReal_div, Complex.ofReal_mul,
        Complex.ofReal_pow, Complex.ofReal_ofNat] using h2.trans (by push_cast; ring)
    have hsqrtC : ((Real.pi * Real.sqrt ((n : ℝ) / 3) : ℝ) : ℂ) =
        ((Real.pi ^ 2 / (6 * ε) : ℝ) : ℂ) := by
      rw [← two_mul_n_mul_epsN hn, hnε_eq]
    rw [hnC, hsqrtC]
    simp only [E_t, E_p, w]
    push_cast
    have hw' : (ε : ℂ) - Complex.I * (θ : ℂ) ≠ 0 := hw_ne
    field_simp [hεC_ne, hw']
    ring_nf
    rw [Complex.I_sq]
    ring
  refine ⟨E_em + E_t + E_p, ?_, ?_⟩
  · -- Bound ‖E_em + E_t + E_p‖ ≤ 3 * s
    have hexp_tail : Real.exp (-2 * (n : ℝ) * ε) ≤ 2 * ε ^ 2 := by
      have h1 : Real.exp (-2 * (n : ℝ) * ε) ≤ Real.exp (-(1 / ε)) :=
        Real.exp_le_exp.mpr (by linarith)
      have h2 : (1 / ε) ^ 2 / 2 ≤ Real.exp (1 / ε) := by
        have hsum := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ε) 3
        simp [Finset.sum_range_succ, Nat.factorial] at hsum
        have heq1 : (1 / ε) ^ 2 / 2 = (ε ^ 2)⁻¹ / 2 := by rw [one_div, inv_pow]
        have heq2 : Real.exp (1 / ε) = Real.exp ε⁻¹ := by rw [one_div]
        rw [heq1, heq2]
        have hinv_pos : 0 ≤ ε⁻¹ := inv_nonneg.mpr hε_pos.le
        linarith
      have h3 : Real.exp (-(1 / ε)) ≤ 2 * ε ^ 2 := by
        rw [Real.exp_neg]
        have hpos : (0 : ℝ) < (1 / ε) ^ 2 / 2 := by positivity
        have hinv := inv_anti₀ hpos h2
        have hval : ((1 / ε) ^ 2 / 2)⁻¹ = 2 * ε ^ 2 := by field_simp [hε_pos.ne']
        linarith
      linarith
    have hE_em_bd : ‖E_em‖ ≤ s := by
      have h1 : 2 * Real.exp (-2 * (n : ℝ) * ε) / ε ≤ 4 * ε := by
        have hmul : 2 * Real.exp (-2 * (n : ℝ) * ε) ≤ 2 * (2 * ε ^ 2) := by linarith
        have hdiv := div_le_div_of_nonneg_right hmul hε_pos.le
        have hval : 2 * (2 * ε ^ 2) / ε = 4 * ε := by field_simp [hε_pos.ne']; ring
        linarith
      have h2 : Real.exp (-2 * (n : ℝ) * ε) ≤ ε := by nlinarith [hexp_tail, hε_small]
      have h3 : 197 * ε ≤ s / 2 := by
        have hε_s2 : ε ≤ s ^ 2 := by
          rw [← hs12]
          exact pow_le_pow_of_le_one hs_pos.le hs1 (by norm_num)
        nlinarith [hs, hs_pos]
      have h4 : |φ| / 2 ≤ s / 2 := by
        have hs4 : s ^ 4 ≤ s := by
          have := pow_le_pow_of_le_one hs_pos.le hs1 (by norm_num : 1 ≤ 4)
          simpa using this
        have hφ_le : |φ| ≤ s ^ 4 := hφ
        linarith
      linarith
    have hE_t_bd : ‖E_t‖ ≤ s := by
      have hnorm_eq : ‖E_t‖ = (Real.pi ^ 2 / 12) * |θ| ^ 3 / (ε ^ 3 * ‖w‖) := by
        simp only [E_t, norm_div, norm_neg, norm_mul, norm_pow, Complex.norm_I, mul_one,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε_pos,
          abs_of_pos Real.pi_pos, abs_of_pos (by norm_num : (0 : ℝ) < 12)]
      rw [hnorm_eq]
      have hpi : Real.pi ^ 2 / 12 ≤ 2 := by
        have hlt : Real.pi ^ 2 < 16 := by nlinarith [Real.pi_lt_four, Real.pi_pos]
        linarith
      have hden : ε ^ 4 ≤ ε ^ 3 * ‖w‖ := by
        calc ε ^ 4 = ε ^ 3 * ε := by ring
          _ ≤ ε ^ 3 * ‖w‖ := mul_le_mul_of_nonneg_left hw_norm_ge (pow_nonneg hε_pos.le 3)
      have hnum : (Real.pi ^ 2 / 12) * |θ| ^ 3 ≤ 2 * (s ^ 17) ^ 3 := by
        have hth3 : |θ| ^ 3 ≤ (s ^ 17) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hθ 3
        exact mul_le_mul hpi hth3 (pow_nonneg (abs_nonneg θ) 3) (by norm_num)
      have hdiv_eq : (2 * (s ^ 17) ^ 3) / ε ^ 4 = 2 * s ^ 3 := by
        rw [← hs12]
        have hpow : 2 * (s ^ 17) ^ 3 = (2 * s ^ 3) * (s ^ 12) ^ 4 := by ring
        rw [hpow, mul_div_cancel_right₀ _ (by positivity)]
      have hs2 : 2 * s ^ 2 ≤ 1 := by
        have : s ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := pow_le_pow_left₀ hs_pos.le hs 2
        linarith [show (1 / 100 : ℝ) ^ 2 ≤ 1 / 2 by norm_num]
      calc (Real.pi ^ 2 / 12) * |θ| ^ 3 / (ε ^ 3 * ‖w‖)
          ≤ (2 * (s ^ 17) ^ 3) / ε ^ 4 := div_le_div₀ (by positivity) hnum (by positivity) hden
        _ = 2 * s ^ 3 := hdiv_eq
        _ = (2 * s ^ 2) * s := by ring
        _ ≤ 1 * s := mul_le_mul_of_nonneg_right hs2 hs_pos.le
        _ = s := one_mul s
    have hE_p_bd : ‖E_p‖ ≤ s := by
      have hnorm_eq : ‖E_p‖ = |φ| ^ 2 * |θ| / (4 * ε * ‖w‖) := by
        simp only [E_p, norm_div, norm_neg, norm_mul, norm_pow, Complex.norm_I, one_mul,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε_pos,
          show ‖(4 : ℂ)‖ = (4 : ℝ) by norm_num]
      rw [hnorm_eq]
      have hden : 4 * ε ^ 2 ≤ 4 * ε * ‖w‖ := by
        calc 4 * ε ^ 2 = (4 * ε) * ε := by ring
          _ ≤ (4 * ε) * ‖w‖ := mul_le_mul_of_nonneg_left hw_norm_ge (by positivity)
      have hnum : |φ| ^ 2 * |θ| ≤ (s ^ 4) ^ 2 * s ^ 17 := by
        have h1 : |φ| ^ 2 ≤ (s ^ 4) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hφ 2
        exact mul_le_mul h1 hθ (abs_nonneg _) (by positivity)
      have hdiv_eq : ((s ^ 4) ^ 2 * s ^ 17) / (4 * ε ^ 2) = s / 4 := by
        rw [← hs12]
        have hpow : (s ^ 4) ^ 2 * s ^ 17 = (s / 4) * (4 * (s ^ 12) ^ 2) := by ring
        rw [hpow, mul_div_cancel_right₀ _ (by positivity)]
      calc |φ| ^ 2 * |θ| / (4 * ε * ‖w‖)
          ≤ ((s ^ 4) ^ 2 * s ^ 17) / (4 * ε ^ 2) :=
            div_le_div₀ (by positivity) hnum (by positivity) hden
        _ = s / 4 := hdiv_eq
        _ ≤ s := by linarith
    have htri := norm_add_le (E_em + E_t) E_p
    have htri2 := norm_add_le E_em E_t
    linarith
  · -- Algebraic identity for integrand
    unfold integrand
    change P n (Complex.exp (-(ε : ℂ) + Complex.I * (θ : ℂ))) (Complex.exp (Complex.I * (φ : ℂ))) *
        Complex.exp ((n : ℂ) * w) = _
    rw [hPeq, ← Complex.exp_add]
    have hexp_eq :
        ((Real.pi ^ 2 / 12 - φ ^ 2 / 4 : ℝ) : ℂ) / w - Complex.log 2 / 2 + E_em + (n : ℂ) * w =
        -(Complex.log 2 / 2) + ((Real.pi * Real.sqrt ((n : ℝ) / 3) : ℝ) : ℂ) +
        ((-(Real.pi ^ 2 / (12 * ε ^ 3)) * θ ^ 2 + -(1 / (4 * ε)) * φ ^ 2 : ℝ) : ℂ) +
        (E_em + E_t + E_p) := by
      linear_combination halg
    rw [hexp_eq, Complex.exp_add, Complex.exp_add, Complex.exp_add, cexp_neg_log_two_div_two]
    rw [← Complex.ofReal_exp, ← Complex.ofReal_exp, Real.exp_add]
    push_cast
    ring

private lemma tendsto_gaussian_interval :
    Tendsto (fun M : ℝ => ∫ u in (-M)..M, Real.exp (-u ^ 2)) atTop (𝓝 (Real.sqrt Real.pi)) := by
  have hint : Integrable (fun u : ℝ => Real.exp (-u ^ 2)) volume := by
    simpa using integrable_exp_neg_mul_sq zero_lt_one
  have h1 := MeasureTheory.intervalIntegral_tendsto_integral hint
    tendsto_neg_atTop_atBot tendsto_id
  have hval : ∫ u : ℝ, Real.exp (-u ^ 2) = Real.sqrt Real.pi := by
    have := integral_gaussian 1
    simpa using this
  rwa [hval] at h1

private lemma gaussian_box_ratio_tendsto :
    Tendsto (fun n : ℕ =>
      (1 / (2 * Real.pi) ^ 2) * (1 / Real.sqrt 2) *
      (∫ θ in (-deltaT n)..(deltaT n), Real.exp (-(Real.pi ^ 2 / (12 * (epsN n) ^ 3)) * θ ^ 2)) *
      (∫ φ in (-deltaP n)..(deltaP n), Real.exp (-(1 / (4 * epsN n)) * φ ^ 2)) /
      (1 / ((2 : ℝ) ^ ((5 : ℝ) / 2) * Real.sqrt 3) / (n : ℝ))) atTop (𝓝 1) := by
  have hscale : ∀ (a d : ℝ), 0 < a →
      ∫ x in (-d)..d, Real.exp (-a * x ^ 2) =
        (Real.sqrt a)⁻¹ * ∫ u in (-(Real.sqrt a * d))..(Real.sqrt a * d), Real.exp (-u ^ 2) := by
    intro a d ha
    have hsq : ∀ x : ℝ, -a * x ^ 2 = -(Real.sqrt a * x) ^ 2 := by
      intro x; rw [mul_pow, Real.sq_sqrt ha.le]; ring
    simp_rw [hsq]
    have hsub := intervalIntegral.integral_comp_mul_left (f := fun u : ℝ => Real.exp (-u ^ 2))
      (c := Real.sqrt a) (a := -d) (b := d) (Real.sqrt_pos.mpr ha).ne'
    simpa [mul_neg, smul_eq_mul] using hsub
  have hM1 : Tendsto (fun n : ℕ => Real.sqrt (Real.pi ^ 2 / (12 * (epsN n) ^ 3)) * deltaT n)
      atTop atTop := by
    have hev : ∀ᶠ n : ℕ in atTop,
        Real.sqrt (Real.pi ^ 2 / (12 * (epsN n) ^ 3)) * deltaT n =
          (Real.pi / Real.sqrt 12) * (sN n)⁻¹ := by
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hpos : 0 < n := by omega
      have hs : 0 < sN n := sN_pos hpos
      have hs12 : (sN n) ^ 12 = epsN n := sN_pow_twelve hpos
      have h1 : Real.pi ^ 2 / (12 * (epsN n) ^ 3) =
          (Real.pi / (Real.sqrt 12 * (sN n) ^ 18)) ^ 2 := by
        rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 12), ← hs12]
        ring
      rw [h1, Real.sqrt_sq (by positivity [Real.pi_pos])]
      unfold deltaT
      have hmul : Real.pi / (Real.sqrt 12 * (sN n) ^ 18) * (sN n) ^ 17 =
          (Real.pi / Real.sqrt 12) * (sN n)⁻¹ := by
        have h12 : Real.sqrt 12 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        field_simp [hs.ne', h12]
      exact hmul
    rw [tendsto_congr' hev]
    have hinv : Tendsto (fun n : ℕ => (sN n)⁻¹) atTop atTop :=
      Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        tendsto_sN (by filter_upwards [Filter.eventually_ge_atTop 1] with n hn; exact sN_pos (by omega)))
    exact hinv.const_mul_atTop (div_pos Real.pi_pos (Real.sqrt_pos.mpr (by norm_num)))
  have hM2 : Tendsto (fun n : ℕ => Real.sqrt (1 / (4 * epsN n)) * deltaP n) atTop atTop := by
    have hev : ∀ᶠ n : ℕ in atTop,
        Real.sqrt (1 / (4 * epsN n)) * deltaP n = (1 / 2) * ((sN n)⁻¹) ^ 2 := by
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hpos : 0 < n := by omega
      have hs : 0 < sN n := sN_pos hpos
      have hs12 : (sN n) ^ 12 = epsN n := sN_pow_twelve hpos
      have h1 : 1 / (4 * epsN n) = (1 / (2 * (sN n) ^ 6)) ^ 2 := by
        rw [div_pow, one_pow, mul_pow, ← hs12]; ring
      rw [h1, Real.sqrt_sq (by positivity)]
      unfold deltaP
      field_simp [hs.ne']
    rw [tendsto_congr' hev]
    have hinv : Tendsto (fun n : ℕ => (sN n)⁻¹) atTop atTop :=
      Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        tendsto_sN (by filter_upwards [Filter.eventually_ge_atTop 1] with n hn; exact sN_pos (by omega)))
    exact ((hinv.atTop_mul_atTop₀ hinv).congr (fun n => by ring)).const_mul_atTop (by norm_num)
  have h_eq : ∀ᶠ n : ℕ in atTop,
      (1 / (2 * Real.pi) ^ 2) * (1 / Real.sqrt 2) *
      (∫ θ in (-deltaT n)..(deltaT n), Real.exp (-(Real.pi ^ 2 / (12 * (epsN n) ^ 3)) * θ ^ 2)) *
      (∫ φ in (-deltaP n)..(deltaP n), Real.exp (-(1 / (4 * epsN n)) * φ ^ 2)) /
      (1 / ((2 : ℝ) ^ ((5 : ℝ) / 2) * Real.sqrt 3) / (n : ℝ)) =
      (1 / Real.pi) *
        (∫ u in (-(Real.sqrt (Real.pi ^ 2 / (12 * (epsN n) ^ 3)) * deltaT n))..
          (Real.sqrt (Real.pi ^ 2 / (12 * (epsN n) ^ 3)) * deltaT n), Real.exp (-u ^ 2)) *
        (∫ v in (-(Real.sqrt (1 / (4 * epsN n)) * deltaP n))..
          (Real.sqrt (1 / (4 * epsN n)) * deltaP n), Real.exp (-v ^ 2)) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hpos : 0 < n := by omega
    have hε : 0 < epsN n := epsN_pos hpos
    have hA : 0 < Real.pi ^ 2 / (12 * (epsN n) ^ 3) := by positivity [Real.pi_pos]
    have hB : 0 < 1 / (4 * epsN n) := by positivity
    rw [hscale _ _ hA, hscale _ _ hB, two_rpow_five_div_two]
    have hAB : Real.sqrt (Real.pi ^ 2 / (12 * (epsN n) ^ 3)) * Real.sqrt (1 / (4 * epsN n)) =
        Real.sqrt 3 * (n : ℝ) / Real.pi := by
      rw [← Real.sqrt_mul hA.le]
      have hsq : Real.pi ^ 2 / (12 * (epsN n) ^ 3) * (1 / (4 * epsN n)) =
          (Real.sqrt 3 * (n : ℝ) / Real.pi) ^ 2 := by
        have h1 := twelve_mul_n_mul_epsN_sq hpos
        rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
        have h2 : 48 * (epsN n) ^ 4 * (3 * (n : ℝ) ^ 2) = Real.pi ^ 4 := by
          calc 48 * (epsN n) ^ 4 * (3 * (n : ℝ) ^ 2) = (12 * (n : ℝ) * (epsN n) ^ 2) ^ 2 := by ring
            _ = (Real.pi ^ 2) ^ 2 := by rw [h1]
            _ = Real.pi ^ 4 := by ring
        field_simp [hε.ne', Real.pi_ne_zero]
        nlinarith [h2]
      rw [hsq, Real.sqrt_sq (by positivity [Real.pi_pos])]
    have hprod_inv :
        (Real.sqrt (Real.pi ^ 2 / (12 * (epsN n) ^ 3)))⁻¹ * (Real.sqrt (1 / (4 * epsN n)))⁻¹ =
          Real.pi / (Real.sqrt 3 * (n : ℝ)) := by
      rw [← mul_inv, hAB, inv_div]
    have hne1 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hne2 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hne3 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    calc (1 / (2 * Real.pi) ^ 2) * (1 / Real.sqrt 2) *
          ((Real.sqrt (Real.pi ^ 2 / (12 * (epsN n) ^ 3)))⁻¹ *
            ∫ u in (-(Real.sqrt (Real.pi ^ 2 / (12 * (epsN n) ^ 3)) * deltaT n))..
              (Real.sqrt (Real.pi ^ 2 / (12 * (epsN n) ^ 3)) * deltaT n), Real.exp (-u ^ 2)) *
          ((Real.sqrt (1 / (4 * epsN n)))⁻¹ *
            ∫ v in (-(Real.sqrt (1 / (4 * epsN n)) * deltaP n))..
              (Real.sqrt (1 / (4 * epsN n)) * deltaP n), Real.exp (-v ^ 2)) /
          (1 / (4 * Real.sqrt 2 * Real.sqrt 3) / (n : ℝ))
        = ((1 / (2 * Real.pi) ^ 2) * (1 / Real.sqrt 2) *
            ((Real.sqrt (Real.pi ^ 2 / (12 * (epsN n) ^ 3)))⁻¹ * (Real.sqrt (1 / (4 * epsN n)))⁻¹) /
            (1 / (4 * Real.sqrt 2 * Real.sqrt 3) / (n : ℝ))) *
          (∫ u in (-(Real.sqrt (Real.pi ^ 2 / (12 * (epsN n) ^ 3)) * deltaT n))..
            (Real.sqrt (Real.pi ^ 2 / (12 * (epsN n) ^ 3)) * deltaT n), Real.exp (-u ^ 2)) *
          (∫ v in (-(Real.sqrt (1 / (4 * epsN n)) * deltaP n))..
            (Real.sqrt (1 / (4 * epsN n)) * deltaP n), Real.exp (-v ^ 2)) := by ring
      _ = (1 / Real.pi) *
          (∫ u in (-(Real.sqrt (Real.pi ^ 2 / (12 * (epsN n) ^ 3)) * deltaT n))..
            (Real.sqrt (Real.pi ^ 2 / (12 * (epsN n) ^ 3)) * deltaT n), Real.exp (-u ^ 2)) *
          (∫ v in (-(Real.sqrt (1 / (4 * epsN n)) * deltaP n))..
            (Real.sqrt (1 / (4 * epsN n)) * deltaP n), Real.exp (-v ^ 2)) := by
        rw [hprod_inv]
        congr 2
        field_simp [hne1, hne2, hne3, hpi]
        ring
  rw [tendsto_congr' h_eq]
  have ht1 := tendsto_gaussian_interval.comp hM1
  have ht2 := tendsto_gaussian_interval.comp hM2
  have hlim := ((tendsto_const_nhds (x := (1 / Real.pi : ℝ))).mul ht1).mul ht2
  have hval : (1 / Real.pi) * Real.sqrt Real.pi * Real.sqrt Real.pi = 1 := by
    rw [mul_assoc, Real.mul_self_sqrt Real.pi_pos.le, one_div_mul_cancel Real.pi_ne_zero]
  rw [hval] at hlim
  exact hlim

private lemma continuous_integrand_joint (n : ℕ) :
    Continuous (fun p : ℝ × ℝ => integrand n p.1 p.2) := by
  unfold integrand P
  refine (continuous_finsetProd _ fun k _ => ?_).mul ?_
  · refine continuous_const.add (Continuous.mul ?_ ?_)
    · split_ifs
      · exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd))
      · exact (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd))).inv₀
          fun p => Complex.exp_ne_zero _
    · exact (Complex.continuous_exp.comp (continuous_const.add
        (continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)))).pow k
  · exact Complex.continuous_exp.comp (continuous_const.mul (continuous_const.sub
      (continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst))))

private lemma continuous_integrand_phi (n : ℕ) (θ : ℝ) :
    Continuous (fun φ : ℝ => integrand n θ φ) := by
  have h := (continuous_integrand_joint n).comp (continuous_const.prodMk continuous_id : Continuous (fun φ : ℝ => (θ, φ)))
  exact h

private lemma continuous_parametric_integrand (n : ℕ) (c d : ℝ) :
    Continuous (fun θ : ℝ => ∫ φ in c..d, integrand n θ φ) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := integrand n) (continuous_integrand_joint n) c d

private lemma local_integral_tendsto_one :
    Tendsto (fun n : ℕ =>
      ((1 / ((2 * Real.pi : ℂ) ^ 2)) *
        ∫ θ in (-deltaT n)..(deltaT n), ∫ φ in (-deltaP n)..(deltaP n), integrand n θ φ) /
        ((mainTerm n : ℝ) : ℂ)) atTop (𝓝 1) := by
  let G_ratio : ℕ → ℝ := fun n =>
    (1 / (2 * Real.pi) ^ 2) * (1 / Real.sqrt 2) *
    (∫ θ in (-deltaT n)..(deltaT n), Real.exp (-(Real.pi ^ 2 / (12 * (epsN n) ^ 3)) * θ ^ 2)) *
    (∫ φ in (-deltaP n)..(deltaP n), Real.exp (-(1 / (4 * epsN n)) * φ ^ 2)) /
    (1 / ((2 : ℝ) ^ ((5 : ℝ) / 2) * Real.sqrt 3) / (n : ℝ))
  have hG_tendR : Tendsto G_ratio atTop (𝓝 1) := gaussian_box_ratio_tendsto
  have hG_tend : Tendsto (fun n : ℕ => ((G_ratio n : ℝ) : ℂ)) atTop (𝓝 1) := by
    have h := Complex.continuous_ofReal.continuousAt.tendsto.comp hG_tendR
    simpa [Function.comp_def] using h
  have hdiff_zero : Tendsto (fun n : ℕ =>
      (((1 / ((2 * Real.pi : ℂ) ^ 2)) *
        ∫ θ in (-deltaT n)..(deltaT n), ∫ φ in (-deltaP n)..(deltaP n), integrand n θ φ) /
        ((mainTerm n : ℝ) : ℂ)) - ((G_ratio n : ℝ) : ℂ)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbd : ∀ᶠ n : ℕ in atTop,
        ‖(((1 / ((2 * Real.pi : ℂ) ^ 2)) *
          ∫ θ in (-deltaT n)..(deltaT n), ∫ φ in (-deltaP n)..(deltaP n), integrand n θ φ) /
          ((mainTerm n : ℝ) : ℂ)) - ((G_ratio n : ℝ) : ℂ)‖ ≤
          6 * sN n * G_ratio n := by
      have hs_ev : ∀ᶠ n : ℕ in atTop, sN n ≤ 1 / 100 :=
        tendsto_sN.eventually (Iic_mem_nhds (by norm_num))
      filter_upwards [Filter.eventually_ge_atTop 1, hs_ev] with n hn hs
      have hpos : 0 < n := by omega
      have hmt : 0 < mainTerm n := mainTerm_pos hpos
      have hmtC : ((mainTerm n : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hmt.ne'
      let C0 : ℝ := 1 / Real.sqrt 2 * Real.exp (Real.pi * Real.sqrt ((n : ℝ) / 3))
      let gT : ℝ → ℝ := fun θ => Real.exp (-(Real.pi ^ 2 / (12 * (epsN n) ^ 3)) * θ ^ 2)
      let gP : ℝ → ℝ := fun φ => Real.exp (-(1 / (4 * epsN n)) * φ ^ 2)
      have hG_eq : ((G_ratio n : ℝ) : ℂ) =
          ((1 / ((2 * Real.pi : ℂ) ^ 2)) *
            ∫ θ in (-deltaT n)..(deltaT n), ∫ φ in (-deltaP n)..(deltaP n),
              ((C0 * (gT θ * gP φ) : ℝ) : ℂ)) / ((mainTerm n : ℝ) : ℂ) := by
        have hinner : ∀ θ : ℝ,
            ∫ φ in (-deltaP n)..(deltaP n), ((C0 * (gT θ * gP φ) : ℝ) : ℂ) =
              ((C0 * gT θ * ∫ φ in (-deltaP n)..(deltaP n), gP φ : ℝ) : ℂ) := by
          intro θ
          have h1 : (fun φ : ℝ => ((C0 * (gT θ * gP φ) : ℝ) : ℂ)) =
              (fun φ : ℝ => ((C0 * gT θ : ℝ) : ℂ) * ((gP φ : ℝ) : ℂ)) := by
            ext φ; push_cast; ring
          rw [h1, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
          push_cast; ring
        simp_rw [hinner]
        have h2 : (fun θ : ℝ => ((C0 * gT θ * ∫ φ in (-deltaP n)..(deltaP n), gP φ : ℝ) : ℂ)) =
            (fun θ : ℝ => ((C0 * ∫ φ in (-deltaP n)..(deltaP n), gP φ : ℝ) : ℂ) * ((gT θ : ℝ) : ℂ)) := by
          ext θ; push_cast; ring
        rw [h2, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
        unfold G_ratio mainTerm
        simp only [C0, gT, gP]
        push_cast
        have hexp_ne : ((Real.exp (Real.pi * Real.sqrt ((n : ℝ) / 3)) : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
        have hn_ne : ((n : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Nat.cast_ne_zero.mpr hpos.ne')
        have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        have hd_ne : (((2 : ℝ) ^ ((5 : ℝ) / 2) * Real.sqrt 3 : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (by positivity)
        field_simp [hexp_ne, hn_ne, hpi_ne, hd_ne]
      have hcont_int : ∀ θ : ℝ, Continuous (fun φ : ℝ => integrand n θ φ) :=
        continuous_integrand_phi n
      have hcont_main : Continuous (fun θ : ℝ =>
          ∫ φ in (-deltaP n)..(deltaP n), integrand n θ φ) :=
        continuous_parametric_integrand n (-deltaP n) (deltaP n)
      have hcont_g : Continuous (fun θ : ℝ =>
          ∫ φ in (-deltaP n)..(deltaP n), ((C0 * (gT θ * gP φ) : ℝ) : ℂ)) := by
        have hjoint : Continuous (fun p : ℝ × ℝ => ((C0 * (gT p.1 * gP p.2) : ℝ) : ℂ)) :=
          Complex.continuous_ofReal.comp (continuous_const.mul
            ((Real.continuous_exp.comp (continuous_const.mul (continuous_fst.pow 2))).mul
             (Real.continuous_exp.comp (continuous_const.mul (continuous_snd.pow 2)))))
        exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (f := fun θ φ => ((C0 * (gT θ * gP φ) : ℝ) : ℂ)) hjoint (-deltaP n) (deltaP n)
      have hsub_eq :
          (((1 / ((2 * Real.pi : ℂ) ^ 2)) *
            ∫ θ in (-deltaT n)..(deltaT n), ∫ φ in (-deltaP n)..(deltaP n), integrand n θ φ) /
            ((mainTerm n : ℝ) : ℂ)) - ((G_ratio n : ℝ) : ℂ) =
          (1 / ((2 * Real.pi : ℂ) ^ 2) / ((mainTerm n : ℝ) : ℂ)) *
            ∫ θ in (-deltaT n)..(deltaT n),
              ∫ φ in (-deltaP n)..(deltaP n),
                (integrand n θ φ - ((C0 * (gT θ * gP φ) : ℝ) : ℂ)) := by
        rw [hG_eq, ← sub_div, ← mul_sub, ← intervalIntegral.integral_sub
          (hcont_main.intervalIntegrable _ _) (hcont_g.intervalIntegrable _ _)]
        have hinner_sub : ∀ θ : ℝ,
            (∫ φ in (-deltaP n)..(deltaP n), integrand n θ φ) -
            (∫ φ in (-deltaP n)..(deltaP n), ((C0 * (gT θ * gP φ) : ℝ) : ℂ)) =
            ∫ φ in (-deltaP n)..(deltaP n), (integrand n θ φ - ((C0 * (gT θ * gP φ) : ℝ) : ℂ)) := by
          intro θ
          rw [← intervalIntegral.integral_sub ((hcont_int θ).intervalIntegrable _ _)]
          refine Continuous.intervalIntegrable ?_ _ _
          exact Complex.continuous_ofReal.comp (continuous_const.mul
            (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul (continuous_id.pow 2)))))
        simp_rw [hinner_sub]
        ring
      rw [hsub_eq, norm_mul, norm_div, norm_div, norm_one, norm_pow, norm_mul,
        show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos, abs_of_pos hmt]
      have hdT_pos : 0 ≤ deltaT n := pow_nonneg (sN_pos hpos).le 17
      have hdP_pos : 0 ≤ deltaP n := pow_nonneg (sN_pos hpos).le 4
      have hinner_bd : ∀ θ ∈ Set.Icc (-deltaT n) (deltaT n),
          ‖∫ φ in (-deltaP n)..(deltaP n), (integrand n θ φ - ((C0 * (gT θ * gP φ) : ℝ) : ℂ))‖ ≤
            (6 * sN n * C0 * gT θ) * ∫ φ in (-deltaP n)..(deltaP n), gP φ := by
        intro θ hθ
        have hpt : ∀ φ : ℝ, φ ∈ Set.Ioc (-deltaP n) (deltaP n) →
            ‖integrand n θ φ - ((C0 * (gT θ * gP φ) : ℝ) : ℂ)‖ ≤ (6 * sN n * C0 * gT θ) * gP φ := by
          intro φ hφ
          have hφ' : |φ| ≤ deltaP n := abs_le.mpr ⟨hφ.1.le, hφ.2⟩
          have hθ' : |θ| ≤ deltaT n := abs_le.mpr hθ
          rcases local_integrand_factor hpos hs hθ' hφ' with ⟨err, herr_bd, hfac⟩
          have hrew : integrand n θ φ - ((C0 * (gT θ * gP φ) : ℝ) : ℂ) =
              ((C0 * (gT θ * gP φ) : ℝ) : ℂ) * (Complex.exp err - 1) := by
            rw [hfac]; simp only [C0, gT, gP, Complex.ofReal_mul]; ring
          have hC0_nn : 0 ≤ C0 * (gT θ * gP φ) := by
            have h1 : 0 ≤ C0 := by positivity [Real.exp_pos]
            have h2 : 0 ≤ gT θ := Real.exp_nonneg _
            have h3 : 0 ≤ gP φ := Real.exp_nonneg _
            positivity
          rw [hrew, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hC0_nn]
          have herr1 : ‖err‖ ≤ 1 := by linarith
          have hexp1 : ‖Complex.exp err - 1‖ ≤ 6 * sN n := by
            have := Complex.norm_exp_sub_one_le herr1
            linarith
          have hmul := mul_le_mul_of_nonneg_left hexp1 hC0_nn
          linarith
        have h1 := intervalIntegral.norm_integral_le_of_norm_le (a := -deltaP n) (b := deltaP n)
          (by linarith) (Filter.Eventually.of_forall hpt)
          (Continuous.intervalIntegrable (μ := volume) (continuous_const.mul
            (Real.continuous_exp.comp (continuous_const.mul (continuous_id.pow 2)))) _ _)
        rw [intervalIntegral.integral_const_mul] at h1
        exact h1
      have houter_bd := intervalIntegral.norm_integral_le_of_norm_le (a := -deltaT n) (b := deltaT n)
        (by linarith)
        (Filter.Eventually.of_forall fun θ hθ => hinner_bd θ ⟨hθ.1.le, hθ.2⟩)
        (Continuous.intervalIntegrable (μ := volume) ((continuous_const.mul
          (Real.continuous_exp.comp (continuous_const.mul (continuous_id.pow 2)))).mul continuous_const) _ _)
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul] at houter_bd
      have hmul_out := mul_le_mul_of_nonneg_left houter_bd
        (div_nonneg (div_nonneg zero_le_one (sq_nonneg (2 * Real.pi))) hmt.le)
      have hrhs_eq :
          1 / (2 * Real.pi) ^ 2 / mainTerm n *
            (6 * sN n * C0 * (∫ θ in (-deltaT n)..(deltaT n), gT θ) *
              (∫ φ in (-deltaP n)..(deltaP n), gP φ)) = 6 * sN n * G_ratio n := by
        unfold G_ratio mainTerm
        simp only [C0, gT, gP]
        have hexp_ne : Real.exp (Real.pi * Real.sqrt ((n : ℝ) / 3)) ≠ 0 := (Real.exp_pos _).ne'
        have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
        have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
        have hd_ne : (2 : ℝ) ^ ((5 : ℝ) / 2) * Real.sqrt 3 ≠ 0 := by positivity
        field_simp [hexp_ne, hn_ne, hpi_ne, hd_ne]
      linarith
    have hlim_rhs : Tendsto (fun n : ℕ => 6 * sN n * G_ratio n) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => 6 * sN n) atTop (𝓝 0) := by
        simpa using tendsto_sN.const_mul 6
      have h2 := h1.mul hG_tendR
      simpa only [zero_mul] using h2
    exact squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) hbd hlim_rhs
  have hsum := hdiff_zero.add hG_tend
  simpa using hsum

/-! ### Section 5: Elementary outer-region bound -/

private noncomputable def SK (K : ℕ) (θ φ : ℝ) : ℝ :=
  ∑ j ∈ Finset.range K,
    ((1 - Real.cos ((2 * (j : ℝ) + 1) * θ + φ)) +
     (1 - Real.cos ((2 * (j : ℝ) + 2) * θ - φ)))

private lemma one_sub_cos_nonneg (x : ℝ) : 0 ≤ 1 - Real.cos x := by
  linarith [Real.cos_le_one x]

private lemma one_sub_cos_ge_sq_div_five {x : ℝ} (hx : |x| ≤ Real.pi) :
    x ^ 2 / 5 ≤ 1 - Real.cos x := by
  have h1 : 1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := by
    have := Real.cos_two_mul (x / 2)
    have h2 : 2 * (x / 2) = x := by ring
    rw [h2] at this
    nlinarith [Real.sin_sq_add_cos_sq (x / 2)]
  rw [h1]
  have hsin : (2 / Real.pi) * |x / 2| ≤ |Real.sin (x / 2)| := by
    have habs : |x / 2| ≤ Real.pi / 2 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have h := Real.mul_le_sin (abs_nonneg (x / 2)) habs
    rcases le_or_gt 0 (x / 2) with hpos | hneg
    · rw [abs_of_nonneg hpos] at h ⊢
      exact le_trans h (le_abs_self _)
    · rw [abs_of_neg hneg] at h ⊢
      have : Real.sin (-(x / 2)) = -Real.sin (x / 2) := Real.sin_neg (x / 2)
      rw [this] at h
      linarith [neg_le_abs (Real.sin (x / 2))]
  have hsq : ((2 / Real.pi) * |x / 2|) ^ 2 ≤ Real.sin (x / 2) ^ 2 := by
    have hnn : 0 ≤ (2 / Real.pi) * |x / 2| := by positivity [Real.pi_pos]
    nlinarith [sq_abs (Real.sin (x / 2)), abs_nonneg (Real.sin (x / 2)), hsin]
  have hpi : Real.pi ^ 2 ≤ 10 := by
    nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have hval : ((2 / Real.pi) * |x / 2|) ^ 2 = x ^ 2 / Real.pi ^ 2 := by
    rw [mul_pow, sq_abs, div_pow, div_pow]
    field_simp [Real.pi_ne_zero]
  rw [hval] at hsq
  have hdiv : x ^ 2 / 10 ≤ x ^ 2 / Real.pi ^ 2 :=
    div_le_div_of_nonneg_left (sq_nonneg x) (sq_pos_of_pos Real.pi_pos) hpi
  linarith

private lemma one_sub_cos_sub_le (x y : ℝ) :
    1 - Real.cos (x - y) ≤ 2 * ((1 - Real.cos x) + (1 - Real.cos y)) := by
  have h0 : ∀ t : ℝ, 1 - Real.cos t = 2 * Real.sin (t / 2) ^ 2 := by
    intro t
    have := Real.cos_two_mul (t / 2)
    have h2 : 2 * (t / 2) = t := by ring
    rw [h2] at this
    nlinarith [Real.sin_sq_add_cos_sq (t / 2)]
  rw [h0 (x - y), h0 x, h0 y]
  have hsub : (x - y) / 2 = x / 2 - y / 2 := by ring
  rw [hsub, Real.sin_sub]
  have h1 : |Real.sin (x / 2) * Real.cos (y / 2) - Real.cos (x / 2) * Real.sin (y / 2)| ≤
      |Real.sin (x / 2)| + |Real.sin (y / 2)| := by
    calc |Real.sin (x / 2) * Real.cos (y / 2) - Real.cos (x / 2) * Real.sin (y / 2)|
        ≤ |Real.sin (x / 2) * Real.cos (y / 2)| + |Real.cos (x / 2) * Real.sin (y / 2)| :=
          abs_sub _ _
      _ = |Real.sin (x / 2)| * |Real.cos (y / 2)| + |Real.cos (x / 2)| * |Real.sin (y / 2)| := by
          rw [abs_mul, abs_mul]
      _ ≤ |Real.sin (x / 2)| * 1 + 1 * |Real.sin (y / 2)| :=
          add_le_add (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _))
            (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (abs_nonneg _))
      _ = |Real.sin (x / 2)| + |Real.sin (y / 2)| := by ring
  have h2 : (Real.sin (x / 2) * Real.cos (y / 2) - Real.cos (x / 2) * Real.sin (y / 2)) ^ 2 ≤
      (|Real.sin (x / 2)| + |Real.sin (y / 2)|) ^ 2 := by
    nlinarith [sq_abs (Real.sin (x / 2) * Real.cos (y / 2) - Real.cos (x / 2) * Real.sin (y / 2)),
      abs_nonneg (Real.sin (x / 2) * Real.cos (y / 2) - Real.cos (x / 2) * Real.sin (y / 2)),
      abs_nonneg (Real.sin (x / 2)), abs_nonneg (Real.sin (y / 2)), h1]
  have h3 : (|Real.sin (x / 2)| + |Real.sin (y / 2)|) ^ 2 ≤
      2 * (Real.sin (x / 2) ^ 2 + Real.sin (y / 2) ^ 2) := by
    nlinarith [sq_nonneg (|Real.sin (x / 2)| - |Real.sin (y / 2)|),
      sq_abs (Real.sin (x / 2)), sq_abs (Real.sin (y / 2))]
  linarith

private lemma one_sub_cos_add_le (x y : ℝ) :
    1 - Real.cos (x + y) ≤ 2 * ((1 - Real.cos x) + (1 - Real.cos y)) := by
  have h := one_sub_cos_sub_le x (-y)
  simpa [sub_neg_eq_add, Real.cos_neg] using h

private lemma abs_sum_cos_mul_sin_le (K : ℕ) (θ φ : ℝ) :
    |∑ j ∈ Finset.range K, Real.cos ((2 * (j : ℝ) + 1) * θ + φ)| * |Real.sin θ| ≤ 1 := by
  have htel : 2 * Real.sin θ * ∑ j ∈ Finset.range K, Real.cos ((2 * (j : ℝ) + 1) * θ + φ) =
      Real.sin (2 * (K : ℝ) * θ + φ) - Real.sin φ := by
    induction K with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      have hstep : 2 * Real.sin θ * Real.cos ((2 * (m : ℝ) + 1) * θ + φ) =
          Real.sin (2 * ((m + 1 : ℕ) : ℝ) * θ + φ) - Real.sin (2 * (m : ℝ) * θ + φ) := by
        have h1 : 2 * ((m + 1 : ℕ) : ℝ) * θ + φ = ((2 * (m : ℝ) + 1) * θ + φ) + θ := by
          push_cast; ring
        have h2 : 2 * (m : ℝ) * θ + φ = ((2 * (m : ℝ) + 1) * θ + φ) - θ := by ring
        rw [h1, h2, Real.sin_add, Real.sin_sub]
        ring
      linarith
  have hbd : |2 * Real.sin θ * ∑ j ∈ Finset.range K, Real.cos ((2 * (j : ℝ) + 1) * θ + φ)| ≤ 2 := by
    rw [htel]
    calc |Real.sin (2 * (K : ℝ) * θ + φ) - Real.sin φ|
        ≤ |Real.sin (2 * (K : ℝ) * θ + φ)| + |Real.sin φ| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
      _ = 2 := by norm_num
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hbd
  linarith

private lemma norm_one_add_mul_exp_le {x α : ℝ} (hx0 : 1 / 3 ≤ x) (hx1 : x ≤ 1) :
    ‖(1 : ℂ) + ((x : ℝ) : ℂ) * Complex.exp (Complex.I * (α : ℂ))‖ ≤
      (1 + x) * Real.exp (-(1 / 12 : ℝ) * (1 - Real.cos α)) := by
  have hsq : ‖(1 : ℂ) + ((x : ℝ) : ℂ) * Complex.exp (Complex.I * (α : ℂ))‖ ^ 2 =
      (1 + x) ^ 2 - 2 * x * (1 - Real.cos α) := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hre : ((1 : ℂ) + ((x : ℝ) : ℂ) * Complex.exp (Complex.I * (α : ℂ))).re =
        1 + x * Real.cos α := by
      rw [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.exp_re]
      simp
    have him : ((1 : ℂ) + ((x : ℝ) : ℂ) * Complex.exp (Complex.I * (α : ℂ))).im =
        x * Real.sin α := by
      rw [Complex.add_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.exp_im]
      simp
    rw [hre, him]
    nlinarith [Real.sin_sq_add_cos_sq α]
  have hcoef : (1 / 6 : ℝ) * (1 + x) ^ 2 ≤ 2 * x := by nlinarith
  have h1 : ‖(1 : ℂ) + ((x : ℝ) : ℂ) * Complex.exp (Complex.I * (α : ℂ))‖ ^ 2 ≤
      (1 + x) ^ 2 * (1 - (1 / 6 : ℝ) * (1 - Real.cos α)) := by
    rw [hsq]
    nlinarith [one_sub_cos_nonneg α, hcoef]
  have hexp : 1 - (1 / 6 : ℝ) * (1 - Real.cos α) ≤ Real.exp (-(1 / 6 : ℝ) * (1 - Real.cos α)) := by
    linarith [Real.add_one_le_exp (-(1 / 6 : ℝ) * (1 - Real.cos α))]
  have h2 : ‖(1 : ℂ) + ((x : ℝ) : ℂ) * Complex.exp (Complex.I * (α : ℂ))‖ ^ 2 ≤
      ((1 + x) * Real.exp (-(1 / 12 : ℝ) * (1 - Real.cos α))) ^ 2 := by
    rw [mul_pow, ← Real.exp_nat_mul]
    have hmul : (2 : ℕ) * (-(1 / 12 : ℝ) * (1 - Real.cos α)) = -(1 / 6 : ℝ) * (1 - Real.cos α) := by
      push_cast; ring
    rw [hmul]
    exact le_trans h1 (mul_le_mul_of_nonneg_left hexp (sq_nonneg _))
  have hnn : 0 ≤ (1 + x) * Real.exp (-(1 / 12 : ℝ) * (1 - Real.cos α)) := by
    positivity [Real.exp_pos]
  nlinarith [norm_nonneg ((1 : ℂ) + ((x : ℝ) : ℂ) * Complex.exp (Complex.I * (α : ℂ))),
    sq_nonneg (‖(1 : ℂ) + ((x : ℝ) : ℂ) * Complex.exp (Complex.I * (α : ℂ))‖ -
      (1 + x) * Real.exp (-(1 / 12 : ℝ) * (1 - Real.cos α)))]

private lemma sum_Icc_two_mul_one_sub_cos (K : ℕ) (θ φ : ℝ) :
    ∑ k ∈ Finset.Icc 1 (2 * K), (1 - Real.cos ((k : ℝ) * θ + if Odd k then φ else -φ)) =
      SK K θ φ := by
  unfold SK
  induction K with
  | zero => simp
  | succ m ih =>
    have hIcc : Finset.Icc 1 (2 * (m + 1)) =
        insert (2 * m + 2) (insert (2 * m + 1) (Finset.Icc 1 (2 * m))) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), Finset.sum_insert (by simp), ih, Finset.sum_range_succ]
    have hodd : Odd (2 * m + 1) := ⟨m, rfl⟩
    have heven : ¬ Odd (2 * m + 2) := by rw [Nat.not_odd_iff_even]; exact ⟨m + 1, by ring⟩
    simp only [hodd, heven, ↓reduceIte, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    ring

private lemma norm_P_le_real_mul_exp {n K : ℕ} {ε θ φ : ℝ}
    (hε : 0 < ε) (hKn : K ≤ n) (hKε : 2 * (K : ℝ) * ε ≤ 1) :
    ‖P n (Complex.exp (-(ε : ℂ) + Complex.I * (θ : ℂ))) (Complex.exp (Complex.I * (φ : ℂ)))‖ ≤
      (∏ k ∈ Finset.Icc 1 (2 * n), (1 + Real.exp (-(k : ℝ) * ε))) *
        Real.exp (-(1 / 12 : ℝ) * SK K θ φ) := by
  unfold P
  rw [norm_prod]
  let f : ℕ → ℝ := fun k =>
    if k ≤ 2 * K then
      (1 + Real.exp (-(k : ℝ) * ε)) *
        Real.exp (-(1 / 12 : ℝ) * (1 - Real.cos ((k : ℝ) * θ + if Odd k then φ else -φ)))
    else 1 + Real.exp (-(k : ℝ) * ε)
  have hpt : ∀ k ∈ Finset.Icc 1 (2 * n),
      ‖1 + (if Odd k then Complex.exp (Complex.I * (φ : ℂ))
        else (Complex.exp (Complex.I * (φ : ℂ)))⁻¹) *
        (Complex.exp (-(ε : ℂ) + Complex.I * (θ : ℂ))) ^ k‖ ≤ f k := by
    intro k hk
    have harg : (if Odd k then Complex.exp (Complex.I * (φ : ℂ))
        else (Complex.exp (Complex.I * (φ : ℂ)))⁻¹) *
        (Complex.exp (-(ε : ℂ) + Complex.I * (θ : ℂ))) ^ k =
      ((Real.exp (-(k : ℝ) * ε) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (((k : ℝ) * θ + if Odd k then φ else -φ : ℝ) : ℂ)) := by
      rw [← Complex.exp_nat_mul, Complex.ofReal_exp, ← Complex.exp_add]
      split_ifs
      · rw [← Complex.exp_add]; congr 1; push_cast; ring
      · rw [← Complex.exp_neg, ← Complex.exp_add]; congr 1; push_cast; ring
    rw [harg]
    simp only [f]
    by_cases hle : k ≤ 2 * K
    · rw [if_pos hle]
      have hx1 : Real.exp (-(k : ℝ) * ε) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) k])
      have hx0 : 1 / 3 ≤ Real.exp (-(k : ℝ) * ε) := by
        have hkε : (k : ℝ) * ε ≤ 1 := by
          have hk' : (k : ℝ) ≤ 2 * (K : ℝ) := by exact_mod_cast hle
          nlinarith
        have he3 : Real.exp 1 ≤ 3 := le_of_lt (Real.exp_one_lt_d9.trans (by norm_num))
        calc (1 / 3 : ℝ) ≤ (Real.exp 1)⁻¹ := by
              rw [one_div]; exact inv_anti₀ (Real.exp_pos 1) he3
          _ = Real.exp (-1) := (Real.exp_neg 1).symm
          _ ≤ Real.exp (-(k : ℝ) * ε) := Real.exp_le_exp.mpr (by linarith)
      exact norm_one_add_mul_exp_le hx0 hx1
    · rw [if_neg hle]
      calc ‖(1 : ℂ) + ((Real.exp (-(k : ℝ) * ε) : ℝ) : ℂ) *
              Complex.exp (Complex.I * (((k : ℝ) * θ + if Odd k then φ else -φ : ℝ) : ℂ))‖
          ≤ ‖(1 : ℂ)‖ + ‖((Real.exp (-(k : ℝ) * ε) : ℝ) : ℂ) *
              Complex.exp (Complex.I * (((k : ℝ) * θ + if Odd k then φ else -φ : ℝ) : ℂ))‖ :=
            norm_add_le _ _
        _ = 1 + Real.exp (-(k : ℝ) * ε) := by
            rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos (Real.exp_pos _), Complex.norm_exp]
            simp
  have hprod_le :
      (∏ k ∈ Finset.Icc 1 (2 * n),
        ‖1 + (if Odd k then Complex.exp (Complex.I * (φ : ℂ))
          else (Complex.exp (Complex.I * (φ : ℂ)))⁻¹) *
          (Complex.exp (-(ε : ℂ) + Complex.I * (θ : ℂ))) ^ k‖) ≤
      ∏ k ∈ Finset.Icc 1 (2 * n), f k :=
    Finset.prod_le_prod (fun _ _ => norm_nonneg _) hpt
  have hprod_eq : ∏ k ∈ Finset.Icc 1 (2 * n), f k =
      (∏ k ∈ Finset.Icc 1 (2 * n), (1 + Real.exp (-(k : ℝ) * ε))) *
        Real.exp (-(1 / 12 : ℝ) * SK K θ φ) := by
    have hsplit : Finset.Icc 1 (2 * n) = Finset.Icc 1 (2 * K) ∪ Finset.Icc (2 * K + 1) (2 * n) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 (2 * K)) (Finset.Icc (2 * K + 1) (2 * n)) := by
      rw [Finset.disjoint_left]; intro k h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    rw [hsplit, Finset.prod_union hdisj, Finset.prod_union hdisj]
    have hleft : ∏ k ∈ Finset.Icc 1 (2 * K), f k =
        (∏ k ∈ Finset.Icc 1 (2 * K), (1 + Real.exp (-(k : ℝ) * ε))) *
        Real.exp (-(1 / 12 : ℝ) * SK K θ φ) := by
      have h1 : ∏ k ∈ Finset.Icc 1 (2 * K), f k =
          ∏ k ∈ Finset.Icc 1 (2 * K),
            ((1 + Real.exp (-(k : ℝ) * ε)) *
              Real.exp (-(1 / 12 : ℝ) * (1 - Real.cos ((k : ℝ) * θ + if Odd k then φ else -φ)))) :=
        Finset.prod_congr rfl fun k hk => by simp [f, (Finset.mem_Icc.mp hk).2]
      rw [h1, Finset.prod_mul_distrib, ← Real.exp_sum]
      congr 2
      rw [← Finset.mul_sum, sum_Icc_two_mul_one_sub_cos]
    have hright : ∏ k ∈ Finset.Icc (2 * K + 1) (2 * n), f k =
        ∏ k ∈ Finset.Icc (2 * K + 1) (2 * n), (1 + Real.exp (-(k : ℝ) * ε)) :=
      Finset.prod_congr rfl fun k hk => by
        have : ¬ k ≤ 2 * K := by have := (Finset.mem_Icc.mp hk).1; omega
        simp [f, this]
    rw [hleft, hright]; ring
  linarith

private lemma SK_outer_case4 {n : ℕ} (hn : 0 < n) (hs : sN n ≤ 1 / 100)
    {θ φ : ℝ} (hφ_pi : |φ| ≤ Real.pi) (hθ_le : |θ| ≤ deltaT n) (hφ_gt : deltaP n < |φ|) :
    let K : ℕ := Nat.floor (1 / (2 * epsN n))
    (1 / 1000 : ℝ) * ((sN n)⁻¹) ^ 2 ≤ SK K θ φ := by
  intro K
  let ε : ℝ := epsN n
  let s : ℝ := sN n
  have hs_pos : 0 < s := sN_pos hn
  have hε_pos : 0 < ε := epsN_pos hn
  have hs12 : s ^ 12 = ε := sN_pow_twelve hn
  have hε_small : ε ≤ 1 / 1000000 := by
    rw [← hs12]
    have : s ^ 12 ≤ (1 / 100 : ℝ) ^ 12 := pow_le_pow_left₀ hs_pos.le hs 12
    linarith [show (1 / 100 : ℝ) ^ 12 ≤ 1 / 1000000 by norm_num]
  have hK_le : (K : ℝ) ≤ 1 / (2 * ε) := Nat.floor_le (by positivity)
  have hK_gt : 1 / (2 * ε) - 1 < (K : ℝ) := Nat.sub_one_lt_floor _
  have hK_ge : 1 / (3 * ε) ≤ (K : ℝ) := by
    have : (1 / (6 * ε) : ℝ) ≥ 1 := by
      rw [ge_iff_le, one_le_div (by positivity)]; linarith
    have hsplit : 1 / (2 * ε) - 1 / (3 * ε) = 1 / (6 * ε) := by field_simp [hε_pos.ne']; ring
    linarith
  have hSK_odd : ∑ j ∈ Finset.range K, (1 - Real.cos ((2 * (j : ℝ) + 1) * θ + φ)) ≤ SK K θ φ := by
    unfold SK
    exact Finset.sum_le_sum fun j _ => by linarith [one_sub_cos_nonneg ((2 * (j : ℝ) + 2) * θ - φ)]
  have hterm4 : ∀ j ∈ Finset.range K,
      (deltaP n) ^ 2 / 20 ≤ 1 - Real.cos ((2 * (j : ℝ) + 1) * θ + φ) := by
    intro j hj
    have hj_lt : 2 * (j : ℝ) + 1 ≤ 2 * (K : ℝ) := by
      have : j + 1 ≤ K := Finset.mem_range.mp hj
      have : (j : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast this
      linarith
    have hshift : |(2 * (j : ℝ) + 1) * θ| ≤ deltaP n / 2 := by
      rw [abs_mul, abs_of_pos (by positivity)]
      have h1 : (2 * (j : ℝ) + 1) * |θ| ≤ (1 / ε) * deltaT n := by
        have h2K : 2 * (K : ℝ) ≤ 1 / ε := by
          have := mul_le_mul_of_nonneg_left hK_le (by norm_num : (0 : ℝ) ≤ 2)
          have hval : 2 * (1 / (2 * ε)) = 1 / ε := by field_simp [hε_pos.ne']
          linarith
        have ha : 2 * (j : ℝ) + 1 ≤ 1 / ε := by linarith
        exact mul_le_mul ha hθ_le (abs_nonneg _) (by positivity)
      have h2 : (1 / ε) * deltaT n = s * deltaP n := by
        unfold deltaT deltaP
        rw [← hs12]
        have hpow : s ^ 17 = (s * s ^ 4) * s ^ 12 := by ring
        rw [one_div_mul_eq_div, hpow, mul_div_cancel_right₀ _ (by positivity)]
      have h3 : s * deltaP n ≤ deltaP n / 2 := by
        have hdP_pos : 0 < deltaP n := by unfold deltaP; positivity
        nlinarith [hs, hdP_pos]
      linarith
    let u : ℝ := (2 * (j : ℝ) + 1) * θ + φ
    have hu_lo : deltaP n / 2 ≤ |u| := by
      have htri : |φ| ≤ |u| + |(2 * (j : ℝ) + 1) * θ| := by
        have : φ = u - (2 * (j : ℝ) + 1) * θ := by simp only [u]; ring
        rw [this]; exact abs_sub _ _
      linarith
    have hu_hi : |u| ≤ Real.pi + 1 / 2 := by
      have hdP1 : deltaP n ≤ 1 := by
        unfold deltaP
        exact pow_le_one₀ hs_pos.le (by linarith)
      calc |u| ≤ |(2 * (j : ℝ) + 1) * θ| + |φ| := abs_add_le _ _
        _ ≤ deltaP n / 2 + Real.pi := add_le_add hshift hφ_pi
        _ ≤ Real.pi + 1 / 2 := by linarith
    by_cases hu_pi : |u| ≤ Real.pi
    · have h1 := one_sub_cos_ge_sq_div_five hu_pi
      have h2 : (deltaP n / 2) ^ 2 ≤ u ^ 2 := by
        have := pow_le_pow_left₀ (by unfold deltaP; positivity) hu_lo 2
        rwa [sq_abs] at this
      linarith
    · have hu_gt : Real.pi < |u| := lt_of_not_ge hu_pi
      have hcos_neg : Real.cos u ≤ 0 := by
        have hcos_eq : Real.cos u = -Real.cos (|u| - Real.pi) := by
          have h1 : Real.cos u = Real.cos |u| := by
            rcases le_or_gt 0 u with h | h
            · rw [abs_of_nonneg h]
            · rw [abs_of_neg h, Real.cos_neg]
          rw [h1]
          have h2 := Real.cos_add_pi (|u| - Real.pi)
          rw [sub_add_cancel] at h2
          exact h2
        have hnn : 0 ≤ Real.cos (|u| - Real.pi) :=
          Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
        linarith
      have hdP1 : deltaP n ≤ 1 := by unfold deltaP; exact pow_le_one₀ hs_pos.le (by linarith)
      have hsq1 : (deltaP n) ^ 2 / 20 ≤ 1 := by nlinarith [show 0 < deltaP n by unfold deltaP; positivity]
      linarith
  have hsum4 : (K : ℝ) * ((deltaP n) ^ 2 / 20) ≤ SK K θ φ := by
    have h1 : (K : ℝ) * ((deltaP n) ^ 2 / 20) = ∑ _j ∈ Finset.range K, ((deltaP n) ^ 2 / 20) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [h1]
    exact le_trans (Finset.sum_le_sum hterm4) hSK_odd
  have hfinal4 : (1 / 1000 : ℝ) * ((sN n)⁻¹) ^ 2 ≤ (K : ℝ) * ((deltaP n) ^ 2 / 20) := by
    have h1 : (1 / (3 * ε)) * ((deltaP n) ^ 2 / 20) ≤ (K : ℝ) * ((deltaP n) ^ 2 / 20) :=
      mul_le_mul_of_nonneg_right hK_ge (by positivity)
    have h2 : (1 / (3 * ε)) * ((deltaP n) ^ 2 / 20) = (1 / 60 : ℝ) * ((sN n)⁻¹) ^ 4 := by
      unfold deltaP
      have hε_eq : ε = (sN n) ^ 12 := hs12.symm
      rw [hε_eq, inv_pow]
      have hs_ne : sN n ≠ 0 := hs_pos.ne'
      have hden : (sN n) ^ 12 = ((sN n) ^ 4) ^ 2 * (sN n) ^ 4 := by ring
      rw [hden]
      field_simp [hs_ne]
      norm_num
    have h3 : (1 : ℝ) ≤ ((sN n)⁻¹) ^ 2 := by
      have : (1 : ℝ) ≤ (sN n)⁻¹ := (one_le_inv₀ hs_pos).mpr (by linarith)
      nlinarith
    have h4 : (1 / 1000 : ℝ) * ((sN n)⁻¹) ^ 2 ≤ (1 / 60 : ℝ) * ((sN n)⁻¹) ^ 4 := by
      nlinarith [sq_nonneg ((sN n)⁻¹)]
    linarith
  exact le_trans hfinal4 hsum4

private lemma SK_outer_lower_bound {n : ℕ} (hn : 0 < n) (hs : sN n ≤ 1 / 100)
    {θ φ : ℝ} (hθ_pi : |θ| ≤ Real.pi) (hφ_pi : |φ| ≤ Real.pi)
    (houter : deltaT n < |θ| ∨ deltaP n < |φ|) :
    let K : ℕ := Nat.floor (1 / (2 * epsN n))
    (1 / 1000 : ℝ) * ((sN n)⁻¹) ^ 2 ≤ SK K θ φ := by
  intro K
  let ε : ℝ := epsN n
  let s : ℝ := sN n
  have hs_pos : 0 < s := sN_pos hn
  have hε_pos : 0 < ε := epsN_pos hn
  have hs12 : s ^ 12 = ε := sN_pow_twelve hn
  have hε_small : ε ≤ 1 / 1000000 := by
    rw [← hs12]
    have : s ^ 12 ≤ (1 / 100 : ℝ) ^ 12 := pow_le_pow_left₀ hs_pos.le hs 12
    linarith [show (1 / 100 : ℝ) ^ 12 ≤ 1 / 1000000 by norm_num]
  have hK_le : (K : ℝ) ≤ 1 / (2 * ε) := Nat.floor_le (by positivity)
  have hK_gt : 1 / (2 * ε) - 1 < (K : ℝ) := Nat.sub_one_lt_floor _
  have hK_ge : 1 / (3 * ε) ≤ (K : ℝ) := by
    have : (1 / (6 * ε) : ℝ) ≥ 1 := by
      rw [ge_iff_le, one_le_div (by positivity)]; linarith
    have hsplit : 1 / (2 * ε) - 1 / (3 * ε) = 1 / (6 * ε) := by field_simp [hε_pos.ne']; ring
    linarith
  have hK_big : (100000 : ℝ) ≤ (K : ℝ) := by
    have : (100000 : ℝ) ≤ 1 / (3 * ε) := by rw [le_div_iff₀ (by positivity)]; linarith
    linarith
  have hK_pos : (0 : ℝ) < (K : ℝ) := by linarith
  have hinv_s : ((s)⁻¹) ^ 2 ≤ 1 / (100 * ε) := by
    have hpow : (s)⁻¹ ^ 2 = s ^ 10 / ε := by
      rw [← hs12]
      have h1 : s ^ 10 = (s⁻¹ ^ 2) * s ^ 12 := by field_simp [hs_pos.ne']
      rw [h1, mul_div_cancel_right₀ _ (by positivity)]
    rw [hpow]
    have hs10 : s ^ 10 ≤ 1 / 100 := by
      have : s ^ 10 ≤ (1 / 100 : ℝ) ^ 10 := pow_le_pow_left₀ hs_pos.le hs 10
      linarith [show (1 / 100 : ℝ) ^ 10 ≤ 1 / 100 by norm_num]
    have h1 : s ^ 10 / ε ≤ (1 / 100) / ε := div_le_div_of_nonneg_right hs10 hε_pos.le
    have h2 : (1 / 100 : ℝ) / ε = 1 / (100 * ε) := by ring
    linarith
  have hinv_le_K : (1 / 1000 : ℝ) * ((sN n)⁻¹) ^ 2 ≤ (K : ℝ) / 100 := by
    have h1 : (1 / (100 * ε) : ℝ) ≤ (1 / (3 * ε) : ℝ) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have h2 : (sN n)⁻¹ ^ 2 ≤ (K : ℝ) := le_trans hinv_s (le_trans h1 hK_ge)
    linarith
  have hSK_odd : ∑ j ∈ Finset.range K, (1 - Real.cos ((2 * (j : ℝ) + 1) * θ + φ)) ≤ SK K θ φ := by
    unfold SK
    exact Finset.sum_le_sum fun j _ => by linarith [one_sub_cos_nonneg ((2 * (j : ℝ) + 2) * θ - φ)]
  -- Case 1: π/K ≤ |θ| ≤ π - π/K
  by_cases hcase1 : Real.pi / (K : ℝ) ≤ |θ| ∧ |θ| ≤ Real.pi - Real.pi / (K : ℝ)
  · have hsin_ge : 2 / (K : ℝ) ≤ |Real.sin θ| := by
      rcases le_or_gt |θ| (Real.pi / 2) with hhalf | hhalf
      · have h1 := Real.mul_le_sin (abs_nonneg θ) hhalf
        have h2 : |Real.sin θ| = Real.sin |θ| := by
          rcases le_or_gt 0 θ with h | h
          · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h
              (le_trans (le_abs_self θ) hθ_pi))]
          · rw [abs_of_neg h, Real.sin_neg, abs_of_nonpos]
            have : 0 ≤ Real.sin (-θ) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
              (by linarith [abs_of_neg h])
            rw [Real.sin_neg] at this; linarith
        rw [h2]
        have h3 : 2 / (K : ℝ) ≤ (2 / Real.pi) * |θ| := by
          have := mul_le_mul_of_nonneg_left hcase1.1 (by positivity [Real.pi_pos] : 0 ≤ 2 / Real.pi)
          have hval : 2 / Real.pi * (Real.pi / (K : ℝ)) = 2 / (K : ℝ) := by
            field_simp [Real.pi_ne_zero, hK_pos.ne']
          linarith
        linarith
      · have hsub : 0 ≤ Real.pi - |θ| := by linarith
        have hsub2 : Real.pi - |θ| ≤ Real.pi / 2 := by linarith
        have h1 := Real.mul_le_sin hsub hsub2
        have h2 : |Real.sin θ| = Real.sin (Real.pi - |θ|) := by
          rw [Real.sin_pi_sub]
          rcases le_or_gt 0 θ with h | h
          · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h
              (le_trans (le_abs_self θ) hθ_pi))]
          · rw [abs_of_neg h, Real.sin_neg, abs_of_nonpos]
            have : 0 ≤ Real.sin (-θ) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
              (by linarith [abs_of_neg h])
            rw [Real.sin_neg] at this; linarith
        rw [h2]
        have h3 : 2 / (K : ℝ) ≤ (2 / Real.pi) * (Real.pi - |θ|) := by
          have := mul_le_mul_of_nonneg_left (by linarith [hcase1.2] : Real.pi / (K : ℝ) ≤ Real.pi - |θ|)
            (by positivity [Real.pi_pos] : 0 ≤ 2 / Real.pi)
          have hval : 2 / Real.pi * (Real.pi / (K : ℝ)) = 2 / (K : ℝ) := by
            field_simp [Real.pi_ne_zero, hK_pos.ne']
          linarith
        linarith
    have hcos_bd := abs_sum_cos_mul_sin_le K θ φ
    have hsum_cos : |∑ j ∈ Finset.range K, Real.cos ((2 * (j : ℝ) + 1) * θ + φ)| ≤ (K : ℝ) / 2 := by
      have h1 : |∑ j ∈ Finset.range K, Real.cos ((2 * (j : ℝ) + 1) * θ + φ)| * (2 / (K : ℝ)) ≤ 1 :=
        le_trans (mul_le_mul_of_nonneg_left hsin_ge (abs_nonneg _)) hcos_bd
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (K : ℝ) / 2)
      have hval : 2 / (K : ℝ) * ((K : ℝ) / 2) = 1 := by field_simp [hK_pos.ne']
      nlinarith
    have hsum_odd : (K : ℝ) / 2 ≤ ∑ j ∈ Finset.range K, (1 - Real.cos ((2 * (j : ℝ) + 1) * θ + φ)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      linarith [(abs_le.mp hsum_cos).2]
    linarith [hSK_odd, hinv_le_K]
  -- Case 2: |θ| > π - π/K
  by_cases hcase2 : Real.pi - Real.pi / (K : ℝ) < |θ|
  · let K' : ℕ := K / 8
    have hK'_le : K' ≤ K := Nat.div_le_self K 8
    have hK'_real_le : (K' : ℝ) ≤ (K : ℝ) / 8 := by
      have h1 : 8 * K' ≤ K := Nat.mul_div_le K 8
      have h2 : (8 : ℝ) * (K' : ℝ) ≤ (K : ℝ) := by exact_mod_cast h1
      linarith
    have hK'_ge : (K : ℝ) / 8 - 1 ≤ (K' : ℝ) := by
      have h1 : K < 8 * (K' + 1) := by omega
      have h2 : (K : ℝ) < 8 * ((K' : ℝ) + 1) := by exact_mod_cast h1
      linarith
    have hsum_sub : ∑ j ∈ Finset.range K',
        ((1 - Real.cos ((2 * (j : ℝ) + 1) * θ + φ)) +
         (1 - Real.cos ((2 * (j : ℝ) + 2) * θ - φ))) ≤ SK K θ φ := by
      unfold SK
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hK'_le)
        fun j _ _ => add_nonneg (one_sub_cos_nonneg _) (one_sub_cos_nonneg _)
    have hterm : ∀ j ∈ Finset.range K',
        (1 / 2 : ℝ) ≤ (1 - Real.cos ((2 * (j : ℝ) + 1) * θ + φ)) +
          (1 - Real.cos ((2 * (j : ℝ) + 2) * θ - φ)) := by
      intro j hj
      have hj' : (j : ℝ) + 1 ≤ (K' : ℝ) := by
        have : j + 1 ≤ K' := Finset.mem_range.mp hj
        exact_mod_cast this
      have hadd := one_sub_cos_add_le ((2 * (j : ℝ) + 1) * θ + φ) ((2 * (j : ℝ) + 2) * θ - φ)
      have hang : ((2 * (j : ℝ) + 1) * θ + φ) + ((2 * (j : ℝ) + 2) * θ - φ) =
          (4 * (j : ℝ) + 3) * θ := by ring
      rw [hang] at hadd
      have hcos_le : Real.cos ((4 * (j : ℝ) + 3) * θ) ≤ 0 := by
        rcases le_or_gt 0 θ with hpos | hneg
        · let t : ℝ := Real.pi - θ
          have ht0 : 0 ≤ t := by simp only [t]; linarith [abs_of_nonneg hpos]
          have ht1 : t ≤ Real.pi / (K : ℝ) := by
            simp only [t]; linarith [abs_of_nonneg hpos]
          have harg : (4 * (j : ℝ) + 3) * θ =
              (Real.pi - (4 * (j : ℝ) + 3) * t) + (((2 * j + 1 : ℕ) : ℤ) : ℝ) * (2 * Real.pi) := by
            simp only [t]; push_cast; ring
          have hcos_eq : Real.cos ((4 * (j : ℝ) + 3) * θ) =
              -Real.cos ((4 * (j : ℝ) + 3) * t) := by
            rw [harg, Real.cos_add_int_mul_two_pi, Real.cos_pi_sub]
          have h4t_le : (4 * (j : ℝ) + 3) * t ≤ Real.pi / 2 := by
            have h4 : 4 * (j : ℝ) + 3 ≤ 4 * (K' : ℝ) := by linarith
            calc (4 * (j : ℝ) + 3) * t ≤ (4 * (K' : ℝ)) * (Real.pi / (K : ℝ)) :=
                  mul_le_mul h4 ht1 ht0 (by positivity)
              _ ≤ (4 * ((K : ℝ) / 8)) * (Real.pi / (K : ℝ)) := by
                  nlinarith [hK'_real_le, div_nonneg Real.pi_pos.le hK_pos.le]
              _ = Real.pi / 2 := by field_simp [hK_pos.ne']; ring
          have hcos_nn : 0 ≤ Real.cos ((4 * (j : ℝ) + 3) * t) :=
            Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, mul_nonneg (by positivity : 0 ≤ 4 * (j : ℝ) + 3) ht0], h4t_le⟩
          linarith
        · let t : ℝ := Real.pi + θ
          have ht0 : 0 ≤ t := by simp only [t]; linarith [abs_of_neg hneg]
          have ht1 : t ≤ Real.pi / (K : ℝ) := by
            simp only [t]; linarith [abs_of_neg hneg]
          have harg : (4 * (j : ℝ) + 3) * θ =
              -((Real.pi - (4 * (j : ℝ) + 3) * t) + (((2 * j + 1 : ℕ) : ℤ) : ℝ) * (2 * Real.pi)) := by
            simp only [t]; push_cast; ring
          have hcos_eq : Real.cos ((4 * (j : ℝ) + 3) * θ) =
              -Real.cos ((4 * (j : ℝ) + 3) * t) := by
            rw [harg, Real.cos_neg, Real.cos_add_int_mul_two_pi, Real.cos_pi_sub]
          have h4t_le : (4 * (j : ℝ) + 3) * t ≤ Real.pi / 2 := by
            have h4 : 4 * (j : ℝ) + 3 ≤ 4 * (K' : ℝ) := by linarith
            calc (4 * (j : ℝ) + 3) * t ≤ (4 * (K' : ℝ)) * (Real.pi / (K : ℝ)) :=
                  mul_le_mul h4 ht1 ht0 (by positivity)
              _ ≤ (4 * ((K : ℝ) / 8)) * (Real.pi / (K : ℝ)) := by
                  nlinarith [hK'_real_le, div_nonneg Real.pi_pos.le hK_pos.le]
              _ = Real.pi / 2 := by field_simp [hK_pos.ne']; ring
          have hcos_nn : 0 ≤ Real.cos ((4 * (j : ℝ) + 3) * t) :=
            Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, mul_nonneg (by positivity : 0 ≤ 4 * (j : ℝ) + 3) ht0], h4t_le⟩
          linarith
      linarith
    have hsum_ge : (K' : ℝ) / 2 ≤ ∑ j ∈ Finset.range K',
        ((1 - Real.cos ((2 * (j : ℝ) + 1) * θ + φ)) +
         (1 - Real.cos ((2 * (j : ℝ) + 2) * θ - φ))) := by
      calc (K' : ℝ) / 2 = ∑ _j ∈ Finset.range K', (1 / 2 : ℝ) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
        _ ≤ _ := Finset.sum_le_sum hterm
    linarith [hsum_sub, hsum_ge, hK'_ge, hK_big, hinv_le_K]
  -- Now |θ| < π / K
  have hθ_lt : |θ| < Real.pi / (K : ℝ) := by
    by_contra h
    exact hcase1 ⟨not_lt.mp h, not_lt.mp hcase2⟩
  -- Case 3: deltaT n < |θ| < π / K
  by_cases hcase3 : deltaT n < |θ|
  · let L : ℕ := K / 2
    have h2L : 2 * L ≤ K := Nat.mul_div_le K 2
    have h2L_real : 2 * (L : ℝ) ≤ (K : ℝ) := by exact_mod_cast h2L
    have hL_ge : 1 / (7 * ε) ≤ (L : ℝ) := by
      have h1 : K < 2 * (L + 1) := by omega
      have h2 : (K : ℝ) < 2 * ((L : ℝ) + 1) := by exact_mod_cast h1
      have h3 : (1 / (42 * ε) : ℝ) ≥ 1 := by
        rw [ge_iff_le, one_le_div (by positivity)]; linarith
      have h4 : 1 / (3 * ε) / 2 - 1 / (7 * ε) = 1 / (42 * ε) := by field_simp [hε_pos.ne']; ring
      linarith
    have h2Lθ_le : |2 * (L : ℝ) * θ| ≤ Real.pi := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (L : ℝ))]
      calc 2 * (L : ℝ) * |θ| ≤ (K : ℝ) * (Real.pi / (K : ℝ)) :=
            mul_le_mul h2L_real hθ_lt.le (abs_nonneg _) hK_pos.le
        _ = Real.pi := mul_div_cancel₀ Real.pi hK_pos.ne'
    have hpair_sum :
        (∑ j ∈ Finset.range L,
          ((1 - Real.cos ((2 * (j : ℝ) + 1) * θ + φ)) +
           (1 - Real.cos ((2 * ((j + L : ℕ) : ℝ) + 1) * θ + φ)))) ≤ SK K θ φ := by
      have h1 : ∑ j ∈ Finset.range L,
          ((1 - Real.cos ((2 * (j : ℝ) + 1) * θ + φ)) +
           (1 - Real.cos ((2 * ((j + L : ℕ) : ℝ) + 1) * θ + φ))) =
          ∑ j ∈ Finset.range (2 * L), (1 - Real.cos ((2 * (j : ℝ) + 1) * θ + φ)) := by
        rw [Finset.sum_add_distrib, two_mul, Finset.sum_range_add]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        have : L + j = j + L := add_comm L j
        rw [this]
      rw [h1]
      exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h2L)
        fun _ _ _ => one_sub_cos_nonneg _) hSK_odd
    have hterm : ∀ j ∈ Finset.range L,
        (2 * (L : ℝ) * θ) ^ 2 / 10 ≤
          (1 - Real.cos ((2 * (j : ℝ) + 1) * θ + φ)) +
          (1 - Real.cos ((2 * ((j + L : ℕ) : ℝ) + 1) * θ + φ)) := by
      intro j _
      have hsub := one_sub_cos_sub_le ((2 * ((j + L : ℕ) : ℝ) + 1) * θ + φ) ((2 * (j : ℝ) + 1) * θ + φ)
      have hang : ((2 * ((j + L : ℕ) : ℝ) + 1) * θ + φ) - ((2 * (j : ℝ) + 1) * θ + φ) =
          2 * (L : ℝ) * θ := by push_cast; ring
      rw [hang] at hsub
      have hge := one_sub_cos_ge_sq_div_five h2Lθ_le
      linarith
    have hsum_ge : (L : ℝ) * ((2 * (L : ℝ) * θ) ^ 2 / 10) ≤ SK K θ φ := by
      have h1 : (L : ℝ) * ((2 * (L : ℝ) * θ) ^ 2 / 10) =
          ∑ _j ∈ Finset.range L, ((2 * (L : ℝ) * θ) ^ 2 / 10) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [h1]
      exact le_trans (Finset.sum_le_sum hterm) hpair_sum
    have hL3 : (1 / (7 * ε)) ^ 3 ≤ (L : ℝ) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hL_ge 3
    have hθ2 : (deltaT n) ^ 2 ≤ θ ^ 2 := by
      have := pow_le_pow_left₀ (pow_nonneg hs_pos.le 17) hcase3.le 2
      rwa [sq_abs] at this
    have hfinal : (1 / 1000 : ℝ) * ((sN n)⁻¹) ^ 2 ≤ (L : ℝ) * ((2 * (L : ℝ) * θ) ^ 2 / 10) := by
      have h1 : (L : ℝ) * ((2 * (L : ℝ) * θ) ^ 2 / 10) = (4 / 10 : ℝ) * (L : ℝ) ^ 3 * θ ^ 2 := by
        ring
      rw [h1]
      have h2 : (4 / 10 : ℝ) * (1 / (7 * ε)) ^ 3 * (deltaT n) ^ 2 ≤
          (4 / 10 : ℝ) * (L : ℝ) ^ 3 * θ ^ 2 := by
        have ha : (4 / 10 : ℝ) * (1 / (7 * ε)) ^ 3 ≤ (4 / 10 : ℝ) * (L : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_left hL3 (by norm_num)
        exact mul_le_mul ha hθ2 (by positivity) (by positivity)
      have h3 : (4 / 10 : ℝ) * (1 / (7 * ε)) ^ 3 * (deltaT n) ^ 2 = (4 / 3430 : ℝ) * ((sN n)⁻¹) ^ 2 := by
        unfold deltaT
        have hε_eq : ε = (sN n) ^ 12 := hs12.symm
        rw [hε_eq, div_pow, one_pow, mul_pow, inv_pow]
        have hs_ne : sN n ≠ 0 := hs_pos.ne'
        have hden : ((sN n) ^ 12) ^ 3 = ((sN n) ^ 17) ^ 2 * (sN n) ^ 2 := by ring
        rw [hden]
        field_simp [hs_ne]
        norm_num
      have h4 : (1 / 1000 : ℝ) * ((sN n)⁻¹) ^ 2 ≤ (4 / 3430 : ℝ) * ((sN n)⁻¹) ^ 2 :=
        mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
      exact le_trans h4 (by rw [← h3]; exact h2)
    exact le_trans hfinal hsum_ge
  -- Case 4: |θ| ≤ deltaT n and deltaP n < |φ|
  exact SK_outer_case4 hn hs hφ_pi (not_lt.mp hcase3) (houter.resolve_left hcase3)

private lemma outer_pointwise_bound {n : ℕ} (hn : 0 < n) (hs : sN n ≤ 1 / 100)
    {θ φ : ℝ} (hθ_pi : |θ| ≤ Real.pi) (hφ_pi : |φ| ≤ Real.pi)
    (houter : deltaT n < |θ| ∨ deltaP n < |φ|) :
    ‖integrand n θ φ‖ ≤
      2 * Real.exp (Real.pi * Real.sqrt ((n : ℝ) / 3)) *
        Real.exp (-(1 / 12000 : ℝ) * ((sN n)⁻¹) ^ 2) := by
  let ε : ℝ := epsN n
  let s : ℝ := sN n
  have hε_pos : 0 < ε := epsN_pos hn
  have hs_pos : 0 < s := sN_pos hn
  have hs12 : s ^ 12 = ε := sN_pow_twelve hn
  let K : ℕ := Nat.floor (1 / (2 * ε))
  have hKε : 2 * (K : ℝ) * ε ≤ 1 := by
    have h1 : (K : ℝ) ≤ 1 / (2 * ε) := Nat.floor_le (by positivity)
    have := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 2 * ε)
    have hval : 1 / (2 * ε) * (2 * ε) = 1 := by field_simp [hε_pos.ne']
    linarith
  have hKn : K ≤ n := by
    have h1 : 2 * (n : ℝ) * ε = Real.pi ^ 2 / (6 * ε) := by
      have := twelve_mul_n_mul_epsN_sq hn
      field_simp [hε_pos.ne']; linarith
    have h2 : 1 ≤ 2 * (n : ℝ) * ε := by
      have hε_sm : ε ≤ 1 / 2 := by
        rw [← hs12]
        have : s ^ 12 ≤ (1 / 100 : ℝ) ^ 12 := pow_le_pow_left₀ hs_pos.le hs 12
        linarith [show (1 / 100 : ℝ) ^ 12 ≤ 1 / 2 by norm_num]
      rw [h1, one_le_div (by positivity)]
      nlinarith [Real.pi_gt_three]
    have h3 : (K : ℝ) ≤ (n : ℝ) := by nlinarith [hKε, h2]
    exact_mod_cast h3
  have hPbd := norm_P_le_real_mul_exp hε_pos hKn hKε (θ := θ) (φ := φ)
  have hSK := SK_outer_lower_bound hn hs hθ_pi hφ_pi houter
  -- Also bound (∏ (1 + exp(-kε))) * exp(nε) ≤ 2 * exp(π √(n/3)) using local_integrand_factor at (0, 0)!
  have hreal_bd : (∏ k ∈ Finset.Icc 1 (2 * n), (1 + Real.exp (-(k : ℝ) * ε))) * Real.exp ((n : ℝ) * ε) ≤
      2 * Real.exp (Real.pi * Real.sqrt ((n : ℝ) / 3)) := by
    have h0 := local_integrand_factor hn hs (θ := 0) (φ := 0)
      (by rw [abs_zero]; exact pow_nonneg hs_pos.le 17)
      (by rw [abs_zero]; exact pow_nonneg hs_pos.le 4)
    rcases h0 with ⟨err, herr_bd, hfac⟩
    have hP0 : integrand n 0 0 =
        (((∏ k ∈ Finset.Icc 1 (2 * n), (1 + Real.exp (-(k : ℝ) * ε))) * Real.exp ((n : ℝ) * ε) : ℝ) : ℂ) := by
      unfold integrand P
      simp only [Complex.ofReal_zero, mul_zero, add_zero, sub_zero, Complex.exp_zero, inv_one,
        ite_self, one_mul, Complex.ofReal_mul, Complex.ofReal_prod, Complex.ofReal_add,
        Complex.ofReal_one, Complex.ofReal_exp]
      congr 1
      · refine Finset.prod_congr rfl fun k _ => ?_
        rw [← Complex.exp_nat_mul]; congr 2; push_cast; ring
    have hnorm_eq :
        (∏ k ∈ Finset.Icc 1 (2 * n), (1 + Real.exp (-(k : ℝ) * ε))) * Real.exp ((n : ℝ) * ε) =
        ‖integrand n 0 0‖ := by
      rw [hP0, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
      exact mul_nonneg (Finset.prod_nonneg fun _ _ => by positivity [Real.exp_pos]) (Real.exp_nonneg _)
    rw [hnorm_eq, hfac]
    have hzero_mul : Real.exp (-(Real.pi ^ 2 / (12 * epsN n ^ 3)) * 0 ^ 2) *
        Real.exp (-(1 / (4 * epsN n)) * 0 ^ 2) = 1 := by simp
    rw [hzero_mul, Complex.ofReal_one, mul_one, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (mul_pos (one_div_pos.mpr (Real.sqrt_pos.mpr (by norm_num))) (Real.exp_pos _)),
      Complex.norm_exp]
    have herr_re : err.re ≤ 1 / 2 := by
      have := le_trans (Complex.re_le_norm err) herr_bd
      linarith
    have hexp_re : Real.exp err.re ≤ 2 := by
      calc Real.exp err.re ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr herr_re
        _ ≤ 2 := by
          have h1 : (Real.exp (1 / 2)) ^ 2 = Real.exp 1 := by
            rw [← Real.exp_nat_mul]; norm_num
          have h2 : Real.exp 1 ≤ 3 := le_of_lt (Real.exp_one_lt_d9.trans (by norm_num))
          nlinarith [Real.exp_pos (1 / 2)]
    have hsq2 : (1 : ℝ) / Real.sqrt 2 ≤ 1 := by
      rw [div_le_one (Real.sqrt_pos.mpr (by norm_num))]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
    have hprod_le : (1 / Real.sqrt 2) * Real.exp err.re ≤ 2 := by
      nlinarith [Real.exp_pos err.re]
    calc 1 / Real.sqrt 2 * Real.exp (Real.pi * Real.sqrt ((n : ℝ) / 3)) * Real.exp err.re
        = (1 / Real.sqrt 2 * Real.exp err.re) * Real.exp (Real.pi * Real.sqrt ((n : ℝ) / 3)) := by ring
      _ ≤ 2 * Real.exp (Real.pi * Real.sqrt ((n : ℝ) / 3)) :=
          mul_le_mul_of_nonneg_right hprod_le (Real.exp_nonneg _)
  unfold integrand
  rw [norm_mul, Complex.norm_exp]
  have hre : ((n : ℂ) * ((ε : ℂ) - Complex.I * (θ : ℂ))).re = (n : ℝ) * ε := by simp
  rw [hre]
  have hexp_mon : Real.exp (-(1 / 12 : ℝ) * SK K θ φ) ≤
      Real.exp (-(1 / 12000 : ℝ) * ((s)⁻¹) ^ 2) :=
    Real.exp_le_exp.mpr (by linarith)
  calc ‖P n (Complex.exp (-(ε : ℂ) + Complex.I * (θ : ℂ))) (Complex.exp (Complex.I * (φ : ℂ)))‖ *
        Real.exp ((n : ℝ) * ε)
      ≤ ((∏ k ∈ Finset.Icc 1 (2 * n), (1 + Real.exp (-(k : ℝ) * ε))) *
          Real.exp (-(1 / 12 : ℝ) * SK K θ φ)) * Real.exp ((n : ℝ) * ε) :=
        mul_le_mul_of_nonneg_right hPbd (Real.exp_nonneg _)
    _ = ((∏ k ∈ Finset.Icc 1 (2 * n), (1 + Real.exp (-(k : ℝ) * ε))) * Real.exp ((n : ℝ) * ε)) *
          Real.exp (-(1 / 12 : ℝ) * SK K θ φ) := by ring
    _ ≤ (2 * Real.exp (Real.pi * Real.sqrt ((n : ℝ) / 3))) *
          Real.exp (-(1 / 12000 : ℝ) * ((s)⁻¹) ^ 2) :=
        mul_le_mul hreal_bd hexp_mon (Real.exp_nonneg _) (by positivity [Real.exp_pos])

/-! ### Section 6: Combine local and outer regions to prove `main` -/

private lemma tendsto_outer_bound_zero :
    Tendsto (fun n : ℕ =>
      (n : ℝ) * Real.exp (-(1 / 12000 : ℝ) * ((sN n)⁻¹) ^ 2)) atTop (𝓝 0) := by
  have hbd : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * Real.exp (-(1 / 12000 : ℝ) * ((sN n)⁻¹) ^ 2) ≤
        ((13 : ℕ).factorial : ℝ) * (12000 : ℝ) ^ 13 * Real.pi ^ 2 * (sN n) ^ 2 := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hpos : 0 < n := by omega
    have hs : 0 < sN n := sN_pos hpos
    have hε : 0 < epsN n := epsN_pos hpos
    have hs12 : (sN n) ^ 12 = epsN n := sN_pow_twelve hpos
    have hn_eq : (n : ℝ) = Real.pi ^ 2 / (12 * (sN n) ^ 24) := by
      have := twelve_mul_n_mul_epsN_sq hpos
      rw [← hs12] at this
      field_simp [hs.ne']
      linarith
    let u : ℝ := (1 / 12000 : ℝ) * ((sN n)⁻¹) ^ 2
    have hu : 0 < u := by positivity
    have hexp_ge : u ^ 13 / ((13 : ℕ).factorial : ℝ) ≤ Real.exp u :=
      Real.pow_div_factorial_le_exp u hu.le 13
    have hexp_le : Real.exp (-u) ≤ ((13 : ℕ).factorial : ℝ) / u ^ 13 := by
      rw [Real.exp_neg]
      have h1 := inv_anti₀ (by positivity : 0 < u ^ 13 / ((13 : ℕ).factorial : ℝ)) hexp_ge
      rwa [inv_div] at h1
    have hrew : -(1 / 12000 : ℝ) * ((sN n)⁻¹) ^ 2 = -u := by simp only [u]; ring
    rw [hrew]
    calc (n : ℝ) * Real.exp (-u)
        ≤ (n : ℝ) * (((13 : ℕ).factorial : ℝ) / u ^ 13) :=
          mul_le_mul_of_nonneg_left hexp_le (Nat.cast_nonneg n)
      _ = ((13 : ℕ).factorial : ℝ) * (12000 : ℝ) ^ 13 * Real.pi ^ 2 / 12 * (sN n) ^ 2 := by
          rw [hn_eq]
          simp only [u]
          rw [mul_pow, ← pow_mul, inv_pow]
          have hpow : (sN n) ^ (2 * 13) = (sN n) ^ 24 * (sN n) ^ 2 := by ring
          rw [hpow]
          field_simp [hs.ne']
      _ ≤ ((13 : ℕ).factorial : ℝ) * (12000 : ℝ) ^ 13 * Real.pi ^ 2 * (sN n) ^ 2 := by
          have hnn : 0 ≤ ((13 : ℕ).factorial : ℝ) * (12000 : ℝ) ^ 13 * Real.pi ^ 2 * (sN n) ^ 2 := by
            positivity [Real.pi_pos]
          have heq : ((13 : ℕ).factorial : ℝ) * (12000 : ℝ) ^ 13 * Real.pi ^ 2 / 12 * (sN n) ^ 2 =
              (((13 : ℕ).factorial : ℝ) * (12000 : ℝ) ^ 13 * Real.pi ^ 2 * (sN n) ^ 2) / 12 := by ring
          rw [heq]
          exact div_le_self hnn (by norm_num)
  have hlim : Tendsto (fun n : ℕ =>
      ((13 : ℕ).factorial : ℝ) * (12000 : ℝ) ^ 13 * Real.pi ^ 2 * (sN n) ^ 2) atTop (𝓝 0) := by
    have hsq : Tendsto (fun n : ℕ => (sN n) ^ 2) atTop (𝓝 0) := by
      simpa using tendsto_sN.pow 2
    simpa using hsq.const_mul (((13 : ℕ).factorial : ℝ) * (12000 : ℝ) ^ 13 * Real.pi ^ 2)
  exact squeeze_zero' (Filter.Eventually.of_forall fun n => by positivity [Real.exp_pos]) hbd hlim

private lemma double_integral_split_box (n : ℕ) :
    (∫ θ in (-Real.pi)..Real.pi, ∫ φ in (-Real.pi)..Real.pi, integrand n θ φ) -
    (∫ θ in (-deltaT n)..(deltaT n), ∫ φ in (-deltaP n)..(deltaP n), integrand n θ φ) =
    (∫ θ in (-Real.pi)..(-deltaT n), ∫ φ in (-Real.pi)..Real.pi, integrand n θ φ) +
    (∫ θ in (deltaT n)..Real.pi, ∫ φ in (-Real.pi)..Real.pi, integrand n θ φ) +
    (∫ θ in (-deltaT n)..(deltaT n), ∫ φ in (-Real.pi)..(-deltaP n), integrand n θ φ) +
    (∫ θ in (-deltaT n)..(deltaT n), ∫ φ in (deltaP n)..Real.pi, integrand n θ φ) := by
  have hjoint := continuous_integrand_joint n
  have hint_outer : ∀ (a b c d : ℝ),
      IntervalIntegrable (fun θ : ℝ => ∫ φ in c..d, integrand n θ φ) volume a b := fun a b c d =>
    (continuous_parametric_integrand n c d).intervalIntegrable a b
  have h1a := intervalIntegral.integral_add_adjacent_intervals
    (hint_outer (-Real.pi) (-deltaT n) (-Real.pi) Real.pi)
    (hint_outer (-deltaT n) (deltaT n) (-Real.pi) Real.pi)
  have h1b := intervalIntegral.integral_add_adjacent_intervals
    (hint_outer (-Real.pi) (deltaT n) (-Real.pi) Real.pi)
    (hint_outer (deltaT n) Real.pi (-Real.pi) Real.pi)
  have h1 : (∫ θ in (-Real.pi)..Real.pi, ∫ φ in (-Real.pi)..Real.pi, integrand n θ φ) =
      (∫ θ in (-Real.pi)..(-deltaT n), ∫ φ in (-Real.pi)..Real.pi, integrand n θ φ) +
      (∫ θ in (-deltaT n)..(deltaT n), ∫ φ in (-Real.pi)..Real.pi, integrand n θ φ) +
      (∫ θ in (deltaT n)..Real.pi, ∫ φ in (-Real.pi)..Real.pi, integrand n θ φ) := by
    rw [← h1b, ← h1a]
  have hinner : ∀ θ : ℝ,
      (∫ φ in (-Real.pi)..Real.pi, integrand n θ φ) =
      (∫ φ in (-Real.pi)..(-deltaP n), integrand n θ φ) +
      (∫ φ in (-deltaP n)..(deltaP n), integrand n θ φ) +
      (∫ φ in (deltaP n)..Real.pi, integrand n θ φ) := by
    intro θ
    have hc : Continuous (fun φ : ℝ => integrand n θ φ) := continuous_integrand_phi n θ
    have ha := intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := volume) (-Real.pi) (-deltaP n))
      (hc.intervalIntegrable (μ := volume) (-deltaP n) (deltaP n))
    have hb := intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := volume) (-Real.pi) (deltaP n))
      (hc.intervalIntegrable (μ := volume) (deltaP n) Real.pi)
    rw [← hb, ← ha]
  have h2 : (∫ θ in (-deltaT n)..(deltaT n), ∫ φ in (-Real.pi)..Real.pi, integrand n θ φ) =
      (∫ θ in (-deltaT n)..(deltaT n), ∫ φ in (-Real.pi)..(-deltaP n), integrand n θ φ) +
      (∫ θ in (-deltaT n)..(deltaT n), ∫ φ in (-deltaP n)..(deltaP n), integrand n θ φ) +
      (∫ θ in (-deltaT n)..(deltaT n), ∫ φ in (deltaP n)..Real.pi, integrand n θ φ) := by
    simp_rw [hinner]
    rw [intervalIntegral.integral_add
        ((hint_outer (-deltaT n) (deltaT n) (-Real.pi) (-deltaP n)).add
         (hint_outer (-deltaT n) (deltaT n) (-deltaP n) (deltaP n)))
        (hint_outer (-deltaT n) (deltaT n) (deltaP n) Real.pi),
      intervalIntegral.integral_add
        (hint_outer (-deltaT n) (deltaT n) (-Real.pi) (-deltaP n))
        (hint_outer (-deltaT n) (deltaT n) (-deltaP n) (deltaP n))]
  rw [h1, h2]
  ring

private lemma rect_integral_norm_le {f : ℝ → ℝ → ℂ} {a b c d M : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) (_hM : 0 ≤ M)
    (hbd : ∀ θ ∈ Set.Ioc a b, ∀ φ ∈ Set.Ioc c d, ‖f θ φ‖ ≤ M) :
    ‖∫ θ in a..b, ∫ φ in c..d, f θ φ‖ ≤ M * (b - a) * (d - c) := by
  have houter : ∀ θ ∈ Set.uIoc a b, ‖∫ φ in c..d, f θ φ‖ ≤ M * (d - c) := by
    intro θ hθ
    rw [Set.uIoc_of_le hab] at hθ
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := c) (b := d) (C := M)
      (fun φ hφ => by rw [Set.uIoc_of_le hcd] at hφ; exact hbd θ hθ φ hφ)
    rwa [abs_of_nonneg (by linarith : 0 ≤ d - c)] at h1
  have h2 := intervalIntegral.norm_integral_le_of_norm_le_const houter
  rw [abs_of_nonneg (by linarith : 0 ≤ b - a)] at h2
  linarith

private lemma outer_integral_tendsto_zero :
    Tendsto (fun n : ℕ =>
      ((1 / ((2 * Real.pi : ℂ) ^ 2)) *
        ((∫ θ in (-Real.pi)..Real.pi, ∫ φ in (-Real.pi)..Real.pi, integrand n θ φ) -
         (∫ θ in (-deltaT n)..(deltaT n), ∫ φ in (-deltaP n)..(deltaP n), integrand n θ φ))) /
        ((mainTerm n : ℝ) : ℂ)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hbd : ∀ᶠ n : ℕ in atTop,
      ‖((1 / ((2 * Real.pi : ℂ) ^ 2)) *
        ((∫ θ in (-Real.pi)..Real.pi, ∫ φ in (-Real.pi)..Real.pi, integrand n θ φ) -
         (∫ θ in (-deltaT n)..(deltaT n), ∫ φ in (-deltaP n)..(deltaP n), integrand n θ φ))) /
        ((mainTerm n : ℝ) : ℂ)‖ ≤
      (8 * ((2 : ℝ) ^ ((5 : ℝ) / 2) * Real.sqrt 3)) *
        ((n : ℝ) * Real.exp (-(1 / 12000 : ℝ) * ((sN n)⁻¹) ^ 2)) := by
    have hs_ev : ∀ᶠ n : ℕ in atTop, sN n ≤ 1 / 100 :=
      tendsto_sN.eventually (Iic_mem_nhds (by norm_num))
    filter_upwards [Filter.eventually_ge_atTop 1, hs_ev] with n hn hs
    have hpos : 0 < n := by omega
    have hs_pos : 0 < sN n := sN_pos hpos
    have hdT_pos : 0 ≤ deltaT n := pow_nonneg hs_pos.le 17
    have hdP_pos : 0 ≤ deltaP n := pow_nonneg hs_pos.le 4
    have hdT_pi : deltaT n ≤ Real.pi := by
      have : deltaT n ≤ 1 := by unfold deltaT; exact pow_le_one₀ hs_pos.le (by linarith)
      linarith [Real.pi_gt_three]
    have hdP_pi : deltaP n ≤ Real.pi := by
      have : deltaP n ≤ 1 := by unfold deltaP; exact pow_le_one₀ hs_pos.le (by linarith)
      linarith [Real.pi_gt_three]
    rw [double_integral_split_box n]
    let M : ℝ := 2 * Real.exp (Real.pi * Real.sqrt ((n : ℝ) / 3)) *
      Real.exp (-(1 / 12000 : ℝ) * ((sN n)⁻¹) ^ 2)
    have hM : 0 ≤ M := by positivity [Real.exp_pos]
    have hr1 : ‖∫ θ in (-Real.pi)..(-deltaT n), ∫ φ in (-Real.pi)..Real.pi, integrand n θ φ‖ ≤
        M * (2 * Real.pi) ^ 2 := by
      have h := rect_integral_norm_le (a := -Real.pi) (b := -deltaT n) (c := -Real.pi) (d := Real.pi)
        (by linarith) (by linarith [Real.pi_pos]) hM fun θ hθ φ hφ => by
          have hθ_pi : |θ| ≤ Real.pi := abs_le.mpr ⟨hθ.1.le, by linarith [hθ.2]⟩
          have hφ_pi : |φ| ≤ Real.pi := abs_le.mpr ⟨hφ.1.le, hφ.2⟩
          by_cases hlt : θ < -deltaT n
          · exact outer_pointwise_bound hpos hs hθ_pi hφ_pi (Or.inl (by
              rw [abs_of_neg (by linarith)]; linarith))
          · have heq : θ = -deltaT n := le_antisymm hθ.2 (not_lt.mp hlt)
            subst heq
            have hcont : Continuous (fun t : ℝ => ‖integrand n t φ‖) :=
              ((continuous_integrand_joint n).comp (continuous_id.prodMk continuous_const)).norm
            have htend : Tendsto (fun t : ℝ => ‖integrand n t φ‖) (𝓝[<] (-deltaT n)) (𝓝 ‖integrand n (-deltaT n) φ‖) :=
              hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
            have hev : ∀ᶠ t : ℝ in 𝓝[<] (-deltaT n), ‖integrand n t φ‖ ≤ M := by
              have hmem : Set.Ioo (-Real.pi) (-deltaT n) ∈ 𝓝[<] (-deltaT n) := by
                have hlt' : -Real.pi < -deltaT n := by
                  have : deltaT n < 1 := by
                    unfold deltaT
                    have : (sN n) ^ 17 ≤ (1 / 100 : ℝ) ^ 17 := pow_le_pow_left₀ hs_pos.le hs 17
                    linarith [show (1 / 100 : ℝ) ^ 17 < 1 by norm_num]
                  linarith [Real.pi_gt_three]
                exact Ioo_mem_nhdsLT hlt'
              filter_upwards [hmem] with t ht
              exact outer_pointwise_bound hpos hs
                (abs_le.mpr ⟨ht.1.le, by linarith [ht.2]⟩) hφ_pi
                (Or.inl (by rw [abs_of_neg (by linarith [ht.2])]; linarith [ht.2]))
            exact le_of_tendsto htend hev
      have hlen : (-deltaT n - -Real.pi) * (Real.pi - -Real.pi) ≤ (2 * Real.pi) ^ 2 := by
        nlinarith [Real.pi_pos, hdT_pos]
      nlinarith
    have hr2 : ‖∫ θ in (deltaT n)..Real.pi, ∫ φ in (-Real.pi)..Real.pi, integrand n θ φ‖ ≤
        M * (2 * Real.pi) ^ 2 := by
      have h := rect_integral_norm_le (a := deltaT n) (b := Real.pi) (c := -Real.pi) (d := Real.pi)
        hdT_pi (by linarith [Real.pi_pos]) hM fun θ hθ φ hφ =>
          outer_pointwise_bound hpos hs
            (abs_le.mpr ⟨by linarith [hθ.1], hθ.2⟩) (abs_le.mpr ⟨hφ.1.le, hφ.2⟩)
            (Or.inl (by rw [abs_of_pos (by linarith [hθ.1])]; exact hθ.1))
      have hlen : (Real.pi - deltaT n) * (Real.pi - -Real.pi) ≤ (2 * Real.pi) ^ 2 := by
        nlinarith [Real.pi_pos, hdT_pos]
      nlinarith
    have hr3 : ‖∫ θ in (-deltaT n)..(deltaT n), ∫ φ in (-Real.pi)..(-deltaP n), integrand n θ φ‖ ≤
        M * (2 * Real.pi) ^ 2 := by
      have h := rect_integral_norm_le (a := -deltaT n) (b := deltaT n) (c := -Real.pi) (d := -deltaP n)
        (by linarith) (by linarith) hM fun θ hθ φ hφ => by
          have hθ_pi : |θ| ≤ Real.pi := abs_le.mpr ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
          have hφ_pi : |φ| ≤ Real.pi := abs_le.mpr ⟨hφ.1.le, by linarith [hφ.2]⟩
          by_cases hlt : φ < -deltaP n
          · exact outer_pointwise_bound hpos hs hθ_pi hφ_pi (Or.inr (by
              rw [abs_of_neg (by linarith)]; linarith))
          · have heq : φ = -deltaP n := le_antisymm hφ.2 (not_lt.mp hlt)
            subst heq
            have hcont : Continuous (fun t : ℝ => ‖integrand n θ t‖) :=
              ((continuous_integrand_joint n).comp (continuous_const.prodMk continuous_id)).norm
            have htend : Tendsto (fun t : ℝ => ‖integrand n θ t‖) (𝓝[<] (-deltaP n)) (𝓝 ‖integrand n θ (-deltaP n)‖) :=
              hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
            have hev : ∀ᶠ t : ℝ in 𝓝[<] (-deltaP n), ‖integrand n θ t‖ ≤ M := by
              have hmem : Set.Ioo (-Real.pi) (-deltaP n) ∈ 𝓝[<] (-deltaP n) := by
                have hlt' : -Real.pi < -deltaP n := by
                  have : deltaP n < 1 := by
                    unfold deltaP
                    have : (sN n) ^ 4 ≤ (1 / 100 : ℝ) ^ 4 := pow_le_pow_left₀ hs_pos.le hs 4
                    linarith [show (1 / 100 : ℝ) ^ 4 < 1 by norm_num]
                  linarith [Real.pi_gt_three]
                exact Ioo_mem_nhdsLT hlt'
              filter_upwards [hmem] with t ht
              exact outer_pointwise_bound hpos hs hθ_pi
                (abs_le.mpr ⟨ht.1.le, by linarith [ht.2]⟩)
                (Or.inr (by rw [abs_of_neg (by linarith [ht.2])]; linarith [ht.2]))
            exact le_of_tendsto htend hev
      have hlen : (deltaT n - -deltaT n) * (-deltaP n - -Real.pi) ≤ (2 * Real.pi) ^ 2 := by
        nlinarith [Real.pi_pos, hdT_pos, hdP_pos, hdT_pi]
      nlinarith
    have hr4 : ‖∫ θ in (-deltaT n)..(deltaT n), ∫ φ in (deltaP n)..Real.pi, integrand n θ φ‖ ≤
        M * (2 * Real.pi) ^ 2 := by
      have h := rect_integral_norm_le (a := -deltaT n) (b := deltaT n) (c := deltaP n) (d := Real.pi)
        (by linarith) hdP_pi hM fun θ hθ φ hφ =>
          outer_pointwise_bound hpos hs (θ := θ) (φ := φ)
            (abs_le.mpr ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)
            (abs_le.mpr ⟨by linarith [hφ.1], hφ.2⟩)
            (Or.inr (by rw [abs_of_pos (by linarith [hφ.1])]; exact hφ.1))
      have hlen : (deltaT n - -deltaT n) * (Real.pi - deltaP n) ≤ (2 * Real.pi) ^ 2 := by
        nlinarith [Real.pi_pos, hdT_pos, hdP_pos, hdT_pi]
      nlinarith
    have hsum_norm :
        ‖(∫ θ in (-Real.pi)..(-deltaT n), ∫ φ in (-Real.pi)..Real.pi, integrand n θ φ) +
         (∫ θ in (deltaT n)..Real.pi, ∫ φ in (-Real.pi)..Real.pi, integrand n θ φ) +
         (∫ θ in (-deltaT n)..(deltaT n), ∫ φ in (-Real.pi)..(-deltaP n), integrand n θ φ) +
         (∫ θ in (-deltaT n)..(deltaT n), ∫ φ in (deltaP n)..Real.pi, integrand n θ φ)‖ ≤
        4 * M * (2 * Real.pi) ^ 2 := by
      have t1 := norm_add_le
        ((∫ θ in (-Real.pi)..(-deltaT n), ∫ φ in (-Real.pi)..Real.pi, integrand n θ φ) +
         (∫ θ in (deltaT n)..Real.pi, ∫ φ in (-Real.pi)..Real.pi, integrand n θ φ) +
         (∫ θ in (-deltaT n)..(deltaT n), ∫ φ in (-Real.pi)..(-deltaP n), integrand n θ φ))
        (∫ θ in (-deltaT n)..(deltaT n), ∫ φ in (deltaP n)..Real.pi, integrand n θ φ)
      have t2 := norm_add_le
        ((∫ θ in (-Real.pi)..(-deltaT n), ∫ φ in (-Real.pi)..Real.pi, integrand n θ φ) +
         (∫ θ in (deltaT n)..Real.pi, ∫ φ in (-Real.pi)..Real.pi, integrand n θ φ))
        (∫ θ in (-deltaT n)..(deltaT n), ∫ φ in (-Real.pi)..(-deltaP n), integrand n θ φ)
      have t3 := norm_add_le
        (∫ θ in (-Real.pi)..(-deltaT n), ∫ φ in (-Real.pi)..Real.pi, integrand n θ φ)
        (∫ θ in (deltaT n)..Real.pi, ∫ φ in (-Real.pi)..Real.pi, integrand n θ φ)
      linarith
    have hmt : 0 < mainTerm n := mainTerm_pos hpos
    rw [norm_div, norm_mul, norm_div, norm_one, norm_pow, norm_mul,
      show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos, abs_of_pos hmt]
    have hcoef_nn : 0 ≤ 1 / (2 * Real.pi) ^ 2 := div_nonneg zero_le_one (sq_nonneg _)
    have h1 := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsum_norm hcoef_nn) hmt.le
    have hval : 1 / (2 * Real.pi) ^ 2 * (4 * M * (2 * Real.pi) ^ 2) / mainTerm n =
        (8 * ((2 : ℝ) ^ ((5 : ℝ) / 2) * Real.sqrt 3)) *
          ((n : ℝ) * Real.exp (-(1 / 12000 : ℝ) * ((sN n)⁻¹) ^ 2)) := by
      unfold mainTerm
      simp only [M]
      have hexp_ne : Real.exp (Real.pi * Real.sqrt ((n : ℝ) / 3)) ≠ 0 := (Real.exp_pos _).ne'
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
      have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
      have hd_ne : (2 : ℝ) ^ ((5 : ℝ) / 2) * Real.sqrt 3 ≠ 0 := by positivity
      field_simp [hexp_ne, hn_ne, hpi_ne, hd_ne]
      ring
    linarith
  have hlim : Tendsto (fun n : ℕ =>
      (8 * ((2 : ℝ) ^ ((5 : ℝ) / 2) * Real.sqrt 3)) *
        ((n : ℝ) * Real.exp (-(1 / 12000 : ℝ) * ((sN n)⁻¹) ^ 2))) atTop (𝓝 0) := by
    simpa using tendsto_outer_bound_zero.const_mul (8 * ((2 : ℝ) ^ ((5 : ℝ) / 2) * Real.sqrt 3))
  exact squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) hbd hlim

theorem main_proof :
    (fun n : ℕ => (a n : ℝ)) ~[atTop]
      (fun n : ℕ => 1 / ((2 : ℝ) ^ ((5 : ℝ) / 2) * Real.sqrt 3) *
        Real.exp (Real.pi * Real.sqrt ((n : ℝ) / 3)) / n) := by
  have hnz : ∀ᶠ n : ℕ in atTop, mainTerm n ≠ 0 := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    exact (mainTerm_pos (by omega)).ne'
  rw [show (fun n : ℕ => 1 / ((2 : ℝ) ^ ((5 : ℝ) / 2) * Real.sqrt 3) *
      Real.exp (Real.pi * Real.sqrt ((n : ℝ) / 3)) / n) = mainTerm from rfl]
  rw [Asymptotics.isEquivalent_iff_tendsto_one hnz]
  have hC : Tendsto (fun n : ℕ => ((a n : ℝ) / mainTerm n : ℂ)) atTop (𝓝 1) := by
    have hEq : ∀ n : ℕ, ((a n : ℝ) / mainTerm n : ℂ) =
        (((1 / ((2 * Real.pi : ℂ) ^ 2)) *
          ∫ θ in (-deltaT n)..(deltaT n), ∫ φ in (-deltaP n)..(deltaP n), integrand n θ φ) /
          ((mainTerm n : ℝ) : ℂ)) +
        (((1 / ((2 * Real.pi : ℂ) ^ 2)) *
          ((∫ θ in (-Real.pi)..Real.pi, ∫ φ in (-Real.pi)..Real.pi, integrand n θ φ) -
           (∫ θ in (-deltaT n)..(deltaT n), ∫ φ in (-deltaP n)..(deltaP n), integrand n θ φ))) /
          ((mainTerm n : ℝ) : ℂ)) := by
      intro n
      have ha := a_eq_double_integral n (epsN n)
      change ((a n : ℝ) : ℂ) / ((mainTerm n : ℝ) : ℂ) = _
      rw [ha]
      unfold integrand
      ring
    simp_rw [hEq]
    simpa using local_integral_tendsto_one.add outer_integral_tendsto_zero
  have hR := Complex.continuous_re.continuousAt.tendsto.comp hC
  have heqR : (fun n : ℕ => (((a n : ℝ) / mainTerm n : ℂ)).re) =
      (fun n : ℕ => (a n : ℝ) / mainTerm n) := by
    ext n
    have : ((a n : ℝ) / mainTerm n : ℂ) = (((a n : ℝ) / mainTerm n : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.ofReal_re]
  simpa [Function.comp_def, heqR, Pi.div_def] using hR

end OMA.S_oeis_a239241

theorem OMA.solution : type_of% @OMA.S_oeis_a239241.main :=
  OMA.S_oeis_a239241.main_proof



