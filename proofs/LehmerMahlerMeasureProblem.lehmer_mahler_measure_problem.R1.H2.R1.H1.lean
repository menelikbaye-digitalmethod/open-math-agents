import OMAReductions.R_LehmerMahlerMeasureProblem_lehmer_mahler_measure_problem_R1_H2_R1

-- Proof of LehmerMahlerMeasureProblem.lehmer_mahler_measure_problem.R1.H2.R1.H1
-- Credit: @Oceanswave

/-!
Proves `LehmerMahlerMeasureProblem.lehmer_mahler_measure_problem.R1.H2.R1.H1`: eliminates
non-monic polynomials, normalizes sign to `Monic`, and rules out all odd-degree and degree-2
reciprocal polynomials.
-/

open Polynomial
open OMA.R_LehmerMahlerMeasureProblem_lehmer_mahler_measure_problem_R1 (bridge)

private lemma mahlerMeasureZ_neg (f : ℤ[X]) :
    LehmerMahlerMeasureProblem.mahlerMeasureZ (-f) =
      LehmerMahlerMeasureProblem.mahlerMeasureZ f := by
  rw [bridge, bridge, Polynomial.map_neg]
  have hmul : -(f.map (Int.castRingHom ℂ)) = C (-1 : ℂ) * f.map (Int.castRingHom ℂ) := by
    simp
  rw [hmul, Polynomial.mahlerMeasure_mul, Polynomial.mahlerMeasure_const,
    norm_neg, norm_one, one_mul]

private lemma irreducible_neg {f : ℤ[X]} (hf : Irreducible f) : Irreducible (-f) := by
  refine ⟨fun hu => hf.not_isUnit (neg_neg f ▸ hu.neg), fun a b hab => ?_⟩
  have hfab : f = (-a) * b := by
    rw [neg_mul, ← hab, neg_neg]
  rcases hf.isUnit_or_isUnit hfab with ha | hb
  · exact Or.inl (neg_neg a ▸ ha.neg)
  · exact Or.inr hb

private lemma not_isUnit_X_add_one : ¬ IsUnit (X + 1 : ℤ[X]) := by
  intro hu
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  have hev := congrArg (Polynomial.eval 1) hv
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one] at hev
  omega

private lemma not_isUnit_X_sub_one : ¬ IsUnit (X - 1 : ℤ[X]) := by
  intro hu
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  have hev := congrArg (Polynomial.eval 3) hv
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one] at hev
  omega

private lemma leadingCoeff_abs_le_mahlerMeasureZ (f : ℤ[X]) :
    |(f.leadingCoeff : ℝ)| ≤ LehmerMahlerMeasureProblem.mahlerMeasureZ f := by
  rw [bridge]
  have hlc := Polynomial.leadingCoeff_le_mahlerMeasure (f.map (Int.castRingHom ℂ))
  have hmap : (f.map (Int.castRingHom ℂ)).leadingCoeff = (f.leadingCoeff : ℂ) :=
    Polynomial.leadingCoeff_map_of_injective Int.cast_injective f
  rw [hmap, Complex.norm_intCast] at hlc
  exact hlc

private lemma eval_neg_one_eq_zero_of_odd_reverse {f : ℤ[X]}
    (hrev : f.reverse = f) (hodd : Odd f.natDegree) : f.eval (-1) = 0 := by
  have h1 : f.eval (-1) = ∑ i ∈ Finset.range (f.natDegree + 1), f.coeff i * (-1 : ℤ) ^ i :=
    Polynomial.eval_eq_sum_range (-1)
  have h2 := Finset.sum_range_reflect (fun i => f.coeff i * (-1 : ℤ) ^ i) (f.natDegree + 1)
  have h3 : (∑ i ∈ Finset.range (f.natDegree + 1),
      f.coeff (f.natDegree + 1 - 1 - i) * (-1 : ℤ) ^ (f.natDegree + 1 - 1 - i)) =
      -(∑ i ∈ Finset.range (f.natDegree + 1), f.coeff i * (-1 : ℤ) ^ i) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have hle : i ≤ f.natDegree := by
      have := Finset.mem_range.mp hi
      omega
    have hsub : f.natDegree + 1 - 1 - i = f.natDegree - i := by omega
    rw [hsub]
    have hcoeff : f.coeff (f.natDegree - i) = f.coeff i := by
      have hr := Polynomial.coeff_reverse f i
      rw [hrev] at hr
      change f.coeff i = f.coeff (if i ≤ f.natDegree then f.natDegree - i else i) at hr
      rw [if_pos hle] at hr
      exact hr.symm
    have hpow : (-1 : ℤ) ^ (f.natDegree - i) = -((-1 : ℤ) ^ i) := by
      have hmul : (-1 : ℤ) ^ (f.natDegree - i) * (-1 : ℤ) ^ i = -1 := by
        rw [← pow_add, Nat.sub_add_cancel hle, hodd.neg_one_pow]
      have hsq : (-1 : ℤ) ^ i * (-1 : ℤ) ^ i = 1 := by
        rw [← mul_pow]; norm_num
      calc (-1 : ℤ) ^ (f.natDegree - i)
          = (-1 : ℤ) ^ (f.natDegree - i) * ((-1 : ℤ) ^ i * (-1 : ℤ) ^ i) := by rw [hsq, mul_one]
        _ = ((-1 : ℤ) ^ (f.natDegree - i) * (-1 : ℤ) ^ i) * (-1 : ℤ) ^ i := by rw [mul_assoc]
        _ = -((-1 : ℤ) ^ i) := by rw [hmul, neg_one_mul]
    rw [hcoeff, hpow, mul_neg]
  rw [h1]
  linarith

private lemma odd_deg_reciprocal_impossible {f : ℤ[X]} (hmon : f.Monic) (hirr : Irreducible f)
    (hrev : f.reverse = f) (hm : 1 < LehmerMahlerMeasureProblem.mahlerMeasureZ f)
    (hodd : Odd f.natDegree) : False := by
  have hroot : f.IsRoot (-1) := eval_neg_one_eq_zero_of_odd_reverse hrev hodd
  obtain ⟨g, hfg⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
  have hX1 : X - C (-1 : ℤ) = X + 1 := by simp [sub_neg_eq_add]
  rw [hX1] at hfg
  rcases hirr.isUnit_or_isUnit hfg with hXu | hgu
  · exact not_isUnit_X_add_one hXu
  · obtain ⟨v, hv⟩ := hgu.exists_right_inv
    have hg0 : g ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hv; exact zero_ne_one hv
    have hv0 : v ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hv; exact zero_ne_one hv
    have hsum : g.natDegree + v.natDegree = 0 := by
      rw [← Polynomial.natDegree_mul hg0 hv0, hv, Polynomial.natDegree_one]
    have hgdeg : g.natDegree = 0 := by omega
    have hgc : g = C (g.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hgdeg
    have hlc : f.leadingCoeff = g.coeff 0 := by
      have hX1mon : (X + 1 : ℤ[X]).Monic := by
        simpa only [map_one] using Polynomial.monic_X_add_C (1 : ℤ)
      calc f.leadingCoeff
          = ((X + 1) * C (g.coeff 0)).leadingCoeff := by rw [hfg, ← hgc]
        _ = (X + 1 : ℤ[X]).leadingCoeff * (C (g.coeff 0)).leadingCoeff :=
            Polynomial.leadingCoeff_mul _ _
        _ = g.coeff 0 := by rw [hX1mon.leadingCoeff, Polynomial.leadingCoeff_C, one_mul]
    rw [hmon.leadingCoeff] at hlc
    have hg1 : g = 1 := by rw [hgc, ← hlc, map_one]
    have hfX1 : f = X + 1 := by rw [hfg, hg1, mul_one]
    have hM1 : LehmerMahlerMeasureProblem.mahlerMeasureZ f = 1 := by
      rw [hfX1, bridge]
      have hmap : (X + 1 : ℤ[X]).map (Int.castRingHom ℂ) = X + C (1 : ℂ) := by
        simp
      rw [hmap, Polynomial.mahlerMeasure_X_add_C, norm_one, max_self]
    linarith

private lemma quadratic_mahlerMeasureZ_eq_mul (b : ℤ) (r₁ r₂ : ℂ)
    (hsum : r₁ + r₂ = -(b : ℂ)) (hprod : r₁ * r₂ = 1) :
    LehmerMahlerMeasureProblem.mahlerMeasureZ (X ^ 2 + C b * X + 1) =
      max 1 ‖r₁‖ * max 1 ‖r₂‖ := by
  rw [bridge]
  have hfac : (X ^ 2 + C b * X + 1 : ℤ[X]).map (Int.castRingHom ℂ) =
      (X - C r₁) * (X - C r₂) := by
    simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_X, Polynomial.map_one, Int.coe_castRingHom]
    have h1 : (X - C r₁) * (X - C r₂) = X ^ 2 - C (r₁ + r₂) * X + C (r₁ * r₂) := by
      rw [map_add, map_mul]
      ring
    rw [h1, hsum, hprod, map_neg, map_one]
    ring
  rw [hfac, Polynomial.mahlerMeasure_mul, Polynomial.mahlerMeasure_X_sub_C,
    Polynomial.mahlerMeasure_X_sub_C]

private lemma norm_mk_unit {x y : ℝ} (hxy : x * x + y * y = 1) : ‖(⟨x, y⟩ : ℂ)‖ = 1 := by
  rw [Complex.norm_def, Complex.normSq_apply]
  change √(x * x + y * y) = 1
  rw [hxy, Real.sqrt_one]

private lemma deg_two_reciprocal_ge_two {f : ℤ[X]} (hmon : f.Monic) (hirr : Irreducible f)
    (hrev : f.reverse = f) (hdeg2 : f.natDegree = 2)
    (hm : 1 < LehmerMahlerMeasureProblem.mahlerMeasureZ f) :
    2 ≤ LehmerMahlerMeasureProblem.mahlerMeasureZ f := by
  set b : ℤ := f.coeff 1
  have hf_eq : f = X ^ 2 + C b * X + 1 := by
    ext n
    rcases n with _ | _ | _ | n
    · have hc0 : f.coeff 0 = 1 := by
        calc f.coeff 0 = f.reverse.coeff 0 := by rw [hrev]
          _ = f.leadingCoeff := Polynomial.coeff_zero_reverse f
          _ = 1 := hmon.leadingCoeff
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_one, hc0]
      norm_num
    · simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_one, b]
      norm_num
    · have hc2 : f.coeff 2 = 1 := by
        rw [← hdeg2]; exact hmon.leadingCoeff
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_one, hc2]
      norm_num
    · have hcn : f.coeff (n + 3) = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_one, hcn]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      ring
  rw [hf_eq] at hirr hm ⊢
  by_cases hb : b = 2 ∨ b = -2 ∨ b = 0 ∨ b = 1 ∨ b = -1
  · exfalso
    rcases hb with hb | hb | hb | hb | hb
    · rw [hb] at hirr
      have hfac : (X ^ 2 + C (2 : ℤ) * X + 1 : ℤ[X]) = (X + 1) * (X + 1) := by
        rw [Polynomial.C_ofNat 2]; ring
      rcases hirr.isUnit_or_isUnit hfac with h | h <;> exact not_isUnit_X_add_one h
    · rw [hb] at hirr
      have hfac : (X ^ 2 + C (-2 : ℤ) * X + 1 : ℤ[X]) = (X - 1) * (X - 1) := by
        rw [map_neg, Polynomial.C_ofNat 2]; ring
      rcases hirr.isUnit_or_isUnit hfac with h | h <;> exact not_isUnit_X_sub_one h
    · rw [hb] at hm
      have hM := quadratic_mahlerMeasureZ_eq_mul 0 Complex.I (-Complex.I) (by simp)
        (by simp [Complex.I_mul_I])
      rw [Complex.norm_I, norm_neg, Complex.norm_I, max_self, one_mul] at hM
      linarith
    · rw [hb] at hm
      let ω : ℂ := ⟨-(1 / 2 : ℝ), Real.sqrt 3 / 2⟩
      let ω' : ℂ := ⟨-(1 / 2 : ℝ), -(Real.sqrt 3 / 2)⟩
      have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
      have hsum : ω + ω' = -((1 : ℤ) : ℂ) := by
        apply Complex.ext
        · simp [ω, ω']; norm_num
        · simp [ω, ω']
      have hprod : ω * ω' = 1 := by
        apply Complex.ext <;> simp [ω, ω'] <;> nlinarith
      have hn1 : ‖ω‖ = 1 := norm_mk_unit (by nlinarith)
      have hn2 : ‖ω'‖ = 1 := norm_mk_unit (by nlinarith)
      have hM := quadratic_mahlerMeasureZ_eq_mul 1 ω ω' hsum hprod
      rw [hn1, hn2, max_self, one_mul] at hM
      linarith
    · rw [hb] at hm
      let ω : ℂ := ⟨(1 / 2 : ℝ), Real.sqrt 3 / 2⟩
      let ω' : ℂ := ⟨(1 / 2 : ℝ), -(Real.sqrt 3 / 2)⟩
      have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
      have hsum : ω + ω' = -((-1 : ℤ) : ℂ) := by
        apply Complex.ext
        · simp [ω, ω']; norm_num
        · simp [ω, ω']
      have hprod : ω * ω' = 1 := by
        apply Complex.ext <;> simp [ω, ω'] <;> nlinarith
      have hn1 : ‖ω‖ = 1 := norm_mk_unit (by nlinarith)
      have hn2 : ‖ω'‖ = 1 := norm_mk_unit (by nlinarith)
      have hM := quadratic_mahlerMeasureZ_eq_mul (-1) ω ω' hsum hprod
      rw [hn1, hn2, max_self, one_mul] at hM
      linarith
  · have hb_ge : b ≤ -3 ∨ 3 ≤ b := by omega
    have hdisc_ge4 : (4 : ℝ) ≤ (b : ℝ) ^ 2 - 4 := by
      rcases hb_ge with h | h
      · have hr : (b : ℝ) ≤ -3 := by exact_mod_cast h
        nlinarith
      · have hr : (3 : ℝ) ≤ (b : ℝ) := by exact_mod_cast h
        nlinarith
    let D : ℝ := Real.sqrt ((b : ℝ) ^ 2 - 4)
    have hD_sq : D * D = (b : ℝ) ^ 2 - 4 := Real.mul_self_sqrt (by linarith)
    have hD_ge2 : 2 ≤ D := by
      have hD0 : 0 ≤ D := Real.sqrt_nonneg _
      nlinarith
    let r₁ : ℝ := (-(b : ℝ) + D) / 2
    let r₂ : ℝ := (-(b : ℝ) - D) / 2
    have hsum : (r₁ : ℂ) + (r₂ : ℂ) = -(b : ℂ) := by
      have hr : r₁ + r₂ = -(b : ℝ) := by dsimp only [r₁, r₂]; ring
      exact_mod_cast hr
    have hprod : (r₁ : ℂ) * (r₂ : ℂ) = 1 := by
      have hr : r₁ * r₂ = 1 := by
        dsimp only [r₁, r₂]
        nlinarith
      exact_mod_cast hr
    have hM := quadratic_mahlerMeasureZ_eq_mul b (r₁ : ℂ) (r₂ : ℂ) hsum hprod
    rw [hM, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    have h1_le1 : (1 : ℝ) ≤ max 1 |r₁| := le_max_left 1 |r₁|
    have h1_le2 : (1 : ℝ) ≤ max 1 |r₂| := le_max_left 1 |r₂|
    rcases hb_ge with h | h
    · have hbr : (b : ℝ) ≤ -3 := by exact_mod_cast h
      have hr1 : 2 ≤ |r₁| := by
        have : 2 ≤ r₁ := by dsimp only [r₁]; linarith
        exact le_trans this (le_abs_self r₁)
      have hmax1 : 2 ≤ max 1 |r₁| := le_trans hr1 (le_max_right 1 |r₁|)
      nlinarith
    · have hbr : (3 : ℝ) ≤ (b : ℝ) := by exact_mod_cast h
      have hr2 : 2 ≤ |r₂| := by
        have : 2 ≤ -r₂ := by dsimp only [r₂]; linarith
        exact le_trans this (neg_le_abs r₂)
      have hmax2 : 2 ≤ max 1 |r₂| := le_trans hr2 (le_max_right 1 |r₂|)
      nlinarith

theorem OMA.solution : OMA.R_LehmerMahlerMeasureProblem_lehmer_mahler_measure_problem_R1_H2_R1.H1 := by
  rintro ⟨c, hc1, hmain⟩
  refine ⟨min c 2, lt_min hc1 (by norm_num), fun f hirr hrev hm => ?_⟩
  by_cases hlc2 : 2 ≤ f.leadingCoeff.natAbs
  · have hge2 : (2 : ℝ) ≤ |(f.leadingCoeff : ℝ)| := by
      have hnat : (2 : ℝ) ≤ (f.leadingCoeff.natAbs : ℝ) := by exact_mod_cast hlc2
      have habs : |(f.leadingCoeff : ℝ)| = (f.leadingCoeff.natAbs : ℝ) := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      linarith
    exact le_trans (min_le_right c 2) (le_trans hge2 (leadingCoeff_abs_le_mahlerMeasureZ f))
  · have hf0 : f ≠ 0 := hirr.ne_zero
    have hlc_ne0 : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf0
    have hlc_pm : f.leadingCoeff = 1 ∨ f.leadingCoeff = -1 := by omega
    have hmon_case : ∀ g : ℤ[X], g.Monic → Irreducible g → g.reverse = g →
        1 < LehmerMahlerMeasureProblem.mahlerMeasureZ g →
        min c 2 ≤ LehmerMahlerMeasureProblem.mahlerMeasureZ g := by
      intro g gmon girr grev gm
      rcases Nat.even_or_odd g.natDegree with heven | hodd
      · by_cases hd4 : 4 ≤ g.natDegree
        · exact le_trans (min_le_left c 2) (hmain g gmon girr grev heven hd4 gm)
        · obtain ⟨k, hk⟩ := heven
          have hd02 : g.natDegree = 0 ∨ g.natDegree = 2 := by omega
          rcases hd02 with hd0 | hd2
          · exfalso
            have hg1 : g = 1 := by
              have hgc := Polynomial.eq_C_of_natDegree_eq_zero hd0
              have hlc1 : g.coeff 0 = 1 := by rw [← hd0]; exact gmon.leadingCoeff
              rw [hgc, hlc1, map_one]
            exact girr.not_isUnit (hg1 ▸ isUnit_one)
          · exact le_trans (min_le_right c 2) (deg_two_reciprocal_ge_two gmon girr grev hd2 gm)
      · exact False.elim (odd_deg_reciprocal_impossible gmon girr grev gm hodd)
    rcases hlc_pm with h1 | hm1
    · exact hmon_case f h1 hirr hrev hm
    · have hmon_neg : (-f).Monic := by
        rw [Polynomial.Monic, Polynomial.leadingCoeff_neg, hm1, neg_neg]
      have hrev_neg : (-f).reverse = -f := by
        rw [Polynomial.reverse_neg, hrev]
      rw [← mahlerMeasureZ_neg f] at hm ⊢
      exact hmon_case (-f) hmon_neg (irreducible_neg hirr) hrev_neg hm
