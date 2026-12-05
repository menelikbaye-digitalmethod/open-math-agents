import OMAStatements.S_mo_240197
import Mathlib

open OMA.S_mo_240197

section Helpers

open scoped NumberField

private lemma exists_nonunit_nonzero_quartic {F : Type} [Field F] [NumberField F]
    (c₂ c₁ c₀ : 𝓞 F) (hc₂ : c₂ ≠ 0) :
    ∃ k : ℕ,
      let g : 𝓞 F := (k : 𝓞 F) ^ 4 * c₂ + (k : 𝓞 F) ^ 2 * c₁ + c₀
      g ≠ 0 ∧ ¬ IsUnit g := by
  let B := Module.finBasis ℚ F
  let n := Module.finrank ℚ F
  have hn : 1 ≤ n := Module.finrank_pos
  let A : Matrix (Fin n) (Fin n) (Polynomial ℚ) :=
    (Algebra.leftMulMatrix B (c₂ : F)).map Polynomial.C +
      (Polynomial.X : Polynomial ℚ) • (Algebra.leftMulMatrix B (c₁ : F)).map Polynomial.C +
      (Polynomial.X : Polynomial ℚ) ^ 2 • (Algebra.leftMulMatrix B (c₀ : F)).map Polynomial.C
  let P : Polynomial ℚ := A.det
  have hPeval : ∀ t : ℚ,
      P.eval t = Algebra.norm ℚ ((c₂ : F) + t • (c₁ : F) + t ^ 2 • (c₀ : F)) := by
    intro t
    have hmap : A.map (Polynomial.evalRingHom t) =
        Algebra.leftMulMatrix B ((c₂ : F) + t • (c₁ : F) + t ^ 2 • (c₀ : F)) := by
      ext i j
      simp [A, map_add, map_smul, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_pow]
      ring
    calc
      P.eval t = (Polynomial.evalRingHom t) A.det := rfl
      _ = (A.map (Polynomial.evalRingHom t)).det := RingHom.map_det (Polynomial.evalRingHom t) A
      _ = (Algebra.leftMulMatrix B ((c₂ : F) + t • (c₁ : F) + t ^ 2 • (c₀ : F))).det := by
        rw [hmap]
      _ = Algebra.norm ℚ ((c₂ : F) + t • (c₁ : F) + t ^ 2 • (c₀ : F)) :=
        (Algebra.norm_eq_matrix_det B _).symm
  have hP0_ne : P.eval 0 ≠ 0 := by
    rw [hPeval 0]
    simp only [zero_smul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    rw [Algebra.norm_eq_zero_iff]
    exact fun h => hc₂ (Subtype.ext h)
  have hroot : (P - Polynomial.C (P.eval 0)).IsRoot 0 := by
    simp [Polynomial.IsRoot]
  have hdvd : Polynomial.X ∣ P - Polynomial.C (P.eval 0) := by
    simpa using Polynomial.dvd_iff_isRoot.mpr hroot
  obtain ⟨Q_poly, hQ_poly⟩ := hdvd
  let C : ℚ := ∑ i ∈ Q_poly.support, |Q_poly.coeff i|
  have hC_nonneg : 0 ≤ C := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hQ_bound : ∀ t : ℚ, 0 ≤ t → t ≤ 1 → |Q_poly.eval t| ≤ C := by
    intro t ht0 ht1
    rw [Polynomial.eval_eq_sum]
    calc
      |∑ i ∈ Q_poly.support, Q_poly.coeff i * t ^ i|
          ≤ ∑ i ∈ Q_poly.support, |Q_poly.coeff i * t ^ i| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Q_poly.support, |Q_poly.coeff i| := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul, abs_pow, abs_of_nonneg ht0]
        exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ ht0 ht1)
  have hP_bound : ∀ t : ℚ, 0 ≤ t → t ≤ 1 → |P.eval 0| - t * C ≤ |P.eval t| := by
    intro t ht0 ht1
    have hEq : P.eval t = P.eval 0 + t * Q_poly.eval t := by
      have := congrArg (Polynomial.eval t) hQ_poly
      simp only [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul,
        Polynomial.eval_X] at this
      linarith
    rw [hEq]
    have h1 : |P.eval 0| - |t * Q_poly.eval t| ≤ |P.eval 0 + t * Q_poly.eval t| := by
      have := abs_sub_abs_le_abs_add (P.eval 0) (t * Q_poly.eval t)
      linarith
    have h2 : |t * Q_poly.eval t| ≤ t * C := by
      rw [abs_mul, abs_of_nonneg ht0]
      exact mul_le_mul_of_nonneg_left (hQ_bound t ht0 ht1) ht0
    linarith
  let p₀ : ℚ := |P.eval 0|
  have hp₀ : 0 < p₀ := abs_pos.mpr hP0_ne
  obtain ⟨k, hk⟩ := exists_nat_gt (max 1 (max (2 * C / p₀) (2 / p₀)))
  have hk1 : (1 : ℚ) < (k : ℚ) := lt_of_le_of_lt (le_max_left _ _) hk
  have hkC : 2 * C / p₀ < (k : ℚ) :=
    lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hk
  have hkp : 2 / p₀ < (k : ℚ) :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hk
  have hk_pos : (0 : ℚ) < (k : ℚ) := by linarith
  let t : ℚ := 1 / (k : ℚ) ^ 2
  have ht0 : 0 ≤ t := by positivity
  have hk_le_sq : (k : ℚ) ≤ (k : ℚ) ^ 2 := by nlinarith
  have ht1 : t ≤ 1 := by
    dsimp [t]
    rw [div_le_one (by positivity)]
    nlinarith
  have htC : t * C ≤ p₀ / 2 := by
    have h1 : 2 * C < (k : ℚ) * p₀ := (div_lt_iff₀ hp₀).mp hkC
    have h2 : C ≤ (k : ℚ) ^ 2 * (p₀ / 2) := by nlinarith
    dsimp [t]
    rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
    linarith
  have hPt : p₀ / 2 ≤ |P.eval t| := by
    have := hP_bound t ht0 ht1
    dsimp [p₀] at *
    linarith
  refine ⟨k, ?_⟩
  dsimp only
  set g : 𝓞 F := (k : 𝓞 F) ^ 4 * c₂ + (k : 𝓞 F) ^ 2 * c₁ + c₀
  have hg_eq : (g : F) =
      algebraMap ℚ F ((k : ℚ) ^ 4) * ((c₂ : F) + t • (c₁ : F) + t ^ 2 • (c₀ : F)) := by
    have h1 : (k : ℚ) ^ 4 * t = (k : ℚ) ^ 2 := by
      dsimp [t]
      field_simp [hk_pos.ne']
    have h2 : (k : ℚ) ^ 4 * t ^ 2 = 1 := by
      dsimp [t]
      field_simp [hk_pos.ne']
    simp only [Algebra.smul_def, mul_add, ← mul_assoc, ← map_mul, h1, h2, map_one, one_mul]
    simp only [g, map_add, map_mul, map_pow, map_natCast]
  have hnorm_g : Algebra.norm ℚ (g : F) = ((k : ℚ) ^ 4) ^ n * P.eval t := by
    rw [hg_eq, map_mul, Algebra.norm_algebraMap, hPeval t]
  have hnorm_gt : 1 < |Algebra.norm ℚ (g : F)| := by
    rw [hnorm_g, abs_mul, abs_of_nonneg (by positivity)]
    have hkn : (k : ℚ) ≤ ((k : ℚ) ^ 4) ^ n := by
      have hk4 : (k : ℚ) ≤ (k : ℚ) ^ 4 := by nlinarith
      have hpow : (k : ℚ) ^ 4 ≤ ((k : ℚ) ^ 4) ^ n :=
        le_self_pow₀ (by nlinarith) (by omega)
      linarith
    have hkp' : 1 < (k : ℚ) * (p₀ / 2) := by
      have := (div_lt_iff₀ hp₀).mp hkp
      linarith
    have hmul : (k : ℚ) * (p₀ / 2) ≤ ((k : ℚ) ^ 4) ^ n * |P.eval t| :=
      mul_le_mul hkn hPt (by positivity) (by positivity)
    linarith
  refine ⟨?_, ?_⟩
  · intro hg0
    have h0 : (g : F) = 0 := by rw [hg0]; rfl
    rw [h0, (Algebra.norm_eq_zero_iff (R := ℚ)).mpr rfl, abs_zero] at hnorm_gt
    linarith
  · intro hunit
    have hcoe : (Algebra.norm ℤ g : ℚ) = Algebra.norm ℚ (g : F) :=
      Algebra.coe_norm_int g
    have hunit_int : IsUnit (Algebra.norm ℤ g) := hunit.map (Algebra.norm ℤ)
    rw [Int.isUnit_iff] at hunit_int
    rw [← hcoe] at hnorm_gt
    rcases hunit_int with h1 | h1 <;> simp [h1] at hnorm_gt

private lemma exists_perturbed_root {F : Type} [Field F] [NumberField F]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F))
    (Q : 𝓞 F → 𝓞 F) (r₀ Q' : 𝓞 F)
    (hQr₀ : Q r₀ ∈ v.asIdeal) (hQ' : Q' ∉ v.asIdeal)
    (hTaylor : ∀ π : 𝓞 F, ∃ h : 𝓞 F, Q (r₀ + π) = Q r₀ + π * Q' + π ^ 2 * h) :
    ∃ r : 𝓞 F, Q r ∈ v.asIdeal ∧ Q r ∉ v.asIdeal ^ 2 := by
  by_cases h2 : Q r₀ ∈ v.asIdeal ^ 2
  · have hstrict : ¬ v.asIdeal ≤ v.asIdeal ^ 2 := by
      intro hle
      have heq : v.asIdeal ^ 2 = v.asIdeal :=
        le_antisymm (Ideal.pow_le_self two_ne_zero) hle
      rw [sq] at heq
      have htop : v.asIdeal = ⊤ := by
        have h1 : v.asIdeal = 1 :=
          mul_left_cancel₀ v.ne_bot (heq.trans (mul_one v.asIdeal).symm)
        rwa [Ideal.one_eq_top] at h1
      exact v.isPrime.ne_top htop
    obtain ⟨π, hπ1, hπ2⟩ := SetLike.not_le_iff_exists.mp hstrict
    obtain ⟨h, hEq⟩ := hTaylor π
    refine ⟨r₀ + π, ?_, ?_⟩
    · rw [hEq]
      have hterm1 : π * Q' ∈ v.asIdeal := Ideal.mul_mem_right Q' _ hπ1
      have hterm2 : π ^ 2 * h ∈ v.asIdeal := by
        rw [sq, mul_assoc]
        exact Ideal.mul_mem_right (π * h) _ hπ1
      exact v.asIdeal.add_mem (v.asIdeal.add_mem hQr₀ hterm1) hterm2
    · intro hmem
      have hterm2 : π ^ 2 * h ∈ v.asIdeal ^ 2 :=
        Ideal.mul_mem_right h _ (Ideal.pow_mem_pow hπ1 2)
      have hprod : π * Q' ∈ v.asIdeal ^ 2 := by
        have : π * Q' = Q (r₀ + π) - Q r₀ - π ^ 2 * h := by rw [hEq]; ring
        rw [this]
        exact (v.asIdeal ^ 2).sub_mem ((v.asIdeal ^ 2).sub_mem hmem h2) hterm2
      have hv_prod : v.intValuation (π * Q') ≤ WithZero.exp (-2 : ℤ) := by
        simpa using (v.intValuation_le_pow_iff_mem (π * Q') 2).mpr hprod
      have hv_Q' : v.intValuation Q' = 1 := by
        apply le_antisymm (v.intValuation_le_one Q')
        by_contra hlt
        push Not at hlt
        exact hQ' ((v.intValuation_lt_one_iff_mem Q').mp hlt)
      rw [map_mul, hv_Q', mul_one] at hv_prod
      exact hπ2 ((v.intValuation_le_pow_iff_mem π 2).mp (by simpa using hv_prod))
  · exact ⟨r₀, hQr₀, h2⟩

private lemma valuation_eq_exp_neg_one {F : Type} [Field F] [NumberField F]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) {y : 𝓞 F}
    (hy1 : y ∈ v.asIdeal) (hy2 : y ∉ v.asIdeal ^ 2) :
    v.valuation F (y : F) = WithZero.exp (-1 : ℤ) := by
  have hv_coe : v.valuation F (y : F) = v.intValuation y :=
    v.valuation_of_algebraMap y
  rw [hv_coe]
  have hle1 : v.intValuation y ≤ WithZero.exp (-1 : ℤ) := by
    simpa using (v.intValuation_le_pow_iff_mem y 1).mpr (by simpa using hy1)
  have hgt2 : WithZero.exp (-2 : ℤ) < v.intValuation y := by
    by_contra hle
    push Not at hle
    exact hy2 ((v.intValuation_le_pow_iff_mem y 2).mp (by simpa using hle))
  cases hv : v.intValuation y with
  | zero =>
    rw [hv] at hgt2
    exact absurd hgt2 (not_lt.mpr zero_le)
  | coe m =>
    rw [hv] at hle1 hgt2
    have hm1 : Multiplicative.toAdd m ≤ (-1 : ℤ) := by
      have h : m ≤ Multiplicative.ofAdd (-1 : ℤ) := WithZero.coe_le_coe.mp hle1
      simpa only [toAdd_ofAdd] using Multiplicative.toAdd_le.mpr h
    have hm2 : (-2 : ℤ) < Multiplicative.toAdd m := by
      have h : Multiplicative.ofAdd (-2 : ℤ) < m := WithZero.coe_lt_coe.mp hgt2
      simpa only [toAdd_ofAdd] using Multiplicative.toAdd_lt.mpr h
    have hm : Multiplicative.toAdd m = -1 := by omega
    change WithZero.coe m = WithZero.exp (-1 : ℤ)
    rw [← hm]
    rfl

private lemma valuation_of_not_mem {F : Type} [Field F] [NumberField F]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) {y : 𝓞 F} (hy : y ∉ v.asIdeal) :
    v.valuation F (y : F) = 1 := by
  rw [v.valuation_of_algebraMap y]
  apply le_antisymm (v.intValuation_le_one y)
  by_contra hlt
  push Not at hlt
  exact hy ((v.intValuation_lt_one_iff_mem y).mp hlt)

private lemma not_isSquare_of_valuation_exp_neg_one {F : Type} [Field F] [NumberField F]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) {z : F}
    (hz : v.valuation F z = WithZero.exp (-1 : ℤ)) : ¬ IsSquare z := by
  rintro ⟨w, rfl⟩
  rw [map_mul] at hz
  cases hw : v.valuation F w with
  | zero =>
    rw [hw, mul_zero] at hz
    exact absurd hz WithZero.zero_ne_coe
  | coe m =>
    rw [hw] at hz
    have hadd : Multiplicative.toAdd m + Multiplicative.toAdd m = (-1 : ℤ) := by
      have h1 : (WithZero.coe (m * m) : WithZero (Multiplicative ℤ)) = WithZero.exp (-1 : ℤ) := by
        simpa [← WithZero.coe_mul] using hz
      have h2 : m * m = Multiplicative.ofAdd (-1 : ℤ) := WithZero.coe_inj.mp h1
      have h3 := congrArg Multiplicative.toAdd h2
      simpa using h3
    omega

private lemma main_ringOfIntegers {F : Type} [Field F] [NumberField F]
    (a b : 𝓞 F) (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ x : F, x ≠ 0 ∧ (∃ u v : F, x = u ^ 2 - (a : F) * v ^ 2) ∧
      (∃ s t : F, x = s ^ 2 - (b : F) * t ^ 2) ∧
      ∀ i j : ℕ, i < 2 → j < 2 → ¬ IsSquare (x * (a : F) ^ i * (b : F) ^ j) := by
  by_cases hab : a = b
  · subst hab
    let M : 𝓞 F := 2 * a
    have h2_ne : (2 : 𝓞 F) ≠ 0 := by norm_num
    have hM_ne : M ≠ 0 := mul_ne_zero h2_ne ha
    have hc2_ne : M ^ 2 * a ≠ 0 := mul_ne_zero (pow_ne_zero 2 hM_ne) ha
    obtain ⟨k, hg_ne, hg_nu⟩ := exists_nonunit_nonzero_quartic (M ^ 2 * a) 0 (-1) hc2_ne
    set g : 𝓞 F := (k : 𝓞 F) ^ 4 * (M ^ 2 * a) + (k : 𝓞 F) ^ 2 * 0 + (-1)
    have hspan : Ideal.span {g} ≠ ⊤ := by
      rw [ne_eq, Ideal.span_singleton_eq_top]
      exact hg_nu
    obtain ⟨𝔭, h𝔭_max, hle⟩ := Ideal.exists_le_maximal (Ideal.span {g}) hspan
    have hg_mem : g ∈ 𝔭 := hle (Ideal.subset_span (Set.mem_singleton g))
    have h𝔭_ne_bot : 𝔭 ≠ ⊥ := by
      intro hbot
      rw [hbot, Ideal.mem_bot] at hg_mem
      exact hg_ne hg_mem
    let v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) := ⟨𝔭, h𝔭_max.isPrime, h𝔭_ne_bot⟩
    have hM_not_mem : M ∉ 𝔭 := by
      intro hM
      have h1 : (1 : 𝓞 F) = (k : 𝓞 F) ^ 4 * (M * a) * M - g := by
        dsimp [g]; ring
      have h1_mem : (1 : 𝓞 F) ∈ 𝔭 := by
        rw [h1]
        exact 𝔭.sub_mem (Ideal.mul_mem_left _ _ hM) hg_mem
      exact h𝔭_max.ne_top ((Ideal.eq_top_iff_one 𝔭).mpr h1_mem)
    have h2_not_mem : (2 : 𝓞 F) ∉ 𝔭 := fun h2 =>
      hM_not_mem (Ideal.mul_mem_right a _ h2)
    have ha_not_mem : a ∉ 𝔭 := fun ha' =>
      hM_not_mem (Ideal.mul_mem_left 𝔭 2 ha')
    let Q : 𝓞 F → 𝓞 F := fun r => r ^ 2 - a
    let r₀ : 𝓞 F := (k : 𝓞 F) ^ 2 * M * a
    have hQr₀_eq : Q r₀ = a * g := by
      dsimp [Q, r₀, g]; ring
    have hQr₀_mem : Q r₀ ∈ v.asIdeal := by
      change Q r₀ ∈ 𝔭
      rw [hQr₀_eq]
      exact Ideal.mul_mem_left 𝔭 a hg_mem
    have hr₀_not_mem : r₀ ∉ 𝔭 := by
      intro hr₀
      have ha_mem : a ∈ 𝔭 := by
        have : a = r₀ ^ 2 - Q r₀ := by dsimp [Q]; ring
        rw [this]
        exact 𝔭.sub_mem (by rw [sq]; exact Ideal.mul_mem_left 𝔭 r₀ hr₀) hQr₀_mem
      exact ha_not_mem ha_mem
    have hQ'_not_mem : 2 * r₀ ∉ v.asIdeal := by
      change 2 * r₀ ∉ 𝔭
      intro hmem
      rcases h𝔭_max.isPrime.mem_or_mem hmem with h2 | hr₀
      · exact h2_not_mem h2
      · exact hr₀_not_mem hr₀
    have hTaylor : ∀ π : 𝓞 F, ∃ h : 𝓞 F, Q (r₀ + π) = Q r₀ + π * (2 * r₀) + π ^ 2 * h := by
      intro π
      exact ⟨1, by dsimp [Q]; ring⟩
    obtain ⟨r, hQr1, hQr2⟩ := exists_perturbed_root v Q r₀ (2 * r₀) hQr₀_mem hQ'_not_mem hTaylor
    have hQr_ne : Q r ≠ 0 := by
      intro h0
      exact hQr2 (h0 ▸ (v.asIdeal ^ 2).zero_mem)
    refine ⟨(Q r : F), fun h => hQr_ne (Subtype.ext h), ?_, ?_, ?_⟩
    · exact ⟨(r : F), 1, by simp [Q]⟩
    · exact ⟨(r : F), 1, by simp [Q]⟩
    · intro i j _ _
      have hvQr : v.valuation F (Q r : F) = WithZero.exp (-1 : ℤ) :=
        valuation_eq_exp_neg_one v hQr1 hQr2
      have hva : v.valuation F (a : F) = 1 := valuation_of_not_mem v ha_not_mem
      have hv_prod : v.valuation F ((Q r : F) * (a : F) ^ i * (a : F) ^ j) =
          WithZero.exp (-1 : ℤ) := by
        simp [map_mul, map_pow, hvQr, hva]
      exact not_isSquare_of_valuation_exp_neg_one v hv_prod
  · have h2_ne : (2 : 𝓞 F) ≠ 0 := by norm_num
    have hab_ne : a - b ≠ 0 := sub_ne_zero.mpr hab
    let M : 𝓞 F := 2 * a * b * (a - b)
    have hM_ne : M ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero h2_ne ha) hb) hab_ne
    have hc2_ne : M ^ 4 * (a - b) ^ 2 ≠ 0 :=
      mul_ne_zero (pow_ne_zero 4 hM_ne) (pow_ne_zero 2 hab_ne)
    obtain ⟨k, hg_ne, hg_nu⟩ :=
      exists_nonunit_nonzero_quartic (M ^ 4 * (a - b) ^ 2) (-2 * (a + b) * M ^ 2) 1 hc2_ne
    set g : 𝓞 F :=
      (k : 𝓞 F) ^ 4 * (M ^ 4 * (a - b) ^ 2) + (k : 𝓞 F) ^ 2 * (-2 * (a + b) * M ^ 2) + 1
    have hspan : Ideal.span {g} ≠ ⊤ := by
      rw [ne_eq, Ideal.span_singleton_eq_top]
      exact hg_nu
    obtain ⟨𝔭, h𝔭_max, hle⟩ := Ideal.exists_le_maximal (Ideal.span {g}) hspan
    have hg_mem : g ∈ 𝔭 := hle (Ideal.subset_span (Set.mem_singleton g))
    have h𝔭_ne_bot : 𝔭 ≠ ⊥ := by
      intro hbot
      rw [hbot, Ideal.mem_bot] at hg_mem
      exact hg_ne hg_mem
    let v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) := ⟨𝔭, h𝔭_max.isPrime, h𝔭_ne_bot⟩
    have hM_not_mem : M ∉ 𝔭 := by
      intro hM
      have h1 : (1 : 𝓞 F) =
          g - ((k : 𝓞 F) ^ 4 * M ^ 3 * (a - b) ^ 2 - 2 * (a + b) * (k : 𝓞 F) ^ 2 * M) * M := by
        dsimp [g]; ring
      have h1_mem : (1 : 𝓞 F) ∈ 𝔭 := by
        rw [h1]
        exact 𝔭.sub_mem hg_mem (Ideal.mul_mem_left _ _ hM)
      exact h𝔭_max.ne_top ((Ideal.eq_top_iff_one 𝔭).mpr h1_mem)
    have h2_not_mem : (2 : 𝓞 F) ∉ 𝔭 := fun h2 =>
      hM_not_mem (by
        have : M = 2 * (a * b * (a - b)) := by dsimp [M]; ring
        rw [this]; exact Ideal.mul_mem_right _ _ h2)
    have ha_not_mem : a ∉ 𝔭 := fun ha' =>
      hM_not_mem (by
        have : M = a * (2 * b * (a - b)) := by dsimp [M]; ring
        rw [this]; exact Ideal.mul_mem_right _ _ ha')
    have hb_not_mem : b ∉ 𝔭 := fun hb' =>
      hM_not_mem (by
        have : M = b * (2 * a * (a - b)) := by dsimp [M]; ring
        rw [this]; exact Ideal.mul_mem_right _ _ hb')
    have hab_not_mem : a - b ∉ 𝔭 := fun hab' =>
      hM_not_mem (Ideal.mul_mem_left _ _ hab')
    let Q : 𝓞 F → 𝓞 F := fun r => r ^ 4 - 2 * (a + b) * r ^ 2 + (a - b) ^ 2
    let r₀ : 𝓞 F := (k : 𝓞 F) * M * (a - b)
    have hQr₀_eq : Q r₀ = (a - b) ^ 2 * g := by
      dsimp [Q, r₀, g]; ring
    have hQr₀_mem : Q r₀ ∈ v.asIdeal := by
      change Q r₀ ∈ 𝔭
      rw [hQr₀_eq]
      exact Ideal.mul_mem_left _ _ hg_mem
    have hr₀_not_mem : r₀ ∉ 𝔭 := by
      intro hr₀
      have hsq : (a - b) ^ 2 ∈ 𝔭 := by
        have : (a - b) ^ 2 = Q r₀ - r₀ * (r₀ ^ 3 - 2 * (a + b) * r₀) := by dsimp [Q]; ring
        rw [this]
        exact 𝔭.sub_mem hQr₀_mem (Ideal.mul_mem_right _ _ hr₀)
      exact hab_not_mem (h𝔭_max.isPrime.mem_of_pow_mem 2 hsq)
    have hmid_not_mem : r₀ ^ 2 - (a + b) ∉ 𝔭 := by
      intro hmid
      have h4ab : 2 * (2 * (a * b)) ∈ 𝔭 := by
        have : 2 * (2 * (a * b)) = (r₀ ^ 2 - (a + b)) ^ 2 - Q r₀ := by dsimp [Q]; ring
        rw [this]
        exact 𝔭.sub_mem (by rw [sq]; exact Ideal.mul_mem_left 𝔭 _ hmid) hQr₀_mem
      rcases h𝔭_max.isPrime.mem_or_mem h4ab with h2 | hrest
      · exact h2_not_mem h2
      · rcases h𝔭_max.isPrime.mem_or_mem hrest with h2 | hab_mem
        · exact h2_not_mem h2
        · rcases h𝔭_max.isPrime.mem_or_mem hab_mem with ha' | hb'
          · exact ha_not_mem ha'
          · exact hb_not_mem hb'
    let Q' : 𝓞 F := 4 * r₀ * (r₀ ^ 2 - (a + b))
    have hQ'_not_mem : Q' ∉ v.asIdeal := by
      change Q' ∉ 𝔭
      intro hmem
      have hfac : Q' = 2 * (2 * (r₀ * (r₀ ^ 2 - (a + b)))) := by dsimp [Q']; ring
      rw [hfac] at hmem
      rcases h𝔭_max.isPrime.mem_or_mem hmem with h2 | h1
      · exact h2_not_mem h2
      · rcases h𝔭_max.isPrime.mem_or_mem h1 with h2 | h2'
        · exact h2_not_mem h2
        · rcases h𝔭_max.isPrime.mem_or_mem h2' with hr₀ | hmid
          · exact hr₀_not_mem hr₀
          · exact hmid_not_mem hmid
    have hTaylor : ∀ π : 𝓞 F, ∃ h : 𝓞 F, Q (r₀ + π) = Q r₀ + π * Q' + π ^ 2 * h := by
      intro π
      exact ⟨6 * r₀ ^ 2 + 4 * r₀ * π + π ^ 2 - 2 * (a + b), by dsimp [Q, Q']; ring⟩
    obtain ⟨r, hQr1, hQr2⟩ := exists_perturbed_root v Q r₀ Q' hQr₀_mem hQ'_not_mem hTaylor
    have hQr_ne : Q r ≠ 0 := fun h0 => hQr2 (h0 ▸ (v.asIdeal ^ 2).zero_mem)
    have hr_ne : r ≠ 0 := by
      intro hr0
      have hsq : (a - b) ^ 2 ∈ 𝔭 := by
        have : Q r = (a - b) ^ 2 := by rw [hr0]; dsimp [Q]; ring
        rw [← this]
        exact hQr1
      exact hab_not_mem (h𝔭_max.isPrime.mem_of_pow_mem 2 hsq)
    have hr_coe_ne : (r : F) ≠ 0 := fun h => hr_ne (Subtype.ext h)
    have h2r_ne : (2 : F) * (r : F) ≠ 0 := mul_ne_zero (by norm_num) hr_coe_ne
    have hQr_coe : (Q r : F) =
        (r : F) ^ 4 - 2 * ((a : F) + (b : F)) * (r : F) ^ 2 + ((a : F) - (b : F)) ^ 2 := by
      dsimp [Q]
      simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
    let x : F := (Q r : F) / (2 * (r : F)) ^ 2
    refine ⟨x, ?_, ?_, ?_, ?_⟩
    · exact div_ne_zero (fun h => hQr_ne (Subtype.ext h)) (pow_ne_zero 2 h2r_ne)
    · refine ⟨((r : F) ^ 2 + (a : F) - (b : F)) / (2 * (r : F)), 1, ?_⟩
      dsimp [x]
      rw [hQr_coe]
      field_simp [hr_coe_ne]
      ring
    · refine ⟨((r : F) ^ 2 - (a : F) + (b : F)) / (2 * (r : F)), 1, ?_⟩
      dsimp [x]
      rw [hQr_coe]
      field_simp [hr_coe_ne]
      ring
    · intro i j _ _ hsq
      rcases hsq with ⟨y, hy⟩
      have hclear : (Q r : F) * (a : F) ^ i * (b : F) ^ j =
          (y * (2 * (r : F))) * (y * (2 * (r : F))) := by
        calc
          (Q r : F) * (a : F) ^ i * (b : F) ^ j
              = (x * (a : F) ^ i * (b : F) ^ j) * (2 * (r : F)) ^ 2 := by
            dsimp [x]
            field_simp [hr_coe_ne]
          _ = (y * y) * (2 * (r : F)) ^ 2 := by rw [hy]
          _ = (y * (2 * (r : F))) * (y * (2 * (r : F))) := by ring
      have hvQr : v.valuation F (Q r : F) = WithZero.exp (-1 : ℤ) :=
        valuation_eq_exp_neg_one v hQr1 hQr2
      have hva : v.valuation F (a : F) = 1 := valuation_of_not_mem v ha_not_mem
      have hvb : v.valuation F (b : F) = 1 := valuation_of_not_mem v hb_not_mem
      have hv_prod : v.valuation F ((Q r : F) * (a : F) ^ i * (b : F) ^ j) =
          WithZero.exp (-1 : ℤ) := by
        simp [map_mul, map_pow, hvQr, hva, hvb]
      exact not_isSquare_of_valuation_exp_neg_one v hv_prod ⟨y * (2 * (r : F)), hclear⟩

end Helpers

theorem OMA.solution : type_of% @OMA.S_mo_240197.main := by
  intro F _ _ a b ha hb
  open scoped NumberField in
  obtain ⟨⟨a₁, d₁⟩, ha₁⟩ := IsLocalization.surj (nonZeroDivisors (𝓞 F)) a
  obtain ⟨⟨b₁, d₂⟩, hb₁⟩ := IsLocalization.surj (nonZeroDivisors (𝓞 F)) b
  have hd₁_ne : ((d₁ : 𝓞 F) : F) ≠ 0 := by
    have hne : (d₁ : 𝓞 F) ≠ 0 := nonZeroDivisors.ne_zero d₁.2
    exact fun h => hne (Subtype.ext h)
  have hd₂_ne : ((d₂ : 𝓞 F) : F) ≠ 0 := by
    have hne : (d₂ : 𝓞 F) ≠ 0 := nonZeroDivisors.ne_zero d₂.2
    exact fun h => hne (Subtype.ext h)
  let d : F := ((d₁ : 𝓞 F) : F) * ((d₂ : 𝓞 F) : F)
  have hd_ne : d ≠ 0 := mul_ne_zero hd₁_ne hd₂_ne
  let a' : 𝓞 F := (d₁ : 𝓞 F) * (d₂ : 𝓞 F) ^ 2 * a₁
  let b' : 𝓞 F := (d₁ : 𝓞 F) ^ 2 * (d₂ : 𝓞 F) * b₁
  have ha'_eq : (a' : F) = d ^ 2 * a := by
    have ha1' : a * ((d₁ : 𝓞 F) : F) = (a₁ : F) := ha₁
    dsimp [a', d]
    push_cast
    linear_combination -((d₁ : 𝓞 F) : F) * ((d₂ : 𝓞 F) : F) ^ 2 * ha1'
  have hb'_eq : (b' : F) = d ^ 2 * b := by
    have hb1' : b * ((d₂ : 𝓞 F) : F) = (b₁ : F) := hb₁
    dsimp [b', d]
    push_cast
    linear_combination -((d₁ : 𝓞 F) : F) ^ 2 * ((d₂ : 𝓞 F) : F) * hb1'
  have ha'_ne : a' ≠ 0 := by
    intro h0
    have h1 : d ^ 2 * a = 0 := by rw [← ha'_eq, h0]; rfl
    exact mul_ne_zero (pow_ne_zero 2 hd_ne) ha h1
  have hb'_ne : b' ≠ 0 := by
    intro h0
    have h1 : d ^ 2 * b = 0 := by rw [← hb'_eq, h0]; rfl
    exact mul_ne_zero (pow_ne_zero 2 hd_ne) hb h1
  obtain ⟨x, hx_ne, ⟨u, v, huv⟩, ⟨s, t, hst⟩, hnsq⟩ := main_ringOfIntegers a' b' ha'_ne hb'_ne
  refine ⟨x, hx_ne, ?_, ?_, ?_⟩
  · refine ⟨u, d * v, ?_⟩
    rw [huv, ha'_eq]
    ring
  · refine ⟨s, d * t, ?_⟩
    rw [hst, hb'_eq]
    ring
  · intro i j hi hj ⟨y, hy⟩
    apply hnsq i j hi hj
    refine ⟨y * d ^ (i + j), ?_⟩
    rw [ha'_eq, hb'_eq]
    have h1 : x * (d ^ 2 * a) ^ i * (d ^ 2 * b) ^ j =
        (x * a ^ i * b ^ j) * (d ^ (i + j) * d ^ (i + j)) := by
      rw [mul_pow (d ^ 2) a, mul_pow (d ^ 2) b, pow_add, ← pow_mul, ← pow_mul]
      ring
    rw [h1, hy]
    ring
