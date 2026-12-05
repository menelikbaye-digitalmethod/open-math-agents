import OMAStatements.S_mo_412588

namespace MO412588Proof

open OMA.S_mo_412588 Matrix
open scoped BigOperators Matrix

/-! ### Section 1: Elementary quadratic & cubic Hurwitz lemmas -/

private lemma quadratic_hurwitz_iff (p₁ p₀ : ℝ) :
    (∀ μ : ℂ, μ ^ 2 + (p₁ : ℂ) * μ + (p₀ : ℂ) = 0 → μ.re < 0) ↔
    0 < p₁ ∧ 0 < p₀ := by
  constructor
  · intro h
    by_cases hΔ : 0 ≤ p₁ ^ 2 - 4 * p₀
    · let r₁ : ℝ := (-p₁ + Real.sqrt (p₁ ^ 2 - 4 * p₀)) / 2
      let r₂ : ℝ := (-p₁ - Real.sqrt (p₁ ^ 2 - 4 * p₀)) / 2
      have hr₁ : (r₁ : ℂ) ^ 2 + (p₁ : ℂ) * (r₁ : ℂ) + (p₀ : ℂ) = 0 := by
        exact_mod_cast (show r₁ ^ 2 + p₁ * r₁ + p₀ = 0 by
          dsimp only [r₁]
          have hsq : Real.sqrt (p₁ ^ 2 - 4 * p₀) ^ 2 = p₁ ^ 2 - 4 * p₀ := Real.sq_sqrt hΔ
          nlinarith)
      have hr₂ : (r₂ : ℂ) ^ 2 + (p₁ : ℂ) * (r₂ : ℂ) + (p₀ : ℂ) = 0 := by
        exact_mod_cast (show r₂ ^ 2 + p₁ * r₂ + p₀ = 0 by
          dsimp only [r₂]
          have hsq : Real.sqrt (p₁ ^ 2 - 4 * p₀) ^ 2 = p₁ ^ 2 - 4 * p₀ := Real.sq_sqrt hΔ
          nlinarith)
      have h1 : r₁ < 0 := by simpa using h r₁ hr₁
      have h2 : r₂ < 0 := by simpa using h r₂ hr₂
      have hsum : r₁ + r₂ = -p₁ := by dsimp only [r₁, r₂]; ring
      have hprod : r₁ * r₂ = p₀ := by
        dsimp only [r₁, r₂]
        have hsq : Real.sqrt (p₁ ^ 2 - 4 * p₀) ^ 2 = p₁ ^ 2 - 4 * p₀ := Real.sq_sqrt hΔ
        nlinarith
      exact ⟨by linarith, by nlinarith⟩
    · push Not at hΔ
      let μ : ℂ := ⟨-p₁ / 2, Real.sqrt (4 * p₀ - p₁ ^ 2) / 2⟩
      have hμ : μ ^ 2 + (p₁ : ℂ) * μ + (p₀ : ℂ) = 0 := by
        apply Complex.ext
        · simp only [μ, sq, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, Complex.zero_re]
          have hsq : Real.sqrt (4 * p₀ - p₁ * p₁) * Real.sqrt (4 * p₀ - p₁ * p₁) =
              4 * p₀ - p₁ * p₁ := Real.mul_self_sqrt (by nlinarith)
          nlinarith
        · simp only [μ, sq, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, Complex.zero_im]
          ring
      have hre : -p₁ / 2 < 0 := by simpa [μ] using h μ hμ
      exact ⟨by linarith, by nlinarith⟩
  · rintro ⟨hp₁, hp₀⟩ μ hμ
    have hre : μ.re ^ 2 - μ.im ^ 2 + p₁ * μ.re + p₀ = 0 := by
      have := congrArg Complex.re hμ
      simp only [sq, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.zero_re] at this
      linarith
    have him : μ.im * (2 * μ.re + p₁) = 0 := by
      have := congrArg Complex.im hμ
      simp only [sq, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.zero_im] at this
      linarith
    rcases mul_eq_zero.mp him with him0 | hlin
    · rw [him0] at hre
      nlinarith [sq_nonneg μ.re]
    · linarith

private lemma exists_real_root_cubic (c₂ c₁ c₀ : ℝ) :
    ∃ a : ℝ, a ^ 3 + c₂ * a ^ 2 + c₁ * a + c₀ = 0 := by
  let f : ℝ → ℝ := fun x => x ^ 3 + c₂ * x ^ 2 + c₁ * x + c₀
  have hcont : Continuous f := by fun_prop
  let R : ℝ := max 1 (|c₂| + |c₁| + |c₀| + 1)
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR2 : |c₂| + |c₁| + |c₀| + 1 ≤ R := le_max_right _ _
  have hR_pos : 0 < R := by linarith
  have hR_sq : 1 ≤ R ^ 2 := by nlinarith
  have hR_le_sq : R ≤ R ^ 2 := by nlinarith
  have hle_negR : f (-R) ≤ 0 := by
    dsimp only [f]
    have h1 : c₂ * (-R) ^ 2 ≤ |c₂| * R ^ 2 := by
      have : (-R) ^ 2 = R ^ 2 := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right (le_abs_self c₂) (sq_nonneg R)
    have h2 : c₁ * (-R) ≤ |c₁| * R ^ 2 := by
      calc c₁ * (-R) ≤ |c₁ * (-R)| := le_abs_self _
        _ = |c₁| * R := by rw [abs_mul, abs_neg, abs_of_pos hR_pos]
        _ ≤ |c₁| * R ^ 2 := mul_le_mul_of_nonneg_left hR_le_sq (abs_nonneg c₁)
    have h3 : c₀ ≤ |c₀| * R ^ 2 := by
      calc c₀ ≤ |c₀| := le_abs_self c₀
        _ ≤ |c₀| * R ^ 2 := le_mul_of_one_le_right (abs_nonneg c₀) hR_sq
    nlinarith [sq_nonneg R]
  have hge_posR : 0 ≤ f R := by
    dsimp only [f]
    have h1 : -(|c₂| * R ^ 2) ≤ c₂ * R ^ 2 := by
      nlinarith [neg_abs_le c₂, sq_nonneg R]
    have h2 : -(|c₁| * R ^ 2) ≤ c₁ * R := by
      have ha : -(|c₁| * R) ≤ c₁ * R := by
        have := mul_le_mul_of_nonneg_right (neg_abs_le c₁) hR_pos.le
        linarith
      have hb : |c₁| * R ≤ |c₁| * R ^ 2 := mul_le_mul_of_nonneg_left hR_le_sq (abs_nonneg c₁)
      linarith
    have h3 : -(|c₀| * R ^ 2) ≤ c₀ := by
      have hb : |c₀| ≤ |c₀| * R ^ 2 := le_mul_of_one_le_right (abs_nonneg c₀) hR_sq
      linarith [neg_abs_le c₀]
    nlinarith [sq_nonneg R]
  have hmem : (0 : ℝ) ∈ Set.Icc (f (-R)) (f R) := ⟨hle_negR, hge_posR⟩
  have hsub := intermediate_value_Icc (by linarith : -R ≤ R) hcont.continuousOn
  obtain ⟨a, _, ha⟩ := hsub hmem
  exact ⟨a, ha⟩

private lemma cubic_hurwitz_iff (c₂ c₁ c₀ : ℝ) :
    (∀ μ : ℂ, μ ^ 3 + (c₂ : ℂ) * μ ^ 2 + (c₁ : ℂ) * μ + (c₀ : ℂ) = 0 → μ.re < 0) ↔
    0 < c₂ ∧ 0 < c₀ ∧ c₀ < c₂ * c₁ := by
  obtain ⟨a, ha⟩ := exists_real_root_cubic c₂ c₁ c₀
  let p₁ : ℝ := c₂ + a
  let p₀ : ℝ := c₁ + a * p₁
  have hc₂ : c₂ = p₁ - a := by dsimp only [p₁]; ring
  have hc₁ : c₁ = p₀ - a * p₁ := by dsimp only [p₀]; ring
  have hc₀ : c₀ = -a * p₀ := by dsimp only [p₀, p₁]; linarith
  have hfac : ∀ μ : ℂ,
      μ ^ 3 + (c₂ : ℂ) * μ ^ 2 + (c₁ : ℂ) * μ + (c₀ : ℂ) =
      (μ - (a : ℂ)) * (μ ^ 2 + (p₁ : ℂ) * μ + (p₀ : ℂ)) := by
    intro μ
    have hc₂C : (c₂ : ℂ) = (p₁ : ℂ) - (a : ℂ) := by exact_mod_cast hc₂
    have hc₁C : (c₁ : ℂ) = (p₀ : ℂ) - (a : ℂ) * (p₁ : ℂ) := by exact_mod_cast hc₁
    have hc₀C : (c₀ : ℂ) = -(a : ℂ) * (p₀ : ℂ) := by exact_mod_cast hc₀
    rw [hc₂C, hc₁C, hc₀C]
    ring
  have hstep1 :
      (∀ μ : ℂ, μ ^ 3 + (c₂ : ℂ) * μ ^ 2 + (c₁ : ℂ) * μ + (c₀ : ℂ) = 0 → μ.re < 0) ↔
      a < 0 ∧ 0 < p₁ ∧ 0 < p₀ := by
    rw [← quadratic_hurwitz_iff p₁ p₀]
    constructor
    · intro h
      refine ⟨?_, fun μ hμ => h μ (by rw [hfac, hμ, mul_zero])⟩
      have ha' : (a : ℂ) ^ 3 + (c₂ : ℂ) * (a : ℂ) ^ 2 + (c₁ : ℂ) * (a : ℂ) + (c₀ : ℂ) = 0 := by
        rw [hfac, sub_self, zero_mul]
      simpa using h (a : ℂ) ha'
    · rintro ⟨ha_neg, hq⟩ μ hμ
      rw [hfac] at hμ
      rcases mul_eq_zero.mp hμ with h1 | h2
      · have hμa : μ = (a : ℂ) := sub_eq_zero.mp h1
        simpa [hμa] using ha_neg
      · exact hq μ h2
  rw [hstep1]
  have hhurw : c₂ * c₁ - c₀ = p₁ * (c₁ + a ^ 2) := by
    rw [hc₂, hc₁, hc₀]
    ring
  constructor
  · rintro ⟨ha_neg, hp₁, hp₀⟩
    have hc₂_pos : 0 < c₂ := by linarith
    have hc₀_pos : 0 < c₀ := by nlinarith
    have hc₁_pos : 0 < c₁ := by nlinarith
    have hdiff_pos : 0 < c₂ * c₁ - c₀ := by
      rw [hhurw]
      exact mul_pos hp₁ (by nlinarith [sq_nonneg a])
    exact ⟨hc₂_pos, hc₀_pos, by linarith⟩
  · rintro ⟨hc₂_pos, hc₀_pos, hlt⟩
    have hc₁_pos : 0 < c₁ := by nlinarith
    have ha_neg : a < 0 := by
      by_contra hge
      push Not at hge
      have : 0 < a ^ 3 + c₂ * a ^ 2 + c₁ * a + c₀ := by
        have h1 : 0 ≤ a ^ 3 := pow_nonneg hge 3
        have h2 : 0 ≤ c₂ * a ^ 2 := mul_nonneg hc₂_pos.le (sq_nonneg a)
        have h3 : 0 ≤ c₁ * a := mul_nonneg hc₁_pos.le hge
        linarith
      linarith
    have hp₀ : 0 < p₀ := by nlinarith
    have hp₁ : 0 < p₁ := by
      have hdiff_pos : 0 < p₁ * (c₁ + a ^ 2) := by linarith
      have hca_pos : 0 < c₁ + a ^ 2 := by nlinarith [sq_nonneg a]
      nlinarith
    exact ⟨ha_neg, hp₁, hp₀⟩

/-! ### Section 2: General eigenvalue-determinant equivalence -/

private lemma isHurwitz_iff_det_eq_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    IsHurwitz A ↔ ∀ μ : ℂ, (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - A.map (algebraMap ℝ ℂ)).det = 0 →
      μ.re < 0 := by
  constructor
  · intro hA μ hdet
    obtain ⟨v, hv0, hv⟩ := (Matrix.exists_mulVec_eq_zero_iff).mpr hdet
    have heig : A.map (algebraMap ℝ ℂ) *ᵥ v = μ • v := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv
      exact hv.symm
    exact hA μ v hv0 heig
  · intro hdet μ v hv0 heig
    apply hdet μ
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨v, hv0, ?_⟩
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, heig, sub_self]

/-! ### Section 3: Part 1 — Exact `2 × 2` Routh–Hurwitz & Interval Matrix Vertex Theorem -/

private lemma algMap_real_complex (r : ℝ) : algebraMap ℝ ℂ r = (r : ℂ) := rfl

private lemma det_sub_fin2 (A : Matrix (Fin 2) (Fin 2) ℝ) (μ : ℂ) :
    (μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - A.map (algebraMap ℝ ℂ)).det =
    μ ^ 2 + ((-(A 0 0 + A 1 1) : ℝ) : ℂ) * μ +
      ((A 0 0 * A 1 1 - A 0 1 * A 1 0 : ℝ) : ℂ) := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [Matrix.det_fin_two, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.map_apply, smul_eq_mul, Fin.isValue, ite_true, Fin.zero_ne_one, h10, ite_false,
    mul_one, mul_zero, zero_sub, algMap_real_complex, Complex.ofReal_neg,
    Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul]
  ring

private lemma isHurwitz_fin2_iff (A : Matrix (Fin 2) (Fin 2) ℝ) :
    IsHurwitz A ↔ A 0 0 + A 1 1 < 0 ∧ 0 < A 0 0 * A 1 1 - A 0 1 * A 1 0 := by
  rw [isHurwitz_iff_det_eq_zero]
  simp_rw [det_sub_fin2]
  rw [quadratic_hurwitz_iff]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, h2⟩

private lemma exists_vertex_det_le_fin2 {L U A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : InIntervalBox L U A) :
    ∃ V : Matrix (Fin 2) (Fin 2) ℝ, IsBoxVertex L U V ∧
      V 0 0 * V 1 1 - V 0 1 * V 1 0 ≤ A 0 0 * A 1 1 - A 0 1 * A 1 0 := by
  have step : ∀ (c d l u x : ℝ), l ≤ x → x ≤ u →
      ∃ y : ℝ, (y = l ∨ y = u) ∧ c * y + d ≤ c * x + d := by
    intro c d l u x hlx hxu
    by_cases hc : 0 ≤ c
    · exact ⟨l, Or.inl rfl, by nlinarith⟩
    · push Not at hc
      exact ⟨u, Or.inr rfl, by nlinarith⟩
  obtain ⟨v00, hv00, h1⟩ := step (A 1 1) (-(A 0 1 * A 1 0)) (L 0 0) (U 0 0) (A 0 0)
    (hA 0 0).1 (hA 0 0).2
  obtain ⟨v11, hv11, h2⟩ := step v00 (-(A 0 1 * A 1 0)) (L 1 1) (U 1 1) (A 1 1)
    (hA 1 1).1 (hA 1 1).2
  obtain ⟨v01, hv01, h3⟩ := step (-A 1 0) (v00 * v11) (L 0 1) (U 0 1) (A 0 1)
    (hA 0 1).1 (hA 0 1).2
  obtain ⟨v10, hv10, h4⟩ := step (-v01) (v00 * v11) (L 1 0) (U 1 0) (A 1 0)
    (hA 1 0).1 (hA 1 0).2
  refine ⟨!![v00, v01; v10, v11], ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simpa using ‹_›
  · simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Fin.isValue]
    linarith

private lemma interval_fin2_iff_vertices (L U : Matrix (Fin 2) (Fin 2) ℝ)
    (hLU : ∀ i j, L i j ≤ U i j) :
    (∀ A, InIntervalBox L U A → IsHurwitz A) ↔
    (∀ V, IsBoxVertex L U V → IsHurwitz V) := by
  constructor
  · intro hAll V hV
    apply hAll V
    intro i j
    rcases hV i j with hL | hU
    · rw [hL]; exact ⟨le_rfl, hLU i j⟩
    · rw [hU]; exact ⟨hLU i j, le_rfl⟩
  · intro hVert A hA
    rw [isHurwitz_fin2_iff]
    have hU : IsHurwitz U := hVert U (fun _ _ => Or.inr rfl)
    have hU_tr : U 0 0 + U 1 1 < 0 := ((isHurwitz_fin2_iff U).mp hU).1
    have hA_tr : A 0 0 + A 1 1 < 0 := by
      have h00 := (hA 0 0).2
      have h11 := (hA 1 1).2
      linarith
    obtain ⟨V, hV, hdet_le⟩ := exists_vertex_det_le_fin2 hA
    have hV_det : 0 < V 0 0 * V 1 1 - V 0 1 * V 1 0 :=
      ((isHurwitz_fin2_iff V).mp (hVert V hV)).2
    exact ⟨hA_tr, lt_of_lt_of_le hV_det hdet_le⟩

/-! ### Section 4: Part 2 — Failure for `m = 1 < n = 2` segments and `3 × 3` interval boxes -/

private lemma seg_counterexample :
    IsHurwitz segA0 ∧ IsHurwitz segA1 ∧
    ¬ IsHurwitz ((1 - (1 / 2 : ℝ)) • segA0 + (1 / 2 : ℝ) • segA1) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [isHurwitz_fin2_iff]
    simp [segA0]
  · rw [isHurwitz_fin2_iff]
    simp [segA1]
  · rw [isHurwitz_fin2_iff]
    simp [segA0, segA1]
    norm_num

private lemma det_sub_fin3 (A : Matrix (Fin 3) (Fin 3) ℝ) (μ : ℂ) :
    (μ • (1 : Matrix (Fin 3) (Fin 3) ℂ) - A.map (algebraMap ℝ ℂ)).det =
    μ ^ 3 + ((-A.trace : ℝ) : ℂ) * μ ^ 2 + ((minorSum3 A : ℝ) : ℂ) * μ +
      ((-A.det : ℝ) : ℂ) := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  simp only [Matrix.det_fin_three, Matrix.trace, Matrix.diag, Fin.sum_univ_three, minorSum3,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.map_apply, smul_eq_mul,
    Fin.isValue, ite_true, h01, h02, h10, h12, h20, h21, ite_false, mul_one, mul_zero, zero_sub,
    algMap_real_complex, Complex.ofReal_neg, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_mul]
  ring

private lemma isHurwitz_fin3_iff (A : Matrix (Fin 3) (Fin 3) ℝ) :
    IsHurwitz A ↔ 0 < -A.trace ∧ 0 < -A.det ∧ -A.det < (-A.trace) * minorSum3 A := by
  rw [isHurwitz_iff_det_eq_zero]
  simp_rw [det_sub_fin3]
  exact cubic_hurwitz_iff (-A.trace) (minorSum3 A) (-A.det)

private lemma box3_counterexample :
    (∀ i j, boxL3 i j ≤ boxU3 i j) ∧
    (∀ V, IsBoxVertex boxL3 boxU3 V → IsHurwitz V) ∧
    InIntervalBox boxL3 boxU3 boxM3 ∧
    ¬ IsHurwitz boxM3 := by
  have hLU : ∀ i j, boxL3 i j ≤ boxU3 i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [boxL3, boxU3]
  have hL_hurw : IsHurwitz boxL3 := by
    rw [isHurwitz_fin3_iff]
    simp [boxL3, minorSum3, Matrix.trace, Matrix.det_fin_three, Fin.sum_univ_three]
    norm_num
  have hU_hurw : IsHurwitz boxU3 := by
    rw [isHurwitz_fin3_iff]
    simp [boxU3, minorSum3, Matrix.trace, Matrix.det_fin_three, Fin.sum_univ_three]
    norm_num
  have hVert : ∀ V, IsBoxVertex boxL3 boxU3 V → IsHurwitz V := by
    intro V hV
    have hLU_eq : ∀ i j : Fin 3, ¬ (i = 0 ∧ j = 0) → boxL3 i j = boxU3 i j := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [boxL3, boxU3]
    rcases hV 0 0 with h00 | h00
    · have hVL : V = boxL3 := by
        ext i j
        by_cases hij : i = 0 ∧ j = 0
        · rw [hij.1, hij.2]; exact h00
        · rcases hV i j with h | h
          · exact h
          · rw [h, ← hLU_eq i j hij]
      rw [hVL]
      exact hL_hurw
    · have hVU : V = boxU3 := by
        ext i j
        by_cases hij : i = 0 ∧ j = 0
        · rw [hij.1, hij.2]; exact h00
        · rcases hV i j with h | h
          · rw [h, hLU_eq i j hij]
          · exact h
      rw [hVU]
      exact hU_hurw
  have hM_in : InIntervalBox boxL3 boxU3 boxM3 := by
    intro i j
    fin_cases i <;> fin_cases j <;> (simp [boxL3, boxU3, boxM3]; try norm_num)
  have hM_not : ¬ IsHurwitz boxM3 := by
    rw [isHurwitz_fin3_iff]
    simp [boxM3, minorSum3, Matrix.trace, Matrix.det_fin_three, Fin.sum_univ_three]
    norm_num
  exact ⟨hLU, hVert, hM_in, hM_not⟩

/-! ### Section 5: Multilinear convex decomposition on `[0, 1]^m` -/

private def boolWeight {m : ℕ} (u : Fin m → ℝ) (e : Fin m → Bool) : ℝ :=
  ∏ k : Fin m, if e k then u k else 1 - u k

private lemma boolWeight_nonneg {m : ℕ} {u : Fin m → ℝ}
    (hu : ∀ k, 0 ≤ u k ∧ u k ≤ 1) (e : Fin m → Bool) :
    0 ≤ boolWeight u e := by
  apply Finset.prod_nonneg
  intro k _
  cases e k with
  | false => simp only [Bool.false_eq_true, ite_false]; linarith [(hu k).2]
  | true => simp only [ite_true]; exact (hu k).1

private lemma sum_boolWeight {m : ℕ} (u : Fin m → ℝ) :
    ∑ e : Fin m → Bool, boolWeight u e = 1 := by
  induction m with
  | zero =>
    simp [boolWeight]
  | succ m ih =>
    let eqv : (Bool × (Fin m → Bool)) ≃ (Fin (m + 1) → Bool) :=
      Fin.consEquiv (fun _ : Fin (m + 1) => Bool)
    rw [← Equiv.sum_comp eqv]
    rw [Fintype.sum_prod_type]
    have hstep : ∀ (b : Bool) (e' : Fin m → Bool),
        boolWeight u (eqv (b, e')) =
        (if b then u 0 else 1 - u 0) * boolWeight (Fin.tail u) e' := by
      intro b e'
      simp only [boolWeight, eqv, Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero,
        Fin.cons_succ, Fin.tail]
    simp_rw [hstep, ← Finset.mul_sum, ih (Fin.tail u), mul_one]
    simp

private lemma sum_boolWeight_mul_corner {m : ℕ} (u : Fin m → ℝ) (k : Fin m) :
    ∑ e : Fin m → Bool, boolWeight u e * boolCorner e k = u k := by
  induction m with
  | zero => exact Fin.elim0 k
  | succ m ih =>
    let eqv : (Bool × (Fin m → Bool)) ≃ (Fin (m + 1) → Bool) :=
      Fin.consEquiv (fun _ : Fin (m + 1) => Bool)
    rw [← Equiv.sum_comp eqv]
    rw [Fintype.sum_prod_type]
    have hstep : ∀ (b : Bool) (e' : Fin m → Bool),
        boolWeight u (eqv (b, e')) =
        (if b then u 0 else 1 - u 0) * boolWeight (Fin.tail u) e' := by
      intro b e'
      simp only [boolWeight, eqv, Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero,
        Fin.cons_succ, Fin.tail]
    refine Fin.cases ?_ ?_ k
    · have h0 : ∀ (b : Bool) (e' : Fin m → Bool),
          boolWeight u (eqv (b, e')) * boolCorner (eqv (b, e')) 0 =
          ((if b then u 0 else 1 - u 0) * (if b then (1 : ℝ) else 0)) *
            boolWeight (Fin.tail u) e' := by
        intro b e'
        rw [hstep b e']
        simp only [boolCorner, eqv, Fin.consEquiv_apply, Fin.cons_zero]
        ring
      simp_rw [h0, ← Finset.mul_sum, sum_boolWeight (Fin.tail u), mul_one]
      simp
    · intro j
      have hj : ∀ (b : Bool) (e' : Fin m → Bool),
          boolWeight u (eqv (b, e')) * boolCorner (eqv (b, e')) j.succ =
          (if b then u 0 else 1 - u 0) *
            (boolWeight (Fin.tail u) e' * boolCorner e' j) := by
        intro b e'
        rw [hstep b e']
        simp only [boolCorner, eqv, Fin.consEquiv_apply, Fin.cons_succ]
        ring
      simp_rw [hj, ← Finset.mul_sum, ih (Fin.tail u) j]
      simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, Fin.tail]
      ring

private lemma affinePolytope_eq_convex_sum {n m : ℕ}
    (A₀ : Matrix (Fin n) (Fin n) ℝ) (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (u : Fin m → ℝ) :
    affinePolytope A₀ B u =
    ∑ e : Fin m → Bool, boolWeight u e • affinePolytope A₀ B (boolCorner e) := by
  simp only [affinePolytope, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul,
    sum_boolWeight u, one_smul]
  congr 1
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_smul, sum_boolWeight_mul_corner u k]

/-! ### Section 6: Part 4 — Continuous-Time Lyapunov Lemma & Polytope LMI Criterion -/

private lemma real_isHermitian_iff_isSymm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    M.IsHermitian ↔ M.IsSymm := by
  simp [Matrix.IsHermitian, Matrix.IsSymm, Matrix.conjTranspose_eq_transpose_of_trivial]

private lemma dotProduct_mulVec_symm {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.IsSymm) (x y : Fin n → ℝ) :
    x ⬝ᵥ P *ᵥ y = y ⬝ᵥ P *ᵥ x := by
  calc x ⬝ᵥ P *ᵥ y
      = (x ᵥ* P) ⬝ᵥ y := dotProduct_mulVec x P y
    _ = y ⬝ᵥ (x ᵥ* P) := dotProduct_comm _ _
    _ = y ⬝ᵥ (Pᵀ *ᵥ x) := by rw [Matrix.mulVec_transpose]
    _ = y ⬝ᵥ P *ᵥ x := by rw [hP.eq]

private lemma lyapunov_posDef_implies_hurwitz {n : ℕ} (A P : Matrix (Fin n) (Fin n) ℝ)
    (hP : P.PosDef) (hQ : (-(Aᵀ * P + P * A)).PosDef) :
    IsHurwitz A := by
  rw [Matrix.posDef_iff_dotProduct_mulVec] at hP hQ
  have hPsymm : P.IsSymm := (real_isHermitian_iff_isSymm P).mp hP.1
  intro μ v hv0 heig
  let x : Fin n → ℝ := fun i => (v i).re
  let y : Fin n → ℝ := fun i => (v i).im
  have hxy_ne : x ≠ 0 ∨ y ≠ 0 := by
    by_contra h
    push Not at h
    apply hv0
    ext i
    apply Complex.ext
    · exact congrFun h.1 i
    · exact congrFun h.2 i
  have hAx : A *ᵥ x = μ.re • x - μ.im • y := by
    ext i
    have hi := congrArg Complex.re (congrFun heig i)
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, algMap_real_complex,
      Pi.smul_apply, smul_eq_mul, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Pi.sub_apply, x, y] at hi ⊢
    exact hi
  have hAy : A *ᵥ y = μ.im • x + μ.re • y := by
    ext i
    have hi := congrArg Complex.im (congrFun heig i)
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, algMap_real_complex,
      Pi.smul_apply, smul_eq_mul, Complex.im_sum, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, Pi.add_apply, x, y] at hi ⊢
    linarith
  have hquad_pos : ∀ (M : Matrix (Fin n) (Fin n) ℝ),
      (∀ ⦃z : Fin n → ℝ⦄, z ≠ 0 → 0 < star z ⬝ᵥ M *ᵥ z) →
      0 < x ⬝ᵥ M *ᵥ x + y ⬝ᵥ M *ᵥ y := by
    intro M hM
    have hnn : ∀ z : Fin n → ℝ, 0 ≤ z ⬝ᵥ M *ᵥ z := by
      intro z
      by_cases hz : z = 0
      · simp [hz]
      · exact le_of_lt (by simpa using hM hz)
    rcases hxy_ne with hx | hy
    · have h1 : 0 < x ⬝ᵥ M *ᵥ x := by simpa using hM hx
      linarith [hnn y]
    · have h2 : 0 < y ⬝ᵥ M *ᵥ y := by simpa using hM hy
      linarith [hnn x]
  have hPpos : 0 < x ⬝ᵥ P *ᵥ x + y ⬝ᵥ P *ᵥ y := hquad_pos P hP.2
  have hQpos : 0 < x ⬝ᵥ (-(Aᵀ * P + P * A)) *ᵥ x + y ⬝ᵥ (-(Aᵀ * P + P * A)) *ᵥ y :=
    hquad_pos (-(Aᵀ * P + P * A)) hQ.2
  have hsym_id : ∀ z : Fin n → ℝ,
      z ⬝ᵥ (-(Aᵀ * P + P * A)) *ᵥ z = -(2 * (z ⬝ᵥ P *ᵥ (A *ᵥ z))) := by
    intro z
    have h1 : z ⬝ᵥ (Aᵀ * P) *ᵥ z = z ⬝ᵥ P *ᵥ (A *ᵥ z) := by
      calc z ⬝ᵥ (Aᵀ * P) *ᵥ z
          = z ⬝ᵥ Aᵀ *ᵥ (P *ᵥ z) := by rw [Matrix.mulVec_mulVec]
        _ = (A *ᵥ z) ⬝ᵥ (P *ᵥ z) := by rw [dotProduct_mulVec, vecMul_transpose]
        _ = z ⬝ᵥ P *ᵥ (A *ᵥ z) := dotProduct_mulVec_symm hPsymm (A *ᵥ z) z
    have h2 : z ⬝ᵥ (P * A) *ᵥ z = z ⬝ᵥ P *ᵥ (A *ᵥ z) := by rw [Matrix.mulVec_mulVec]
    rw [Matrix.neg_mulVec, Matrix.add_mulVec, dotProduct_neg, dotProduct_add, h1, h2]
    ring
  have hway1 :
      2 * (x ⬝ᵥ P *ᵥ (A *ᵥ x) + y ⬝ᵥ P *ᵥ (A *ᵥ y)) =
      -(x ⬝ᵥ (-(Aᵀ * P + P * A)) *ᵥ x + y ⬝ᵥ (-(Aᵀ * P + P * A)) *ᵥ y) := by
    rw [hsym_id x, hsym_id y]
    ring
  have hway2 :
      x ⬝ᵥ P *ᵥ (A *ᵥ x) + y ⬝ᵥ P *ᵥ (A *ᵥ y) =
      μ.re * (x ⬝ᵥ P *ᵥ x + y ⬝ᵥ P *ᵥ y) := by
    rw [hAx, hAy, Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Matrix.mulVec_smul, Matrix.mulVec_smul, dotProduct_sub, dotProduct_add,
      dotProduct_smul, dotProduct_smul, dotProduct_smul, dotProduct_smul]
    simp only [smul_eq_mul]
    rw [dotProduct_mulVec_symm hPsymm y x]
    ring
  nlinarith

private lemma posDef_convex_sum {n : ℕ} {ι : Type*} [Fintype ι]
    (M : ι → Matrix (Fin n) (Fin n) ℝ) (w : ι → ℝ)
    (hM : ∀ i, (M i).PosDef) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i : ι, w i = 1) :
    (∑ i : ι, w i • M i).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · rw [real_isHermitian_iff_isSymm]
    unfold Matrix.IsSymm
    rw [Matrix.transpose_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.transpose_smul]
    have hsi : (M i).IsSymm :=
      (real_isHermitian_iff_isSymm (M i)).mp ((Matrix.posDef_iff_dotProduct_mulVec.mp (hM i)).1)
    rw [hsi.eq]
  · intro x hx
    simp only [star_trivial, Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum,
      dotProduct_smul, smul_eq_mul]
    have hpos_i : ∀ i, 0 < x ⬝ᵥ (M i) *ᵥ x := fun i => by
      simpa using (Matrix.posDef_iff_dotProduct_mulVec.mp (hM i)).2 hx
    have hex : ∃ i : ι, 0 < w i := by
      by_contra h
      push Not at h
      have h0 : ∀ i, w i = 0 := fun i => le_antisymm (h i) (hw i)
      have : ∑ i : ι, w i = 0 := Finset.sum_eq_zero fun i _ => h0 i
      linarith
    obtain ⟨i₀, hi₀⟩ := hex
    have hterm : 0 < w i₀ * (x ⬝ᵥ (M i₀) *ᵥ x) := mul_pos hi₀ (hpos_i i₀)
    have hge : w i₀ * (x ⬝ᵥ (M i₀) *ᵥ x) ≤ ∑ i : ι, w i * (x ⬝ᵥ (M i) *ᵥ x) := by
      refine Finset.single_le_sum (fun i _ => mul_nonneg (hw i) (hpos_i i).le) (Finset.mem_univ i₀)
    linarith

private lemma polytope_lmi_hurwitz {n m : ℕ}
    (A₀ : Matrix (Fin n) (Fin n) ℝ) (B : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : P.PosDef)
    (hVert : ∀ e : Fin m → Bool,
      (-((affinePolytope A₀ B (boolCorner e))ᵀ * P +
        P * affinePolytope A₀ B (boolCorner e))).PosDef)
    (u : Fin m → ℝ) (hu : ∀ k, 0 ≤ u k ∧ u k ≤ 1) :
    IsHurwitz (affinePolytope A₀ B u) := by
  apply lyapunov_posDef_implies_hurwitz (affinePolytope A₀ B u) P hP
  have heq : -((affinePolytope A₀ B u)ᵀ * P + P * affinePolytope A₀ B u) =
      ∑ e : Fin m → Bool, boolWeight u e •
        (-((affinePolytope A₀ B (boolCorner e))ᵀ * P +
          P * affinePolytope A₀ B (boolCorner e))) := by
    rw [affinePolytope_eq_convex_sum A₀ B u]
    simp only [Matrix.transpose_sum, Matrix.transpose_smul, Finset.sum_mul, Finset.mul_sum,
      Matrix.smul_mul, Matrix.mul_smul, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib,
      smul_neg, smul_add]
  rw [heq]
  exact posDef_convex_sum _ (boolWeight u) hVert (boolWeight_nonneg hu) (sum_boolWeight u)

/-! ### Section 7: Part 3 — Positive Kharitonov Theorem for Symmetric Matrix Polytopes -/

private lemma symm_isHurwitz_iff_neg_posDef {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsSymm) :
    IsHurwitz A ↔ (-A).PosDef := by
  constructor
  · intro hHurw
    have hHerm : (-A).IsHermitian := by
      rw [real_isHermitian_iff_isSymm]
      unfold Matrix.IsSymm
      rw [Matrix.transpose_neg, hA.eq]
    rw [hHerm.posDef_iff_eigenvalues_pos]
    intro i
    let u : Fin n → ℝ := (hHerm.eigenvectorBasis i).ofLp
    have hu_ne : u ≠ 0 := by
      intro h0
      have hnorm : ‖hHerm.eigenvectorBasis i‖ = 1 := hHerm.eigenvectorBasis.orthonormal.1 i
      have hzero : hHerm.eigenvectorBasis i = 0 := WithLp.ofLp_injective 2 h0
      rw [hzero, norm_zero] at hnorm
      norm_num at hnorm
    have hmul : (-A) *ᵥ u = hHerm.eigenvalues i • u :=
      hHerm.mulVec_eigenvectorBasis i
    let v : Fin n → ℂ := fun j => (u j : ℂ)
    have hv_ne : v ≠ 0 := by
      intro h0
      apply hu_ne
      ext j
      exact Complex.ofReal_eq_zero.mp (congrFun h0 j)
    have hAv : A.map (algebraMap ℝ ℂ) *ᵥ v = (-(hHerm.eigenvalues i) : ℂ) • v := by
      ext j
      have hj := congrFun hmul j
      simp only [Matrix.neg_mulVec, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hj
      have hj' : (A *ᵥ u) j = -(hHerm.eigenvalues i) * u j := by linarith
      have hjC : ((A *ᵥ u) j : ℂ) = (-(hHerm.eigenvalues i) : ℂ) * (u j : ℂ) := by
        exact_mod_cast hj'
      simpa [Matrix.mulVec, dotProduct, v] using hjC
    have hlt := hHurw (-(hHerm.eigenvalues i) : ℂ) v hv_ne hAv
    simp only [Complex.neg_re, Complex.ofReal_re] at hlt
    linarith
  · intro hneg
    have hI : (1 : Matrix (Fin n) (Fin n) ℝ).PosDef := Matrix.PosDef.one
    have hQ : (-(Aᵀ * 1 + 1 * A)).PosDef := by
      rw [hA.eq, Matrix.mul_one, Matrix.one_mul]
      have h2 : -(A + A) = (2 : ℝ) • (-A) := by
        ext i j; simp; ring
      rw [h2]
      exact hneg.smul (by norm_num : (0 : ℝ) < 2)
    exact lyapunov_posDef_implies_hurwitz A 1 hI hQ

private lemma symm_convex_hurwitz {n m : ℕ}
    (A : Fin m → Matrix (Fin n) (Fin n) ℝ) (w : Fin m → ℝ)
    (hSymm : ∀ k, (A k).IsSymm) (hHurw : ∀ k, IsHurwitz (A k))
    (hw : ∀ k, 0 ≤ w k) (hsum : ∑ k : Fin m, w k = 1) :
    IsHurwitz (∑ k : Fin m, w k • A k) := by
  have hS : (∑ k : Fin m, w k • A k).IsSymm := by
    unfold Matrix.IsSymm
    rw [Matrix.transpose_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.transpose_smul, (hSymm k).eq]
  rw [symm_isHurwitz_iff_neg_posDef _ hS]
  have hneg : -(∑ k : Fin m, w k • A k) = ∑ k : Fin m, w k • (-A k) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => by rw [smul_neg]
  rw [hneg]
  exact posDef_convex_sum (fun k => -A k) w
    (fun k => (symm_isHurwitz_iff_neg_posDef (A k) (hSymm k)).mp (hHurw k)) hw hsum

private lemma symm_polytope_iff_vertices {n m : ℕ}
    (A₀ : Matrix (Fin n) (Fin n) ℝ) (B : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (hA₀ : A₀.IsSymm) (hB : ∀ k, (B k).IsSymm) :
    (∀ u : Fin m → ℝ, (∀ k, 0 ≤ u k ∧ u k ≤ 1) → IsHurwitz (affinePolytope A₀ B u)) ↔
    (∀ e : Fin m → Bool, IsHurwitz (affinePolytope A₀ B (boolCorner e))) := by
  constructor
  · intro hAll e
    apply hAll (boolCorner e)
    intro k
    dsimp only [boolCorner]
    cases e k <;> simp
  · intro hVert u hu
    have hS : ∀ v : Fin m → ℝ, (affinePolytope A₀ B v).IsSymm := by
      intro v
      unfold affinePolytope Matrix.IsSymm
      rw [Matrix.transpose_add, hA₀.eq, Matrix.transpose_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.transpose_smul, (hB k).eq]
    rw [affinePolytope_eq_convex_sum A₀ B u]
    have hS_sum : (∑ e : Fin m → Bool, boolWeight u e • affinePolytope A₀ B (boolCorner e)).IsSymm := by
      rw [← affinePolytope_eq_convex_sum]
      exact hS u
    rw [symm_isHurwitz_iff_neg_posDef _ hS_sum]
    have hneg : -(∑ e : Fin m → Bool, boolWeight u e • affinePolytope A₀ B (boolCorner e)) =
        ∑ e : Fin m → Bool, boolWeight u e • (-affinePolytope A₀ B (boolCorner e)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun e _ => by rw [smul_neg]
    rw [hneg]
    exact posDef_convex_sum (fun e => -affinePolytope A₀ B (boolCorner e)) (boolWeight u)
      (fun e => (symm_isHurwitz_iff_neg_posDef _ (hS (boolCorner e))).mp (hVert e))
      (boolWeight_nonneg hu) (sum_boolWeight u)

/-! ### Section 8: Part 5 — Positive Kharitonov Theorem for Metzler Interval Matrices -/

private lemma metzler_box_all_metzler {n : ℕ} {L U : Matrix (Fin n) (Fin n) ℝ}
    (hL : IsMetzler L) {A : Matrix (Fin n) (Fin n) ℝ} (hA : InIntervalBox L U A) :
    IsMetzler A := fun i j hij => (hL i j hij).trans (hA i j).1

private lemma metzler_posVec_hurwitz {n : ℕ} {L U : Matrix (Fin n) (Fin n) ℝ}
    (hL : IsMetzler L)
    (hv : ∃ v : Fin n → ℝ, (∀ i, 0 < v i) ∧ (∀ i, (U *ᵥ v) i < 0))
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : InIntervalBox L U A) :
    IsHurwitz A := by
  obtain ⟨v, hv_pos, hv_neg⟩ := hv
  have hAMetz : IsMetzler A := metzler_box_all_metzler hL hA
  intro μ w hw0 heig
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hw0
    ext i
    exact False.elim (by simpa [h] using Finset.mem_univ i)
  obtain ⟨i, _, hi_max⟩ := Finset.exists_max_image Finset.univ (fun j => ‖w j‖ / v j) hne
  have hwi_pos : 0 < ‖w i‖ := by
    have hex : ∃ j : Fin n, w j ≠ 0 := by
      by_contra h
      push Not at h
      exact hw0 (funext h)
    obtain ⟨j₀, hj₀⟩ := hex
    have hpos0 : 0 < ‖w j₀‖ / v j₀ := div_pos (norm_pos_iff.mpr hj₀) (hv_pos j₀)
    have hle : ‖w j₀‖ / v j₀ ≤ ‖w i‖ / v i := hi_max j₀ (Finset.mem_univ j₀)
    have hdiv_pos : 0 < ‖w i‖ / v i := lt_of_lt_of_le hpos0 hle
    exact (div_pos_iff_of_pos_right (hv_pos i)).mp hdiv_pos
  have hw_bound : ∀ j : Fin n, ‖w j‖ ≤ (‖w i‖ / v i) * v j := by
    intro j
    have hle : ‖w j‖ / v j ≤ ‖w i‖ / v i := hi_max j (Finset.mem_univ j)
    exact (div_le_iff₀ (hv_pos j)).mp hle
  have hrow : (μ - (A i i : ℂ)) * w i =
      ∑ j ∈ Finset.univ.erase i, (A i j : ℂ) * w j := by
    have hi := congrFun heig i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, algMap_real_complex,
      Pi.smul_apply, smul_eq_mul] at hi
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hi
    linear_combination -hi
  have hAv_neg : (A *ᵥ v) i < 0 := by
    have hle : (A *ᵥ v) i ≤ (U *ᵥ v) i := by
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_le_sum fun j _ => ?_
      exact mul_le_mul_of_nonneg_right (hA i j).2 (hv_pos j).le
    exact lt_of_le_of_lt hle (hv_neg i)
  have hoff_lt : ∑ j ∈ Finset.univ.erase i, A i j * v j < -(A i i * v i) := by
    simp only [Matrix.mulVec, dotProduct] at hAv_neg
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hAv_neg
    linarith
  have h1 : (μ.re - A i i) * ‖w i‖ ≤ ‖(μ - (A i i : ℂ)) * w i‖ := by
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have hre : (μ - (A i i : ℂ)).re = μ.re - A i i := by simp
    rw [← hre]
    exact (le_abs_self _).trans (Complex.abs_re_le_norm _)
  have h2 : ‖∑ j ∈ Finset.univ.erase i, (A i j : ℂ) * w j‖ ≤
      (‖w i‖ / v i) * ∑ j ∈ Finset.univ.erase i, A i j * v j := by
    calc ‖∑ j ∈ Finset.univ.erase i, (A i j : ℂ) * w j‖
        ≤ ∑ j ∈ Finset.univ.erase i, ‖(A i j : ℂ) * w j‖ := norm_sum_le _ _
      _ = ∑ j ∈ Finset.univ.erase i, A i j * ‖w j‖ := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hAMetz i j hij)]
      _ ≤ ∑ j ∈ Finset.univ.erase i, A i j * ((‖w i‖ / v i) * v j) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
          exact mul_le_mul_of_nonneg_left (hw_bound j) (hAMetz i j hij)
      _ = (‖w i‖ / v i) * ∑ j ∈ Finset.univ.erase i, A i j * v j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
  have h3 : (‖w i‖ / v i) * ∑ j ∈ Finset.univ.erase i, A i j * v j < -(A i i) * ‖w i‖ := by
    have hratio : 0 < ‖w i‖ / v i := div_pos hwi_pos (hv_pos i)
    calc (‖w i‖ / v i) * ∑ j ∈ Finset.univ.erase i, A i j * v j
        < (‖w i‖ / v i) * (-(A i i * v i)) := mul_lt_mul_of_pos_left hoff_lt hratio
      _ = -(A i i) * ‖w i‖ := by field_simp [(hv_pos i).ne']
  have hlt : (μ.re - A i i) * ‖w i‖ < -(A i i) * ‖w i‖ := by
    rw [hrow] at h1
    exact lt_of_le_of_lt (h1.trans h2) h3
  have hmul_neg : μ.re * ‖w i‖ < 0 := by linarith
  nlinarith

private lemma metzler_fin2_hurwitz_iff_posVec (U : Matrix (Fin 2) (Fin 2) ℝ)
    (hU : IsMetzler U) :
    IsHurwitz U ↔ ∃ v : Fin 2 → ℝ, (∀ i, 0 < v i) ∧ (∀ i, (U *ᵥ v) i < 0) := by
  constructor
  · intro hHurw
    obtain ⟨htr, hdet⟩ := (isHurwitz_fin2_iff U).mp hHurw
    have hb : 0 ≤ U 0 1 := hU 0 1 (by decide)
    have hc : 0 ≤ U 1 0 := hU 1 0 (by decide)
    have had : 0 < U 0 0 * U 1 1 := by nlinarith
    have ha_neg : U 0 0 < 0 := by nlinarith
    have hd_neg : U 1 1 < 0 := by nlinarith
    refine ⟨![-U 1 1 + U 0 1, U 1 0 - U 0 0], ?_, ?_⟩
    · intro i
      fin_cases i <;> simp <;> linarith
    · intro i
      fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
        linarith
  · intro hv
    exact metzler_posVec_hurwitz hU hv (fun i j => ⟨le_rfl, le_rfl⟩)

/-! ### Section 9: Assembly of the main theorem -/

theorem main :
    ((∀ A : Matrix (Fin 2) (Fin 2) ℝ,
        IsHurwitz A ↔ A 0 0 + A 1 1 < 0 ∧ 0 < A 0 0 * A 1 1 - A 0 1 * A 1 0) ∧
      (∀ L U : Matrix (Fin 2) (Fin 2) ℝ, (∀ i j, L i j ≤ U i j) →
        ((∀ A, InIntervalBox L U A → IsHurwitz A) ↔
          (∀ V, IsBoxVertex L U V → IsHurwitz V)))) ∧
    ((IsHurwitz segA0 ∧ IsHurwitz segA1 ∧
        ¬ IsHurwitz ((1 - (1 / 2 : ℝ)) • segA0 + (1 / 2 : ℝ) • segA1)) ∧
      (∀ A : Matrix (Fin 3) (Fin 3) ℝ,
        IsHurwitz A ↔
          0 < -A.trace ∧ 0 < -A.det ∧ -A.det < (-A.trace) * minorSum3 A) ∧
      ((∀ i j, boxL3 i j ≤ boxU3 i j) ∧
        (∀ V, IsBoxVertex boxL3 boxU3 V → IsHurwitz V) ∧
        InIntervalBox boxL3 boxU3 boxM3 ∧
        ¬ IsHurwitz boxM3)) ∧
    ((∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ), A.IsSymm →
        (IsHurwitz A ↔ (-A).PosDef)) ∧
      (∀ {n m : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℝ) (w : Fin m → ℝ),
        (∀ k, (A k).IsSymm) → (∀ k, IsHurwitz (A k)) →
        (∀ k, 0 ≤ w k) → (∑ k : Fin m, w k = 1) →
        IsHurwitz (∑ k : Fin m, w k • A k)) ∧
      (∀ {n m : ℕ} (A₀ : Matrix (Fin n) (Fin n) ℝ) (B : Fin m → Matrix (Fin n) (Fin n) ℝ),
        A₀.IsSymm → (∀ k, (B k).IsSymm) →
        ((∀ u : Fin m → ℝ, (∀ k, 0 ≤ u k ∧ u k ≤ 1) → IsHurwitz (affinePolytope A₀ B u)) ↔
          (∀ e : Fin m → Bool, IsHurwitz (affinePolytope A₀ B (boolCorner e)))))) ∧
    ((∀ {n : ℕ} (A P : Matrix (Fin n) (Fin n) ℝ),
        P.PosDef → (-(Aᵀ * P + P * A)).PosDef → IsHurwitz A) ∧
      (∀ {n m : ℕ} (A₀ : Matrix (Fin n) (Fin n) ℝ) (B : Fin m → Matrix (Fin n) (Fin n) ℝ)
          (P : Matrix (Fin n) (Fin n) ℝ),
        P.PosDef →
        (∀ e : Fin m → Bool,
          (-((affinePolytope A₀ B (boolCorner e))ᵀ * P +
            P * affinePolytope A₀ B (boolCorner e))).PosDef) →
        ∀ u : Fin m → ℝ, (∀ k, 0 ≤ u k ∧ u k ≤ 1) → IsHurwitz (affinePolytope A₀ B u))) ∧
    ((∀ {n : ℕ} (L U : Matrix (Fin n) (Fin n) ℝ),
        (∀ i j, L i j ≤ U i j) → IsMetzler L →
        (∀ A, InIntervalBox L U A → IsMetzler A) ∧
        ((∃ v : Fin n → ℝ, (∀ i, 0 < v i) ∧ (∀ i, (U *ᵥ v) i < 0)) →
          ∀ A, InIntervalBox L U A → IsHurwitz A) ∧
        ((∀ A, InIntervalBox L U A → IsHurwitz A) → IsHurwitz U)) ∧
      (∀ U : Matrix (Fin 2) (Fin 2) ℝ, IsMetzler U →
        (IsHurwitz U ↔ ∃ v : Fin 2 → ℝ, (∀ i, 0 < v i) ∧ (∀ i, (U *ᵥ v) i < 0)))) :=
  ⟨⟨isHurwitz_fin2_iff, interval_fin2_iff_vertices⟩,
   ⟨seg_counterexample, isHurwitz_fin3_iff, box3_counterexample⟩,
   ⟨fun A hA => symm_isHurwitz_iff_neg_posDef A hA,
    fun A w hS hH hw hs => symm_convex_hurwitz A w hS hH hw hs,
    fun A₀ B hA₀ hB => symm_polytope_iff_vertices A₀ B hA₀ hB⟩,
   ⟨fun A P hP hQ => lyapunov_posDef_implies_hurwitz A P hP hQ,
    fun A₀ B P hP hV u hu => polytope_lmi_hurwitz A₀ B P hP hV u hu⟩,
   ⟨fun _ U hLU hL =>
      ⟨fun _ hA => metzler_box_all_metzler hL hA,
       fun hv _ hA => metzler_posVec_hurwitz hL hv hA,
       fun hAll => hAll U (fun i j => ⟨hLU i j, le_rfl⟩)⟩,
    metzler_fin2_hurwitz_iff_posVec⟩⟩

end MO412588Proof

theorem OMA.solution : type_of% @OMA.S_mo_412588.main := @MO412588Proof.main
