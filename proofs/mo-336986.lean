import OMAStatements.S_mo_336986

namespace OMA.P_mo_336986

open Complex MeasureTheory Filter Set Real
open scoped FourierTransform

private lemma normSq_add_mul_I (a y : ℝ) :
    ‖(a : ℂ) + (y : ℂ) * Complex.I‖ ^ 2 = a ^ 2 + y ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]

lemma integrable_diff_inv (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Integrable (fun ξ : ℝ =>
      (1 : ℂ) / ((a : ℂ) + (2 * Real.pi * ξ : ℝ) * Complex.I) -
        1 / ((b : ℂ) + (2 * Real.pi * ξ : ℝ) * Complex.I)) := by
  let m : ℝ := min a b
  have hm : 0 < m := lt_min ha hb
  have hm_sq : 0 < m ^ 2 := sq_pos_of_pos hm
  have hbase : Integrable (fun ξ : ℝ =>
      (|b - a| / m ^ 2) * (1 + ((2 * Real.pi / m) * ξ) ^ 2)⁻¹) := by
    have hcomp : Integrable (fun ξ : ℝ => (1 + ((2 * Real.pi / m) * ξ) ^ 2)⁻¹) :=
      (integrable_comp_mul_left_iff (fun x : ℝ => (1 + x ^ 2)⁻¹) (by positivity)).mpr
        integrable_inv_one_add_sq
    exact hcomp.const_mul _
  refine hbase.mono' ?_ ?_
  · refine Continuous.aestronglyMeasurable ?_
    refine Continuous.sub ?_ ?_
    · refine continuous_const.div (by fun_prop) fun ξ => ?_
      intro h0
      have hre := congr_arg Complex.re h0
      simp at hre
      linarith
    · refine continuous_const.div (by fun_prop) fun ξ => ?_
      intro h0
      have hre := congr_arg Complex.re h0
      simp at hre
      linarith
  · filter_upwards with ξ
    have hna : (a : ℂ) + (2 * Real.pi * ξ : ℝ) * Complex.I ≠ 0 := by
      intro h0
      have hre := congr_arg Complex.re h0
      simp at hre
      linarith
    have hnb : (b : ℂ) + (2 * Real.pi * ξ : ℝ) * Complex.I ≠ 0 := by
      intro h0
      have hre := congr_arg Complex.re h0
      simp at hre
      linarith
    have heq :
        (1 : ℂ) / ((a : ℂ) + (2 * Real.pi * ξ : ℝ) * Complex.I) -
            1 / ((b : ℂ) + (2 * Real.pi * ξ : ℝ) * Complex.I) =
          ((b - a : ℝ) : ℂ) /
            (((a : ℂ) + (2 * Real.pi * ξ : ℝ) * Complex.I) *
              ((b : ℂ) + (2 * Real.pi * ξ : ℝ) * Complex.I)) := by
      field_simp [hna, hnb]
      push_cast
      ring
    rw [heq, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have ha_ge : m ^ 2 + (2 * Real.pi * ξ) ^ 2 ≤
        ‖(a : ℂ) + (2 * Real.pi * ξ : ℝ) * Complex.I‖ ^ 2 := by
      rw [normSq_add_mul_I]
      gcongr
      exact min_le_left a b
    have hb_ge : m ^ 2 + (2 * Real.pi * ξ) ^ 2 ≤
        ‖(b : ℂ) + (2 * Real.pi * ξ : ℝ) * Complex.I‖ ^ 2 := by
      rw [normSq_add_mul_I]
      gcongr
      exact min_le_right a b
    have hpos_m : 0 < m ^ 2 + (2 * Real.pi * ξ) ^ 2 := by positivity
    have hden_ge : m ^ 2 + (2 * Real.pi * ξ) ^ 2 ≤
        ‖(a : ℂ) + (2 * Real.pi * ξ : ℝ) * Complex.I‖ *
          ‖(b : ℂ) + (2 * Real.pi * ξ : ℝ) * Complex.I‖ := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ m ^ 2 + (2 * Real.pi * ξ) ^ 2)]
      rw [← Real.sqrt_sq (by positivity :
        0 ≤ ‖(a : ℂ) + (2 * Real.pi * ξ : ℝ) * Complex.I‖ *
          ‖(b : ℂ) + (2 * Real.pi * ξ : ℝ) * Complex.I‖)]
      apply Real.sqrt_le_sqrt
      calc
        (m ^ 2 + (2 * Real.pi * ξ) ^ 2) ^ 2
            = (m ^ 2 + (2 * Real.pi * ξ) ^ 2) * (m ^ 2 + (2 * Real.pi * ξ) ^ 2) := sq _
        _ ≤ ‖(a : ℂ) + (2 * Real.pi * ξ : ℝ) * Complex.I‖ ^ 2 *
              ‖(b : ℂ) + (2 * Real.pi * ξ : ℝ) * Complex.I‖ ^ 2 :=
            mul_le_mul ha_ge hb_ge hpos_m.le (by positivity)
        _ = (‖(a : ℂ) + (2 * Real.pi * ξ : ℝ) * Complex.I‖ *
              ‖(b : ℂ) + (2 * Real.pi * ξ : ℝ) * Complex.I‖) ^ 2 := (mul_pow _ _ 2).symm
    calc
      |b - a| / (‖(a : ℂ) + (2 * Real.pi * ξ : ℝ) * Complex.I‖ *
          ‖(b : ℂ) + (2 * Real.pi * ξ : ℝ) * Complex.I‖)
          ≤ |b - a| / (m ^ 2 + (2 * Real.pi * ξ) ^ 2) := by
            gcongr
      _ = (|b - a| / m ^ 2) * (1 + ((2 * Real.pi / m) * ξ) ^ 2)⁻¹ := by
            field_simp [hm.ne']

lemma integral_exp_diff_inv (a b t : ℝ) (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) :
    (∫ k : ℝ, Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) *
        (1 / ((k : ℂ) - Complex.I * (a : ℂ)) - 1 / ((k : ℂ) - Complex.I * (b : ℂ)))) =
      2 * (Real.pi : ℂ) * Complex.I *
        (Complex.exp (-(a : ℂ) * (t : ℂ)) - Complex.exp (-(b : ℂ) * (t : ℂ))) := by
  let g : ℝ → ℂ := fun x =>
    Complex.exp (-(a : ℂ) * (max x 0 : ℝ)) - Complex.exp (-(b : ℂ) * (max x 0 : ℝ))
  have hg_cont : Continuous g := by fun_prop
  have hg_eq_zero : ∀ x ∈ Set.Iic (0 : ℝ), g x = 0 := by
    intro x hx
    simp [g, max_eq_right (Set.mem_Iic.mp hx)]
  have hg_eq_pos : ∀ x ∈ Set.Ioi (0 : ℝ),
      g x = Complex.exp (-(a : ℂ) * (x : ℂ)) - Complex.exp (-(b : ℂ) * (x : ℂ)) := by
    intro x hx
    simp [g, max_eq_left (Set.mem_Ioi.mp hx).le]
  have ha_re : (-(a : ℂ)).re < 0 := by simpa using ha
  have hb_re : (-(b : ℂ)).re < 0 := by simpa using hb
  have hg_int_Iic : IntegrableOn g (Set.Iic 0) :=
    (integrableOn_zero (μ := volume) (s := Set.Iic (0 : ℝ))).congr_fun
      (fun x hx => (hg_eq_zero x hx).symm) measurableSet_Iic
  have hg_int_Ioi : IntegrableOn g (Set.Ioi 0) :=
    ((integrableOn_exp_mul_complex_Ioi ha_re 0).sub
      (integrableOn_exp_mul_complex_Ioi hb_re 0)).congr_fun
      (fun x hx => (hg_eq_pos x hx).symm) measurableSet_Ioi
  have hg_int : Integrable g := by
    rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
    exact hg_int_Iic.union hg_int_Ioi
  have hfourier_eq : ∀ ξ : ℝ,
      (𝓕 g) ξ = (1 : ℂ) / ((a : ℂ) + (2 * Real.pi * ξ : ℝ) * Complex.I) -
        1 / ((b : ℂ) + (2 * Real.pi * ξ : ℝ) * Complex.I) := by
    intro ξ
    rw [Real.fourier_real_eq_integral_exp_smul]
    have hsplit : (∫ v : ℝ, Complex.exp (((-2 * Real.pi * v * ξ : ℝ) : ℂ) * Complex.I) • g v) =
        (∫ v in Set.Ioi (0 : ℝ),
            Complex.exp (((-2 * Real.pi * v * ξ : ℝ) : ℂ) * Complex.I) • g v) +
          (∫ v in (Set.Ioi (0 : ℝ))ᶜ,
            Complex.exp (((-2 * Real.pi * v * ξ : ℝ) : ℂ) * Complex.I) • g v) := by
      refine (integral_add_compl measurableSet_Ioi ?_).symm
      refine hg_int.norm.mono' ?_ ?_
      · exact (Continuous.aestronglyMeasurable
          (Continuous.cexp (Continuous.mul (Complex.continuous_ofReal.comp (by fun_prop))
            continuous_const))).smul hg_int.1
      · filter_upwards with v
        simp only [smul_eq_mul, norm_mul]
        have hnorm : ‖Complex.exp (((-2 * Real.pi * v * ξ : ℝ) : ℂ) * Complex.I)‖ = 1 := by
          rw [Complex.norm_exp]
          simp
        rw [hnorm, one_mul]
    rw [hsplit]
    have hcompl_zero :
        (∫ v in (Set.Ioi (0 : ℝ))ᶜ,
          Complex.exp (((-2 * Real.pi * v * ξ : ℝ) : ℂ) * Complex.I) • g v) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun v hv => ?_
      have hv' : v ∈ Set.Iic (0 : ℝ) := by simpa using hv
      simp [hg_eq_zero v hv']
    rw [hcompl_zero, add_zero]
    have hint_rewrite :
        Set.EqOn
          (fun v : ℝ => Complex.exp (((-2 * Real.pi * v * ξ : ℝ) : ℂ) * Complex.I) • g v)
          (fun v : ℝ => Complex.exp (-((a : ℂ) + (2 * Real.pi * ξ : ℝ) * Complex.I) * v) -
            Complex.exp (-((b : ℂ) + (2 * Real.pi * ξ : ℝ) * Complex.I) * v))
          (Set.Ioi 0) := by
      intro v hv
      simp only [smul_eq_mul, hg_eq_pos v hv, mul_sub, ← Complex.exp_add]
      congr 2
      · push_cast; ring
      · push_cast; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hint_rewrite]
    have ha' : (-((a : ℂ) + (2 * Real.pi * ξ : ℝ) * Complex.I)).re < 0 := by
      simp [ha]
    have hb' : (-((b : ℂ) + (2 * Real.pi * ξ : ℝ) * Complex.I)).re < 0 := by
      simp [hb]
    rw [integral_sub (integrableOn_exp_mul_complex_Ioi ha' 0)
      (integrableOn_exp_mul_complex_Ioi hb' 0)]
    rw [integral_exp_mul_complex_Ioi ha' 0, integral_exp_mul_complex_Ioi hb' 0]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_div, inv_neg, neg_neg, one_div]
  have hF_int : Integrable (𝓕 g) := by
    have h := integrable_diff_inv a b ha hb
    simpa [funext hfourier_eq] using h
  have hinv := congr_fun (hg_cont.fourierInv_fourier_eq hg_int hF_int) t
  rw [Real.fourierInv_eq'] at hinv
  have hinv2 :
      (∫ ξ : ℝ, Complex.exp (((2 * Real.pi * ξ * t : ℝ) : ℂ) * Complex.I) *
          ((1 : ℂ) / ((a : ℂ) + (2 * Real.pi * ξ : ℝ) * Complex.I) -
            1 / ((b : ℂ) + (2 * Real.pi * ξ : ℝ) * Complex.I))) =
        Complex.exp (-(a : ℂ) * (t : ℂ)) - Complex.exp (-(b : ℂ) * (t : ℂ)) := by
    have h1 :
        (fun ξ : ℝ => Complex.exp (((2 * Real.pi * ξ * t : ℝ) : ℂ) * Complex.I) *
            ((1 : ℂ) / ((a : ℂ) + (2 * Real.pi * ξ : ℝ) * Complex.I) -
              1 / ((b : ℂ) + (2 * Real.pi * ξ : ℝ) * Complex.I))) =
          (fun ξ : ℝ => Complex.exp (((2 * Real.pi * inner ℝ ξ t : ℝ) : ℂ) * Complex.I) •
            (𝓕 g) ξ) := by
      ext ξ
      simp [hfourier_eq, RCLike.inner_apply, smul_eq_mul, mul_assoc, mul_comm]
    rw [h1]
    have ht0 : 0 ≤ t := ht.le
    simpa [g, max_eq_left ht0] using hinv
  have hcomp :
      (∫ ξ : ℝ, Complex.exp (((2 * Real.pi * ξ * t : ℝ) : ℂ) * Complex.I) *
          ((1 : ℂ) / ((a : ℂ) + (2 * Real.pi * ξ : ℝ) * Complex.I) -
            1 / ((b : ℂ) + (2 * Real.pi * ξ : ℝ) * Complex.I))) =
        (2 * Real.pi)⁻¹ • ∫ k : ℝ, Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) *
          ((1 : ℂ) / ((a : ℂ) + Complex.I * (k : ℂ)) -
            1 / ((b : ℂ) + Complex.I * (k : ℂ))) := by
    have hfn :
        (fun ξ : ℝ => Complex.exp (((2 * Real.pi * ξ * t : ℝ) : ℂ) * Complex.I) *
            ((1 : ℂ) / ((a : ℂ) + (2 * Real.pi * ξ : ℝ) * Complex.I) -
              1 / ((b : ℂ) + (2 * Real.pi * ξ : ℝ) * Complex.I))) =
          (fun ξ : ℝ => (fun k : ℝ => Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) *
            ((1 : ℂ) / ((a : ℂ) + Complex.I * (k : ℂ)) -
              1 / ((b : ℂ) + Complex.I * (k : ℂ)))) ((2 * Real.pi) * ξ)) := by
      ext ξ
      dsimp only
      push_cast
      ring
    rw [hfn, Measure.integral_comp_mul_left (g := fun k : ℝ =>
      Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) *
        ((1 : ℂ) / ((a : ℂ) + Complex.I * (k : ℂ)) -
          1 / ((b : ℂ) + Complex.I * (k : ℂ)))) (2 * Real.pi)]
    rw [abs_of_pos (inv_pos.mpr Real.two_pi_pos)]
  rw [hcomp] at hinv2
  have hpi_ne : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
  have h3 :
      (∫ k : ℝ, Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) *
          ((1 : ℂ) / ((a : ℂ) + Complex.I * (k : ℂ)) -
            1 / ((b : ℂ) + Complex.I * (k : ℂ)))) =
        (2 * Real.pi : ℂ) *
          (Complex.exp (-(a : ℂ) * (t : ℂ)) - Complex.exp (-(b : ℂ) * (t : ℂ))) := by
    have hs := congr_arg (fun z : ℂ => (2 * Real.pi : ℝ) • z) hinv2
    rw [smul_smul, mul_inv_cancel₀ hpi_ne, one_smul, Complex.real_smul] at hs
    simpa using hs
  have h4 := congr_arg (fun z : ℂ => Complex.I * z) h3
  rw [← integral_const_mul] at h4
  rw [show 2 * (Real.pi : ℂ) * Complex.I *
      (Complex.exp (-(a : ℂ) * (t : ℂ)) - Complex.exp (-(b : ℂ) * (t : ℂ))) =
    Complex.I * ((2 * Real.pi : ℂ) *
      (Complex.exp (-(a : ℂ) * (t : ℂ)) - Complex.exp (-(b : ℂ) * (t : ℂ)))) by ring, ← h4]
  congr 1 with k
  have hka1 : (a : ℂ) + Complex.I * (k : ℂ) ≠ 0 := by
    intro h0
    have hre := congr_arg Complex.re h0
    simp at hre
    linarith
  have hka2 : (k : ℂ) - Complex.I * (a : ℂ) ≠ 0 := by
    intro h0
    have him := congr_arg Complex.im h0
    simp at him
    linarith
  have hkb1 : (b : ℂ) + Complex.I * (k : ℂ) ≠ 0 := by
    intro h0
    have hre := congr_arg Complex.re h0
    simp at hre
    linarith
  have hkb2 : (k : ℂ) - Complex.I * (b : ℂ) ≠ 0 := by
    intro h0
    have him := congr_arg Complex.im h0
    simp at him
    linarith
  have ha_eq : Complex.I * (1 / ((a : ℂ) + Complex.I * (k : ℂ))) =
      1 / ((k : ℂ) - Complex.I * (a : ℂ)) := by
    field_simp [hka1, hka2]
    calc
      Complex.I * ((k : ℂ) - Complex.I * (a : ℂ)) =
          Complex.I * (k : ℂ) - Complex.I * Complex.I * (a : ℂ) := by ring
      _ = (a : ℂ) + Complex.I * (k : ℂ) := by simp; ring
  have hb_eq : Complex.I * (1 / ((b : ℂ) + Complex.I * (k : ℂ))) =
      1 / ((k : ℂ) - Complex.I * (b : ℂ)) := by
    field_simp [hkb1, hkb2]
    calc
      Complex.I * ((k : ℂ) - Complex.I * (b : ℂ)) =
          Complex.I * (k : ℂ) - Complex.I * Complex.I * (b : ℂ) := by ring
      _ = (b : ℂ) + Complex.I * (k : ℂ) := by simp; ring
  calc
    Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) *
        (1 / ((k : ℂ) - Complex.I * (a : ℂ)) - 1 / ((k : ℂ) - Complex.I * (b : ℂ)))
        = Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) *
            (Complex.I * (1 / ((a : ℂ) + Complex.I * (k : ℂ))) -
              Complex.I * (1 / ((b : ℂ) + Complex.I * (k : ℂ)))) := by
          rw [ha_eq, hb_eq]
    _ = Complex.I * (Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) *
          ((1 : ℂ) / ((a : ℂ) + Complex.I * (k : ℂ)) -
            1 / ((b : ℂ) + Complex.I * (k : ℂ)))) := by ring

lemma partial_fractions {n : ℕ} (hn : 2 ≤ n) {r : Fin n → ℂ}
    (hr : Function.Injective r) :
    let c : Fin n → ℂ := fun i => (∏ m ∈ Finset.univ.erase i, (r i - r m))⁻¹
    (∑ i : Fin n, c i = 0) ∧
      ∀ z : ℂ, (∀ m : Fin n, z - r m ≠ 0) →
        (1 : ℂ) / (∏ m : Fin n, (z - r m)) = ∑ i : Fin n, c i / (z - r i) := by
  intro c
  let P : Polynomial ℂ :=
    ∑ i : Fin n, Polynomial.C (c i) *
      ∏ m ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (r m))
  have hdeg : P.natDegree < n := by
    have hle : P.natDegree ≤ n - 1 := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      refine (Polynomial.natDegree_prod_le _ _).trans ?_
      have hcard : (Finset.univ.erase i).card = n - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
      simp [smul_eq_mul, hcard]
    omega
  have heval : ∀ j : Fin n, P.eval (r j) = (1 : Polynomial ℂ).eval (r j) := by
    intro j
    simp only [Polynomial.eval_one, P, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X]
    rw [Finset.sum_eq_single j]
    · have hne : ∏ m ∈ Finset.univ.erase j, (r j - r m) ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]
        intro m hm
        rw [Finset.mem_erase] at hm
        exact sub_ne_zero.mpr fun heq => hm.1 (hr heq).symm
      simp [c, inv_mul_cancel₀ hne]
    · intro i _ hij
      have h0 : ∏ m ∈ Finset.univ.erase i, (r j - r m) = 0 :=
        Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩) (sub_self _)
      simp [h0]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  have hP_eq : P = 1 := by
    refine Polynomial.eq_of_natDegree_lt_card_of_eval_eq P 1 hr heval ?_
    simp only [Polynomial.natDegree_one, Fintype.card_fin]
    omega
  constructor
  · have hcoeff := congr_arg (fun q : Polynomial ℂ => q.coeff (n - 1)) hP_eq
    have h1coeff : (1 : Polynomial ℂ).coeff (n - 1) = 0 := by
      rw [Polynomial.coeff_one]
      have : n - 1 ≠ 0 := by omega
      simp [this]
    rw [h1coeff] at hcoeff
    rw [← hcoeff]
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    let Q : Polynomial ℂ := ∏ m ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (r m))
    have hmonic : Q.Monic :=
      Polynomial.monic_prod_of_monic _ _ fun m _ => Polynomial.monic_X_sub_C (r m)
    have hdegQ : Q.natDegree = n - 1 := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun m _ => Polynomial.monic_X_sub_C (r m)]
      have hcard : (Finset.univ.erase i).card = n - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
      rw [← hcard]
      exact (Finset.sum_congr rfl fun m _ => Polynomial.natDegree_X_sub_C (r m)).trans (by simp)
    have hQcoeff : Q.coeff (n - 1) = 1 := by
      rw [← hdegQ]
      exact hmonic.leadingCoeff
    change c i = c i * Q.coeff (n - 1)
    rw [hQcoeff, mul_one]
  · intro z hz
    have hevalz := congr_arg (fun q : Polynomial ℂ => q.eval z) hP_eq
    simp only [Polynomial.eval_one, P, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X] at hevalz
    have hprod_ne : ∏ m : Fin n, (z - r m) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun m _ => hz m
    calc
      (1 : ℂ) / ∏ m : Fin n, (z - r m)
          = (∑ i : Fin n, c i * ∏ m ∈ Finset.univ.erase i, (z - r m)) /
              ∏ m : Fin n, (z - r m) := by rw [hevalz]
      _ = ∑ i : Fin n, (c i * ∏ m ∈ Finset.univ.erase i, (z - r m)) /
            ∏ m : Fin n, (z - r m) := by rw [Finset.sum_div]
      _ = ∑ i : Fin n, c i / (z - r i) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            have hsplit : ∏ m : Fin n, (z - r m) =
                (z - r i) * ∏ m ∈ Finset.univ.erase i, (z - r m) :=
              (Finset.mul_prod_erase Finset.univ (fun m => z - r m) (Finset.mem_univ i)).symm
            have hsub_ne : ∏ m ∈ Finset.univ.erase i, (z - r m) ≠ 0 :=
              Finset.prod_ne_zero_iff.mpr fun m _ => hz m
            rw [hsplit]
            field_simp [hz i, hsub_ne]

end OMA.P_mo_336986

open OMA.P_mo_336986 Complex MeasureTheory Filter Set Real in
theorem OMA.solution : type_of% @OMA.S_mo_336986.main := by
  intro n hn a ha ha_pos I hI
  let r : Fin n → ℂ := fun i => Complex.I * (a i : ℂ)
  have hr_inj : Function.Injective r := by
    intro i j hij
    apply ha
    have him := congr_arg Complex.im hij
    simpa [r] using him
  obtain ⟨hc_sum, hpf⟩ := partial_fractions hn hr_inj
  let c : Fin n → ℂ := fun i => (∏ m ∈ Finset.univ.erase i, (r i - r m))⁻¹
  let i₀ : Fin n := ⟨0, by omega⟩
  have hdiff_int : ∀ i : Fin n, Integrable (fun k : ℝ =>
      Complex.exp (Complex.I * (k : ℂ) * ((Real.exp I - 1 : ℝ) : ℂ)) *
        (1 / ((k : ℂ) - Complex.I * (a i : ℂ)) -
          1 / ((k : ℂ) - Complex.I * (a i₀ : ℂ)))) := by
    intro i
    have hint := integrable_diff_inv (a i) (a i₀) (ha_pos i) (ha_pos i₀)
    have hint_comp : Integrable (fun k : ℝ =>
        (1 : ℂ) / ((a i : ℂ) + (2 * Real.pi * ((2 * Real.pi)⁻¹ * k) : ℝ) * Complex.I) -
          1 / ((a i₀ : ℂ) + (2 * Real.pi * ((2 * Real.pi)⁻¹ * k) : ℝ) * Complex.I)) :=
      (integrable_comp_mul_left_iff _ (show (2 * Real.pi)⁻¹ ≠ 0 by positivity)).mpr hint
    have hscale : Integrable (fun k : ℝ =>
        (1 : ℂ) / ((k : ℂ) - Complex.I * (a i : ℂ)) -
          1 / ((k : ℂ) - Complex.I * (a i₀ : ℂ))) := by
      have hmul := hint_comp.const_mul Complex.I
      refine hmul.congr ?_
      filter_upwards with k
      have hk1 : (a i : ℂ) + Complex.I * (k : ℂ) ≠ 0 := by
        intro h0
        have hre := congr_arg Complex.re h0
        simp at hre
        linarith [ha_pos i]
      have hk2 : (k : ℂ) - Complex.I * (a i : ℂ) ≠ 0 := by
        intro h0
        have him := congr_arg Complex.im h0
        simp at him
        linarith [ha_pos i]
      have h01 : (a i₀ : ℂ) + Complex.I * (k : ℂ) ≠ 0 := by
        intro h0
        have hre := congr_arg Complex.re h0
        simp at hre
        linarith [ha_pos i₀]
      have h02 : (k : ℂ) - Complex.I * (a i₀ : ℂ) ≠ 0 := by
        intro h0
        have him := congr_arg Complex.im h0
        simp at him
        linarith [ha_pos i₀]
      have hpi_ne : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
      simp only [mul_inv_cancel_left₀ hpi_ne, mul_sub]
      congr 1
      · field_simp [hk1, hk2]
        calc
          Complex.I * ((k : ℂ) - Complex.I * (a i : ℂ)) =
              Complex.I * (k : ℂ) - Complex.I * Complex.I * (a i : ℂ) := by ring
          _ = (a i : ℂ) + Complex.I * (k : ℂ) := by simp; ring
      · field_simp [h01, h02]
        calc
          Complex.I * ((k : ℂ) - Complex.I * (a i₀ : ℂ)) =
              Complex.I * (k : ℂ) - Complex.I * Complex.I * (a i₀ : ℂ) := by ring
          _ = (a i₀ : ℂ) + Complex.I * (k : ℂ) := by simp; ring
    refine hscale.norm.mono' ?_ ?_
    · exact (Continuous.aestronglyMeasurable (by fun_prop)).mul hscale.1
    · filter_upwards with k
      rw [norm_mul]
      have hnorm : ‖Complex.exp (Complex.I * (k : ℂ) * ((Real.exp I - 1 : ℝ) : ℂ))‖ = 1 := by
        rw [Complex.norm_exp]
        have : (Complex.I * (k : ℂ) * ((Real.exp I - 1 : ℝ) : ℂ)).re = 0 := by
          simp
        rw [this, Real.exp_zero]
      rw [hnorm, one_mul]
  have hint_rew :
      (fun k : ℝ => (1 / (2 * Real.pi) : ℂ) *
          Complex.exp (Complex.I * (k : ℂ) * (Real.exp I - 1)) /
            ∏ i : Fin n, ((k : ℂ) - Complex.I * (a i : ℂ))) =
        (fun k : ℝ => ∑ i : Fin n, ((1 / (2 * Real.pi) : ℂ) * c i) *
          (Complex.exp (Complex.I * (k : ℂ) * ((Real.exp I - 1 : ℝ) : ℂ)) *
            (1 / ((k : ℂ) - Complex.I * (a i : ℂ)) -
              1 / ((k : ℂ) - Complex.I * (a i₀ : ℂ))))) := by
    ext k
    have hz : ∀ m : Fin n, (k : ℂ) - r m ≠ 0 := by
      intro m h0
      have him := congr_arg Complex.im h0
      simp [r] at him
      linarith [ha_pos m]
    have hpfk := hpf k hz
    have hsub0 : (∑ i : Fin n, c i / ((k : ℂ) - r i)) =
        ∑ i : Fin n, c i * (1 / ((k : ℂ) - r i) - 1 / ((k : ℂ) - r i₀)) := by
      calc
        ∑ i : Fin n, c i / ((k : ℂ) - r i)
            = (∑ i : Fin n, c i * (1 / ((k : ℂ) - r i))) -
                (∑ i : Fin n, c i) * (1 / ((k : ℂ) - r i₀)) := by
              rw [hc_sum, zero_mul, sub_zero]
              simp only [mul_one_div]
        _ = ∑ i : Fin n, c i * (1 / ((k : ℂ) - r i) - 1 / ((k : ℂ) - r i₀)) := by
              rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun i _ => by ring
    rw [div_eq_mul_inv, ← one_div]
    rw [show (∏ i : Fin n, ((k : ℂ) - Complex.I * (a i : ℂ))) = ∏ m : Fin n, ((k : ℂ) - r m)
      from rfl]
    rw [hpfk, hsub0, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [r]
    push_cast
    ring
  rw [OMA.S_mo_336986.pdf, hint_rew]
  rw [integral_finsetSum _ fun i _ => (hdiff_int i).const_mul _]
  have ht : 0 < Real.exp I - 1 := by
    have : 1 < Real.exp I := Real.one_lt_exp_iff.mpr hI
    linarith
  have hsum_eval :
      (∑ i : Fin n, ∫ k : ℝ, ((1 / (2 * Real.pi) : ℂ) * c i) *
          (Complex.exp (Complex.I * (k : ℂ) * ((Real.exp I - 1 : ℝ) : ℂ)) *
            (1 / ((k : ℂ) - Complex.I * (a i : ℂ)) -
              1 / ((k : ℂ) - Complex.I * (a i₀ : ℂ))))) =
        Complex.I * ∑ i : Fin n, c i *
          Complex.exp (-(a i : ℂ) * ((Real.exp I - 1 : ℝ) : ℂ)) := by
    have hterm : ∀ i : Fin n,
        (∫ k : ℝ, ((1 / (2 * Real.pi) : ℂ) * c i) *
          (Complex.exp (Complex.I * (k : ℂ) * ((Real.exp I - 1 : ℝ) : ℂ)) *
            (1 / ((k : ℂ) - Complex.I * (a i : ℂ)) -
              1 / ((k : ℂ) - Complex.I * (a i₀ : ℂ))))) =
          Complex.I * c i *
            (Complex.exp (-(a i : ℂ) * ((Real.exp I - 1 : ℝ) : ℂ)) -
              Complex.exp (-(a i₀ : ℂ) * ((Real.exp I - 1 : ℝ) : ℂ))) := by
      intro i
      rw [integral_const_mul, integral_exp_diff_inv (a i) (a i₀) (Real.exp I - 1)
        (ha_pos i) (ha_pos i₀) ht]
      have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      field_simp [hpi_ne]
    simp_rw [hterm, mul_sub, Finset.sum_sub_distrib]
    have h0 : (∑ i : Fin n, Complex.I * c i *
        Complex.exp (-(a i₀ : ℂ) * ((Real.exp I - 1 : ℝ) : ℂ))) = 0 := by
      have hfac : (∑ i : Fin n, Complex.I * c i *
          Complex.exp (-(a i₀ : ℂ) * ((Real.exp I - 1 : ℝ) : ℂ))) =
          Complex.I * (∑ i : Fin n, c i) *
            Complex.exp (-(a i₀ : ℂ) * ((Real.exp I - 1 : ℝ) : ℂ)) := by
        rw [Finset.mul_sum, Finset.sum_mul]
      rw [hfac, hc_sum, mul_zero, zero_mul]
    rw [h0, sub_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hsum_eval]
  have hprod_factor :
      (∏ i : Fin n, (-Complex.I * (a i : ℂ))) = (-Complex.I) ^ n * (∏ i : Fin n, (a i : ℂ)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
  have hc_factor : ∀ i : Fin n,
      c i = ((-Complex.I) ^ (n - 1))⁻¹ * (∏ m ∈ Finset.univ.erase i, ((a m : ℂ) - (a i : ℂ)))⁻¹ := by
    intro i
    have hinner : (∏ m ∈ Finset.univ.erase i, (r i - r m)) =
        (-Complex.I) ^ (n - 1) * ∏ m ∈ Finset.univ.erase i, ((a m : ℂ) - (a i : ℂ)) := by
      have hrew : ∀ m : Fin n, r i - r m = (-Complex.I) * ((a m : ℂ) - (a i : ℂ)) := by
        intro m
        simp [r]
        ring
      simp_rw [hrew, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
    simp only [c, hinner, mul_inv]
  have hI_cancel : (-Complex.I) ^ n * Complex.I * ((-Complex.I) ^ (n - 1))⁻¹ = 1 := by
    have hpow : (-Complex.I) ^ n = (-Complex.I) ^ (n - 1) * (-Complex.I) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
    have hne : (-Complex.I) ^ (n - 1) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr Complex.I_ne_zero)
    rw [hpow]
    calc
      (-Complex.I) ^ (n - 1) * (-Complex.I) * Complex.I * ((-Complex.I) ^ (n - 1))⁻¹
          = ((-Complex.I) ^ (n - 1) * ((-Complex.I) ^ (n - 1))⁻¹) * (-Complex.I * Complex.I) := by
            ring
      _ = 1 * 1 := by
            rw [mul_inv_cancel₀ hne]
            simp
      _ = 1 := by ring
  rw [hprod_factor]
  push_cast
  simp only [OMA.S_mo_336986.f]
  push_cast
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hc_factor i]
  have ha_ne : (a i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ha_pos i).ne'
  have hprod_ne : (∏ m ∈ Finset.univ.erase i, ((a m : ℂ) - (a i : ℂ))) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro m hm
    rw [Finset.mem_erase] at hm
    exact sub_ne_zero.mpr fun h0 =>
      hm.1 (ha (Complex.ofReal_injective h0))
  calc
    Complex.exp (I : ℂ) * ((-Complex.I) ^ n * ∏ x : Fin n, (a x : ℂ)) *
        (Complex.I * (((-Complex.I) ^ (n - 1))⁻¹ *
          (∏ m ∈ Finset.univ.erase i, ((a m : ℂ) - (a i : ℂ)))⁻¹ *
          Complex.exp (-(a i : ℂ) * (Complex.exp (I : ℂ) - 1))))
        = ((-Complex.I) ^ n * Complex.I * ((-Complex.I) ^ (n - 1))⁻¹) *
            ((∏ x : Fin n, (a x : ℂ)) *
              (((a i : ℂ) * (Complex.exp (I : ℂ) *
                Complex.exp (-(a i : ℂ) * (Complex.exp (I : ℂ) - 1)))) /
                ((a i : ℂ) * ∏ m ∈ Finset.univ.erase i, ((a m : ℂ) - (a i : ℂ))))) := by
          field_simp [ha_ne, hprod_ne]
    _ = (∏ x : Fin n, (a x : ℂ)) *
          ((a i : ℂ) * Complex.exp ((I : ℂ) - (a i : ℂ) * (Complex.exp (I : ℂ) - 1)) /
            ((a i : ℂ) * ∏ m ∈ Finset.univ.erase i, ((a m : ℂ) - (a i : ℂ)))) := by
          rw [hI_cancel, one_mul, ← Complex.exp_add]
          congr 3
          ring
