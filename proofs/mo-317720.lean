import OMAStatements.S_mo_317720
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Calculus.MeanValue

open scoped Topology
open Filter Metric Set Complex

namespace OMA.Mo317720Proof

private lemma eq_of_exp_mul_I_eq_of_abs_sub_lt {a b : ℝ}
    (hexp : Complex.exp (a * Complex.I) = Complex.exp (b * Complex.I))
    (hdist : |a - b| < 2 * Real.pi) : a = b := by
  have hsub : Complex.exp (((a - b : ℝ) : ℂ) * Complex.I) = 1 := by
    have h1 : (((a - b : ℝ) : ℂ) * Complex.I) = (a : ℂ) * Complex.I - (b : ℂ) * Complex.I := by
      push_cast; ring
    rw [h1, Complex.exp_sub, hexp, div_self (Complex.exp_ne_zero _)]
  rw [Complex.exp_eq_one_iff] at hsub
  rcases hsub with ⟨k, hk⟩
  have hk_real : a - b = (k : ℝ) * (2 * Real.pi) := by
    have hmul : (((a - b : ℝ) : ℂ)) = ((k : ℂ) * (2 * Real.pi)) := by
      apply mul_right_cancel₀ Complex.I_ne_zero
      calc (((a - b : ℝ) : ℂ)) * Complex.I = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
        _ = (k : ℂ) * (2 * Real.pi) * Complex.I := by ring
    exact_mod_cast hmul
  have hk0 : k = 0 := by
    by_contra hk_ne
    have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk_ne
    have h2 : 2 * Real.pi ≤ |a - b| := by
      rw [hk_real, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
      nlinarith [Real.pi_pos]
    linarith
  subst hk0
  simp at hk_real
  linarith

private lemma abs_arg_lt_pi_div_two_of_re_pos {w : ℂ} (hre : 0 < w.re) :
    |w.arg| < Real.pi / 2 := by
  have hw0 : w ≠ 0 := by
    intro hw; rw [hw] at hre; simp at hre
  have hnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have hsq : w.im ^ 2 < ‖w‖ ^ 2 := by
    have hns : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    nlinarith
  have him_lt : |w.im| < ‖w‖ := by
    nlinarith [sq_abs w.im, abs_nonneg w.im, hnorm_pos]
  have hdiv_lt : |w.im / ‖w‖| < 1 := by
    rw [abs_div, abs_of_pos hnorm_pos, div_lt_one hnorm_pos]
    exact him_lt
  rw [Complex.arg_of_re_nonneg (le_of_lt hre)]
  rw [abs_lt] at hdiv_lt ⊢
  have hmem := Real.arcsin_mem_Icc (w.im / ‖w‖)
  have hsin_eq : Real.sin (Real.arcsin (w.im / ‖w‖)) = w.im / ‖w‖ :=
    Real.sin_arcsin (le_of_lt hdiv_lt.1) (le_of_lt hdiv_lt.2)
  constructor
  · by_contra hle
    push Not at hle
    have hge : Real.sin (Real.arcsin (w.im / ‖w‖)) ≤ Real.sin (-(Real.pi / 2)) :=
      Real.strictMonoOn_sin.monotoneOn hmem ⟨le_rfl, by linarith [Real.pi_pos]⟩ hle
    rw [hsin_eq, Real.sin_neg, Real.sin_pi_div_two] at hge
    linarith
  · by_contra hge
    push Not at hge
    have hle : Real.sin (Real.pi / 2) ≤ Real.sin (Real.arcsin (w.im / ‖w‖)) :=
      Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.pi_pos], le_rfl⟩ hmem hge
    rw [hsin_eq, Real.sin_pi_div_two] at hle
    linarith

private lemma abs_arg_lt_pi_div_four {w : ℂ} (h : ‖w - 1‖ < 1 / 2) :
    |w.arg| < Real.pi / 4 := by
  have hre_sub : |w.re - 1| < 1 / 2 := by
    calc |w.re - 1| = |(w - 1).re| := by simp
      _ ≤ ‖w - 1‖ := Complex.abs_re_le_norm _
      _ < 1 / 2 := h
  have him : |w.im| < 1 / 2 := by
    calc |w.im| = |(w - 1).im| := by simp
      _ ≤ ‖w - 1‖ := Complex.abs_im_le_norm _
      _ < 1 / 2 := h
  have hre_gt : 1 / 2 < w.re := by linarith [(abs_lt.mp hre_sub).1]
  have hre_pos : 0 < w.re := by linarith
  have hw0 : w ≠ 0 := by
    intro hw; rw [hw] at hre_pos; simp at hre_pos
  have hnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have him_lt_re : |w.im| < w.re := by linarith [(abs_lt.mp him).1, (abs_lt.mp him).2]
  have hsq : 2 * w.im ^ 2 < ‖w‖ ^ 2 := by
    have hns : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have him2 : w.im ^ 2 < w.re ^ 2 := by
      nlinarith [sq_abs w.im, abs_nonneg w.im]
    linarith
  have hsin_val : Real.sin (Real.pi / 4) = Real.sqrt 2 / 2 := Real.sin_pi_div_four
  have hsin_sq : Real.sin (Real.pi / 4) ^ 2 = 1 / 2 := by
    rw [hsin_val, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hsin_pos : 0 < Real.sin (Real.pi / 4) := by
    rw [hsin_val]; positivity
  have hdiv_sq : (w.im / ‖w‖) ^ 2 < Real.sin (Real.pi / 4) ^ 2 := by
    rw [hsin_sq, div_pow, div_lt_iff₀ (sq_pos_of_pos hnorm_pos)]
    linarith
  have hdiv_abs : |w.im / ‖w‖| < Real.sin (Real.pi / 4) := by
    nlinarith [sq_abs (w.im / ‖w‖), abs_nonneg (w.im / ‖w‖), hsin_pos]
  rw [Complex.arg_of_re_nonneg (le_of_lt hre_pos)]
  rw [abs_lt] at hdiv_abs ⊢
  have hsin_le1 : Real.sin (Real.pi / 4) ≤ 1 := Real.sin_le_one _
  have hmem := Real.arcsin_mem_Icc (w.im / ‖w‖)
  have hsin_eq : Real.sin (Real.arcsin (w.im / ‖w‖)) = w.im / ‖w‖ :=
    Real.sin_arcsin (by linarith) (by linarith)
  constructor
  · by_contra hle
    push Not at hle
    have hge : Real.sin (Real.arcsin (w.im / ‖w‖)) ≤ Real.sin (-(Real.pi / 4)) :=
      Real.strictMonoOn_sin.monotoneOn hmem ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hle
    rw [hsin_eq, Real.sin_neg] at hge
    linarith
  · by_contra hge
    push Not at hge
    have hle : Real.sin (Real.pi / 4) ≤ Real.sin (Real.arcsin (w.im / ‖w‖)) :=
      Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hmem hge
    rw [hsin_eq] at hle
    linarith

private lemma exp_arg_mul_I (z : ℂ) (hz : z ≠ 0) :
    Complex.exp (z.arg * Complex.I) = z / (‖z‖ : ℂ) := by
  have hnorm : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
  have h := Complex.norm_mul_exp_arg_mul_I z
  apply eq_div_of_mul_eq hnorm
  rw [mul_comm, h]

private lemma arg_exp_mul_I_of_mem_Ioo {x : ℝ} (h0 : 0 < x) (hpi : x < Real.pi) :
    (Complex.exp ((x : ℂ) * Complex.I)).arg = x := by
  have hexp0 : Complex.exp ((x : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  have hnorm : ‖Complex.exp ((x : ℂ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I x
  apply eq_of_exp_mul_I_eq_of_abs_sub_lt
  · rw [exp_arg_mul_I _ hexp0, hnorm]
    simp
  · have hmem := Complex.arg_mem_Ioc (Complex.exp ((x : ℂ) * Complex.I))
    rw [abs_lt]
    constructor <;> linarith [hmem.1, hmem.2]

private lemma plaquette_arg_zero {u₀ u₁ u₂ u₃ : ℂ}
    (hu₀ : u₀ ≠ 0) (hu₁ : u₁ ≠ 0) (hu₂ : u₂ ≠ 0) (hu₃ : u₃ ≠ 0)
    (h01 : ‖u₁ / u₀ - 1‖ < 1 / 2)
    (h12 : ‖u₂ / u₁ - 1‖ < 1 / 2)
    (h23 : ‖u₃ / u₂ - 1‖ < 1 / 2)
    (h30 : ‖u₀ / u₃ - 1‖ < 1 / 2) :
    (u₁ / u₀).arg + (u₂ / u₁).arg + (u₃ / u₂).arg + (u₀ / u₃).arg = 0 := by
  have a01 := abs_arg_lt_pi_div_four h01
  have a12 := abs_arg_lt_pi_div_four h12
  have a23 := abs_arg_lt_pi_div_four h23
  have a30 := abs_arg_lt_pi_div_four h30
  apply eq_of_exp_mul_I_eq_of_abs_sub_lt
  · have hdiv01 : u₁ / u₀ ≠ 0 := div_ne_zero hu₁ hu₀
    have hdiv12 : u₂ / u₁ ≠ 0 := div_ne_zero hu₂ hu₁
    have hdiv23 : u₃ / u₂ ≠ 0 := div_ne_zero hu₃ hu₂
    have hdiv30 : u₀ / u₃ ≠ 0 := div_ne_zero hu₀ hu₃
    have hexp :
        Complex.exp ((((u₁ / u₀).arg + (u₂ / u₁).arg + (u₃ / u₂).arg + (u₀ / u₃).arg : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((u₁ / u₀).arg * Complex.I) * Complex.exp ((u₂ / u₁).arg * Complex.I) *
        Complex.exp ((u₃ / u₂).arg * Complex.I) * Complex.exp ((u₀ / u₃).arg * Complex.I) := by
      push_cast
      rw [add_mul, add_mul, add_mul, Complex.exp_add, Complex.exp_add, Complex.exp_add]
    rw [hexp, exp_arg_mul_I _ hdiv01, exp_arg_mul_I _ hdiv12, exp_arg_mul_I _ hdiv23, exp_arg_mul_I _ hdiv30]
    have hprod_norm :
        (‖u₁ / u₀‖ : ℂ) * (‖u₂ / u₁‖ : ℂ) * (‖u₃ / u₂‖ : ℂ) * (‖u₀ / u₃‖ : ℂ) = 1 := by
      have hn0 : ‖u₀‖ ≠ 0 := norm_ne_zero_iff.mpr hu₀
      have hn1 : ‖u₁‖ ≠ 0 := norm_ne_zero_iff.mpr hu₁
      have hn2 : ‖u₂‖ ≠ 0 := norm_ne_zero_iff.mpr hu₂
      have hn3 : ‖u₃‖ ≠ 0 := norm_ne_zero_iff.mpr hu₃
      have hr : ‖u₁ / u₀‖ * ‖u₂ / u₁‖ * ‖u₃ / u₂‖ * ‖u₀ / u₃‖ = 1 := by
        simp only [norm_div]
        field_simp
      exact_mod_cast hr
    have hprod_val : (u₁ / u₀) * (u₂ / u₁) * (u₃ / u₂) * (u₀ / u₃) = 1 := by
      field_simp
    calc (u₁ / u₀) / (‖u₁ / u₀‖ : ℂ) * ((u₂ / u₁) / (‖u₂ / u₁‖ : ℂ)) *
          ((u₃ / u₂) / (‖u₃ / u₂‖ : ℂ)) * ((u₀ / u₃) / (‖u₀ / u₃‖ : ℂ))
        = ((u₁ / u₀) * (u₂ / u₁) * (u₃ / u₂) * (u₀ / u₃)) /
          ((‖u₁ / u₀‖ : ℂ) * (‖u₂ / u₁‖ : ℂ) * (‖u₃ / u₂‖ : ℂ) * (‖u₀ / u₃‖ : ℂ)) := by ring
      _ = 1 / 1 := by rw [hprod_val, hprod_norm]
      _ = Complex.exp ((0 : ℝ) * Complex.I) := by simp
  · rw [sub_zero]
    have hle : |(u₁ / u₀).arg + (u₂ / u₁).arg + (u₃ / u₂).arg + (u₀ / u₃).arg| ≤
        |(u₁ / u₀).arg| + |(u₂ / u₁).arg| + |(u₃ / u₂).arg| + |(u₀ / u₃).arg| := by
      linarith [abs_add_le ((u₁ / u₀).arg + (u₂ / u₁).arg + (u₃ / u₂).arg) (u₀ / u₃).arg,
                abs_add_le ((u₁ / u₀).arg + (u₂ / u₁).arg) (u₃ / u₂).arg,
                abs_add_le (u₁ / u₀).arg (u₂ / u₁).arg]
    linarith [Real.pi_pos]

private lemma arg_div_eq_sub_of_re_pos {u v : ℂ}
    (hu : 0 < u.re) (hv : 0 < v.re) (hclose : ‖v / u - 1‖ < 1 / 2) :
    (v / u).arg = v.arg - u.arg := by
  have hu0 : u ≠ 0 := by intro h; rw [h] at hu; simp at hu
  have hv0 : v ≠ 0 := by intro h; rw [h] at hv; simp at hv
  have hvu0 : v / u ≠ 0 := div_ne_zero hv0 hu0
  have ha1 : |u.arg| < Real.pi / 2 := abs_arg_lt_pi_div_two_of_re_pos hu
  have ha2 : |v.arg| < Real.pi / 2 := abs_arg_lt_pi_div_two_of_re_pos hv
  have ha3 : |(v / u).arg| < Real.pi / 4 := abs_arg_lt_pi_div_four hclose
  apply eq_of_exp_mul_I_eq_of_abs_sub_lt
  · rw [exp_arg_mul_I _ hvu0]
    have hsub : (((v.arg - u.arg : ℝ) : ℂ) * Complex.I) =
        (v.arg : ℂ) * Complex.I - (u.arg : ℂ) * Complex.I := by push_cast; ring
    rw [hsub, Complex.exp_sub, exp_arg_mul_I _ hv0, exp_arg_mul_I _ hu0]
    rw [norm_div, Complex.ofReal_div]
    have hn0 : (‖u‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hu0
    have hn1 : (‖v‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hv0
    field_simp
  · have hle : |(v / u).arg - (v.arg - u.arg)| ≤ |(v / u).arg| + |v.arg| + |u.arg| := by
      have h1 := abs_sub ((v / u).arg) (v.arg - u.arg)
      have h2 := abs_sub v.arg u.arg
      linarith
    linarith [Real.pi_pos]

private lemma arg_inv_of_close {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0)
    (h1 : ‖v / u - 1‖ < 1 / 2) (h2 : ‖u / v - 1‖ < 1 / 2) :
    (u / v).arg = -((v / u).arg) := by
  have a1 := abs_arg_lt_pi_div_four h1
  have a2 := abs_arg_lt_pi_div_four h2
  apply eq_of_exp_mul_I_eq_of_abs_sub_lt
  · rw [exp_arg_mul_I _ (div_ne_zero hu hv)]
    have hneg : (((-((v / u).arg) : ℝ) : ℂ) * Complex.I) = -((v / u).arg * Complex.I) := by
      push_cast; ring
    rw [hneg, Complex.exp_neg, exp_arg_mul_I _ (div_ne_zero hv hu)]
    rw [inv_div, norm_div, norm_div, Complex.ofReal_div, Complex.ofReal_div]
    have hn0 : (‖u‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hu
    have hn1 : (‖v‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hv
    field_simp
  · have hle : |(u / v).arg - -(v / u).arg| ≤ |(u / v).arg| + |(v / u).arg| := by
      rw [sub_neg_eq_add]; exact abs_add_le _ _
    linarith [Real.pi_pos]

private def toComplex (p : ℝ × ℝ) : ℂ := (p.1 : ℂ) + (p.2 : ℂ) * Complex.I

private lemma toComplex_continuous : Continuous toComplex := by
  unfold toComplex
  fun_prop

private lemma toComplex_re (p : ℝ × ℝ) : (toComplex p).re = p.1 := by
  simp [toComplex]

private lemma toComplex_im (p : ℝ × ℝ) : (toComplex p).im = p.2 := by
  simp [toComplex]

private lemma toComplex_ne_zero {p : ℝ × ℝ} (hp : p ≠ 0) : toComplex p ≠ 0 := by
  intro h
  apply hp
  ext
  · simpa [toComplex_re] using congr_arg Complex.re h
  · simpa [toComplex_im] using congr_arg Complex.im h

private lemma not_half_plane_of_homotopic
    (γ : ℝ → ℝ × ℝ)
    (H : ℝ × ℝ → ℝ × ℝ)
    (hH_cont : ContinuousOn H (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ))
    (hH_per : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t : ℝ, H (s, t + 2 * Real.pi) = H (s, t))
    (hH_ne : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t : ℝ, H (s, t) ≠ 0)
    (hH0 : ∀ t : ℝ, H (0, t) = (Real.cos t, Real.sin t))
    (hH1 : ∀ t : ℝ, H (1, t) = γ t) :
    ¬ ∃ ζ : ℂ, ζ ≠ 0 ∧ ∀ t : ℝ, 0 < (ζ * toComplex (γ t)).re := by
  rintro ⟨ζ, hζ0, hζ_pos⟩
  let K : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)
  have hK_compact : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hK_sub : K ⊆ Set.Icc (0 : ℝ) 1 ×ˢ Set.univ := fun p hp => ⟨hp.1, trivial⟩
  let z : ℝ × ℝ → ℂ := fun p => toComplex (H p)
  have hz_cont : ContinuousOn z K := (toComplex_continuous.comp_continuousOn hH_cont).mono hK_sub
  have hz_ne : ∀ p ∈ K, z p ≠ 0 := fun p hp => toComplex_ne_zero (hH_ne p.1 hp.1 p.2)
  have hK_ne : K.Nonempty := ⟨(0, 0), ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, by positivity⟩⟩⟩
  obtain ⟨pmin, hpmin_mem, hpmin_le⟩ :=
    hK_compact.exists_isMinOn hK_ne (continuous_norm.comp_continuousOn hz_cont)
  set δ : ℝ := ‖z pmin‖ with hδ_def
  have hδ_pos : 0 < δ := norm_pos_iff.mpr (hz_ne pmin hpmin_mem)
  have hz_uc : UniformContinuousOn z K := hK_compact.uniformContinuousOn_of_continuous hz_cont
  rw [Metric.uniformContinuousOn_iff] at hz_uc
  obtain ⟨η, hη_pos, hη⟩ := hz_uc (δ / 2) (by linarith)
  obtain ⟨N, hN⟩ := exists_nat_gt (max 5 (2 * Real.pi / η))
  have hN5 : 5 ≤ N := by
    have : (5 : ℝ) < N := lt_of_le_of_lt (le_max_left _ _) hN
    exact_mod_cast le_of_lt this
  have hN_pos : (0 : ℝ) < N := by positivity
  have hstep_t : 2 * Real.pi / N < η := by
    have : 2 * Real.pi / η < N := lt_of_le_of_lt (le_max_right _ _) hN
    exact (div_lt_iff₀ hN_pos).mpr ((div_lt_iff₀ hη_pos).mp this |>.trans_eq (mul_comm _ _))
  have hstep_s : (1 : ℝ) / N < η := by
    have : (1 : ℝ) < 2 * Real.pi := by linarith [Real.pi_gt_three]
    have hdiv : (1 : ℝ) / N < 2 * Real.pi / N := by gcongr
    exact lt_trans hdiv hstep_t
  let sg (i : ℕ) : ℝ := (i : ℝ) / N
  let tg (j : ℕ) : ℝ := 2 * Real.pi * (j : ℝ) / N
  let Z (i j : ℕ) : ℂ := z (sg i, tg j)
  have hsg_mem : ∀ i ≤ N, sg i ∈ Set.Icc (0 : ℝ) 1 := by
    intro i hi
    refine ⟨by positivity, ?_⟩
    rw [div_le_one hN_pos]
    exact_mod_cast hi
  have htg_mem : ∀ j ≤ N, tg j ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
    intro j hj
    refine ⟨by positivity, ?_⟩
    show 2 * Real.pi * (j : ℝ) / N ≤ 2 * Real.pi
    rw [div_le_iff₀ hN_pos]
    have hj' : (j : ℝ) ≤ N := by exact_mod_cast hj
    nlinarith [Real.pi_pos]
  have hZ_ne : ∀ i ≤ N, ∀ j ≤ N, Z i j ≠ 0 :=
    fun i hi j hj => hz_ne (sg i, tg j) ⟨hsg_mem i hi, htg_mem j hj⟩
  have hclose_pair : ∀ {p q : ℝ × ℝ}, p ∈ K → q ∈ K → dist p q < η → ‖z q / z p - 1‖ < 1 / 2 := by
    intro p q hp hq hd
    have hzp : z p ≠ 0 := hz_ne p hp
    have hdiff : ‖z q - z p‖ < δ / 2 := by
      simpa [dist_eq_norm] using hη q hq p hp (by rwa [dist_comm])
    have hnorm : δ ≤ ‖z p‖ := hpmin_le hp
    have hdiv_eq : z q / z p - 1 = (z q - z p) / z p := by field_simp
    rw [hdiv_eq, norm_div, div_lt_iff₀ (norm_pos_iff.mpr hzp)]
    linarith
  have hclose_h : ∀ i ≤ N, ∀ j < N,
      ‖Z i (j + 1) / Z i j - 1‖ < 1 / 2 ∧ ‖Z i j / Z i (j + 1) - 1‖ < 1 / 2 := by
    intro i hi j hj
    have hp : (sg i, tg j) ∈ K := ⟨hsg_mem i hi, htg_mem j (le_of_lt hj)⟩
    have hq : (sg i, tg (j + 1)) ∈ K := ⟨hsg_mem i hi, htg_mem (j + 1) hj⟩
    have hd : dist (sg i, tg j) (sg i, tg (j + 1)) < η := by
      rw [Prod.dist_eq, dist_self]
      have htg_sub : dist (tg j) (tg (j + 1)) = 2 * Real.pi / N := by
        rw [Real.dist_eq]
        have hsub : tg j - tg (j + 1) = -(2 * Real.pi / N) := by
          simp only [tg]; push_cast; ring
        rw [hsub, abs_neg, abs_of_pos (by positivity)]
      rw [htg_sub, max_eq_right (by positivity)]
      exact hstep_t
    exact ⟨hclose_pair hp hq hd, hclose_pair hq hp (by rwa [dist_comm])⟩
  have hclose_v : ∀ i < N, ∀ j ≤ N,
      ‖Z (i + 1) j / Z i j - 1‖ < 1 / 2 ∧ ‖Z i j / Z (i + 1) j - 1‖ < 1 / 2 := by
    intro i hi j hj
    have hp : (sg i, tg j) ∈ K := ⟨hsg_mem i (le_of_lt hi), htg_mem j hj⟩
    have hq : (sg (i + 1), tg j) ∈ K := ⟨hsg_mem (i + 1) hi, htg_mem j hj⟩
    have hd : dist (sg i, tg j) (sg (i + 1), tg j) < η := by
      rw [Prod.dist_eq, dist_self]
      have hsg_sub : dist (sg i) (sg (i + 1)) = 1 / N := by
        rw [Real.dist_eq]
        have hsub : sg i - sg (i + 1) = -(1 / N) := by
          simp only [sg]; push_cast; ring
        rw [hsub, abs_neg, abs_of_pos (by positivity)]
      rw [hsg_sub, max_eq_left (by positivity)]
      exact hstep_s
    exact ⟨hclose_pair hp hq hd, hclose_pair hq hp (by rwa [dist_comm])⟩
  let W (i : ℕ) : ℝ := ∑ j ∈ Finset.range N, (Z i (j + 1) / Z i j).arg
  have hZ_per : ∀ i ≤ N, Z i N = Z i 0 := by
    intro i hi
    simp only [Z, z, tg]
    have hN0 : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
    have h1 : 2 * Real.pi * (N : ℝ) / (N : ℝ) = 0 + 2 * Real.pi := by field_simp; ring
    have h2 : 2 * Real.pi * ((0 : ℕ) : ℝ) / (N : ℝ) = 0 := by simp
    rw [h1, h2, hH_per (sg i) (hsg_mem i hi) 0]
  have hW_step : ∀ i < N, W (i + 1) = W i := by
    intro i hi
    have hdiff : W (i + 1) - W i =
        ∑ j ∈ Finset.range N,
          ((Z (i + 1) (j + 1) / Z i (j + 1)).arg - (Z (i + 1) j / Z i j).arg) := by
      rw [show W (i + 1) - W i =
          ∑ j ∈ Finset.range N, ((Z (i + 1) (j + 1) / Z (i + 1) j).arg - (Z i (j + 1) / Z i j).arg)
        by simp only [W, Finset.sum_sub_distrib]]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj_lt : j < N := Finset.mem_range.mp hj
      have hpl := plaquette_arg_zero
        (hZ_ne i (le_of_lt hi) j (le_of_lt hj_lt))
        (hZ_ne i (le_of_lt hi) (j + 1) hj_lt)
        (hZ_ne (i + 1) hi (j + 1) hj_lt)
        (hZ_ne (i + 1) hi j (le_of_lt hj_lt))
        (hclose_h i (le_of_lt hi) j hj_lt).1
        (hclose_v i hi (j + 1) hj_lt).1
        (hclose_h (i + 1) hi j hj_lt).2
        (hclose_v i hi j (le_of_lt hj_lt)).2
      have hinv1 := arg_inv_of_close
        (hZ_ne (i + 1) hi j (le_of_lt hj_lt))
        (hZ_ne (i + 1) hi (j + 1) hj_lt)
        (hclose_h (i + 1) hi j hj_lt).1
        (hclose_h (i + 1) hi j hj_lt).2
      have hinv2 := arg_inv_of_close
        (hZ_ne i (le_of_lt hi) j (le_of_lt hj_lt))
        (hZ_ne (i + 1) hi j (le_of_lt hj_lt))
        (hclose_v i hi j (le_of_lt hj_lt)).1
        (hclose_v i hi j (le_of_lt hj_lt)).2
      linarith
    have htele :
        ∑ j ∈ Finset.range N,
          ((Z (i + 1) (j + 1) / Z i (j + 1)).arg - (Z (i + 1) j / Z i j).arg) =
        (Z (i + 1) N / Z i N).arg - (Z (i + 1) 0 / Z i 0).arg :=
      Finset.sum_range_sub (fun j => (Z (i + 1) j / Z i j).arg) N
    rw [htele, hZ_per (i + 1) hi, hZ_per i (le_of_lt hi), sub_self] at hdiff
    linarith
  have hW_const : ∀ i ≤ N, W i = W 0 := by
    intro i hi
    induction i with
    | zero => rfl
    | succ k ih =>
      rw [hW_step k hi, ih (Nat.le_of_succ_le hi)]
  have hWN_eq_W0 : W N = W 0 := hW_const N le_rfl
  have hW0 : W 0 = 2 * Real.pi := by
    have hterm : ∀ j ∈ Finset.range N, (Z 0 (j + 1) / Z 0 j).arg = 2 * Real.pi / N := by
      intro j _
      have hz0 : ∀ t : ℝ, z (0, t) = Complex.exp ((t : ℂ) * Complex.I) := by
        intro t
        simp only [z, hH0 t, toComplex, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
      have hsg0 : sg 0 = 0 := by simp [sg]
      have hratio : Z 0 (j + 1) / Z 0 j = Complex.exp (((2 * Real.pi / N : ℝ) : ℂ) * Complex.I) := by
        simp only [Z, hsg0, hz0]
        rw [← Complex.exp_sub]
        congr 1
        simp only [tg]
        push_cast
        ring
      rw [hratio]
      apply arg_exp_mul_I_of_mem_Ioo (by positivity)
      rw [div_lt_iff₀ hN_pos]
      have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast (by omega : 3 ≤ N)
      nlinarith [Real.pi_pos]
    simp only [W, Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
  have hWN : W N = 0 := by
    have hsgN : sg N = 1 := by simp [sg, div_self (ne_of_gt hN_pos)]
    have hterm : ∀ j ∈ Finset.range N,
        (Z N (j + 1) / Z N j).arg = (ζ * Z N (j + 1)).arg - (ζ * Z N j).arg := by
      intro j hj
      have hj_lt : j < N := Finset.mem_range.mp hj
      have hreq : Z N (j + 1) / Z N j = (ζ * Z N (j + 1)) / (ζ * Z N j) := by
        rw [mul_div_mul_left _ _ hζ0]
      rw [hreq]
      apply arg_div_eq_sub_of_re_pos
      · simpa only [Z, z, hsgN, hH1] using hζ_pos (tg j)
      · simpa only [Z, z, hsgN, hH1] using hζ_pos (tg (j + 1))
      · rw [← hreq]
        exact (hclose_h N le_rfl j hj_lt).1
    have hsum : W N = ∑ j ∈ Finset.range N, ((ζ * Z N (j + 1)).arg - (ζ * Z N j).arg) :=
      Finset.sum_congr rfl hterm
    rw [hsum, Finset.sum_range_sub (fun j => (ζ * Z N j).arg) N, hZ_per N le_rfl, sub_self]
  linarith [Real.pi_pos]

private lemma exists_independent_derivs
    (γ : ℝ → ℝ × ℝ)
    (hγ : ContDiff ℝ (⊤ : WithTop ℕ∞) γ)
    (hγ_ne : ∀ t : ℝ, γ t ≠ 0)
    (hnot_half : ¬ ∃ ζ : ℂ, ζ ≠ 0 ∧ ∀ t : ℝ, 0 < (ζ * toComplex (γ t)).re) :
    ∃ t₀ t₁ : ℝ, (deriv γ t₀).1 * (deriv γ t₁).2 - (deriv γ t₀).2 * (deriv γ t₁).1 ≠ 0 := by
  by_contra hall
  push Not at hall
  have hline_contra : ∀ (w₁ w₂ c : ℝ), (w₁ ≠ 0 ∨ w₂ ≠ 0) →
      (∀ t : ℝ, w₁ * (γ t).1 + w₂ * (γ t).2 = c) → False := by
    intro w₁ w₂ c hw hconst
    by_cases hc : c = 0
    · let f : ℝ → ℝ := fun t => -w₂ * (γ t).1 + w₁ * (γ t).2
      have hf_cont : Continuous f := by
        have hγc : Continuous γ := hγ.continuous
        exact (continuous_const.mul (continuous_fst.comp hγc)).add
          (continuous_const.mul (continuous_snd.comp hγc))
      have hf_ne : ∀ t : ℝ, f t ≠ 0 := by
        intro t hft
        have h1 : w₁ * (γ t).1 + w₂ * (γ t).2 = 0 := by rw [hconst t, hc]
        have hsq : (w₁ ^ 2 + w₂ ^ 2) * ((γ t).1 ^ 2 + (γ t).2 ^ 2) = 0 := by
          have hident : (w₁ ^ 2 + w₂ ^ 2) * ((γ t).1 ^ 2 + (γ t).2 ^ 2) =
              (w₁ * (γ t).1 + w₂ * (γ t).2) ^ 2 + (-w₂ * (γ t).1 + w₁ * (γ t).2) ^ 2 := by ring
          rw [hident, h1, show -w₂ * (γ t).1 + w₁ * (γ t).2 = 0 from hft]
          ring
        have hw_pos : 0 < w₁ ^ 2 + w₂ ^ 2 := by
          rcases hw with hw1 | hw2 <;> positivity
        have hg_sq : (γ t).1 ^ 2 + (γ t).2 ^ 2 = 0 :=
          (mul_eq_zero.mp hsq).resolve_left (ne_of_gt hw_pos)
        apply hγ_ne t
        ext <;> simp <;> nlinarith [sq_nonneg (γ t).1, sq_nonneg (γ t).2]
      rcases lt_or_gt_of_ne (hf_ne 0) with hneg | hpos
      · apply hnot_half
        refine ⟨⟨w₂, w₁⟩, ?_, fun t => ?_⟩
        · intro h
          rcases hw with hw1 | hw2
          · exact hw1 (congr_arg Complex.im h)
          · exact hw2 (congr_arg Complex.re h)
        · have hft_neg : f t < 0 := by
            by_contra hge
            push Not at hge
            have h0_mem : (0 : ℝ) ∈ Set.Icc (f 0) (f t) := ⟨le_of_lt hneg, hge⟩
            have hmem : (0 : ℝ) ∈ f '' Set.univ := by
              have hconn : IsPreconnected (f '' Set.univ) :=
                isPreconnected_univ.image f hf_cont.continuousOn
              exact hconn.Icc_subset ⟨0, trivial, rfl⟩ ⟨t, trivial, rfl⟩ h0_mem
            rcases hmem with ⟨s, _, hs⟩
            exact hf_ne s hs
          have hre : (⟨w₂, w₁⟩ * toComplex (γ t)).re = -f t := by
            simp [toComplex, f]; ring
          rw [hre]; linarith
      · apply hnot_half
        refine ⟨⟨-w₂, -w₁⟩, ?_, fun t => ?_⟩
        · intro h
          rcases hw with hw1 | hw2
          · exact hw1 (neg_eq_zero.mp (congr_arg Complex.im h))
          · exact hw2 (neg_eq_zero.mp (congr_arg Complex.re h))
        · have hft_pos : 0 < f t := by
            by_contra hle
            push Not at hle
            have h0_mem : (0 : ℝ) ∈ Set.Icc (f t) (f 0) := ⟨hle, le_of_lt hpos⟩
            have hmem : (0 : ℝ) ∈ f '' Set.univ := by
              have hconn : IsPreconnected (f '' Set.univ) :=
                isPreconnected_univ.image f hf_cont.continuousOn
              exact hconn.Icc_subset ⟨t, trivial, rfl⟩ ⟨0, trivial, rfl⟩ h0_mem
            rcases hmem with ⟨s, _, hs⟩
            exact hf_ne s hs
          have hre : (⟨-w₂, -w₁⟩ * toComplex (γ t)).re = f t := by
            simp [toComplex, f]
          rw [hre]; exact hft_pos
    · rcases lt_or_gt_of_ne hc with hc_neg | hc_pos
      · apply hnot_half
        refine ⟨⟨-w₁, w₂⟩, ?_, fun t => ?_⟩
        · intro h
          rcases hw with hw1 | hw2
          · exact hw1 (neg_eq_zero.mp (congr_arg Complex.re h))
          · exact hw2 (congr_arg Complex.im h)
        · have hre : (⟨-w₁, w₂⟩ * toComplex (γ t)).re = -(w₁ * (γ t).1 + w₂ * (γ t).2) := by
            simp [toComplex]; ring
          rw [hre, hconst t]; linarith
      · apply hnot_half
        refine ⟨⟨w₁, -w₂⟩, ?_, fun t => ?_⟩
        · intro h
          rcases hw with hw1 | hw2
          · exact hw1 (congr_arg Complex.re h)
          · exact hw2 (neg_eq_zero.mp (congr_arg Complex.im h))
        · have hre : (⟨w₁, -w₂⟩ * toComplex (γ t)).re = w₁ * (γ t).1 + w₂ * (γ t).2 := by
            simp [toComplex]
          rw [hre, hconst t]; exact hc_pos
  have hγ_diff : Differentiable ℝ γ := hγ.differentiable (by simp)
  have hγ1_diff : Differentiable ℝ (fun t => (γ t).1) := differentiable_fst.comp hγ_diff
  have hγ2_diff : Differentiable ℝ (fun t => (γ t).2) := differentiable_snd.comp hγ_diff
  by_cases hzero : ∀ t : ℝ, deriv γ t = 0
  · have hconst : ∀ t : ℝ, γ t = γ 0 := fun t => is_const_of_deriv_eq_zero hγ_diff hzero t 0
    exact hline_contra 1 0 (γ 0).1 (Or.inl one_ne_zero) (fun t => by rw [hconst t]; ring)
  · push Not at hzero
    rcases hzero with ⟨t₀, ht₀⟩
    set v := deriv γ t₀
    have hv_ne : (-v.2) ≠ 0 ∨ v.1 ≠ 0 := by
      by_contra h
      push Not at h
      apply ht₀
      ext <;> simp
      · exact h.2
      · linarith [h.1]
    let g : ℝ → ℝ := fun t => -v.2 * (γ t).1 + v.1 * (γ t).2
    have hg_diff : Differentiable ℝ g :=
      (hγ1_diff.const_mul (-v.2)).add (hγ2_diff.const_mul v.1)
    have hg_deriv : ∀ t : ℝ, deriv g t = 0 := by
      intro t
      have h1 : HasDerivAt (fun s => (γ s).1) (deriv γ t).1 t :=
        ((hγ_diff t).hasDerivAt).fst
      have h2 : HasDerivAt (fun s => (γ s).2) (deriv γ t).2 t :=
        ((hγ_diff t).hasDerivAt).snd
      have hg : HasDerivAt g (-v.2 * (deriv γ t).1 + v.1 * (deriv γ t).2) t :=
        (h1.const_mul (-v.2)).add (h2.const_mul v.1)
      rw [hg.deriv]
      have hdet := hall t₀ t
      dsimp only [v]
      linarith
    have hg_const : ∀ t : ℝ, g t = g 0 := fun t => is_const_of_deriv_eq_zero hg_diff hg_deriv t 0
    exact hline_contra (-v.2) v.1 (g 0) hv_ne hg_const

private lemma range_add_mem_nhds
    (γ : ℝ → ℝ × ℝ) (hγ : ContDiff ℝ (⊤ : WithTop ℕ∞) γ)
    {t₀ t₁ : ℝ}
    (hdet : (deriv γ t₀).1 * (deriv γ t₁).2 - (deriv γ t₀).2 * (deriv γ t₁).1 ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball (γ t₀ + γ t₁) r ⊆ Set.range (fun p : ℝ × ℝ => γ p.1 + γ p.2) := by
  let F : ℝ × ℝ → ℝ × ℝ := fun p => γ p.1 + γ p.2
  have hγ_sdiff : ∀ t : ℝ, HasStrictDerivAt γ (deriv γ t) t := fun t =>
    (hγ.contDiffAt.hasStrictDerivAt (by simp))
  have hF_sdiff : HasStrictFDerivAt F
      (((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv γ t₀)).comp
          (ContinuousLinearMap.fst ℝ ℝ ℝ)) +
       ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv γ t₁)).comp
          (ContinuousLinearMap.snd ℝ ℝ ℝ))) (t₀, t₁) := by
    have h1 : HasStrictFDerivAt (fun p : ℝ × ℝ => γ p.1)
        ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv γ t₀)).comp
          (ContinuousLinearMap.fst ℝ ℝ ℝ)) (t₀, t₁) :=
      (hγ_sdiff t₀).hasStrictFDerivAt.comp (t₀, t₁) (hasStrictFDerivAt_fst)
    have h2 : HasStrictFDerivAt (fun p : ℝ × ℝ => γ p.2)
        ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv γ t₁)).comp
          (ContinuousLinearMap.snd ℝ ℝ ℝ)) (t₀, t₁) :=
      (hγ_sdiff t₁).hasStrictFDerivAt.comp (t₀, t₁) (hasStrictFDerivAt_snd)
    exact h1.add h2
  set d₀ := deriv γ t₀
  set d₁ := deriv γ t₁
  set Δ := d₀.1 * d₁.2 - d₀.2 * d₁.1 with hΔ_def
  let e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
    { toFun := fun p => (p.1 * d₀.1 + p.2 * d₁.1, p.1 * d₀.2 + p.2 * d₁.2)
      map_add' := fun p q => by ext <;> simp <;> ring
      map_smul' := fun c p => by ext <;> simp <;> ring
      invFun := fun q => ((d₁.2 * q.1 - d₁.1 * q.2) / Δ, (-d₀.2 * q.1 + d₀.1 * q.2) / Δ)
      left_inv := fun p => by
        ext
        · dsimp only
          field_simp [hdet]
          rw [hΔ_def]; ring
        · dsimp only
          field_simp [hdet]
          rw [hΔ_def]; ring
      right_inv := fun q => by
        ext
        · dsimp only
          field_simp [hdet]
          rw [hΔ_def]; ring
        · dsimp only
          field_simp [hdet]
          rw [hΔ_def]; ring
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hL_eq :
      (((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) d₀).comp
          (ContinuousLinearMap.fst ℝ ℝ ℝ)) +
       ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) d₁).comp
          (ContinuousLinearMap.snd ℝ ℝ ℝ))) = (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) := by
    apply ContinuousLinearMap.ext
    rintro ⟨a, b⟩
    ext <;> simp [e]
  rw [hL_eq] at hF_sdiff
  have hmap : Filter.map F (𝓝 (t₀, t₁)) = 𝓝 (F (t₀, t₁)) :=
    hF_sdiff.map_nhds_eq_of_equiv
  have hrange_mem : Set.range F ∈ 𝓝 (F (t₀, t₁)) := by
    rw [← hmap]
    exact Filter.mem_map.mpr (Filter.univ_mem' fun p => Set.mem_range_self p)
  exact Metric.mem_nhds_iff.mp hrange_mem

private lemma addSubgroup_eq_top_of_ball_subset (G : AddSubgroup (ℝ × ℝ))
    {p : ℝ × ℝ} {r : ℝ} (hr : 0 < r) (hp : p ∈ G) (hball : Metric.ball p r ⊆ (G : Set (ℝ × ℝ))) :
    G = ⊤ := by
  ext x
  simp only [AddSubgroup.mem_top, iff_true]
  obtain ⟨N, hN⟩ := exists_nat_gt (‖x‖ / r)
  have hN_pos : 0 < N := by
    have : (0 : ℝ) < N := lt_of_le_of_lt (div_nonneg (norm_nonneg x) (le_of_lt hr)) hN
    exact_mod_cast this
  have hN_rpos : (0 : ℝ) < N := by positivity
  let y : ℝ × ℝ := ((N : ℝ)⁻¹) • x
  have hy_norm : ‖y‖ < r := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hN_rpos)), inv_mul_eq_div]
    exact (div_lt_iff₀ hN_rpos).mpr ((div_lt_iff₀ hr).mp hN |>.trans_eq (mul_comm _ _))
  have hpy_mem : p + y ∈ G := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact hy_norm
  have hy_mem : y ∈ G := by
    have := G.sub_mem hpy_mem hp
    simpa [add_sub_cancel_left] using this
  have hNx : N • y = x := by
    have hN0 : (N : ℝ) ≠ 0 := ne_of_gt hN_rpos
    ext <;> simp [y, nsmul_eq_mul] <;> field_simp
  rw [← hNx]
  exact G.nsmul_mem hy_mem N

end OMA.Mo317720Proof

theorem OMA.solution : type_of% @OMA.S_mo_317720.main := by
  intro G γ hγ hγ_per hH hG
  rcases hH with ⟨H, hH_cd, hH_per, hH_ne, hH0, hH1⟩
  have hγ_ne : ∀ t : ℝ, γ t ≠ 0 := fun t => by
    rw [← hH1 t]
    exact hH_ne 1 ⟨zero_le_one, le_rfl⟩ t
  have hnot_half := OMA.Mo317720Proof.not_half_plane_of_homotopic
    γ H hH_cd.continuousOn hH_per hH_ne hH0 hH1
  obtain ⟨t₀, t₁, hdet⟩ :=
    OMA.Mo317720Proof.exists_independent_derivs γ hγ hγ_ne hnot_half
  obtain ⟨r, hr, hball⟩ :=
    OMA.Mo317720Proof.range_add_mem_nhds γ hγ hdet
  have hsub : Metric.ball (γ t₀ + γ t₁) r ⊆ (G : Set (ℝ × ℝ)) := by
    intro y hy
    rcases hball hy with ⟨p, rfl⟩
    exact G.add_mem (hG p.1) (hG p.2)
  exact OMA.Mo317720Proof.addSubgroup_eq_top_of_ball_subset G hr (G.add_mem (hG t₀) (hG t₁)) hsub
