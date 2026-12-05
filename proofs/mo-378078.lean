import OMAStatements.S_mo_378078
import Mathlib

/-! A Fourier–Gram proof of the fractional Brownian covariance formula.
The Fourier representation is suggested in MathOverflow answer 452765. Strictness
follows from linear independence of the distinct characters at the observation times and zero. -/

open MeasureTheory Set Real Filter
open scoped BigOperators

namespace FractionalCovariance

private noncomputable def kernel (a u x : ℝ) : ℝ :=
  (1 - cos (u*x)) * x ^ (-1-a)

private theorem kernel_int {a : ℝ} (ha : 0 < a) (hb : a < 2) (u : ℝ) :
    IntegrableOn (kernel a u) (Ioi 0) := by
  have meas : Measurable (kernel a u) := by unfold kernel; fun_prop
  have small : IntegrableOn (kernel a u) (Ioo 0 1) := by
    have major := ((intervalIntegral.integrableOn_Ioo_rpow_iff (s := 1-a) zero_lt_one).2
      (by linarith)).const_mul (u^2)
    apply major.mono' meas.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx
    have hx' : 0 < x := hx.1
    have he : x ^ (1-a) = x ^ (2:ℕ) * x ^ (-1-a) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hx']; congr 1; norm_num; ring
    rw [he, kernel, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sub_nonneg.mpr (cos_le_one _)) (Real.rpow_nonneg hx'.le _))]
    have hc := Real.one_sub_sq_div_two_le_cos (x := u*x)
    calc (1-cos (u*x)) * _ ≤ (u*x)^2 * x^(-1-a) :=
           mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (u*x)]) (Real.rpow_nonneg hx'.le _)
         _ = _ := by ring
  have large : IntegrableOn (kernel a u) (Ioi 1) := by
    apply ((integrableOn_Ioi_rpow_of_lt (by linarith : -1-a < -1) zero_lt_one).const_mul 2).mono' meas.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
    have hx' : 0 ≤ x := le_trans zero_le_one hx.le
    rw [kernel, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sub_nonneg.mpr (cos_le_one _)) (Real.rpow_nonneg hx' _))]
    exact mul_le_mul_of_nonneg_right (by linarith [neg_one_le_cos (u*x)]) (Real.rpow_nonneg hx' _)
  have left : IntegrableOn (kernel a u) (Ioc 0 1) := by
    rwa [integrableOn_Ioc_iff_integrableOn_Ioo]
  simpa using left.union large

private theorem kernel_scale {a : ℝ} (ha : 0 < a) (u : ℝ) :
    (∫ x in Ioi 0, kernel a u x) = |u| ^ a * ∫ x in Ioi 0, kernel a 1 x := by
  rcases eq_or_ne u 0 with rfl | hn
  · simp [kernel, Real.zero_rpow ha.ne']
  have hp := abs_pos.mpr hn
  have eqk (x : ℝ) (hx : 0 < x) : kernel a u x =
      |u| ^ (1+a) * kernel a 1 (|u| * x) := by
    have he : cos (|u| * x) = cos (u*x) := by
      rcases le_or_gt 0 u with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg h, neg_mul, Real.cos_neg]
    simp only [kernel, one_mul, he, Real.mul_rpow hp.le hx.le]
    rw [show -1-a = -(1+a) by ring, Real.rpow_neg hp.le]
    field_simp
  rw [setIntegral_congr_fun measurableSet_Ioi eqk, integral_const_mul,
    integral_comp_mul_left_Ioi (kernel a 1) 0 hp, mul_zero, smul_eq_mul,
    Real.rpow_add hp, Real.rpow_one]
  field_simp

private noncomputable def form {n : ℕ} (t c : Fin n → ℝ) (a x : ℝ) : ℝ :=
  ∑ i, c i * ∑ j, c j * (kernel a (t i) x + kernel a (t j) x - kernel a (t i-t j) x)

private theorem form_integrable {n : ℕ} (t c : Fin n → ℝ) {a : ℝ} (ha : 0<a) (hb : a<2) :
    IntegrableOn (form t c a) (Ioi 0) := by
  apply integrable_finsetSum
  intro i _
  apply Integrable.const_mul
  apply integrable_finsetSum
  intro j _
  exact (((kernel_int ha hb (t i)).add (kernel_int ha hb (t j))).sub
    (kernel_int ha hb (t i-t j))).const_mul (c j)

private theorem integral_form {n : ℕ} (t c : Fin n → ℝ) {a : ℝ} (ha : 0<a) (hb : a<2)
    (ht : ∀ i, 0 < t i) :
    (∫ x in Ioi 0, form t c a x) =
    (∫ x in Ioi 0, kernel a 1 x) *
      ∑ i, c i * ∑ j, c j * (t i^a + t j^a - |t i-t j| ^ a) := by
  have term (i j : Fin n) : IntegrableOn (fun x => c j * (kernel a (t i) x + kernel a (t j) x - kernel a (t i-t j) x)) (Ioi 0) := (((kernel_int ha hb (t i)).add (kernel_int ha hb (t j))).sub
    (kernel_int ha hb (t i-t j))).const_mul (c j)
  simp only [form]
  rw [integral_finsetSum Finset.univ (fun i _ => (integrable_finsetSum Finset.univ (fun j _ => term i j)).const_mul (c i)),
    Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  rw [integral_const_mul, integral_finsetSum Finset.univ (fun j _ => term i j), mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro j _
  have addInt : IntegrableOn (fun x => kernel a (t i) x + kernel a (t j) x) (Ioi 0) :=
    (kernel_int ha hb _).add (kernel_int ha hb _)
  rw [integral_const_mul, integral_sub addInt (kernel_int ha hb (t i-t j)),
    integral_add (kernel_int ha hb (t i)) (kernel_int ha hb (t j))]
  rw [kernel_scale ha (t i), kernel_scale ha (t j), kernel_scale ha (t i-t j),
    abs_of_pos (ht i), abs_of_pos (ht j)]
  ring

private theorem gram {n : ℕ} (t c : Fin n → ℝ) (a x : ℝ) :
    form t c a x = ((∑ i, c i * (cos (t i*x)-1))^2 +
      (∑ i, c i * sin (t i*x))^2) * x^(-1-a) := by
  simp only [form, kernel, sub_mul, Real.cos_sub, sq, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  ring

private noncomputable def wave (u : ℝ) : Multiplicative ℝ →* ℂ where
  toFun x := Complex.exp (((u * x.toAdd : ℝ) : ℂ) * Complex.I)
  map_one' := by simp
  map_mul' x y := by simp [mul_add, add_mul, Complex.exp_add]

private theorem wave_inj : Function.Injective wave := by
  intro u v he
  by_contra h
  let x := Real.pi / (u-v)
  have hh := DFunLike.congr_fun he (Multiplicative.ofAdd x)
  change Complex.exp (((u*x : ℝ):ℂ) * Complex.I) =
    Complex.exp (((v*x : ℝ):ℂ) * Complex.I) at hh
  have hd : u*x-v*x = Real.pi := by dsimp [x]; field_simp
  have eq : Complex.exp ((Real.pi : ℂ) * Complex.I) = 1 := by
    rw [← hd, Complex.ofReal_sub, sub_mul, Complex.exp_sub, hh, div_self (Complex.exp_ne_zero _)]
  rw [Complex.exp_pi_mul_I] at eq
  norm_num at eq

private theorem waves_unique {n : ℕ} (t c : Fin n → ℝ) (ht : StrictMono t)
    (hp : ∀ i, 0 < t i)
    (hcos : ∀ x : ℝ, (∑ i, c i * (cos (t i * x)-1)) = 0)
    (hsin : ∀ x : ℝ, (∑ i, c i * sin (t i * x)) = 0) : c = 0 := by
  classical
  let u : Option (Fin n) → ℝ := Option.elim' 0 t
  have hi : Function.Injective u := by
    intro i j hij
    cases i with
    | none =>
      cases j with
      | none => rfl
      | some j => exact False.elim ((hp j).ne' (show t j = 0 from hij.symm))
    | some i =>
      cases j with
      | none => exact False.elim ((hp i).ne' (show t i = 0 from hij))
      | some j => exact congrArg some (ht.injective hij)
  let b : Option (Fin n) → ℂ := Option.elim' (-(∑ i, (c i : ℂ))) (fun i => (c i : ℂ))
  have ind := (linearIndependent_monoidHom (Multiplicative ℝ) ℂ).comp (wave ∘ u) (wave_inj.comp hi)
  have hz : ∑ i, b i • (⇑(wave (u i)) : Multiplicative ℝ → ℂ) = 0 := by
    ext1 x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Fintype.sum_option]
    change -(∑ i, (c i : ℂ)) * Complex.exp (((0 * x.toAdd : ℝ):ℂ)*Complex.I) +
      ∑ i, (c i : ℂ) * Complex.exp (((t i*x.toAdd : ℝ):ℂ)*Complex.I) = 0
    simp only [zero_mul, Complex.ofReal_zero, Complex.exp_zero, mul_one]
    apply Complex.ext
    · have hc := hcos x.toAdd
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib] at hc
      simpa [-Complex.ofReal_mul, Complex.add_re, Complex.neg_re, Complex.re_sum, Complex.mul_re,
        Complex.exp_ofReal_mul_I_re] using (show -(∑ i, c i) + ∑ i, c i * cos (t i*x.toAdd) = 0 by linarith)
    · simp [-Complex.ofReal_mul, Complex.add_im, Complex.neg_im, Complex.im_sum, Complex.mul_im,
        Complex.exp_ofReal_mul_I_im, hsin x.toAdd]
  have hb := Fintype.linearIndependent_iff.mp ind b hz
  funext i
  exact_mod_cast (show (c i : ℂ) = 0 from hb (some i))

private theorem integral_form_pos {n : ℕ} (t c : Fin n → ℝ) {a : ℝ}
    (ha : 0<a) (hb : a<2) (ht : StrictMono t) (hp : ∀ i, 0<t i) (hc : c ≠ 0) :
    0 < ∫ x in Ioi 0, form t c a x := by
  have nn : 0 ≤ᵐ[volume.restrict (Ioi 0)] form t c a := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
    rw [Pi.zero_apply, gram]
    exact mul_nonneg (by positivity) (Real.rpow_nonneg (le_of_lt hx) _)
  by_contra! h
  have hz := (integral_eq_zero_iff_of_nonneg_ae nn (form_integrable t c ha hb)).mp
    (le_antisymm h (integral_nonneg_of_ae nn))
  have hcont : ContinuousOn (form t c a) (Ioi 0) := by
    unfold form
    apply continuousOn_finsetSum; intro i _
    apply continuousOn_const.mul
    apply continuousOn_finsetSum; intro j _
    apply continuousOn_const.mul
    have cont (u : ℝ) : ContinuousOn (kernel a u) (Ioi 0) := by
      intro x hx
      unfold kernel
      apply ContinuousAt.continuousWithinAt
      exact (continuousAt_const.sub (Real.continuous_cos.continuousAt.comp (continuousAt_const.mul continuousAt_id))).mul
        (continuousAt_id.rpow_const (Or.inl (show 0<x from hx).ne'))
    exact ((cont _).add (cont _)).sub (cont _)
  have point := Measure.eqOn_open_of_ae_eq hz isOpen_Ioi hcont continuousOn_const
  have both (x : ℝ) (hx : 0 < x) :
      (∑ i, c i * (cos (t i*x)-1)) = 0 ∧ (∑ i, c i * sin (t i*x)) = 0 := by
    have hh := point hx
    rw [gram] at hh
    have sumz := (mul_eq_zero.mp hh).resolve_right (Real.rpow_pos_of_pos hx _).ne'
    constructor <;> nlinarith [sq_nonneg (∑ i, c i * (cos (t i*x)-1)),
      sq_nonneg (∑ i, c i * sin (t i*x))]
  apply hc
  apply waves_unique t c ht hp
  · intro x
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · simpa only [mul_neg, Real.cos_neg] using (both (-x) (neg_pos.mpr hx)).1
    · simp
    · exact (both x hx).1
  · intro x
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · simpa only [mul_neg, Real.sin_neg, Finset.sum_neg_distrib, neg_eq_zero] using
        (both (-x) (neg_pos.mpr hx)).2
    · simp
    · exact (both x hx).2


end FractionalCovariance

open OMA.S_mo_378078 FractionalCovariance

theorem OMA.solution : type_of% @OMA.S_mo_378078.main := by
  intro n t h hp ht hh hh'
  have sym : (fbmMatrix t h).IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, fbmMatrix, Matrix.of_apply, star_trivial]
    rw [abs_sub_comm (t j) (t i)]
    ring
  rcases eq_or_lt_of_le hh' with rfl | hlt
  · refine ⟨Matrix.PosSemidef.of_dotProduct_mulVec_nonneg sym (fun c => ?_), by simp⟩
    have ent (i j : Fin n) : fbmMatrix t 1 i j = 2 * t i * t j := by
      simp only [fbmMatrix, Matrix.of_apply, mul_one, Real.rpow_two, sq_abs]; ring
    simp only [dotProduct, Matrix.mulVec, ent, Pi.star_apply, star_trivial]
    have eq : (∑ i, c i * ∑ j, 2 * t i * t j * c j) = 2 * (∑ i, c i * t i)^2 := by
      simp only [sq, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      ring
    rw [eq]
    positivity
  · have ha : 0 < 2*h := by positivity
    have hb : 2*h < 2 := by linarith
    have pd : (fbmMatrix t h).PosDef := by
      apply Matrix.PosDef.of_dotProduct_mulVec_pos sym
      intro c hc
      have pos := integral_form_pos t c ha hb ht hp hc
      rw [integral_form t c ha hb hp] at pos
      have kpos : 0 ≤ ∫ x in Ioi 0, kernel (2*h) 1 x := by
        apply setIntegral_nonneg measurableSet_Ioi
        intro x hx
        exact mul_nonneg (sub_nonneg.mpr (cos_le_one _)) (Real.rpow_nonneg (le_of_lt hx) _)
      have qpos := pos_of_mul_pos_right pos kpos
      simpa only [dotProduct, Matrix.mulVec, fbmMatrix, Matrix.of_apply, Pi.star_apply,
        star_trivial, mul_comm] using qpos
    exact ⟨pd.posSemidef, fun _ => pd⟩

