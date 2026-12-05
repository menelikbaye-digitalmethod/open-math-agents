import OMAStatements.S_mo_338817
import Mathlib

namespace OMA.P338817

open MeasureTheory Set OMA.S_mo_338817

lemma hasSum_exp (z : ℝ) : HasSum (fun n : ℕ => z ^ n / (n.factorial : ℝ)) (Real.exp z) := by
  have := NormedSpace.expSeries_div_hasSum_exp z
  rwa [← Real.exp_eq_exp_ℝ] at this

lemma weight_pos (a p y : ℝ) : 0 < weight a p y := by
  unfold weight; positivity

lemma weight_le (a p y : ℝ) (hp : 0 ≤ p) : weight a p y ≤ Real.exp (-a * y ^ 2) := by
  unfold weight
  have h1 : (1 + y ^ 2) ^ (-p) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [sq_nonneg y]) (by linarith)
  have h2 := Real.exp_pos (-a * y ^ 2)
  nlinarith

lemma weight_cont (a p : ℝ) : Continuous (weight a p) := by
  unfold weight
  exact (by fun_prop : Continuous fun y : ℝ => Real.exp (-a * y ^ 2)).mul
    ((by fun_prop : Continuous fun y : ℝ => 1 + y ^ 2).rpow_const
      (fun y => Or.inl (by positivity)))

lemma weight_abs (a p y : ℝ) : weight a p |y| = weight a p y := by
  unfold weight; rw [sq_abs]

lemma weight_neg (a p y : ℝ) : weight a p (-y) = weight a p y := by
  unfold weight; rw [neg_sq]

lemma moment (a p : ℝ) (k : ℕ) : ∫ y, y ^ k * weight a p y = coefficient a p k := by
  unfold coefficient scaledU
  simp only []
  rcases Nat.even_or_odd k with hk | hk
  · rw [hk.neg_one_pow]
    have h1 := integral_comp_abs (f := fun t => t ^ k * weight a p t)
    simp only [hk.pow_abs, weight_abs] at h1
    rw [h1]
    have h2 : ∫ y in Ioi (0 : ℝ), y ^ k * weight a p y =
        ∫ y in Ioi (0 : ℝ), y ^ (2 * (((k : ℝ) + 1) / 2) - 1) * Real.exp (-a * y ^ 2) *
          (1 + y ^ 2) ^ (((k : ℝ) + 1) / 2 + 1 - p - ((k : ℝ) + 1) / 2 - 1) := by
      refine setIntegral_congr_fun measurableSet_Ioi (fun y hy => ?_)
      have e1 : (2 * (((k : ℝ) + 1) / 2) - 1) = (k : ℝ) := by ring
      have e2 : (((k : ℝ) + 1) / 2 + 1 - p - ((k : ℝ) + 1) / 2 - 1) = -p := by ring
      rw [e1, e2, Real.rpow_natCast]
      unfold weight; ring
    rw [h2]; ring
  · rw [hk.neg_one_pow]
    have h1 : ∫ y, (-y) ^ k * weight a p (-y) = ∫ y, y ^ k * weight a p y :=
      integral_neg_eq_self (fun y => y ^ k * weight a p y) volume
    have h2 : (fun y : ℝ => (-y) ^ k * weight a p (-y)) = fun y => -(y ^ k * weight a p y) := by
      funext y; rw [hk.neg_pow, weight_neg]; ring
    rw [h2, integral_neg] at h1
    have h3 : ∫ y, y ^ k * weight a p y = 0 := by linarith
    rw [h3]; ring

lemma int_bound (a p b : ℝ) (ha : 0 < a) (hp : 0 ≤ p) (r : ℕ)
    (hr : Integrable (fun y : ℝ => |y| ^ r * Real.exp (-(a / 2) * y ^ 2))) :
    Integrable (fun y : ℝ => |y| ^ r * Real.exp |b * y| * weight a p y) := by
  have hc := weight_cont a p
  refine Integrable.mono' (hr.const_mul (Real.exp (b ^ 2 / (2 * a)))) (by fun_prop) ?_
  refine ae_of_all _ (fun y => ?_)
  have hw := weight_pos a p y
  rw [Real.norm_of_nonneg (by positivity)]
  have hle := weight_le a p y hp
  have key : |b * y| - a * y ^ 2 ≤ b ^ 2 / (2 * a) + (-(a / 2) * y ^ 2) := by
    rw [← sub_nonneg]
    have : b ^ 2 / (2 * a) + (-(a / 2) * y ^ 2) - (|b * y| - a * y ^ 2)
        = (a * |y| - |b|) ^ 2 / (2 * a) := by
      rw [abs_mul, ← sq_abs b, ← sq_abs y]
      field_simp
      ring
    rw [this]; positivity
  have h3 : Real.exp |b * y| * weight a p y ≤ Real.exp (b ^ 2 / (2 * a)) * Real.exp (-(a / 2) * y ^ 2) := by
    calc Real.exp |b * y| * weight a p y ≤ Real.exp |b * y| * Real.exp (-a * y ^ 2) :=
          mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
      _ = Real.exp (|b * y| - a * y ^ 2) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (b ^ 2 / (2 * a) + (-(a / 2) * y ^ 2)) := Real.exp_le_exp.2 key
      _ = _ := Real.exp_add _ _
  have h4 : 0 ≤ |y| ^ r := by positivity
  calc |y| ^ r * Real.exp |b * y| * weight a p y = |y| ^ r * (Real.exp |b * y| * weight a p y) := by ring
    _ ≤ |y| ^ r * (Real.exp (b ^ 2 / (2 * a)) * Real.exp (-(a / 2) * y ^ 2)) :=
        mul_le_mul_of_nonneg_left h3 h4
    _ = _ := by ring

lemma key (a p b : ℝ) (ha : 0 < a) (hp : 0 ≤ p) (r : ℕ)
    (hr : Integrable (fun y : ℝ => |y| ^ r * Real.exp (-(a / 2) * y ^ 2))) :
    HasSum (terms a p b r) (∫ y, y ^ r * (weight a p y * Real.exp (b * y))) := by
  have hF : ∀ n, terms a p b r n =
      ∫ y, y ^ r * ((b * y) ^ n / (n.factorial : ℝ)) * weight a p y := by
    intro n
    unfold terms
    rw [← moment, ← integral_const_mul]
    congr 1; funext y; rw [mul_pow, pow_add]; ring
  rw [show terms a p b r = fun n => ∫ y, y ^ r * ((b * y) ^ n / (n.factorial : ℝ)) * weight a p y
    from funext hF]
  have hc := weight_cont a p
  have hsum : ∀ y : ℝ, HasSum (fun n : ℕ => |y| ^ r * (|b * y| ^ n / (n.factorial : ℝ)) * weight a p y)
      (|y| ^ r * Real.exp |b * y| * weight a p y) :=
    fun y => ((hasSum_exp |b * y|).mul_left (|y| ^ r)).mul_right (weight a p y)
  refine hasSum_integral_of_dominated_convergence
    (fun n y => |y| ^ r * (|b * y| ^ n / (n.factorial : ℝ)) * weight a p y) ?_ ?_ ?_ ?_ ?_
  · intro n; exact Continuous.aestronglyMeasurable (by fun_prop)
  · intro n
    refine ae_of_all _ (fun y => ?_)
    have hw := weight_pos a p y
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_pow, abs_pow, abs_of_pos hw,
      abs_of_pos (by positivity : (0 : ℝ) < (n.factorial : ℝ))]
  · exact ae_of_all _ (fun y => (hsum y).summable)
  · have : (fun y : ℝ => ∑' n : ℕ, |y| ^ r * (|b * y| ^ n / (n.factorial : ℝ)) * weight a p y)
        = fun y => |y| ^ r * Real.exp |b * y| * weight a p y := funext (fun y => (hsum y).tsum_eq)
    rw [this]
    exact int_bound a p b ha hp r hr
  · refine ae_of_all _ (fun y => ?_)
    have := ((hasSum_exp (b * y)).mul_left (y ^ r)).mul_right (weight a p y)
    rwa [show y ^ r * (weight a p y * Real.exp (b * y)) = y ^ r * Real.exp (b * y) * weight a p y
      by ring]

lemma hr0 (a : ℝ) (ha : 0 < a) : Integrable (fun y : ℝ => |y| ^ 0 * Real.exp (-(a / 2) * y ^ 2)) := by
  simp only [pow_zero, one_mul]
  exact integrable_exp_neg_mul_sq (by positivity)

lemma hr1 (a : ℝ) (ha : 0 < a) : Integrable (fun y : ℝ => |y| ^ 1 * Real.exp (-(a / 2) * y ^ 2)) := by
  have := (integrable_mul_exp_neg_mul_sq (b := a / 2) (by positivity)).norm
  refine this.congr (ae_of_all _ (fun y => ?_))
  simp only [Real.norm_eq_abs, abs_mul, pow_one, abs_of_pos (Real.exp_pos _)]

lemma main' (x s a p b : ℝ) (ha : 0 < a) (hp : 0 ≤ p) :
    0 < ∫ y, weight a p y * Real.exp (b * y) ∧
    Summable (terms a p b 0) ∧ Summable (terms a p b 1) ∧
    x + s * ((∫ y, y * (weight a p y * Real.exp (b * y))) / ∫ y, weight a p y * Real.exp (b * y)) =
    x + s * ((∑' n, terms a p b 1 n) / ∑' n, terms a p b 0 n) := by
  have k0 := key a p b ha hp 0 (hr0 a ha)
  have k1 := key a p b ha hp 1 (hr1 a ha)
  simp only [pow_zero, one_mul, pow_one] at k0 k1
  refine ⟨?_, k0.summable, k1.summable, by rw [k0.tsum_eq, k1.tsum_eq]⟩
  have hc := weight_cont a p
  have hi := int_bound a p b ha hp 0 (hr0 a ha)
  have hint : Integrable (fun y => weight a p y * Real.exp (b * y)) := by
    refine hi.mono' (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ (fun y => ?_))
    have hw := weight_pos a p y
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hw, abs_of_pos (Real.exp_pos _), pow_zero, one_mul,
      mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (le_abs_self _)) hw.le
  rw [integral_pos_iff_support_of_nonneg (fun y => (mul_pos (weight_pos a p y) (Real.exp_pos _)).le) hint]
  have : Function.support (fun y => weight a p y * Real.exp (b * y)) = univ := by
    ext y; simp only [Function.mem_support, mem_univ, iff_true]
    exact (mul_pos (weight_pos a p y) (Real.exp_pos _)).ne'
  rw [this]; simp

end OMA.P338817

theorem OMA.solution : type_of% @OMA.S_mo_338817.main := by
  intro x m τ σ ν hτ hσ hν
  have hs : 0 < Real.sqrt ν * σ := mul_pos (Real.sqrt_pos.2 hν) hσ
  exact OMA.P338817.main' x _ _ _ _ (by positivity) (by linarith)
