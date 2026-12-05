import OMAStatements.S_mo_432479
import Mathlib

/-!
# The coefficient formula for the rational line integral

Credit: @parton69

Regularize each simple fraction by subtracting its common first-order
term `x/(1+x²)`. Its integral is constant in each open half-plane of pole
locations. Higher-order fractions have primitives vanishing at both ends.
The two regularizations cancel because the original fraction has a
numerator at least two degrees below its denominator.
-/

namespace RationalLineIntegral

open OMA.S_mo_432479

open MeasureTheory Filter Set
open scoped Topology

private noncomputable def pole (z : ℂ) (x : ℝ) : ℂ := (x : ℂ) - z

private theorem im_abs_le_pole (z : ℂ) (x : ℝ) : |z.im| ≤ ‖pole z x‖ := by
  simpa [pole] using Complex.abs_im_le_norm (pole z x)

private theorem pole_ne {z : ℂ} (hz : z.im ≠ 0) (x : ℝ) : pole z x ≠ 0 := by
  exact norm_pos_iff.mp ((abs_pos.mpr hz).trans_le (im_abs_le_pole z x))

private theorem real_abs_le_pole_add (z : ℂ) (x : ℝ) : |x| ≤ ‖pole z x‖ + ‖z‖ := by
  have h := norm_add_le (pole z x) z
  simpa [pole, Complex.norm_real, Real.norm_eq_abs] using h

private theorem pole_inv_sq_bound {z : ℂ} {m R : ℝ} (hm : 0 < m)
    (hmz : m ≤ |z.im|) (hR : ‖z‖ ≤ R) (x : ℝ) :
    ‖(pole z x)⁻¹ ^ 2‖ ≤ (2 + (1 + 2 * R ^ 2) / m ^ 2) * (1 + x ^ 2)⁻¹ := by
  have hp := hm.trans_le (hmz.trans (im_abs_le_pole z x))
  have hR₀ := (norm_nonneg z).trans hR
  have htri := (real_abs_le_pole_add z x).trans (add_le_add_right hR _)
  have hs : x ^ 2 ≤ 2 * ‖pole z x‖ ^ 2 + 2 * R ^ 2 := by
    have H := pow_le_pow_left₀ (abs_nonneg x) htri 2
    rw [sq_abs] at H
    nlinarith only [H, sq_nonneg (‖pole z x‖ - R)]
  have h₁ : 1 + 2 * R ^ 2 ≤ (1 + 2 * R ^ 2) / m ^ 2 * ‖pole z x‖ ^ 2 := by
    have h := pow_le_pow_left₀ hm.le (hmz.trans (im_abs_le_pole z x)) 2
    have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ (1 + 2 * R ^ 2) / m ^ 2 by positivity)
    rwa [div_mul_cancel₀ _ (pow_ne_zero _ hm.ne')] at h'
  rw [norm_pow, norm_inv, inv_pow, ← div_eq_mul_inv, ← one_div (‖pole z x‖ ^ 2)]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  nlinarith only [hs, h₁]

private theorem pole_power_integrable {z : ℂ} (hz : z.im ≠ 0) (k : ℕ) :
    Integrable (fun x => (pole z x)⁻¹ ^ (k + 2)) := by
  let m := |z.im|
  have hm : 0 < m := abs_pos.mpr hz
  let C := 2 + (1 + 2 * ‖z‖ ^ 2) / m ^ 2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have H : Continuous (fun x => pole z x) := by unfold pole; fun_prop
  have Hi : Continuous (fun x => (pole z x)⁻¹ ^ (k + 2)) := (H.inv₀ (pole_ne hz)).pow _
  refine (_root_.integrable_inv_one_add_sq.const_mul (m⁻¹ ^ k * C)).mono'
    Hi.measurable.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  change ‖(pole z x)⁻¹ ^ (k + 2)‖ ≤ (m⁻¹ ^ k * C) * (1 + x ^ 2)⁻¹
  rw [pow_add, norm_mul, norm_pow _ k, norm_inv]
  have h := pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _))
    (inv_anti₀ hm (im_abs_le_pole z x)) k
  have := mul_le_mul h (pole_inv_sq_bound hm le_rfl le_rfl x) (norm_nonneg _)
    (show 0 ≤ m⁻¹ ^ k by positivity)
  simpa only [C, mul_assoc] using this

private theorem pole_inverse_tendsto {z : ℂ} {L : Filter ℝ}
    (hL : Tendsto (fun x : ℝ => |x|) L atTop) : Tendsto (fun x => (pole z x)⁻¹) L (𝓝 0) := by
  have h : Tendsto (fun x => ‖pole z x‖) L atTop := by
    apply tendsto_atTop.2
    intro M
    filter_upwards [tendsto_atTop.1 hL (M + ‖z‖)] with x hx
    linarith [real_abs_le_pole_add z x]
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [norm_inv, Function.comp_def] using tendsto_inv_atTop_zero.comp h

private theorem integral_pole_power {z : ℂ} (hz : z.im ≠ 0) (k : ℕ) :
    (∫ x, (pole z x)⁻¹ ^ (k + 2)) = 0 := by
  let F : ℝ → ℂ := fun x => -((k : ℂ) + 1)⁻¹ * (pole z x)⁻¹ ^ (k + 1)
  have hderiv (x : ℝ) : HasDerivAt F ((pole z x)⁻¹ ^ (k + 2)) x := by
    have h₁ := ((hasDerivAt_id (x : ℂ)).sub_const z).inv (pole_ne hz x)
    have h₂ := ((h₁.pow (k + 1)).const_mul (-((k : ℂ) + 1)⁻¹)).comp_ofReal
    have hk : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    convert h₂ using 1
    · rfl
    · simp only [pole, id_eq, Pi.inv_apply, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
      rw [pow_add, inv_pow _ 2, div_eq_mul_inv]
      linear_combination
        -((((↑x : ℂ) - z)⁻¹ ^ k) * (((↑x : ℂ) - z) ^ 2)⁻¹) * (inv_mul_cancel₀ hk)
  have h_top_abs : Tendsto (fun x : ℝ => |x|) atTop atTop := by
    apply tendsto_atTop.2
    intro M
    filter_upwards [eventually_ge_atTop M] with x hx
    exact hx.trans (le_abs_self x)
  have h_bot_abs : Tendsto (fun x : ℝ => |x|) atBot atTop := by
    apply tendsto_atTop.2
    intro M
    filter_upwards [eventually_le_atBot (-M)] with x hx
    exact (by linarith : M ≤ -x).trans (neg_le_abs x)
  have htop : Tendsto F atTop (𝓝 0) := by
    simpa [F] using ((pole_inverse_tendsto (z := z) h_top_abs).pow (k + 1)).const_mul
      (-((k : ℂ) + 1)⁻¹)
  have hbot : Tendsto F atBot (𝓝 0) := by
    simpa [F] using ((pole_inverse_tendsto (z := z) h_bot_abs).pow (k + 1)).const_mul
      (-((k : ℂ) + 1)⁻¹)
  simpa using integral_of_hasDerivAt_of_tendsto hderiv (pole_power_integrable hz k) hbot htop

private noncomputable def simplePole (z : ℂ) (x : ℝ) : ℂ :=
  (pole z x)⁻¹ - (x : ℂ) / (1 + (x : ℂ) ^ 2)

private theorem real_den_ne (x : ℝ) : (1 : ℂ) + (x : ℂ) ^ 2 ≠ 0 := by
  have h : (0 : ℝ) < 1 + x ^ 2 := by positivity
  exact_mod_cast h.ne'

private theorem simplePole_integrable {z : ℂ} (hz : z.im ≠ 0) : Integrable (simplePole z) := by
  let C := ‖z‖ + (1 + ‖z‖ ^ 2) / |z.im|
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hc : Continuous (simplePole z) := by
    unfold simplePole
    exact ((show Continuous (pole z) by unfold pole; fun_prop).inv₀ (pole_ne hz)).sub
      ((by fun_prop : Continuous (fun x : ℝ => (x : ℂ))).div (by fun_prop) real_den_ne)
  refine (_root_.integrable_inv_one_add_sq.const_mul C).mono' hc.measurable.aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  have heq : simplePole z x = (1 + (x : ℂ) * z) / (pole z x * (1 + (x : ℂ) ^ 2)) := by
    unfold simplePole pole
    field_simp [pole_ne hz x, real_den_ne x, show (x : ℂ) - z ≠ 0 from pole_ne hz x]
    ring
  have hnum : ‖1 + (x : ℂ) * z‖ ≤ C * ‖pole z x‖ := by
    calc
      _ ≤ ‖(1 : ℂ)‖ + ‖(x : ℂ) * z‖ := norm_add_le _ _
      _ = 1 + |x| * ‖z‖ := by rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ 1 + (‖pole z x‖ + ‖z‖) * ‖z‖ :=
        add_le_add_right (mul_le_mul_of_nonneg_right (real_abs_le_pole_add z x) (norm_nonneg _)) _
      _ ≤ _ := by
        unfold C
        have hs := mul_le_mul_of_nonneg_left (im_abs_le_pole z x)
          (show 0 ≤ (1 + ‖z‖ ^ 2) / |z.im| by positivity)
        rw [div_mul_cancel₀ _ (abs_pos.mpr hz).ne'] at hs
        linarith only [hs]
  have hpn : 0 < ‖pole z x‖ := norm_pos_iff.mpr (pole_ne hz x)
  have hd : ‖(1 : ℂ) + (x : ℂ) ^ 2‖ = 1 + x ^ 2 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_add,
      Complex.norm_of_nonneg (by positivity)]
  rw [heq, norm_div, norm_mul, hd, ← div_div, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right ((div_le_iff₀ hpn).mpr hnum) (by positivity)

private noncomputable def simplePoleIntegral (z : ℂ) : ℂ := ∫ x, simplePole z x

private theorem simplePoleIntegral_deriv {z : ℂ} (hz : z.im ≠ 0) : HasDerivAt simplePoleIntegral 0 z := by
  let m := |z.im| / 2
  let R := ‖z‖ + m
  let C := 2 + (1 + 2 * R ^ 2) / m ^ 2
  have hm : 0 < m := half_pos (abs_pos.mpr hz)
  have h_ball (w : ℂ) (hw : w ∈ Metric.ball z m) : m ≤ |w.im| ∧ ‖w‖ ≤ R := by
    have hd : ‖w - z‖ < m := by simpa [dist_eq_norm] using hw
    have hdiff : |w.im - z.im| < m := by
      simpa only [Complex.sub_im] using (Complex.abs_im_le_norm (w - z)).trans_lt hd
    constructor
    · have htri := abs_add_le (z.im - w.im) w.im
      rw [sub_add_cancel, abs_sub_comm] at htri
      dsimp [m] at hdiff ⊢
      linarith
    · have htri := norm_add_le (w - z) z
      rw [sub_add_cancel] at htri
      dsimp [R]
      linarith
  have h_nozero (w : ℂ) (hw : w ∈ Metric.ball z m) : w.im ≠ 0 := by
    exact abs_pos.mp (hm.trans_le (h_ball w hw).1)
  have hf (w : ℂ) (hw : w ∈ Metric.ball z m) (x : ℝ) :
      HasDerivAt (fun v => simplePole v x) ((pole w x)⁻¹ ^ 2) w := by
    have h := ((hasDerivAt_id w).const_sub (x : ℂ)).inv (pole_ne (h_nozero w hw) x)
    simpa [simplePole, pole, inv_pow, one_div] using
      h.sub_const ((x : ℂ) / (1 + (x : ℂ) ^ 2))
  have hnear : ∀ᶠ w in 𝓝 z, w ∈ Metric.ball z m := Metric.ball_mem_nhds z hm
  have hD := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := simplePole) (F' := fun w x => (pole w x)⁻¹ ^ 2) (bound := fun x => C * (1 + x ^ 2)⁻¹)
    (Metric.ball_mem_nhds z hm) (hnear.mono fun w hw =>
      (simplePole_integrable (h_nozero w hw)).aestronglyMeasurable)
    (simplePole_integrable hz) (by simpa using (pole_power_integrable hz 0).aestronglyMeasurable)
    (Eventually.of_forall fun x w hw => pole_inv_sq_bound hm (h_ball w hw).1 (h_ball w hw).2 x)
    (_root_.integrable_inv_one_add_sq.const_mul C)
    (Eventually.of_forall fun x w hw => hf w hw x)).2
  have hzero : (∫ x, (pole z x)⁻¹ ^ 2) = 0 := by simpa using integral_pole_power hz 0
  rwa [hzero] at hD

private theorem simplePole_integral_reference (z : ℂ) (hz : z = Complex.I ∨ z = -Complex.I) :
    simplePoleIntegral z = z * (Real.pi : ℂ) := by
  have h (x : ℝ) : simplePole z x = z * (((1 + x ^ 2)⁻¹ : ℝ) : ℂ) := by
    have hzi : z.im ≠ 0 := by rcases hz with h | h <;> simp [h]
    have hsq : z ^ 2 = -1 := by rcases hz with h | h <;> simp [h, Complex.I_sq]
    unfold simplePole pole
    push_cast
    field_simp [real_den_ne x, show (x : ℂ) - z ≠ 0 from pole_ne hzi x]
    linear_combination hsq
  unfold simplePoleIntegral
  simp_rw [h]
  rw [integral_const_mul, integral_complex_ofReal, _root_.integral_univ_inv_one_add_sq]

private theorem integral_simplePole {z : ℂ} (hz : z.im ≠ 0) :
    simplePoleIntegral z = (if 0 < z.im then Complex.I else -Complex.I) * (Real.pi : ℂ) := by
  split_ifs with hp
  · let U : Set ℂ := {w | 0 < w.im}
    have h_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
    have h_conn : IsPreconnected U := (convex_halfSpace_gt Complex.imCLM.isLinear 0).isPreconnected
    have hderiv (w) (hw : w ∈ U) : HasDerivAt simplePoleIntegral 0 w :=
      simplePoleIntegral_deriv (show 0 < w.im from hw).ne'
    have he := h_open.is_const_of_deriv_eq_zero h_conn
      (fun w hw => (hderiv w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => (hderiv w hw).deriv) hp (show Complex.I ∈ U by simp [U])
    exact he.trans (simplePole_integral_reference _ (Or.inl rfl))
  · let U : Set ℂ := {w | w.im < 0}
    have h_open : IsOpen U := isOpen_lt Complex.continuous_im continuous_const
    have h_conn : IsPreconnected U := (convex_halfSpace_lt Complex.imCLM.isLinear 0).isPreconnected
    have hderiv (w) (hw : w ∈ U) : HasDerivAt simplePoleIntegral 0 w :=
      simplePoleIntegral_deriv (show w.im < 0 from hw).ne
    have he := h_open.is_const_of_deriv_eq_zero h_conn
      (fun w hw => (hderiv w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => (hderiv w hw).deriv) (lt_of_le_of_ne (le_of_not_gt hp) hz)
      (show -Complex.I ∈ U by simp [U])
    exact he.trans (simplePole_integral_reference _ (Or.inr rfl))


open Polynomial
open scoped BigOperators

set_option maxHeartbeats 800000 in
private theorem proper_fraction_expansion {p q : ℂ[X]} (hq : q.Monic)
    (hp : p.degree < q.degree) (hreal : ∀ z, q.IsRoot z → z.im ≠ 0) :
    ∃ (s : Finset ℂ) (n : ℂ → ℕ) (a : (z : ℂ) → Fin (n z) → ℂ),
      (∀ z ∈ s, z.im ≠ 0) ∧
      (∀ x : ℝ, p.eval (x : ℂ) / q.eval (x : ℂ) =
        ∑ z ∈ s, ∑ j : Fin (n z), a z j * (pole z x)⁻¹ ^ (n z - j.val)) ∧
      p.coeff (q.natDegree - 1) =
        (∑ z ∈ s, ∑ j : Fin (n z), if j.val + 1 = n z then a z j else 0) ∧
      (∀ z ∈ s, q.IsRoot z) := by
  classical
  let s := q.roots.toFinset
  let n (z : ℂ) := q.roots.count z
  let g (z : ℂ) : ℂ[X] := X - C z
  let B (z : ℂ) (j : Fin (n z)) := g z ^ j.val * ∏ w ∈ s.erase z, g w ^ n w
  have hg (z : ℂ) : (g z).Monic := monic_X_sub_C z
  have hroots (z : ℂ) (hz : z ∈ s) : q.IsRoot z :=
    (mem_roots hq.ne_zero).mp (Multiset.mem_toFinset.mp hz)
  have hs (z : ℂ) (hz : z ∈ s) : z.im ≠ 0 := hreal z (hroots z hz)
  have heval (x : ℝ) : q.eval (x : ℂ) ≠ 0 := fun h => hreal (x : ℂ) h (by simp)
  have hqprod : q = ∏ z ∈ s, g z ^ n z := by
    exact ((IsAlgClosed.splits q).eq_prod_roots_of_monic hq).trans (Finset.prod_multiset_map_count _ _)
  have hcop : Set.Pairwise (s : Set ℂ) fun i j => IsCoprime (g i) (g j) := by
    intro i _ j _ hij
    exact isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hij).isUnit
  have hB (z : ℂ) (j : Fin (n z)) : (B z j).Monic :=
    ((hg z).pow _).mul (monic_prod_of_monic _ _ fun w _ => (hg w).pow _)
  have hf (z : ℂ) (hz : z ∈ s) (j : Fin (n z)) : B z j * g z ^ (n z - j.val) = q := by
    calc
      _ = g z ^ n z * ∏ w ∈ s.erase z, g w ^ n w := by
        unfold B
        rw [mul_right_comm, ← pow_add, Nat.add_sub_of_le j.isLt.le]
      _ = q := (Finset.mul_prod_erase s (fun w => g w ^ n w) hz).trans hqprod.symm
  have hdeg (z : ℂ) (hz : z ∈ s) (j : Fin (n z)) : (B z j).natDegree + (n z - j.val) = q.natDegree := by
    rw [← hf z hz j, (hB z j).natDegree_mul ((hg z).pow _), natDegree_pow, show (g z).natDegree = 1 from natDegree_X_sub_C z, mul_one]
  obtain ⟨t, r, hr, hpdec⟩ := eq_quo_mul_prod_pow_add_sum_rem_mul_prod_pow p (fun z _ => hg z) hcop n
  let a (z : ℂ) (j : Fin (n z)) := (r z j).coeff 0
  have hrC (z : ℂ) (hz : z ∈ s) (j : Fin (n z)) : r z j = C (a z j) := by
    apply eq_C_of_natDegree_le_zero
    have H := hr z hz j
    rw [show (g z).degree = 1 from degree_X_sub_C z] at H
    by_contra hn
    have hd : 1 ≤ (r z j).natDegree := by omega
    have hne : r z j ≠ 0 := by
      intro hz
      simp [hz] at hd
    rw [degree_eq_natDegree hne] at H
    exact (not_lt_of_ge (by exact_mod_cast hd)) H
  have hpdec' : p = t * q + ∑ z ∈ s, ∑ j : Fin (n z), C (a z j) * B z j := by
    conv_lhs => rw [hpdec]
    rw [← hqprod]
    apply congrArg (fun w : ℂ[X] => t * q + w)
    refine Finset.sum_congr rfl fun z hz => Finset.sum_congr rfl fun j _ => ?_
    rw [hrC z hz j, mul_assoc]
  have hterm (z : ℂ) (j : Fin (n z)) : (C (a z j) * B z j).natDegree ≤ (B z j).natDegree := by
    simpa using natDegree_mul_le (p := C (a z j)) (q := B z j)
  have ht : t = 0 := by
    by_contra ht
    have htq : (t * q).natDegree = t.natDegree + q.natDegree := natDegree_mul ht hq.ne_zero
    have hdq : q.natDegree ≤ (t * q).natDegree := by rw [htq]; omega
    have hP0 : p.coeff ((t * q).natDegree) = 0 :=
      coeff_eq_zero_of_degree_lt (hp.trans_le (degree_le_natDegree.trans (by exact_mod_cast hdq)))
    have hSum0 : (∑ z ∈ s, ∑ j : Fin (n z), C (a z j) * B z j).coeff ((t * q).natDegree) = 0 := by
      simp only [finsetSum_coeff]
      refine Finset.sum_eq_zero fun z hz => Finset.sum_eq_zero fun j _ => ?_
      apply coeff_eq_zero_of_natDegree_lt
      have H := hdeg z hz j
      have Hj := j.isLt
      have Hb := hterm z j
      omega
    have H := congrArg (fun f : ℂ[X] => f.coeff ((t * q).natDegree)) hpdec'
    rw [coeff_add, hP0, hSum0, add_zero, coeff_natDegree] at H
    exact leadingCoeff_ne_zero.mpr (mul_ne_zero ht hq.ne_zero) H.symm
  rw [ht, zero_mul, zero_add] at hpdec'
  refine ⟨s, n, a, hs, ?_, ?_, hroots⟩
  · intro x
    calc
      _ = ∑ z ∈ s, ∑ j : Fin (n z), a z j * ((B z j).eval (x : ℂ) / q.eval (x : ℂ)) := by
        conv_lhs => rw [hpdec']
        simp only [eval_finsetSum, eval_mul, eval_C, div_eq_mul_inv]
        simp_rw [Finset.sum_mul, mul_assoc]
      _ = _ := by
        refine Finset.sum_congr rfl fun z hz => Finset.sum_congr rfl fun j _ => ?_
        apply congrArg (fun c : ℂ => a z j * c)
        have hpz := pole_ne (hs z hz) x
        have H := congrArg (fun f : ℂ[X] => f.eval (x : ℂ)) (hf z hz j)
        simp only [eval_mul, eval_pow, g, eval_sub, eval_X, eval_C] at H
        change (B z j).eval (x : ℂ) * (pole z x) ^ (n z - j.val) = q.eval (x : ℂ) at H
        apply (div_eq_iff (heval x)).2
        rw [← H, inv_pow, ← mul_left_comm, inv_mul_cancel₀ (pow_ne_zero _ hpz), mul_one]
  · conv_lhs => rw [hpdec']
    simp only [finsetSum_coeff]
    refine Finset.sum_congr rfl fun z hz => Finset.sum_congr rfl fun j _ => ?_
    have H := hdeg z hz j
    have Hj := j.isLt
    split_ifs with h
    · have hindex : q.natDegree - 1 = (B z j).natDegree := by omega
      rw [hindex, coeff_C_mul, coeff_natDegree, (hB z j).leadingCoeff, mul_one]
    · apply coeff_eq_zero_of_natDegree_lt
      have Hb := hterm z j
      omega


open Polynomial
open scoped BigOperators

private noncomputable def decayCorrection (x : ℝ) : ℂ :=
  (x : ℂ) / (1 + (x : ℂ) ^ 2)

private noncomputable def correctedPole (z : ℂ) (k : ℕ) (x : ℝ) : ℂ :=
  (pole z x)⁻¹ ^ k - (if k = 1 then decayCorrection x else 0)

private theorem correctedPole_integral {z : ℂ} (hz : z.im ≠ 0) {k : ℕ} (hk : 0 < k) :
    Integrable (correctedPole z k) ∧
      (∫ x, correctedPole z k x) =
        if k = 1 then (if 0 < z.im then Complex.I else -Complex.I) * (Real.pi : ℂ) else 0 := by
  by_cases h : k = 1
  · subst k
    have heq : correctedPole z 1 = simplePole z := by
      funext x
      simp [correctedPole, decayCorrection, simplePole]
    rw [heq]
    exact ⟨simplePole_integrable hz, by simpa [simplePoleIntegral] using integral_simplePole hz⟩
  · have H : k - 2 + 2 = k := by omega
    have heq : correctedPole z k = fun x => (pole z x)⁻¹ ^ (k - 2 + 2) := by
      funext x
      simp [correctedPole, h, H]
    rw [heq, if_neg h]
    exact ⟨pole_power_integrable hz (k - 2), integral_pole_power hz (k - 2)⟩

private noncomputable def correctedFraction (p q : ℂ[X]) (x : ℝ) : ℂ :=
  p.eval (x : ℂ) / q.eval (x : ℂ) - p.coeff (q.natDegree - 1) * decayCorrection x

private theorem correctedFraction_integral {p q : ℂ[X]} (hq : q.Monic)
    (hp : p.degree < q.degree) (hreal : ∀ z, q.IsRoot z → z.im ≠ 0) {ε : ℂ}
    (hsign : ∀ z, q.IsRoot z → (if 0 < z.im then Complex.I else -Complex.I) = ε) :
    Integrable (correctedFraction p q) ∧
      (∫ x, correctedFraction p q x) = p.coeff (q.natDegree - 1) * (ε * (Real.pi : ℂ)) := by
  classical
  obtain ⟨s, n, a, hn, hfrac, hcoeff, hroots⟩ := proper_fraction_expansion hq hp hreal
  let f (z : ℂ) (j : Fin (n z)) (x : ℝ) := a z j * correctedPole z (n z - j.val) x
  have hpos (z : ℂ) (j : Fin (n z)) : 0 < n z - j.val := Nat.sub_pos_of_lt j.isLt
  have hindex (z : ℂ) (j : Fin (n z)) : (n z - j.val = 1) ↔ j.val + 1 = n z := by
    have := j.isLt
    omega
  have hfun (x : ℝ) : correctedFraction p q x = ∑ z ∈ s, ∑ j : Fin (n z), f z j x := by
    rw [correctedFraction, hfrac, hcoeff, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [f, correctedPole, hindex, mul_sub]
    split_ifs <;> simp
  have hf (z : ℂ) (hz : z ∈ s) (j : Fin (n z)) : Integrable (f z j) :=
    ((correctedPole_integral (hn z hz) (hpos z j)).1).const_mul _
  have hinner (z : ℂ) (hz : z ∈ s) : Integrable (fun x => ∑ j : Fin (n z), f z j x) :=
    integrable_finsetSum _ fun j _ => hf z hz j
  refine ⟨(integrable_finsetSum _ hinner).congr (Eventually.of_forall fun x => (hfun x).symm), ?_⟩
  simp_rw [hfun]
  rw [integral_finsetSum _ hinner, hcoeff, Finset.sum_mul]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [integral_finsetSum _ (fun j _ => hf z hz j), Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  change (∫ x, a z j * correctedPole z (n z - j.val) x) = _
  rw [integral_const_mul, (correctedPole_integral (hn z hz) (hpos z j)).2,
    hsign z (hroots z hz), if_congr (hindex z j) rfl rfl]
  split_ifs <;> simp


open Polynomial
open scoped BigOperators

private theorem unique_monic_factor_pair {q : ℂ[X]} (hq : q.Monic)
    (hreal : ∀ z, q.IsRoot z → z.im ≠ 0) : ∃! f, MonicFactorPair q f := by
  classical
  let above (z : ℂ) : Prop := 0 < z.im
  let below (z : ℂ) : Prop := ¬ above z
  let prod (s : Multiset ℂ) : ℂ[X] := (s.map fun z => X - C z).prod
  let u := prod (q.roots.filter above)
  let v := prod (q.roots.filter below)
  have hMonic (s : Multiset ℂ) : (prod s).Monic := monic_multisetProd_X_sub_C s
  have hroots (s : Multiset ℂ) : (prod s).roots = s := roots_multiset_prod_X_sub_C s
  have hprod : u * v = q := by
    change prod _ * prod _ = q
    rw [← Multiset.prod_add, ← Multiset.map_add, Multiset.filter_add_not]
    exact ((IsAlgClosed.splits q).eq_prod_roots_of_monic hq).symm
  have hu (z : ℂ) (hz : u.IsRoot z) : 0 < z.im := by
    have H := (mem_roots (hMonic _).ne_zero).mpr hz
    rw [show u.roots = q.roots.filter above from hroots _] at H
    exact (Multiset.mem_filter.mp H).2
  have hv (z : ℂ) (hz : v.IsRoot z) : z.im < 0 := by
    have H := (mem_roots (hMonic _).ne_zero).mpr hz
    rw [show v.roots = q.roots.filter below from hroots _] at H
    obtain ⟨hm, hle⟩ := Multiset.mem_filter.mp H
    exact lt_of_le_of_ne (le_of_not_gt hle) (hreal z ((mem_roots hq.ne_zero).mp hm))
  refine ⟨(u, v), ⟨hMonic _, hMonic _, hprod, hu, hv⟩, ?_⟩
  rintro ⟨u', v'⟩ ⟨hu', hv', hq', ha', hb'⟩
  change u' * v' = q at hq'
  have hqroots : q.roots = u'.roots + v'.roots := by
    rw [← hq', roots_mul (mul_ne_zero hu'.ne_zero hv'.ne_zero)]
  have ha (z : ℂ) (hz : z ∈ u'.roots) : 0 < z.im := ha' z ((mem_roots hu'.ne_zero).mp hz)
  have hb (z : ℂ) (hz : z ∈ v'.roots) : z.im < 0 := hb' z ((mem_roots hv'.ne_zero).mp hz)
  have huRoots : q.roots.filter above = u'.roots := by
    rw [hqroots, Multiset.filter_add, Multiset.filter_eq_self.mpr ha,
      Multiset.filter_eq_nil.mpr (fun z hz => (hb z hz).not_gt), add_zero]
  have hvRoots : q.roots.filter below = v'.roots := by
    rw [hqroots, Multiset.filter_add, Multiset.filter_eq_nil.mpr (fun z hz => not_not.mpr (ha z hz)),
      Multiset.filter_eq_self.mpr (fun z hz => (hb z hz).not_gt), zero_add]
  apply Prod.ext
  · change u' = prod (q.roots.filter above)
    rw [huRoots]
    exact (IsAlgClosed.splits u').eq_prod_roots_of_monic hu'
  · change v' = prod (q.roots.filter below)
    rw [hvRoots]
    exact (IsAlgClosed.splits v').eq_prod_roots_of_monic hv'

private theorem unique_bounded_numerator_pair {p u v : ℂ[X]} (hu : u.Monic) (hv : v.Monic)
    (hc : IsCoprime u v) (hp : p.degree < (u * v).degree) :
    ∃! a, BoundedNumeratorPair p (u, v) a := by
  obtain ⟨b, c, hbc⟩ := hc
  let r := (p * c) % u
  have hr : r.degree < u.degree := degree_mod_lt _ hu.ne_zero
  have hdiv : u ∣ p - r * v := by
    use p * b + ((p * c) / u) * v
    have H₁ := congrArg (p * ·) hbc
    have H₂ := congrArg (· * v) (EuclideanDomain.mod_add_div' (p * c) u)
    change (p * (b * u + c * v) : ℂ[X]) = p * 1 at H₁
    change (r + (p * c) / u * u) * v = p * c * v at H₂
    linear_combination -H₁ - H₂
  obtain ⟨t, ht⟩ := hdiv
  have hrv : (r * v).degree < (u * v).degree := by
    rw [degree_mul, degree_mul, WithBot.add_lt_add_iff_right (degree_ne_bot.mpr hv.ne_zero)]
    exact hr
  have htd : t.degree < v.degree := by
    have H := (degree_sub_le p (r * v)).trans_lt (max_lt hp hrv)
    rwa [ht, degree_mul, degree_mul, WithBot.add_lt_add_iff_left (degree_ne_bot.mpr hu.ne_zero)] at H
  have ht' : r * v + t * u = p := by linear_combination -ht
  refine ⟨(r, t), ⟨hr, htd, ht'⟩, ?_⟩
  rintro ⟨r', t'⟩ ⟨hr', ht'd, hprod⟩
  change r' * v + t' * u = p at hprod
  have hdvd : u ∣ (r' - r) * v := by
    use t - t'
    linear_combination hprod - ht'
  have hdvd' : u ∣ r' - r := (show IsCoprime u v from ⟨b, c, hbc⟩).dvd_of_dvd_mul_right hdvd
  have hrsub : (r' - r).degree < u.degree :=
    (degree_sub_le _ _).trans_lt (max_lt hr' hr)
  have hre : r' = r := sub_eq_zero.mp ((hu.not_dvd_of_degree_lt · hrsub).mtr hdvd')
  apply Prod.ext hre
  change t' = t
  apply mul_right_cancel₀ hu.ne_zero
  rw [hre] at hprod
  linear_combination hprod - ht'


open Polynomial
open scoped BigOperators

private theorem coeff_mul_below_monic {r u v : ℂ[X]} (hu : u.Monic) (hv : v.Monic)
    (hr : r.degree < u.degree) :
    (r * v).coeff ((u * v).natDegree - 1) = r.coeff (u.natDegree - 1) := by
  by_cases hu0 : u.natDegree = 0
  · have H : u = 1 := hu.natDegree_eq_zero.mp hu0
    rw [H, degree_one] at hr
    have hr0 : r = 0 := by
      by_contra hn
      rw [degree_eq_natDegree hn] at hr
      exact not_lt_of_ge (by positivity : 0 ≤ (r.natDegree : WithBot ℕ)) hr
    simp [hr0]
  · have hindex : (u * v).natDegree - 1 = (u.natDegree - 1) + v.natDegree := by
      rw [natDegree_mul hu.ne_zero hv.ne_zero]
      omega
    have hdeg : r.natDegree ≤ u.natDegree - 1 := by
      by_cases hr0 : r = 0
      · simp [hr0]
      · rw [degree_eq_natDegree hr0, degree_eq_natDegree hu.ne_zero] at hr
        have H : r.natDegree < u.natDegree := by exact_mod_cast hr
        omega
    rw [hindex, coeff_mul_add_eq_of_natDegree_le hdeg le_rfl, hv.coeff_natDegree, mul_one]

private theorem coeff_zero_of_degree_gap {p q : ℂ[X]} (hq : q ≠ 0)
    (hgap : p.degree + 2 ≤ q.degree) : p.coeff (q.natDegree - 1) = 0 := by
  by_cases hp : p = 0
  · simp [hp]
  · apply coeff_eq_zero_of_natDegree_lt
    rw [degree_eq_natDegree hp, degree_eq_natDegree hq] at hgap
    have H : p.natDegree + 2 ≤ q.natDegree := by exact_mod_cast hgap
    omega

private theorem two_sided_fraction_integral {p q u v r t : ℂ[X]}
    (hf : MonicFactorPair q (u, v)) (hn : BoundedNumeratorPair p (u, v) (r, t))
    (hgap : p.degree + 2 ≤ q.degree) :
    Integrable (fun x : ℝ => p.eval (x : ℂ) / q.eval (x : ℂ)) ∧
      (∫ x : ℝ, p.eval (x : ℂ) / q.eval (x : ℂ)) =
        2 * Complex.I * (Real.pi : ℂ) * r.coeff (u.natDegree - 1) := by
  rcases hf with ⟨hu, hv, hq, hau, hbv⟩
  rcases hn with ⟨hr, ht, hnum⟩
  change u * v = q at hq
  change r * v + t * u = p at hnum
  have ha (z : ℂ) (hz : u.IsRoot z) : 0 < z.im := hau z hz
  have hb (z : ℂ) (hz : v.IsRoot z) : z.im < 0 := hbv z hz
  have hU := correctedFraction_integral hu hr (fun z hz => (ha z hz).ne')
    (ε := Complex.I) (fun z hz => if_pos (ha z hz))
  have hV := correctedFraction_integral hv ht (fun z hz => (hb z hz).ne)
    (ε := -Complex.I) (fun z hz => if_neg (hb z hz).not_gt)
  have hcoeff : r.coeff (u.natDegree - 1) + t.coeff (v.natDegree - 1) = 0 := by
    have H := coeff_zero_of_degree_gap (hq ▸ mul_ne_zero hu.ne_zero hv.ne_zero) hgap
    rw [← hnum, ← hq, coeff_add, coeff_mul_below_monic hu hv hr, mul_comm u v,
      coeff_mul_below_monic hv hu ht] at H
    exact H
  have he (x : ℝ) : p.eval (x : ℂ) / q.eval (x : ℂ) =
      correctedFraction r u x + correctedFraction t v x := by
    have hU0 : u.eval (x : ℂ) ≠ 0 := fun h => by simpa using ha (x : ℂ) h
    have hV0 : v.eval (x : ℂ) ≠ 0 := fun h => by simpa using hb (x : ℂ) h
    have H : p.eval (x : ℂ) / q.eval (x : ℂ) = r.eval (x : ℂ) / u.eval (x : ℂ) +
        t.eval (x : ℂ) / v.eval (x : ℂ) := by
      rw [← hq, ← hnum, eval_add, eval_mul, eval_mul, eval_mul]
      field_simp [hU0, hV0]
    rw [H, correctedFraction, correctedFraction]
    linear_combination decayCorrection x * hcoeff
  rw [funext he]
  refine ⟨hU.1.add hV.1, ?_⟩
  rw [integral_add hU.1 hV.1, hU.2, hV.2]
  linear_combination -(Complex.I * (Real.pi : ℂ)) * hcoeff


open Polynomial
open MeasureTheory

theorem coefficient_formula (p q : ℝ[X]) (hgap : p.degree + 2 ≤ q.degree) (hreal : ∀ x : ℝ, q.eval x ≠ 0) :
    (∃! d, HasCoefficientData p q d) ∧
      ∀ d, HasCoefficientData p q d →
        Integrable (fun x : ℝ => p.eval x / q.eval x) ∧
          (∫ x : ℝ, p.eval x / q.eval x) = coefficientValue d := by
  have hq0 : q ≠ 0 := by
    rintro rfl
    exact hreal 0 eval_zero
  have hlc : (q.leadingCoeff : ℂ) ≠ 0 := by exact_mod_cast leadingCoeff_ne_zero.mpr hq0
  have hmonic : (normalized q q).Monic := by
    apply monic_C_mul_of_mul_leadingCoeff_eq_one
    rw [leadingCoeff_map_of_injective Complex.ofReal_injective]
    exact inv_mul_cancel₀ hlc
  have hdegree (r : ℝ[X]) : (normalized q r).degree = r.degree := by
    rw [normalized, degree_C_mul_of_isUnit (inv_ne_zero hlc).isUnit, degree_map]
  have hgap' : (normalized q p).degree + 2 ≤ (normalized q q).degree := by
    simpa only [hdegree] using hgap
  have hproper : (normalized q p).degree < (normalized q q).degree := by
    by_cases hp : p = 0
    · rw [hdegree, hdegree, hp, degree_zero]
      exact bot_lt_iff_ne_bot.mpr (degree_ne_bot.mpr hq0)
    · rw [hdegree, hdegree, degree_eq_natDegree hp, degree_eq_natDegree hq0]
      rw [degree_eq_natDegree hp, degree_eq_natDegree hq0] at hgap
      have H : p.natDegree + 2 ≤ q.natDegree := by exact_mod_cast hgap
      exact_mod_cast (show p.natDegree < q.natDegree by omega)
  have hEv (r : ℝ[X]) (x : ℝ) :
      (normalized q r).eval (x : ℂ) = (q.leadingCoeff : ℂ)⁻¹ * ((r.eval x : ℝ) : ℂ) := by
    rw [normalized, eval_mul, eval_C]
    exact congrArg ((q.leadingCoeff : ℂ)⁻¹ * ·) (eval_map_apply (p := r) Complex.ofRealHom x)
  have hNoReal (z : ℂ) (hz : (normalized q q).IsRoot z) : z.im ≠ 0 := by
    intro him
    have H : (z.re : ℂ) = z := Complex.ext (by simp) (by simp [him])
    change (normalized q q).eval z = 0 at hz
    rw [← H, hEv] at hz
    exact (mul_ne_zero (inv_ne_zero hlc) (by exact_mod_cast hreal z.re)) hz
  obtain ⟨⟨u, v⟩, huv, huniqF⟩ := unique_monic_factor_pair hmonic hNoReal
  have hc : IsCoprime u v := by
    refine (isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ u v).2 fun z => ?_
    simp only [aeval_def, Algebra.algebraMap_self, eval₂_id]
    by_cases hz : u.IsRoot z
    · right
      intro hv
      exact not_lt_of_ge (huv.2.2.2.1 z hz).le (huv.2.2.2.2 z hv)
    · exact Or.inl hz
  obtain ⟨a, ha, huniqA⟩ := unique_bounded_numerator_pair huv.1 huv.2.1 hc
    (show (normalized q p).degree < (u * v).degree from huv.2.2.1.symm ▸ hproper)
  refine ⟨⟨((u, v), a), ⟨huv, ha⟩, ?_⟩, ?_⟩
  · rintro ⟨f', a'⟩ ⟨hf', ha'⟩
    have he : f' = (u, v) := huniqF _ hf'
    subst f'
    exact Prod.ext rfl (huniqA _ ha')
  · rintro ⟨⟨u', v'⟩, ⟨r', t'⟩⟩ ⟨hf', ha'⟩
    obtain ⟨hi, hI⟩ := two_sided_fraction_integral hf' ha' hgap'
    have heval (x : ℝ) : (normalized q p).eval (x : ℂ) / (normalized q q).eval (x : ℂ) =
        ((p.eval x / q.eval x : ℝ) : ℂ) := by
      rw [hEv, hEv, mul_div_mul_left _ _ (inv_ne_zero hlc), Complex.ofReal_div]
    simp_rw [heval] at hi hI
    refine ⟨by simpa using hi.re, ?_⟩
    rw [integral_complex_ofReal] at hI
    have hre := congrArg Complex.re hI
    simpa [coefficientValue, Complex.mul_re, Complex.mul_im, mul_assoc, mul_left_comm, mul_comm] using hre


end RationalLineIntegral

theorem OMA.solution : type_of% @OMA.S_mo_432479.main :=
  RationalLineIntegral.coefficient_formula
