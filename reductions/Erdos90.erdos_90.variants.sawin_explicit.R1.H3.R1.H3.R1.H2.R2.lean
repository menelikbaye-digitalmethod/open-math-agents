import OMAReductions.R_Erdos90_erdos_90_variants_sawin_explicit_R1_H3_R1_H3_R1

/-!
# The relative Dedekind zeta residue in Sawin's unit-distance proof

We derive the optimized bound from the Hecke kernel representation and
the comparison between the Dedekind and Riemann zeta Euler products.
The inversion x ↦ 1/x produces the two integrals and the factor of two.
Minkowski's bound gives the required range of the optimizing parameter.
We prove the gamma-zeta estimate directly by comparing the Dirichlet series
with integrals and using convex interpolation of the gamma factor.

Sources: Stéphane Louboutin, J. Number Theory 85 (2000), 263–282,
https://doi.org/10.1006/jnth.2000.2545, Theorem 2 and equation (21);
Will Sawin, https://arxiv.org/abs/2605.20579, Lemma 9.
Credit: @rautej1
-/
namespace OMA.Louboutin
open NumberField
open scoped NumberField

/-- A quadratic extension has enough absolute discriminant to dominate both the
square of its base discriminant and an exponential in the base degree. -/
theorem quadratic_discriminant_ratio (F K : Type*) [Field F] [NumberField F]
    [Field K] [NumberField K] [Algebra F K] (hdeg : Module.finrank F K = 2) :
    (3/2 : ℝ) ^ Module.finrank ℚ F ≤ |(discr K : ℝ)| / |(discr F : ℝ)| := by
  let d := Module.finrank ℚ F
  have hd : 0 < d := Module.finrank_pos
  have degree : Module.finrank ℚ K = 2*d := by
    rw [← Module.finrank_mul_finrank ℚ F K, hdeg, Nat.mul_comm]
  have lower := NumberField.abs_discr_ge (K := K) (by omega : 1 < Module.finrank ℚ K)
  rw [degree] at lower
  have scale : (2/3 : ℝ) ^ (2*d) ≤ 4/9 := calc
    _ ≤ (2/3 : ℝ)^2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    _ = _ := by norm_num
  have main : ((3/2 : ℝ)^d)^2 ≤ |(discr K : ℝ)| := calc
    _ = (3/2 : ℝ)^(2*d) := by rw [← pow_mul, Nat.mul_comm]
    _ ≤ ((2/3 : ℝ)*(3*Real.pi/4))^(2*d) := by
      gcongr
      linarith [Real.pi_gt_three]
    _ = (2/3 : ℝ)^(2*d)*(3*Real.pi/4)^(2*d) := mul_pow _ _ _
    _ ≤ 4/9*(3*Real.pi/4)^(2*d) := mul_le_mul_of_nonneg_right scale (by positivity)
    _ ≤ _ := by exact_mod_cast lower
  have tower := natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow F (𝓞 F) K (𝓞 K)
  rw [hdeg] at tower
  have norm_pos : 0 < Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 K)) := by
    by_contra! h
    have : (discr K).natAbs = 0 := by simpa [Nat.eq_zero_of_le_zero h] using tower
    exact discr_ne_zero K (Int.natAbs_eq_zero.mp this)
  have smaller : (discr F).natAbs ^ 2 ≤ (discr K).natAbs := by
    rw [tower]
    exact Nat.le_mul_of_pos_left _ norm_pos
  have smaller' : |(discr F : ℝ)| ^ 2 ≤ |(discr K : ℝ)| := by
    have cast_abs (v : ℤ) : |(v : ℝ)| = (v.natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    simp only [cast_abs]
    exact_mod_cast smaller
  apply (le_div_iff₀ (abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero F)))).mpr
  rcases le_total |(discr F : ℝ)| ((3/2 : ℝ)^d) with h | h
  · exact (mul_le_mul_of_nonneg_left h (by positivity)).trans (by simpa [sq] using main)
  · exact (mul_le_mul_of_nonneg_right h (abs_nonneg _)).trans (by simpa [sq] using smaller')

/-- Uniform logarithmic conductor lower bound, including imaginary quadratic fields. -/
theorem cm_log_discriminant_ratio (K : Type*) [Field K] [NumberField K] [IsCMField K] :
    2 * (Module.finrank ℚ (maximalRealSubfield K) : ℝ) / 5 ≤
      Real.log (|(discr K : ℝ)| / |(discr (maximalRealSubfield K) : ℝ)|) := by
  let F := maximalRealSubfield K
  have ratio := quadratic_discriminant_ratio F K (Algebra.IsQuadraticExtension.finrank_eq_two F K)
  have hlog := Real.le_log_of_pow_le (by norm_num : (0 : ℝ) < 3/2) ratio
  have c : (2/5 : ℝ) ≤ Real.log (3/2) := by
    rw [Real.log_div (by norm_num) (by norm_num)]
    linarith [Real.log_three_gt_d9, Real.log_two_lt_d9]
  change 2 * (Module.finrank ℚ F : ℝ) / 5 ≤ _
  linarith [mul_le_mul_of_nonneg_left c (Nat.cast_nonneg (Module.finrank ℚ F) : 0 ≤ (Module.finrank ℚ F : ℝ))]

end OMA.Louboutin

namespace OMA.LouboutinParameter
open Real

theorem value_at_minimizer {a : ℝ} {d : ℕ} (ha : 0 < a) (hd : 0 < d) :
    exp (a*(2*(d:ℝ)/a)/2)/(2*(d:ℝ)/a)^d = (exp 1*a/(2*(d:ℝ)))^d := by
  have h : a*(2*(d:ℝ)/a)/2 = (d:ℝ)*1 := by field_simp
  rw [h, Real.exp_nat_mul, ← div_pow]
  congr 1
  field_simp

end OMA.LouboutinParameter

/- The split at one and the positive-kernel estimate in Stéphane Louboutin,
*Explicit Bounds for Residues of Dedekind Zeta Functions, Values of L-Functions
at s=1, and Relative Class Numbers*, J. Number Theory 85 (2000), pp. 272–273,
equations (16), (17), (20) and (21). DOI: 10.1006/jnth.2000.2545. -/

namespace OMA.Louboutin
open Set MeasureTheory Real
open scoped Pointwise

/-- The reflection law transfers the part below one to the conjugate kernel
above one. Inversion contributes its full Jacobian and leaves the weight dx/x. -/
theorem hecke_mellin_split (f g : ℝ → ℂ) (W : ℂ) (hf : IntegrableOn f (Ioi 0))
    (reflect : ∀ x : ℝ, 0 < x → f x = W / (x:ℂ) * g x⁻¹) :
    mellin f 1 = (∫ x in Ioi (1:ℝ), f x) + W * ∫ x in Ioi (1:ℝ), g x / (x:ℂ) := by
  have img : (fun x : ℝ => x⁻¹) '' Ioi 1 = Ioo 0 1 := by
    rw [image_inv_eq_inv, inv_Ioi₀ (by norm_num : (0:ℝ)<1), inv_one]
  have inv_integral := integral_image_eq_integral_abs_deriv_smul (s := Ioi (1:ℝ))
    measurableSet_Ioi (fun x hx => (hasDerivAt_inv (by
      exact (zero_lt_one.trans (mem_Ioi.mp hx)).ne')).hasDerivWithinAt) inv_injective.injOn f
  rw [img] at inv_integral
  have lower : (∫ x in Ioo (0:ℝ) 1, f x) = W * ∫ x in Ioi (1:ℝ), g x / (x:ℂ) := by
    rw [inv_integral, ← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    have xpos : 0 < x := zero_lt_one.trans hx
    change |-(x^2)⁻¹| • f x⁻¹ = W * (g x / (x:ℂ))
    rw [reflect x⁻¹ (inv_pos.mpr xpos), inv_inv, abs_neg, abs_of_nonneg (by positivity)]
    simp only [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow]
    field_simp [Complex.ofReal_ne_zero.mpr xpos.ne']
  simp only [mellin, sub_self, Complex.cpow_zero, one_smul]
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0:ℝ)≤1),
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hf.mono_set (fun _ hx => hx.1)) (hf.mono_set (Ioi_subset_Ioi zero_le_one)),
    integral_Ioc_eq_integral_Ioo, lower, add_comm]

/-- Louboutin's integral bound, with its actual Mellin weight x^(s-1).
The real nonnegative kernel H dominates both character kernels above one. -/
theorem hecke_mellin_majorant (f g : ℝ → ℂ) (H : ℝ → ℝ) (W : ℂ) {s : ℝ} (hs : 1 < s)
    (hW : ‖W‖ = 1) (hf : IntegrableOn f (Ioi 0))
    (reflect : ∀ x : ℝ, 0 < x → f x = W / (x:ℂ) * g x⁻¹)
    (Hnonneg : ∀ x : ℝ, 0 < x → 0 ≤ H x)
    (dom : ∀ x : ℝ, 1 < x → ‖f x‖ ≤ H x ∧ ‖g x‖ ≤ H x)
    (hint : IntegrableOn (fun x : ℝ => H x * x ^ (s-1)) (Ioi 0)) :
    ‖mellin f 1‖ ≤ 2 * ∫ x in Ioi (0:ℝ), H x * x ^ (s-1) := by
  let h := fun x : ℝ => H x * x ^ (s-1)
  have subset : Ioi (1:ℝ) ⊆ Ioi 0 := Ioi_subset_Ioi zero_le_one
  have hbig : IntegrableOn h (Ioi 1) := hint.mono_set subset
  have ge {x : ℝ} (hx : 1 < x) : H x ≤ h x :=
    le_mul_of_one_le_right (Hnonneg x (zero_lt_one.trans hx))
      (Real.one_le_rpow hx.le (by linarith))
  have fst : ‖∫ x in Ioi (1:ℝ), f x‖ ≤ ∫ x in Ioi (1:ℝ), h x := by
    apply norm_integral_le_of_norm_le hbig
    exact (ae_restrict_mem measurableSet_Ioi).mono (fun x hx => ((dom x hx).1).trans (ge hx))
  have snd : ‖∫ x in Ioi (1:ℝ), g x / (x:ℂ)‖ ≤ ∫ x in Ioi (1:ℝ), h x := by
    apply norm_integral_le_of_norm_le hbig
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (zero_lt_one.trans hx).le]
    exact (div_le_self (norm_nonneg _) hx.le).trans (((dom x hx).2).trans (ge hx))
  have extend : (∫ x in Ioi (1:ℝ), h x) ≤ ∫ x in Ioi (0:ℝ), h x := by
    apply setIntegral_mono_set hint _ (Filter.Eventually.of_forall subset)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact mul_nonneg (Hnonneg x hx) (Real.rpow_nonneg hx.le _)
  rw [hecke_mellin_split f g W hf reflect]
  apply (norm_add_le _ _).trans
  rw [norm_mul, hW, one_mul]
  change _ ≤ 2 * ∫ x in Ioi (0:ℝ), h x
  linarith

end OMA.Louboutin

/- Piecewise elementary estimates for the odd gamma and zeta factors in
Louboutin's explicit bound. The numerical bounds on the four unit intervals
use only convex interpolation and the integral test for the zeta series. -/
namespace OMA.LouboutinChords
open Real Set

theorem tail_decreasing {i t : ℝ} (hi : 0 ≤ i) (hit : i ≤ t) :
    (1+t/2)/(2:ℝ)^t ≤ (1+i/2)/2^i := by
  let u := t-i
  have hu : 0 ≤ u := sub_nonneg.mpr hit
  have hz : 1+u/2 ≤ (2:ℝ)^u := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    have hl : 1/2 ≤ log 2 := by linarith [Real.log_two_gt_d9]
    nlinarith [Real.add_one_le_exp (log 2*u), mul_nonneg (sub_nonneg.mpr hl) hu]
  have rel : (2:ℝ)^t = 2^i * 2^u := by rw [← Real.rpow_add (by norm_num)]; congr 1; dsimp [u]; ring
  apply (div_le_div_iff₀ (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos (by norm_num) _)).mpr
  rw [rel]
  have hh : 1+t/2 ≤ (1+i/2)*2^u := calc
    _ ≤ (1+i/2)*(1+u/2) := by dsimp [u] at *; nlinarith [mul_nonneg hi (sub_nonneg.mpr hit)]
    _ ≤ _ := mul_le_mul_of_nonneg_left hz (by linarith)
  nlinarith only [mul_le_mul_of_nonneg_right hh (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) i).le]

private theorem chord {A : ℝ → ℝ} (hc : ConvexOn ℝ (Ici 0) A) {i t lo up : ℝ}
    (hi : 0 ≤ i) (hit : i ≤ t) (hti : t ≤ i+1) (hl : A i ≤ lo) (hu : A (i+1) ≤ up) :
    A t ≤ (i+1-t)*lo + (t-i)*up := by
  have w := hc.2 (show i ∈ Ici 0 from hi) (show i+1 ∈ Ici 0 by exact le_add_of_le_of_nonneg hi zero_le_one)
    (show 0 ≤ i+1-t by linarith) (show 0 ≤ t-i by linarith) (show i+1-t+(t-i)=1 by ring)
  simp only [smul_eq_mul] at w
  have eq : (i+1-t)*i+(t-i)*(i+1) = t := by ring
  rw [eq] at w
  exact w.trans (add_le_add (mul_le_mul_of_nonneg_left hl (by linarith))
    (mul_le_mul_of_nonneg_left hu (by linarith)))

/-- Valid for t from 1 to 5. The input z stands for t ζ(1+t). -/
theorem high_interval {A : ℝ → ℝ} (hc : ConvexOn ℝ (Ici 0) A)
    (a1 : A 1 ≤ 1/2) (a2 : A 2 ≤ 8/25) (a3 : A 3 ≤ 6/25)
    (a4 : A 4 ≤ 41/200) (a5 : A 5 ≤ 24/125) {t z : ℝ}
    (h1 : 1 ≤ t) (h5 : t ≤ 5) (ha : 0 ≤ A t) (hz : z ≤ t+(1+t/2)/2^t) :
    z*A t ≤ 1 := by
  have piece {i lo up c : ℝ} (hi : 0 ≤ i) (hlo : i ≤ t) (hup : t ≤ i+1)
      (al : A i ≤ lo) (au : A (i+1) ≤ up) (cc : (1+i/2)/2^i=c) (pc : 0 ≤ t+c) :
      z*A t ≤ (t+c)*((i+1-t)*lo+(t-i)*up) := by
    have tail := tail_decreasing hi hlo
    rw [cc] at tail
    exact (mul_le_mul_of_nonneg_right (hz.trans (add_le_add_right tail t)) ha).trans
      (mul_le_mul_of_nonneg_left (chord hc hi hlo hup al au) pc)
  by_cases b2 : t ≤ 2
  · have b := piece (i:=1) (c:=3/4) (by norm_num) h1 (by linarith) a1
      (by norm_num; exact a2) (by norm_num) (by linarith)
    nlinarith [sq_nonneg (t-3/2)]
  by_cases b3 : t ≤ 3
  · have b := piece (i:=2) (c:=1/2) (by norm_num) (by linarith) (by linarith) a2
      (by norm_num; exact a3) (by norm_num) (by linarith)
    nlinarith [sq_nonneg (t-5/2)]
  by_cases b4 : t ≤ 4
  · have b := piece (i:=3) (c:=5/16) (by norm_num) (by linarith) (by linarith) a3
      (by norm_num; exact a4) (by norm_num) (by linarith)
    nlinarith [sq_nonneg (t-4)]
  · have b := piece (i:=4) (c:=3/16) (by norm_num) (by linarith) (by linarith) a4
      (by norm_num; exact a5) (by norm_num) (by linarith)
    nlinarith [sq_nonneg (t-5)]

end OMA.LouboutinChords

namespace OMA.Louboutin

open Set MeasureTheory Filter

/-- The defining Dirichlet series on the real half-line to the right of one. -/
theorem zeta_series {t : ℝ} (ht : 0 < t) :
    (riemannZeta (1+(t:ℂ))).re = ∑' n : ℕ, (n:ℝ)^(-(1+t)) := by
  have hsum : riemannZeta (1+(t:ℂ)) = ((∑' n : ℕ, (n:ℝ)^(-(1+t)) : ℝ) : ℂ) := by
    rw [zeta_eq_tsum_one_div_nat_cpow (by simpa using ht), Complex.ofReal_tsum]
    apply tsum_congr
    intro n
    rw [Real.rpow_neg (Nat.cast_nonneg n), Complex.ofReal_inv, Complex.ofReal_cpow (Nat.cast_nonneg n)]
    push_cast
    exact one_div _
  exact congrArg Complex.re hsum

theorem real_zeta_one_le {t : ℝ} (ht : 0 < t) : 1 ≤ (riemannZeta (1+(t:ℂ))).re := by
  rw [zeta_series ht]
  have hsum : Summable (fun n : ℕ => (n:ℝ)^(-(1+t))) :=
    Real.summable_nat_rpow.mpr (by linarith)
  simpa only [Nat.cast_one, Real.one_rpow] using hsum.le_tsum
    (1:ℕ) (fun n _ => Real.rpow_nonneg (Nat.cast_nonneg n) _)

/-- Retain the first two terms of the series and bound its tail by the integral
starting at two. -/
theorem zeta_two_term_bound {t : ℝ} (ht : 0 < t) :
    t * (riemannZeta (1+(t:ℂ))).re ≤ t + (1+t/2)*(2:ℝ)^(-t) := by
  let s := -(1+t)
  have hs : s < -1 := by dsimp [s]; linarith
  have tail := AntitoneOn.tsum_comp_add_le_integral (f := fun x : ℝ => x^s) 2
    (fun x hx y _ hxy => Real.rpow_le_rpow_of_nonpos (by exact_mod_cast
      (lt_of_lt_of_le (by norm_num : (0:ℝ)<2) hx)) hxy (by linarith))
    (integrableOn_Ioi_rpow_of_lt hs (by norm_num)) (fun x hx => Real.rpow_nonneg (by
      exact le_of_lt (lt_trans (by norm_num : (0:ℝ)<2) hx)) _)
  rw [integral_Ioi_rpow_of_lt hs (by norm_num)] at tail
  have hplus : s+1 = -t := by dsimp [s]; ring
  rw [hplus, neg_div_neg_eq] at tail
  have hsum := (Real.summable_nat_rpow.mpr hs).sum_add_tsum_nat_add 3
  have hzero : (0:ℝ)^s = 0 := Real.zero_rpow (by linarith)
  have htwo : (2:ℝ)^s = (2:ℝ)^(-t)/2 := by
    rw [show s = -t-1 by dsimp [s]; ring, Real.rpow_sub (by norm_num), Real.rpow_one]
  rw [zeta_series ht]
  change t * (∑' n : ℕ, (n:ℝ)^s) ≤ _
  rw [← hsum]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat, hzero, Real.one_rpow, zero_add, htwo]
  have bound := (le_div_iff₀ ht).mp tail
  change (∑' n : ℕ, ((n+3:ℕ):ℝ)^s)*t ≤ (2:ℝ)^(-t) at bound
  linarith

end OMA.Louboutin

namespace OMA.Louboutin
open Real Set Filter MeasureTheory
open scoped Interval

/-- The tangent to a negative power lies below its graph on the positive axis. -/
private theorem rpow_tangent {m x p : ℝ} (hm : 0 < m) (hx : 0 < x) (hp : p ≤ 0) :
    (m ^ p * p / m) * x + (m ^ p - (m ^ p * p / m) * m) ≤ x ^ p := by
  have hu := div_pos hx hm
  have support : 1 + (x / m - 1) * p ≤ (x / m) ^ p := by
    rw [Real.rpow_def_of_pos hu]
    have h := mul_le_mul_of_nonpos_right (Real.log_le_sub_one_of_pos hu) hp
    linarith [Real.add_one_le_exp (Real.log (x / m) * p)]
  calc
    _ = m ^ p * (1 + (x / m - 1) * p) := by field_simp; ring
    _ ≤ m ^ p * (x / m) ^ p := mul_le_mul_of_nonneg_left support (Real.rpow_nonneg hm.le _)
    _ = _ := by rw [← Real.mul_rpow hm.le hu.le, show m * (x / m) = x by field_simp]

/-- The integral over the unit interval centred at m dominates its midpoint
value because integrating the lower tangent cancels its linear displacement. -/
theorem midpoint_rpow_step {t m : ℝ} (ht : 0 < t) (hm : 1 ≤ m) :
    t * m ^ (-(1+t)) ≤ (m - 1/2) ^ (-t) - (m + 1/2) ^ (-t) := by
  let p := -(1+t)
  let c := m ^ p * p / m
  have edges : m - 1/2 ≤ m + 1/2 := by linarith
  have nonzero : (0:ℝ) ∉ [[m-1/2, m+1/2]] := by
    rw [Set.uIcc_of_le edges]
    intro h
    linarith [h.1]
  have tangent : (∫ x in m-1/2..m+1/2, c*x + (m^p-c*m)) = m^p := by
    rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul, integral_id,
      intervalIntegral.integral_const]
    · simp only [smul_eq_mul]; ring
    · exact (by fun_prop : Continuous (fun x : ℝ => c * x)).intervalIntegrable _ _
    · exact intervalIntegrable_const
  have lower : m^p ≤ ∫ x in m-1/2..m+1/2, x^p := by
    rw [← tangent]
    apply intervalIntegral.integral_mono_on edges
      ((by fun_prop : Continuous (fun x : ℝ => c*x+(m^p-c*m))).intervalIntegrable _ _)
      (intervalIntegral.intervalIntegrable_rpow (Or.inr nonzero))
    intro x hx
    exact rpow_tangent (by linarith) (by linarith [hx.1]) (by dsimp [p]; linarith)
  rw [integral_rpow (Or.inr ⟨by dsimp [p]; linarith, nonzero⟩),
    show p+1 = -t by dsimp [p]; ring] at lower
  have := (le_div_iff_of_neg (neg_neg_of_pos ht)).mp lower
  dsimp [p] at this
  linarith

/-- Summing the centred integrals telescopes to the integral from one half. -/
theorem zeta_midpoint_series {t : ℝ} (ht : 0 < t) :
    t * (∑' n : ℕ, (n:ℝ)^(-(1+t))) ≤ (2:ℝ)^t := by
  let p := -(1+t)
  have hp : p < -1 := by dsimp [p]; linarith
  have hzero : (0:ℝ)^p = 0 := Real.zero_rpow (by linarith)
  have finite_bound (N : ℕ) :
      t * ∑ n ∈ Finset.range (N+1), (n:ℝ)^p ≤
        (1/2:ℝ)^(-t) - ((N:ℝ)+1/2)^(-t) := by
    induction N with
    | zero => simp [hzero]
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add]
      have step := midpoint_rpow_step ht (m := (n:ℝ)+1) (by
        linarith [Nat.cast_nonneg (α := ℝ) n])
      rw [show (n:ℝ)+1-1/2 = n+1/2 by ring] at step
      push_cast
      exact (add_le_add ih step).trans (by linarith)
  have half : (1/2:ℝ)^(-t) = (2:ℝ)^t := by
    rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]
  have summ := (Real.summable_nat_rpow.mpr hp).hasSum.tendsto_sum_nat
  apply le_of_tendsto (tendsto_const_nhds.mul summ)
  apply Eventually.of_forall
  intro N
  cases N with
  | zero => simp; positivity
  | succ n =>
    have rem := Real.rpow_nonneg (by positivity : 0 ≤ (n:ℝ)+1/2) (-t)
    rw [← half]
    exact (finite_bound n).trans (sub_le_self _ rem)


theorem zeta_midpoint_bound {t : ℝ} (ht : 0 < t) :
    t * (riemannZeta ((1+t:ℝ):ℂ)).re ≤ (2:ℝ)^t := by
  push_cast
  rw [zeta_series ht]
  exact zeta_midpoint_series ht

end OMA.Louboutin

/- Uniform control of the normalized odd gamma–zeta factor on the whole
interval relevant to CM fields. -/
namespace OMA.LouboutinScalar
open Real Set

theorem gamma_bounds :
    let a := fun t : ℝ => π ^ (-t / 2) * Real.Gamma (1 + t / 2)
    ConvexOn ℝ (Set.Ici 0) a ∧ (∀ {t : ℝ}, 0 ≤ t → 0 < a t) ∧
      (∀ {t : ℝ}, t ∈ Set.Icc 0 1 → a t ≤ (2:ℝ)^(-t)) ∧
      a 1 ≤ 1/2 ∧ a 2 ≤ 8/25 ∧ a 3 ≤ 6/25 ∧ a 4 ≤ 41/200 ∧ a 5 ≤ 24/125 :=
by
  let a := fun t : ℝ => π ^ (-t / 2) * Real.Gamma (1 + t / 2)
  have a_pos {t : ℝ} (ht : 0 ≤ t) : 0 < a t :=
    mul_pos (rpow_pos_of_pos pi_pos _) (Gamma_pos_of_pos (by linarith))

  have log_a {t : ℝ} (ht : 0 ≤ t) :
      log (a t) = (-t / 2) * log π + log (Real.Gamma (1 + t / 2)) := by
    dsimp only [a]
    rw [log_mul (rpow_pos_of_pos pi_pos _).ne' (Gamma_pos_of_pos (by linarith)).ne',
      log_rpow pi_pos]

  have logconvex_a : ConvexOn ℝ (Ici 0) (fun t => log (a t)) := by
    refine ⟨convex_Ici _, fun x hx y hy u v hu hv huv => ?_⟩
    change 0 ≤ x at hx
    change 0 ≤ y at hy
    simp only [smul_eq_mul]
    have h₁ : 0 < 1 + x / 2 := by linarith
    have h₂ : 0 < 1 + y / 2 := by linarith
    have hγ := convexOn_log_Gamma.2 h₁ h₂ hu hv huv
    simp only [smul_eq_mul, Function.comp_apply] at hγ
    have hmix : 1 + (u * x + v * y) / 2 = u * (1 + x / 2) + v * (1 + y / 2) := by
      linear_combination -huv
    rw [log_a (by positivity), log_a hx, log_a hy, hmix]
    linarith

  have convex_a : ConvexOn ℝ (Ici 0) a := by
    refine ⟨convex_Ici _, fun x hx y hy u v hu hv huv => ?_⟩
    have hlog := logconvex_a.2 hx hy hu hv huv
    have hexp := convexOn_exp.2 (mem_univ (log (a x))) (mem_univ (log (a y))) hu hv huv
    have huvx : 0 ≤ u * x + v * y := add_nonneg (mul_nonneg hu hx) (mul_nonneg hv hy)
    simpa [smul_eq_mul, exp_log (a_pos hx), exp_log (a_pos hy), exp_log (a_pos huvx)]
      using ((exp_le_exp.mpr hlog).trans hexp)

  have a_zero : a 0 = 1 := by simp [a]

  have a_one : a 1 = 1 / 2 := by
    have hs : 0 < √π := sqrt_pos.mpr pi_pos
    dsimp only [a]
    rw [neg_div, rpow_neg pi_pos.le, ← sqrt_eq_rpow,
      add_comm (1 : ℝ) (1 / 2), Gamma_add_one (by norm_num), Gamma_one_half_eq]
    field_simp

  have a_add_two (t : ℝ) (ht : 0 ≤ t) : a (t + 2) = a t * (1 + t / 2) / π := by
    dsimp only [a]
    rw [show -(t + 2) / 2 = -t / 2 + -1 by ring,
      rpow_add pi_pos, rpow_neg_one,
      show 1 + (t + 2) / 2 = (1 + t / 2) + 1 by ring,
      Gamma_add_one (by linarith)]
    ring

  have a_two : a 2 = 1 / π := by
    simpa [a_zero] using a_add_two 0 (by norm_num)

  have a_three : a 3 = 3 / (4 * π) := by
    rw [show (3 : ℝ) = 1 + 2 by norm_num, a_add_two _ (by norm_num), a_one]
    ring

  have a_four : a 4 = 2 / π ^ 2 := by
    rw [show (4 : ℝ) = 2 + 2 by norm_num, a_add_two _ (by norm_num), a_two]
    field_simp
    ring

  have a_five : a 5 = 15 / (8 * π ^ 2) := by
    rw [show (5 : ℝ) = 3 + 2 by norm_num, a_add_two _ (by norm_num), a_three]
    field_simp
    ring

  have a_le_two_neg {t : ℝ} (ht : t ∈ Icc 0 1) : a t ≤ (2 : ℝ) ^ (-t) := by
    obtain ⟨h₀, h₁⟩ := ht
    have h := logconvex_a.2 (show (0 : ℝ) ∈ Ici 0 by norm_num) (show (1 : ℝ) ∈ Ici 0 by norm_num)
      (show 0 ≤ 1 - t by linarith) h₀ (show 1 - t + t = 1 by ring)
    simp only [smul_eq_mul, mul_zero, mul_one, zero_add, a_zero, log_one, a_one, one_div, log_inv] at h
    rw [← exp_log (a_pos h₀), rpow_def_of_pos (by norm_num)]
    apply exp_le_exp.mpr
    linarith

  have rational_endpoints :
      a 1 ≤ 1 / 2 ∧ a 2 ≤ 8 / 25 ∧ a 3 ≤ 6 / 25 ∧
      a 4 ≤ 41 / 200 ∧ a 5 ≤ 24 / 125 := by
    have hp : (3.14 : ℝ) < π := pi_gt_d2
    have hp₂ : (3.14 : ℝ)^2 ≤ π^2 := by gcongr
    simp only [a_one, le_refl, true_and, a_two, a_three, a_four, a_five]
    constructor
    · apply (div_le_iff₀ pi_pos).mpr
      linarith
    constructor
    · apply (div_le_iff₀ (by positivity)).mpr
      linarith
    constructor
    · apply (div_le_iff₀ (by positivity)).mpr
      linarith
    · apply (div_le_iff₀ (by positivity)).mpr
      linarith
  exact ⟨convex_a, a_pos, a_le_two_neg, rational_endpoints⟩

theorem odd_factor_bound_of_midpoint {t : ℝ} (ht : 0 < t) (h5 : t ≤ 5)
    (mid : t * (riemannZeta (1+(t:ℂ))).re ≤ (2:ℝ)^t) :
    t * ((π ^ (-t/2) * Real.Gamma (1+t/2)) * (riemannZeta (1+(t:ℂ))).re) ≤ 1 := by
  let a := fun u : ℝ => π ^ (-u/2) * Real.Gamma (1+u/2)
  let z := (riemannZeta (1+(t:ℂ))).re
  obtain ⟨conv, pos, small, a1,a2,a3,a4,a5⟩ := gamma_bounds
  have ap : 0 ≤ a t := (pos ht.le).le
  have nonneg : 0 ≤ z := zero_le_one.trans (Louboutin.real_zeta_one_le ht)
  suffices goal : (t*z)*a t ≤ 1 by
    change t*(a t*z) ≤ 1
    linarith only [goal]
  by_cases low : t ≤ 1
  · have v : a t ≤ (2:ℝ)^(-t) := small ⟨ht.le,low⟩
    calc
      (t*z)*a t ≤ (2:ℝ)^t*2^(-t) := mul_le_mul mid v ap (Real.rpow_pos_of_pos (by norm_num) _).le
      _ = 1 := by rw [← Real.rpow_add (by norm_num)]; simp
  · apply LouboutinChords.high_interval conv a1 a2 a3 a4 a5 (le_of_not_ge low) h5 ap
    simpa only [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),div_eq_mul_inv] using Louboutin.zeta_two_term_bound ht

end OMA.LouboutinScalar

namespace OMA.R_Erdos90_erdos_90_variants_sawin_explicit_R1_H3_R1_H3_R1_H2_R2
open NumberField Real Module Set MeasureTheory

/-- The reflected Hecke kernels for the CM quadratic character, and the positive
untwisted kernel from the ideal coefficients. All are divided by the same
conductor normalization to make the moment at one the relative residue. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsCMField K],
    let F := maximalRealSubfield K
    let d := finrank ℚ F
    let a := log (|(discr K : ℝ)| / |(discr F : ℝ)|)
    ∃ (f g : ℝ → ℂ) (h : ℝ → ℝ) (W : ℂ),
      ‖W‖ = 1 ∧ IntegrableOn f (Ioi 0) ∧
      (∀ x : ℝ, 0 < x → f x = W / (x:ℂ) * g x⁻¹) ∧
      (∀ x : ℝ, 0 < x → 0 ≤ h x) ∧
      (∀ x : ℝ, 1 < x → ‖f x‖ ≤ h x ∧ ‖g x‖ ≤ h x) ∧
      (mellin f 1).re = dedekindZeta_residue K / dedekindZeta_residue F ∧
      ∀ t : ℝ, 0 < t →
        IntegrableOn (fun x : ℝ => h x * x^t) (Ioi 0) ∧
        (∫ x in Ioi (0:ℝ), h x * x^t) =
          exp (a*t/2) * (π^(-t/2)*Real.Gamma (1+t/2))^d *
          (dedekindZeta F (1+(t:ℂ))).re

/-- At a real argument greater than one, compare the ideal Euler factors of
a totally real field with one copy of the Riemann zeta function per degree. -/
def H2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (t : ℝ), 0 < t →
    (dedekindZeta F (1+(t:ℂ))).re ≤ (riemannZeta (1+(t:ℂ))).re ^ finrank ℚ F

theorem main : H1 → H2 → OMA.R_Erdos90_erdos_90_variants_sawin_explicit_R1_H3_R1_H3_R1.H2 := by
  intro hecke euler K _ _ _
  let F := maximalRealSubfield K
  let d := finrank ℚ F
  let a := log (|(discr K : ℝ)| / |(discr F : ℝ)|)
  have dn : 0 < d := finrank_pos
  have dr : 0 < (d:ℝ) := by exact_mod_cast dn
  have dl : 2*(d:ℝ)/5 ≤ a := OMA.Louboutin.cm_log_discriminant_ratio K
  have ha : 0 < a := by linarith
  let t := 2*(d:ℝ)/a
  have ht : 0 < t := div_pos (by positivity) ha
  have h5 : t ≤ 5 := (div_le_iff₀ ha).mpr (by linarith)
  let A := π ^ (-t/2) * Real.Gamma (1+t/2)
  let z := (riemannZeta (1+(t:ℂ))).re
  let rF := dedekindZeta_residue F
  have ap : 0 < A := mul_pos (rpow_pos_of_pos pi_pos _) (Gamma_pos_of_pos (by linarith))
  have zp : 0 ≤ z := zero_le_one.trans (OMA.Louboutin.real_zeta_one_le ht)
  have rp : 0 ≤ rF := (dedekindZeta_residue_pos F).le
  have base : A*z ≤ 1/t := (le_div_iff₀ ht).mpr (by
    have mid := OMA.Louboutin.zeta_midpoint_bound ht
    push_cast at mid
    have b := OMA.LouboutinScalar.odd_factor_bound_of_midpoint ht h5 mid
    change t*(A*z) ≤ 1 at b
    linarith only [b])
  have value : exp (a*t/2)/t^d = (exp 1*a/(2*(d:ℝ)))^d :=
    OMA.LouboutinParameter.value_at_minimizer ha dn
  obtain ⟨f,g,h,W,hW,hi,refl,hn,dom,one,hm⟩ := hecke K
  obtain ⟨hint,hval⟩ := hm t ht
  have eq : 1+t-1 = t := by ring
  have maj : ‖mellin f 1‖ ≤ 2 * ∫ x in Ioi (0:ℝ), h x*x^t := by
    simpa only [eq] using OMA.Louboutin.hecke_mellin_majorant f g h W
      (s:=1+t) (by linarith) hW hi refl hn dom (by simpa only [eq] using hint)
  rw [hval] at maj
  have bound := one ▸ (Complex.re_le_norm (mellin f 1)).trans maj
  change dedekindZeta_residue K ≤ rF*(2*(exp 1*a/(2*(d:ℝ)))^d)
  calc
    dedekindZeta_residue K ≤ rF*(2*(exp (a*t/2)*A^d))*(dedekindZeta F (1+(t:ℂ))).re := by
      change dedekindZeta_residue K / rF ≤ 2*(exp (a*t/2)*A^d*(dedekindZeta F (1+(t:ℂ))).re) at bound
      linarith only [(div_le_iff₀ (dedekindZeta_residue_pos F)).mp bound]
    _ ≤ rF*(2*(exp (a*t/2)*A^d))*z^d := mul_le_mul_of_nonneg_left (euler F t ht) (by positivity)
    _ = rF*(2*(exp (a*t/2)*(A*z)^d)) := by rw [mul_pow]; ring
    _ ≤ rF*(2*(exp (a*t/2)*(1/t)^d)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_nonneg ap.le zp) base d) (exp_pos _).le) (by norm_num)) rp
    _ = rF*(2*(exp 1*a/(2*(d:ℝ)))^d) := by rw [div_pow,one_pow,← value]; ring

end OMA.R_Erdos90_erdos_90_variants_sawin_explicit_R1_H3_R1_H3_R1_H2_R2
