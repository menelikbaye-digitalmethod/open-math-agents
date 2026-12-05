import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R2
import Mathlib

/-!
# Guth–Maynard Section 13.1 zero-density reduction on dyadic height bands

Reduces the pointwise dyadic-band zero-density target
`OMA.R_DensityHypothesis_guth_maynard_zero_density_R2.H2` (`17/30 < q < 1`)
following Section 13.1 of L. Guth and J. Maynard, *New large value estimates
for Dirichlet polynomials* (`arXiv:2405.20552`, *Annals of Mathematics*), with
zero-auxiliary-`def` adaptations of MIT-0 components by S. McColm
(`https://github.com/smccolm/Lean`, commit `6e2d10c6c225`, MIT No Attribution):

1. **Montgomery's discrete mean-value theorem and Halász–Montgomery `L²` bound**
   (proved unconditionally in-file via Fourier sawtooth Hilbert inequality,
   logarithmic kernel error bound, and unit-interval Sobolev trace).
2. **Subpolynomial divisor and `k`-fold factorization bounds, exact Dirichlet
   polynomial `k`-th power identity, and simultaneous dyadic-block + ordinate
   pigeonholing** (proved unconditionally in-file).
3. **Abel Mellin continuation of `ζ(s)`, Euler/Möbius lower bound on `Re(s) = 2`,
   Jensen local zero-multiplicity bound, Phragmén–Lindelöf `β`-dependence removal,
   and weighted `1`-separated ordinate extraction** (proved unconditionally in-file).
4. **Complete Section 13.1 integer-power selection (`2 ≤ k ≤ 101`), scale split
   at `T^{α(q)}`, and three-regime exponent comparison** across `(17/30, 7/10]`,
   `(7/10, 4/5)`, and `[4/5, 1)`.
-/

namespace OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1

section
open Complex Set Finset
open scoped BigOperators Interval ComplexConjugate
private lemma pigeonhole_real_sum (n : ℕ) (a : ℕ → ℝ) (S : ℝ)
    (hS : S ≤ ∑ i ∈ Finset.range n, a i) (hn : 0 < n) :
    ∃ i ∈ Finset.range n, S / n ≤ a i := by
  by_contra h
  push Not at h
  have h_sum : ∑ i ∈ Finset.range n, a i < ∑ _i ∈ Finset.range n, (S / n) := by
    apply Finset.sum_lt_sum
    · intro i hi
      exact le_of_lt (h i hi)
    · exact ⟨0, Finset.mem_range.mpr hn, h 0 (Finset.mem_range.mpr hn)⟩
  have h_sum_eq : ∑ _i ∈ Finset.range n, (S / n) = S := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hn_real : (n : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hn
    exact mul_div_cancel₀ S hn_real
  rw [h_sum_eq] at h_sum
  linarith

private lemma sum_sq_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 := by
  have h_CS := Finset.sum_mul_sq_le_sq_mul_sq s f (fun _ => 1)
  have h_sum_one : ∑ _i ∈ s, (1 : ℝ) ^ 2 = (s.card : ℝ) := by
    simp only [one_pow, sum_const, nsmul_eq_mul, mul_one]
  have h_sum_f : ∑ i ∈ s, f i * 1 = ∑ i ∈ s, f i := by
    apply Finset.sum_congr rfl
    intro x _
    rw [mul_one]
  rw [h_sum_f, h_sum_one, mul_comm] at h_CS
  exact h_CS

private lemma integral_cexp_int (k : ℤ) :
    (∫ x : ℝ in 0..2 * Real.pi,
      Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) =
      if k = 0 then (2 * Real.pi : ℝ) else 0 := by
  by_cases hk : k = 0
  · subst k
    simp
  · simp only [hk, if_false]
    have hc : Complex.I * (k : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hk)
    rw [integral_exp_mul_complex hc]
    have hcexp :
        Complex.exp (Complex.I * (k : ℂ) * (((2 * Real.pi : ℝ) : ℂ))) = 1 := by
      rw [show Complex.I * (k : ℂ) * (((2 * Real.pi : ℝ) : ℂ)) =
          (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I k
    rw [hcexp]
    simp

private lemma integral_conj_fourier_term_mul_fourier_term (a b : ℂ) (n m : ℤ) :
    (∫ x : ℝ in 0..2 * Real.pi,
      conj (a * Complex.exp (Complex.I * (n : ℂ) * (x : ℂ))) *
        (b * Complex.exp (Complex.I * (m : ℂ) * (x : ℂ)))) =
      if n = m then (2 * Real.pi : ℝ) * (conj a * b) else 0 := by
  have hfun : ∀ x : ℝ,
      conj (a * Complex.exp (Complex.I * (n : ℂ) * (x : ℂ))) *
          (b * Complex.exp (Complex.I * (m : ℂ) * (x : ℂ))) =
        (conj a * b) * Complex.exp (Complex.I * ((m - n : ℤ) : ℂ) * (x : ℂ)) := by
    intro x
    rw [map_mul, ← Complex.exp_conj]
    simp only [map_mul, conj_I, map_intCast, conj_ofReal, neg_mul]
    rw [show (conj a * Complex.exp (-(Complex.I * (n : ℂ) * (x : ℂ)))) *
          (b * Complex.exp (Complex.I * (m : ℂ) * (x : ℂ))) =
        (conj a * b) * (Complex.exp (-(Complex.I * (n : ℂ) * (x : ℂ))) *
          Complex.exp (Complex.I * (m : ℂ) * (x : ℂ))) by ring]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring_nf
  simp_rw [hfun]
  rw [intervalIntegral.integral_const_mul (conj a * b)]
  rw [integral_cexp_int (m - n)]
  by_cases hnm : n = m
  · subst m
    simp
    ring
  · have hsub : m - n ≠ 0 := sub_ne_zero.mpr (Ne.symm hnm)
    simp [hnm, hsub]

private lemma integral_norm_sq_trigPoly (s : Finset ℤ) (a : ℤ → ℂ) :
    (∫ x : ℝ in 0..2 * Real.pi,
      ‖∑ n ∈ s, a n * Complex.exp (Complex.I * (n : ℂ) * (x : ℂ))‖ ^ 2) =
      2 * Real.pi * ∑ n ∈ s, ‖a n‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  have hpoint : ∀ x : ℝ,
      ((‖∑ n ∈ s, a n * Complex.exp (Complex.I * (n : ℂ) * (x : ℂ))‖ ^ 2 : ℝ) : ℂ) =
        ∑ m ∈ s, ∑ n ∈ s,
          conj (a n * Complex.exp (Complex.I * (n : ℂ) * (x : ℂ))) *
            (a m * Complex.exp (Complex.I * (m : ℂ) * (x : ℂ))) := by
    intro x
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
    simp only [map_sum, Finset.sum_mul, Finset.mul_sum]
  simp_rw [hpoint]
  rw [intervalIntegral.integral_finsetSum]
  · calc
      (∑ m ∈ s, ∫ x : ℝ in 0..2 * Real.pi, ∑ n ∈ s,
          conj (a n * Complex.exp (Complex.I * (n : ℂ) * (x : ℂ))) *
            (a m * Complex.exp (Complex.I * (m : ℂ) * (x : ℂ)))) =
          ∑ m ∈ s, ∑ n ∈ s, ∫ x : ℝ in 0..2 * Real.pi,
            conj (a n * Complex.exp (Complex.I * (n : ℂ) * (x : ℂ))) *
              (a m * Complex.exp (Complex.I * (m : ℂ) * (x : ℂ))) := by
        apply Finset.sum_congr rfl
        intro m _hm
        exact intervalIntegral.integral_finsetSum (fun n _hn => by
          apply Continuous.intervalIntegrable
          fun_prop)
      _ = (2 * Real.pi : ℝ) * ∑ n ∈ s, conj (a n) * a n := by
        simp_rw [integral_conj_fourier_term_mul_fourier_term]
        simp [Finset.mul_sum]
      _ = ↑(2 * Real.pi * ∑ n ∈ s, ‖a n‖ ^ 2) := by
        push_cast
        congr 1
        apply Finset.sum_congr rfl
        intro n _hn
        rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq,
          Complex.normSq_eq_conj_mul_self]
  · intro m _hm
    apply Continuous.intervalIntegrable
    fun_prop

private lemma integral_sawtooth_cexp (k : ℤ) (hk : k ≠ 0) :
    (∫ x : ℝ in 0..2 * Real.pi,
      ((Real.pi - x : ℝ) : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) =
      2 * Real.pi * Complex.I / (k : ℂ) := by
  let c : ℂ := Complex.I * (k : ℂ)
  have hc : c ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hk)
  let v : ℝ → ℂ := fun x => Complex.exp (c * (x : ℂ)) / c
  have hv : ∀ x : ℝ, HasDerivAt v (Complex.exp (c * (x : ℂ))) x := by
    intro x
    dsimp [v]
    have h1 : HasDerivAt (fun y : ℝ => c * (y : ℂ)) (c * 1) x :=
      ((hasDerivAt_id x).ofReal_comp).const_mul c
    have h2 : HasDerivAt (fun y : ℝ => Complex.exp (c * (y : ℂ))) (Complex.exp (c * (x : ℂ)) * (c * 1)) x :=
      (Complex.hasDerivAt_exp (c * (x : ℂ))).comp x h1
    exact (h2.div_const c).congr_deriv (by field_simp [hc])
  have hu : ∀ x : ℝ, HasDerivAt (fun y : ℝ => ((Real.pi - y : ℝ) : ℂ)) (-1) x := by
    intro x
    exact (((hasDerivAt_const x Real.pi).sub (hasDerivAt_id x)).ofReal_comp).congr_deriv (by norm_num)
  have hu' : IntervalIntegrable (fun _ : ℝ => (-1 : ℂ)) MeasureTheory.volume 0
      (2 * Real.pi) := continuous_const.intervalIntegrable _ _
  have hv' : IntervalIntegrable (fun y : ℝ => Complex.exp (c * (y : ℂ)))
      MeasureTheory.volume 0 (2 * Real.pi) := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := (0 : ℝ)) (b := 2 * Real.pi)
    (u := fun y : ℝ => ((Real.pi - y : ℝ) : ℂ))
    (u' := fun _ => (-1 : ℂ)) (v := v)
    (v' := fun y => Complex.exp (c * (y : ℂ)))
    (fun x _ => hu x) (fun x _ => hv x) hu' hv'
  change (∫ x : ℝ in 0..2 * Real.pi,
      ((Real.pi - x : ℝ) : ℂ) * Complex.exp (c * (x : ℂ))) = _
  rw [show (∫ x : ℝ in 0..2 * Real.pi,
      ((Real.pi - x : ℝ) : ℂ) * Complex.exp (c * (x : ℂ))) = _ by
        simpa only using hparts]
  have hcexp : Complex.exp (c * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
    dsimp [c]
    rw [show Complex.I * (k : ℂ) * ((2 * Real.pi : ℝ) : ℂ) =
        (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I k
  have hv0 : v 0 = 1 / c := by simp [v]
  have hv2 : v (2 * Real.pi) = 1 / c := by
    change Complex.exp (c * (((2 * Real.pi : ℝ) : ℂ))) / c = 1 / c
    rw [hcexp]
  have hvint : (∫ x : ℝ in 0..2 * Real.pi, v x) = 0 := by
    simp only [v, div_eq_mul_inv]
    rw [intervalIntegral.integral_mul_const c⁻¹
      (fun x : ℝ => Complex.exp (c * (x : ℂ))), integral_exp_mul_complex hc, hcexp]
    simp
  have hterm : (∫ x : ℝ in 0..2 * Real.pi, (-1 : ℂ) * v x) = 0 := by
    rw [intervalIntegral.integral_const_mul (-1 : ℂ) v, hvint, mul_zero]
  rw [hv0, hv2, hterm, sub_zero]
  dsimp [c]
  field_simp
  rw [Complex.I_sq]
  push_cast
  ring_nf

private lemma integral_sawtooth_cexp_all (k : ℤ) :
    (∫ x : ℝ in 0..2 * Real.pi,
      ((Real.pi - x : ℝ) : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) =
      if k = 0 then 0 else 2 * Real.pi * Complex.I / (k : ℂ) := by
  by_cases hk : k = 0
  · subst k
    simp
    simp_rw [← Complex.ofReal_sub]
    rw [intervalIntegral.integral_ofReal]
    norm_cast
    rw [intervalIntegral.integral_sub (f := fun _ : ℝ => Real.pi) (g := fun x : ℝ => x)
      (continuous_const.intervalIntegrable 0 (2 * Real.pi))
      (continuous_id.intervalIntegrable 0 (2 * Real.pi))]
    simp
    ring_nf
  · simpa only [hk, if_false] using integral_sawtooth_cexp k hk

private lemma integral_sawtooth_conj_fourier_mul_fourier (a b : ℂ) (n m : ℤ) :
    (∫ x : ℝ in 0..2 * Real.pi,
      ((Real.pi - x : ℝ) : ℂ) *
        (conj (a * Complex.exp (Complex.I * (n : ℂ) * (x : ℂ))) *
          (b * Complex.exp (Complex.I * (m : ℂ) * (x : ℂ))))) =
      if n = m then 0 else
        2 * Real.pi * Complex.I * (conj a * b / ((m - n : ℤ) : ℂ)) := by
  have hfourier : ∀ x : ℝ,
      conj (a * Complex.exp (Complex.I * (n : ℂ) * (x : ℂ))) *
          (b * Complex.exp (Complex.I * (m : ℂ) * (x : ℂ))) =
        (conj a * b) * Complex.exp (Complex.I * ((m - n : ℤ) : ℂ) * (x : ℂ)) := by
    intro x
    rw [map_mul, ← Complex.exp_conj]
    simp only [map_mul, conj_I, map_intCast, conj_ofReal, neg_mul]
    rw [show (conj a * Complex.exp (-(Complex.I * (n : ℂ) * (x : ℂ)))) *
          (b * Complex.exp (Complex.I * (m : ℂ) * (x : ℂ))) =
        (conj a * b) * (Complex.exp (-(Complex.I * (n : ℂ) * (x : ℂ))) *
          Complex.exp (Complex.I * (m : ℂ) * (x : ℂ))) by ring]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring_nf
  simp_rw [hfourier]
  calc
    (∫ x : ℝ in 0..2 * Real.pi,
      ((Real.pi - x : ℝ) : ℂ) * ((conj a * b) *
        Complex.exp (Complex.I * ((m - n : ℤ) : ℂ) * (x : ℂ)))) =
        ∫ x : ℝ in 0..2 * Real.pi, (conj a * b) *
          (((Real.pi - x : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((m - n : ℤ) : ℂ) * (x : ℂ))) := by
      apply intervalIntegral.integral_congr
      intro x _hx
      ring
    _ = (conj a * b) * (∫ x : ℝ in 0..2 * Real.pi,
        ((Real.pi - x : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((m - n : ℤ) : ℂ) * (x : ℂ))) :=
      intervalIntegral.integral_const_mul (conj a * b) _
    _ = if n = m then 0 else
        2 * Real.pi * Complex.I * (conj a * b / ((m - n : ℤ) : ℂ)) := by
      rw [integral_sawtooth_cexp_all]
      by_cases hnm : n = m
      · simp [hnm]
      · have hsub : m - n ≠ 0 := sub_ne_zero.mpr (Ne.symm hnm)
        simp only [hnm, if_false, hsub]
        ring

private theorem hilbertForm_norm_le (s : Finset ℤ) (a b : ℤ → ℂ) :
    ‖∑ m ∈ s, ∑ n ∈ s,
      if n = m then (0 : ℂ) else conj (a n) * b m / ((m - n : ℤ) : ℂ)‖ ≤
      Real.pi * ((∑ n ∈ s, ‖a n‖ ^ 2) + ∑ n ∈ s, ‖b n‖ ^ 2) := by
  let trigA : ℝ → ℂ := fun x => ∑ n ∈ s, a n * Complex.exp (Complex.I * (n : ℂ) * (x : ℂ))
  let trigB : ℝ → ℂ := fun x => ∑ n ∈ s, b n * Complex.exp (Complex.I * (n : ℂ) * (x : ℂ))
  let H : ℂ := ∑ m ∈ s, ∑ n ∈ s,
    if n = m then (0 : ℂ) else conj (a n) * b m / ((m - n : ℤ) : ℂ)
  let F : ℝ → ℂ := fun x => ((Real.pi - x : ℝ) : ℂ) * (conj (trigA x) * trigB x)
  let G : ℝ → ℝ := fun x => Real.pi * (‖trigA x‖ ^ 2 + ‖trigB x‖ ^ 2)
  have htwoPi : 0 ≤ 2 * Real.pi := by positivity
  have haCont : Continuous trigA := by dsimp [trigA]; fun_prop
  have hbCont : Continuous trigB := by dsimp [trigB]; fun_prop
  have hFcont : Continuous F := by dsimp [F]; fun_prop (disch := aesop)
  have hGcont : Continuous G := by dsimp [G]; fun_prop (disch := aesop)
  have hIdent : (∫ x : ℝ in 0..2 * Real.pi, F x) = 2 * Real.pi * Complex.I * H := by
    have hexpand : ∀ x : ℝ, F x = ∑ m ∈ s, ∑ n ∈ s,
        ((Real.pi - x : ℝ) : ℂ) *
          (conj (a n * Complex.exp (Complex.I * (n : ℂ) * (x : ℂ))) *
            (b m * Complex.exp (Complex.I * (m : ℂ) * (x : ℂ)))) := by
      intro x
      dsimp [F, trigA, trigB]
      simp only [map_sum, Finset.sum_mul, Finset.mul_sum]
    simp_rw [hexpand]
    rw [intervalIntegral.integral_finsetSum]
    · calc
        (∑ m ∈ s, ∫ x : ℝ in 0..2 * Real.pi, ∑ n ∈ s,
            ((Real.pi - x : ℝ) : ℂ) *
              (conj (a n * Complex.exp (Complex.I * (n : ℂ) * (x : ℂ))) *
                (b m * Complex.exp (Complex.I * (m : ℂ) * (x : ℂ))))) =
            ∑ m ∈ s, ∑ n ∈ s, ∫ x : ℝ in 0..2 * Real.pi,
              ((Real.pi - x : ℝ) : ℂ) *
                (conj (a n * Complex.exp (Complex.I * (n : ℂ) * (x : ℂ))) *
                  (b m * Complex.exp (Complex.I * (m : ℂ) * (x : ℂ)))) := by
          apply Finset.sum_congr rfl
          intro m _hm
          exact intervalIntegral.integral_finsetSum (fun n _hn => by
            apply Continuous.intervalIntegrable
            fun_prop)
        _ = 2 * Real.pi * Complex.I * H := by
          simp_rw [integral_sawtooth_conj_fourier_mul_fourier]
          dsimp [H]
          simp only [Finset.mul_sum, mul_ite, mul_zero]
    · intro m _hm
      apply Continuous.intervalIntegrable
      fun_prop
  have hNormIntegral : ‖∫ x : ℝ in 0..2 * Real.pi, F x‖ ≤
      ∫ x : ℝ in 0..2 * Real.pi, ‖F x‖ :=
    intervalIntegral.norm_integral_le_integral_norm htwoPi
  have hPointwiseIntegral : (∫ x : ℝ in 0..2 * Real.pi, ‖F x‖) ≤
      ∫ x : ℝ in 0..2 * Real.pi, G x := by
    apply intervalIntegral.integral_mono_on htwoPi
      (hFcont.norm.intervalIntegrable 0 (2 * Real.pi))
      (hGcont.intervalIntegrable 0 (2 * Real.pi))
    intro x hx
    have hpi : 0 ≤ Real.pi := Real.pi_pos.le
    have hw : |Real.pi - x| ≤ Real.pi := by
      rw [abs_le]
      constructor <;> linarith [hx.1, hx.2]
    have huv : ‖trigA x‖ * ‖trigB x‖ ≤ ‖trigA x‖ ^ 2 + ‖trigB x‖ ^ 2 := by
      nlinarith [sq_nonneg (‖trigA x‖ - ‖trigB x‖)]
    dsimp [F, G]
    calc
      ‖((Real.pi - x : ℝ) : ℂ) * (conj (trigA x) * trigB x)‖ =
          |Real.pi - x| * (‖trigA x‖ * ‖trigB x‖) := by
        simp only [norm_mul, norm_conj, norm_real, Real.norm_eq_abs]
      _ ≤ Real.pi * (‖trigA x‖ * ‖trigB x‖) :=
        mul_le_mul_of_nonneg_right hw (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ ≤ Real.pi * (‖trigA x‖ ^ 2 + ‖trigB x‖ ^ 2) :=
        mul_le_mul_of_nonneg_left huv hpi
  have hGIntegral : (∫ x : ℝ in 0..2 * Real.pi, G x) =
      2 * Real.pi * Real.pi * ((∑ n ∈ s, ‖a n‖ ^ 2) + ∑ n ∈ s, ‖b n‖ ^ 2) := by
    dsimp [G]
    have haInt : IntervalIntegrable (fun x : ℝ => ‖trigA x‖ ^ 2) MeasureTheory.volume 0 (2 * Real.pi) :=
      (Continuous.pow haCont.norm 2).intervalIntegrable 0 (2 * Real.pi)
    have hbInt : IntervalIntegrable (fun x : ℝ => ‖trigB x‖ ^ 2) MeasureTheory.volume 0 (2 * Real.pi) :=
      (Continuous.pow hbCont.norm 2).intervalIntegrable 0 (2 * Real.pi)
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add haInt hbInt]
    dsimp [trigA, trigB]
    rw [integral_norm_sq_trigPoly, integral_norm_sq_trigPoly]
    ring
  have hScaled : 2 * Real.pi * ‖H‖ ≤
      2 * Real.pi * Real.pi * ((∑ n ∈ s, ‖a n‖ ^ 2) + ∑ n ∈ s, ‖b n‖ ^ 2) := by
    calc
      2 * Real.pi * ‖H‖ = ‖∫ x : ℝ in 0..2 * Real.pi, F x‖ := by
        rw [hIdent]
        simp only [norm_mul, norm_real, Real.norm_eq_abs, norm_I]
        have hnormTwo : ‖(2 : ℂ)‖ = 2 := by norm_num
        rw [hnormTwo, abs_of_pos Real.pi_pos]
        ring
      _ ≤ ∫ x : ℝ in 0..2 * Real.pi, ‖F x‖ := hNormIntegral
      _ ≤ ∫ x : ℝ in 0..2 * Real.pi, G x := hPointwiseIntegral
      _ = _ := hGIntegral
  have hpiPos : 0 < Real.pi := Real.pi_pos
  dsimp [H] at hScaled
  nlinarith

private theorem nat_hilbertForm_norm_le (s : Finset ℕ) (a b : ℕ → ℂ) :
    ‖∑ m ∈ s, ∑ n ∈ s, if n = m then (0 : ℂ) else
        conj (a n) * b m / (((m : ℤ) - (n : ℤ) : ℤ) : ℂ)‖ ≤
      Real.pi * ((∑ n ∈ s, ‖a n‖ ^ 2) + ∑ n ∈ s, ‖b n‖ ^ 2) := by
  let sz : Finset ℤ := s.image (fun n : ℕ => (n : ℤ))
  let az : ℤ → ℂ := fun z => if 0 ≤ z then a z.toNat else 0
  let bz : ℤ → ℂ := fun z => if 0 ≤ z then b z.toNat else 0
  have h := hilbertForm_norm_le sz az bz
  simpa [sz, az, bz] using h

private lemma abs_inv_log_sub_sub_div_le_one {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hxy : x ≠ y) :
    |(Real.log y - Real.log x)⁻¹ - x / (y - x)| ≤ 1 := by
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · let d := y - x
    have hd : 0 < d := sub_pos.mpr hlt
    have hr : 0 < y / x := div_pos hy hx
    have hlog : Real.log y - Real.log x = Real.log (y / x) := by
      rw [Real.log_div hy.ne' hx.ne']
    have hLpos : 0 < Real.log (y / x) := Real.log_pos ((one_lt_div hx).2 hlt)
    have hLower : d / y ≤ Real.log (y / x) := by
      have := Real.one_sub_inv_le_log_of_pos hr
      dsimp [d]
      convert this using 1; field_simp
    have hUpper : Real.log (y / x) ≤ d / x := by
      have := Real.log_le_sub_one_of_pos hr
      dsimp [d]
      convert this using 1; field_simp
    have hInvLower : x / d ≤ (Real.log (y / x))⁻¹ := by
      calc
        x / d = (d / x)⁻¹ := by rw [inv_div]
        _ ≤ (Real.log (y / x))⁻¹ := inv_anti₀ hLpos hUpper
    have hInvUpper : (Real.log (y / x))⁻¹ ≤ y / d := by
      calc
        (Real.log (y / x))⁻¹ ≤ (d / y)⁻¹ := inv_anti₀ (div_pos hd hy) hLower
        _ = y / d := by rw [inv_div]
    rw [hlog, abs_le]
    have hyd : y / d = x / d + 1 := by
      have hone : (1 : ℝ) = d / d := (div_self hd.ne').symm
      rw [hone, ← add_div]
      dsimp [d]
      ring
    constructor <;> linarith
  · let d := x - y
    have hd : 0 < d := sub_pos.mpr hgt
    have hr : 0 < x / y := div_pos hx hy
    have hlog : Real.log y - Real.log x = -Real.log (x / y) := by
      rw [Real.log_div hx.ne' hy.ne']
      ring
    have hLpos : 0 < Real.log (x / y) := Real.log_pos ((one_lt_div hy).2 hgt)
    have hLower : d / x ≤ Real.log (x / y) := by
      have := Real.one_sub_inv_le_log_of_pos hr
      dsimp [d]
      convert this using 1; field_simp
    have hUpper : Real.log (x / y) ≤ d / y := by
      have := Real.log_le_sub_one_of_pos hr
      dsimp [d]
      convert this using 1; field_simp
    have hInvLower : y / d ≤ (Real.log (x / y))⁻¹ := by
      calc
        y / d = (d / y)⁻¹ := by rw [inv_div]
        _ ≤ (Real.log (x / y))⁻¹ := inv_anti₀ hLpos hUpper
    have hInvUpper : (Real.log (x / y))⁻¹ ≤ x / d := by
      calc
        (Real.log (x / y))⁻¹ ≤ (d / x)⁻¹ := inv_anti₀ (div_pos hd hx) hLower
        _ = x / d := by rw [inv_div]
    have hyx : y - x = -d := by dsimp [d]; ring
    have hxd : x / d = y / d + 1 := by
      have hone : (1 : ℝ) = d / d := (div_self hd.ne').symm
      rw [hone, ← add_div]
      dsimp [d]
      ring
    rw [hlog, inv_neg, hyx, div_neg, abs_le]
    constructor <;> linarith

private lemma norm_complex_log_kernel_error_le_one {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hnm : n ≠ m) :
    ‖(((Real.log m - Real.log n)⁻¹ : ℝ) : ℂ) -
        (n : ℂ) / (((m : ℤ) - (n : ℤ) : ℤ) : ℂ)‖ ≤ 1 := by
  have hreal := abs_inv_log_sub_sub_div_le_one
    (show (0 : ℝ) < n by exact_mod_cast hn)
    (show (0 : ℝ) < m by exact_mod_cast hm)
    (by exact_mod_cast hnm)
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_intCast]
  rw [← Complex.ofReal_div, ← Complex.ofReal_sub]
  rw [Complex.norm_real, Real.norm_eq_abs]
  norm_cast at hreal ⊢

private theorem logHilbertQuad_norm_le (N : ℕ) (a : ℕ → ℂ) (hN : 0 < N) :
    ‖∑ m ∈ Finset.Ioc N (2 * N), ∑ n ∈ Finset.Ioc N (2 * N),
      if n = m then (0 : ℂ) else
        conj (a n) * a m / (((Real.log m - Real.log n : ℝ) : ℂ))‖ ≤
      (5 * Real.pi + 1) * (N : ℝ) *
        ∑ n ∈ Finset.Ioc N (2 * N), ‖a n‖ ^ 2 := by
  let s := Finset.Ioc N (2 * N)
  let mainQ : ℂ := ∑ m ∈ s, ∑ n ∈ s,
    if n = m then 0 else conj (a n) * a m * (n : ℂ) / (((m : ℤ) - (n : ℤ) : ℤ) : ℂ)
  let errQ : ℂ := ∑ m ∈ s, ∑ n ∈ s,
    if n = m then 0 else conj (a n) * a m *
      (((((Real.log m - Real.log n)⁻¹ : ℝ) : ℂ)) -
        (n : ℂ) / (((m : ℤ) - (n : ℤ) : ℤ) : ℂ))
  have hSplit :
      (∑ m ∈ s, ∑ n ∈ s, if n = m then (0 : ℂ) else
        conj (a n) * a m / (((Real.log m - Real.log n : ℝ) : ℂ))) = mainQ + errQ := by
    dsimp [mainQ, errQ]
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro m _hm
    apply Finset.sum_congr rfl
    intro n _hn
    by_cases hnm : n = m
    · simp [hnm]
    · simp only [hnm, if_false, div_eq_mul_inv, ← Complex.ofReal_inv]
      ring
  have hErr : ‖errQ‖ ≤ (N : ℝ) * ∑ n ∈ s, ‖a n‖ ^ 2 := by
    have hterm : ∀ m ∈ s, ∀ n ∈ s,
        ‖if n = m then (0 : ℂ) else conj (a n) * a m *
          (((((Real.log m - Real.log n)⁻¹ : ℝ) : ℂ)) -
            (n : ℂ) / (((m : ℤ) - (n : ℤ) : ℤ) : ℂ))‖ ≤
          ‖a n‖ * ‖a m‖ := by
      intro m hm n hn
      by_cases hnm : n = m
      · simp [hnm, mul_nonneg]
      · simp only [hnm, if_false, norm_mul, norm_conj]
        have hnPos : 0 < n := lt_trans hN (Finset.mem_Ioc.mp hn).1
        have hmPos : 0 < m := lt_trans hN (Finset.mem_Ioc.mp hm).1
        have hk := norm_complex_log_kernel_error_le_one hnPos hmPos hnm
        exact (mul_le_mul_of_nonneg_left hk
          (mul_nonneg (norm_nonneg (a n)) (norm_nonneg (a m)))).trans_eq (mul_one _)
    calc
      ‖errQ‖ ≤ ∑ m ∈ s, ∑ n ∈ s, ‖a n‖ * ‖a m‖ :=
        norm_sum_le_of_le s (fun m hm => norm_sum_le_of_le s (fun n hn => hterm m hm n hn))
      _ = (∑ n ∈ s, ‖a n‖) ^ 2 := by rw [pow_two]; simp only [Finset.mul_sum, Finset.sum_mul]
      _ ≤ (s.card : ℝ) * ∑ n ∈ s, ‖a n‖ ^ 2 := sum_sq_le_card_mul_sum_sq s (fun n => ‖a n‖)
      _ = (N : ℝ) * ∑ n ∈ s, ‖a n‖ ^ 2 := by
        have hcard : s.card = N := by dsimp [s]; simp; omega
        rw [hcard]
  let sc : ℕ → ℂ := fun n => (n : ℂ) / (N : ℂ) * a n
  have hMain : ‖mainQ‖ ≤ (5 * Real.pi) * (N : ℝ) * ∑ n ∈ s, ‖a n‖ ^ 2 := by
    let H : ℂ := ∑ m ∈ s, ∑ n ∈ s,
      if n = m then 0 else conj (sc n) * a m / (((m : ℤ) - (n : ℤ) : ℤ) : ℂ)
    have hEq : mainQ = (N : ℂ) * H := by
      dsimp [mainQ, H, sc]
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m _hm
      apply Finset.sum_congr rfl
      intro n _hn
      by_cases hnm : n = m
      · simp [hnm]
      · simp only [hnm, if_false, map_mul, map_div₀, map_natCast]
        have hNC : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
        field_simp
    have hHilbert := nat_hilbertForm_norm_le s sc a
    have hScL2 : (∑ n ∈ s, ‖sc n‖ ^ 2) ≤ 4 * ∑ n ∈ s, ‖a n‖ ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro n hn
      have hNR : (0 : ℝ) < N := by exact_mod_cast hN
      have hnUpper : (n : ℝ) ≤ 2 * N := by exact_mod_cast (Finset.mem_Ioc.mp hn).2
      have hratio : (n : ℝ) / (N : ℝ) ≤ 2 := by rw [div_le_iff₀ hNR]; nlinarith
      have hratioNonneg : 0 ≤ (n : ℝ) / (N : ℝ) := by positivity
      have hnormRatio : ‖(n : ℂ) / (N : ℂ)‖ = (n : ℝ) / (N : ℝ) := by
        rw [norm_div, Complex.norm_natCast, Complex.norm_natCast]
      dsimp [sc]
      rw [norm_mul, hnormRatio]
      have hrsq : ((n : ℝ) / (N : ℝ)) ^ 2 ≤ 4 := by nlinarith
      calc
        ((n : ℝ) / (N : ℝ) * ‖a n‖) ^ 2 = ((n : ℝ) / (N : ℝ)) ^ 2 * ‖a n‖ ^ 2 := by ring
        _ ≤ 4 * ‖a n‖ ^ 2 := mul_le_mul_of_nonneg_right hrsq (sq_nonneg ‖a n‖)
    have hH : ‖H‖ ≤ 5 * Real.pi * ∑ n ∈ s, ‖a n‖ ^ 2 := by
      calc
        ‖H‖ ≤ Real.pi * ((∑ n ∈ s, ‖sc n‖ ^ 2) + ∑ n ∈ s, ‖a n‖ ^ 2) := hHilbert
        _ ≤ Real.pi * (4 * (∑ n ∈ s, ‖a n‖ ^ 2) + ∑ n ∈ s, ‖a n‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (add_le_add hScL2 le_rfl) Real.pi_pos.le
        _ = 5 * Real.pi * ∑ n ∈ s, ‖a n‖ ^ 2 := by ring
    rw [hEq, norm_mul, Complex.norm_natCast]
    calc
      (N : ℝ) * ‖H‖ ≤ (N : ℝ) * (5 * Real.pi * ∑ n ∈ s, ‖a n‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hH (Nat.cast_nonneg N)
      _ = (5 * Real.pi) * (N : ℝ) * ∑ n ∈ s, ‖a n‖ ^ 2 := by ring
  change ‖∑ m ∈ s, ∑ n ∈ s, _‖ ≤ (5 * Real.pi + 1) * (N : ℝ) * ∑ n ∈ s, ‖a n‖ ^ 2
  rw [hSplit]
  calc
    ‖mainQ + errQ‖ ≤ ‖mainQ‖ + ‖errQ‖ := norm_add_le _ _
    _ ≤ (5 * Real.pi) * (N : ℝ) * ∑ n ∈ s, ‖a n‖ ^ 2 +
        (N : ℝ) * ∑ n ∈ s, ‖a n‖ ^ 2 := add_le_add hMain hErr
    _ = (5 * Real.pi + 1) * (N : ℝ) * ∑ n ∈ s, ‖a n‖ ^ 2 := by ring

private lemma integral_conj_dirichlet_term_mul_dirichlet_term
    (T : ℝ) (a : ℕ → ℂ) {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    (∫ t : ℝ in 0..T,
      conj (a n * Complex.exp (-(Complex.I * (t : ℂ) * (Real.log n : ℂ)))) *
        (a m * Complex.exp (-(Complex.I * (t : ℂ) * (Real.log m : ℂ))))) =
      if n = m then (T : ℂ) * (conj (a n) * a n) else
        Complex.I *
          (conj (a n * Complex.exp (-(Complex.I * (T : ℂ) * (Real.log n : ℂ)))) *
            (a m * Complex.exp (-(Complex.I * (T : ℂ) * (Real.log m : ℂ)))) -
              conj (a n) * a m) /
            ((Real.log m - Real.log n : ℝ) : ℂ) := by
  by_cases hnm : n = m
  · subst m
    simp only [if_pos]
    have hpoint : ∀ t : ℝ,
        conj (a n * Complex.exp (-(Complex.I * (t : ℂ) * (Real.log n : ℂ)))) *
          (a n * Complex.exp (-(Complex.I * (t : ℂ) * (Real.log n : ℂ)))) =
        conj (a n) * a n := by
      intro t
      rw [map_mul, ← Complex.exp_conj]
      simp only [map_neg, map_mul, conj_I, conj_ofReal]
      rw [show -(-Complex.I * (t : ℂ) * (Real.log n : ℂ)) =
          Complex.I * (t : ℂ) * (Real.log n : ℂ) by ring]
      rw [show conj (a n) * Complex.exp (Complex.I * (t : ℂ) * (Real.log n : ℂ)) *
          (a n * Complex.exp (-(Complex.I * (t : ℂ) * (Real.log n : ℂ)))) =
        (conj (a n) * a n) *
          (Complex.exp (Complex.I * (t : ℂ) * (Real.log n : ℂ)) *
            Complex.exp (-(Complex.I * (t : ℂ) * (Real.log n : ℂ)))) by ring]
      rw [show Complex.exp (Complex.I * (t : ℂ) * (Real.log n : ℂ)) *
          Complex.exp (-(Complex.I * (t : ℂ) * (Real.log n : ℂ))) = 1 by
        rw [← Complex.exp_add]; simp]
      simp
    simp_rw [hpoint]
    rw [intervalIntegral.integral_const, sub_zero]
    exact Complex.real_smul
  · simp only [if_neg hnm]
    have hlogne : Real.log n - Real.log m ≠ 0 := by
      rw [sub_ne_zero]
      exact ne_of_apply_ne Real.exp (by
        simpa [Real.exp_log (show (0 : ℝ) < n by exact_mod_cast hn),
          Real.exp_log (show (0 : ℝ) < m by exact_mod_cast hm)] using hnm)
    let c : ℂ := Complex.I * ((Real.log n - Real.log m : ℝ) : ℂ)
    have hc : c ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hlogne)
    have hpoint : ∀ t : ℝ,
        conj (a n * Complex.exp (-(Complex.I * (t : ℂ) * (Real.log n : ℂ)))) *
          (a m * Complex.exp (-(Complex.I * (t : ℂ) * (Real.log m : ℂ)))) =
        (conj (a n) * a m) * Complex.exp (c * (t : ℂ)) := by
      intro t
      rw [map_mul, ← Complex.exp_conj]
      simp only [map_neg, map_mul, conj_I, conj_ofReal]
      rw [show -(-Complex.I * (t : ℂ) * (Real.log n : ℂ)) =
          Complex.I * (t : ℂ) * (Real.log n : ℂ) by ring]
      rw [show conj (a n) * Complex.exp (Complex.I * (t : ℂ) * (Real.log n : ℂ)) *
          (a m * Complex.exp (-(Complex.I * (t : ℂ) * (Real.log m : ℂ)))) =
        (conj (a n) * a m) *
          (Complex.exp (Complex.I * (t : ℂ) * (Real.log n : ℂ)) *
            Complex.exp (-(Complex.I * (t : ℂ) * (Real.log m : ℂ)))) by ring]
      rw [← Complex.exp_add]
      congr 1
      dsimp [c]
      push_cast
      ring_nf
    simp_rw [hpoint]
    rw [intervalIntegral.integral_const_mul (conj (a n) * a m), integral_exp_mul_complex hc]
    dsimp [c]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    have hdiff : (((Real.log m - Real.log n : ℝ) : ℂ)) =
        -(((Real.log n - Real.log m : ℝ) : ℂ)) := by push_cast; ring
    rw [hdiff, div_neg]
    have hdC : (((Real.log n - Real.log m : ℝ) : ℂ)) ≠ 0 := by exact_mod_cast hlogne
    field_simp [hdC, Complex.I_ne_zero]
    rw [Complex.I_sq]
    ring

private theorem integral_norm_sq_dirichletTime_le (N : ℕ) (T : ℝ) (a : ℕ → ℂ)
    (hN : 0 < N) (hT : 0 ≤ T) :
    (∫ t : ℝ in 0..T,
      ‖∑ n ∈ Finset.Ioc N (2 * N),
        a n * Complex.exp (-(Complex.I * (t : ℂ) * (Real.log n : ℂ)))‖ ^ 2) ≤
      (T + 2 * (5 * Real.pi + 1) * (N : ℝ)) *
        ∑ n ∈ Finset.Ioc N (2 * N), ‖a n‖ ^ 2 := by
  let s := Finset.Ioc N (2 * N)
  let dirT : ℝ → ℂ := fun t =>
    ∑ n ∈ s, a n * Complex.exp (-(Complex.I * (t : ℂ) * (Real.log n : ℂ)))
  let tw : ℕ → ℂ := fun n =>
    a n * Complex.exp (-(Complex.I * (T : ℂ) * (Real.log n : ℂ)))
  let quad : (ℕ → ℂ) → ℂ := fun c =>
    ∑ m ∈ s, ∑ n ∈ s, if n = m then 0 else
      conj (c n) * c m / (((Real.log m - Real.log n : ℝ) : ℂ))
  let S : ℝ := ∑ n ∈ s, ‖a n‖ ^ 2
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hcast : (((∫ t : ℝ in 0..T, ‖dirT t‖ ^ 2) : ℝ) : ℂ) =
      (T : ℂ) * (∑ n ∈ s, conj (a n) * a n) + Complex.I * (quad tw - quad a) := by
    rw [← intervalIntegral.integral_ofReal]
    have hpoint : ∀ t : ℝ, ((‖dirT t‖ ^ 2 : ℝ) : ℂ) =
        ∑ m ∈ s, ∑ n ∈ s,
          conj (a n * Complex.exp (-(Complex.I * (t : ℂ) * (Real.log n : ℂ)))) *
            (a m * Complex.exp (-(Complex.I * (t : ℂ) * (Real.log m : ℂ)))) := by
      intro t
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
      dsimp [dirT]
      simp only [map_sum, Finset.sum_mul, Finset.mul_sum]
    simp_rw [hpoint]
    rw [intervalIntegral.integral_finsetSum]
    · rw [show (∑ m ∈ s, ∫ t : ℝ in 0..T, ∑ n ∈ s,
          conj (a n * Complex.exp (-(Complex.I * (t : ℂ) * (Real.log n : ℂ)))) *
            (a m * Complex.exp (-(Complex.I * (t : ℂ) * (Real.log m : ℂ))))) =
          ∑ m ∈ s, ∑ n ∈ s, ∫ t : ℝ in 0..T,
            conj (a n * Complex.exp (-(Complex.I * (t : ℂ) * (Real.log n : ℂ)))) *
              (a m * Complex.exp (-(Complex.I * (t : ℂ) * (Real.log m : ℂ)))) by
        apply Finset.sum_congr rfl
        intro m _hm
        exact intervalIntegral.integral_finsetSum (fun n _hn => by
          apply Continuous.intervalIntegrable
          fun_prop)]
      rw [show (∑ m ∈ s, ∑ n ∈ s, ∫ t : ℝ in 0..T,
          conj (a n * Complex.exp (-(Complex.I * (t : ℂ) * (Real.log n : ℂ)))) *
            (a m * Complex.exp (-(Complex.I * (t : ℂ) * (Real.log m : ℂ))))) =
          ∑ m ∈ s, ∑ n ∈ s, (
            (if n = m then (T : ℂ) * (conj (a n) * a n) else 0) +
            (if n = m then 0 else Complex.I * (conj (tw n) * tw m) /
              ((Real.log m - Real.log n : ℝ) : ℂ)) -
            (if n = m then 0 else Complex.I * (conj (a n) * a m) /
              ((Real.log m - Real.log n : ℝ) : ℂ))) by
        apply Finset.sum_congr rfl
        intro m hm
        apply Finset.sum_congr rfl
        intro n hn
        rw [integral_conj_dirichlet_term_mul_dirichlet_term T a
          (lt_trans hN (Finset.mem_Ioc.mp hn).1)
          (lt_trans hN (Finset.mem_Ioc.mp hm).1)]
        dsimp [tw]
        by_cases hnm : n = m
        · simp [hnm]
        · simp [hnm]; ring]
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, quad,
        Finset.mul_sum, mul_sub]
      have hdiag : (∑ m ∈ s, ∑ n ∈ s, if n = m then (T : ℂ) * (conj (a n) * a n) else 0) =
          ∑ m ∈ s, (T : ℂ) * (conj (a m) * a m) := by
        apply Finset.sum_congr rfl
        intro m hm
        calc
          (∑ n ∈ s, if n = m then (T : ℂ) * (conj (a n) * a n) else 0) =
              ∑ n ∈ s, if n = m then (T : ℂ) * (conj (a m) * a m) else 0 := by
            apply Finset.sum_congr rfl
            intro n _hn
            by_cases hnm : n = m <;> simp [hnm]
          _ = (T : ℂ) * (conj (a m) * a m) := by simp [hm]
      rw [hdiag]
      simp only [mul_ite]
      ring_nf
    · intro m _hm
      apply Continuous.intervalIntegrable
      fun_prop
  have hdiag : ‖(T : ℂ) * ∑ n ∈ s, conj (a n) * a n‖ = T * S := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hT]
    have hsum : (∑ n ∈ s, conj (a n) * a n) = (S : ℂ) := by
      dsimp [S]
      push_cast
      apply Finset.sum_congr rfl
      intro n _hn
      rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
      exact map_pow Complex.ofRealHom ‖a n‖ 2
    rw [hsum, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hS]
  have htwist : ∑ n ∈ s, ‖tw n‖ ^ 2 = S := by
    dsimp [S, tw]
    apply Finset.sum_congr rfl
    intro n _hn
    rw [norm_mul, Complex.norm_exp]
    have hre : (-(Complex.I * (T : ℂ) * (Real.log n : ℂ))).re = 0 := by
      simp only [Complex.neg_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [hre, Real.exp_zero, mul_one]
  have hoff : ‖Complex.I * (quad tw - quad a)‖ ≤ 2 * (5 * Real.pi + 1) * (N : ℝ) * S := by
    rw [norm_mul, Complex.norm_I, one_mul]
    calc
      ‖quad tw - quad a‖ ≤ ‖quad tw‖ + ‖quad a‖ := norm_sub_le _ _
      _ ≤ (5 * Real.pi + 1) * (N : ℝ) * S + (5 * Real.pi + 1) * (N : ℝ) * S :=
        add_le_add (by simpa [quad, s, htwist] using logHilbertQuad_norm_le N tw hN)
          (by simpa [quad, s, S] using logHilbertQuad_norm_le N a hN)
      _ = 2 * (5 * Real.pi + 1) * (N : ℝ) * S := by ring
  let L : ℝ := ∫ t : ℝ in 0..T, ‖dirT t‖ ^ 2
  change L ≤ (T + 2 * (5 * Real.pi + 1) * (N : ℝ)) * S
  calc
    L ≤ |L| := le_abs_self L
    _ = ‖(L : ℂ)‖ := (Complex.norm_real L).symm
    _ = ‖(T : ℂ) * (∑ n ∈ s, conj (a n) * a n) + Complex.I * (quad tw - quad a)‖ := by
      dsimp [L]
      rw [hcast]
    _ ≤ ‖(T : ℂ) * ∑ n ∈ s, conj (a n) * a n‖ + ‖Complex.I * (quad tw - quad a)‖ :=
      norm_add_le _ _
    _ ≤ T * S + 2 * (5 * Real.pi + 1) * (N : ℝ) * S := add_le_add (le_of_eq hdiag) hoff
    _ = (T + 2 * (5 * Real.pi + 1) * (N : ℝ)) * S := by ring

private lemma local_sample_le_energy (g : ℝ → ℂ) (t : ℝ)
    (hg : Differentiable ℝ g) (hgd : Continuous (deriv g)) :
    ‖g t‖ ^ 2 ≤ ∫ x : ℝ in t..t + 1, 2 * ‖g x‖ ^ 2 + ‖deriv g x‖ ^ 2 := by
  let h : ℝ → ℝ := fun x => ‖g x‖ ^ 2
  let q : ℝ → ℝ := fun x => ‖g x‖ ^ 2 + ‖deriv g x‖ ^ 2
  have hhCont : Continuous h := hg.continuous.norm.pow 2
  have hqCont : Continuous q := hg.continuous.norm.pow 2 |>.add (hgd.norm.pow 2)
  have hderivBound : ∀ y : ℝ, ‖deriv h y‖ ≤ q y := by
    intro y
    have hy := (hg y).hasDerivAt.norm_sq
    rw [hy.deriv, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hinner : |inner ℝ (g y) (deriv g y)| ≤ ‖g y‖ * ‖deriv g y‖ :=
      abs_real_inner_le_norm _ _
    dsimp [q]
    calc
      2 * |inner ℝ (g y) (deriv g y)| ≤ 2 * (‖g y‖ * ‖deriv g y‖) :=
        mul_le_mul_of_nonneg_left hinner (by norm_num)
      _ ≤ ‖g y‖ ^ 2 + ‖deriv g y‖ ^ 2 := by nlinarith [sq_nonneg (‖g y‖ - ‖deriv g y‖)]
  have hpoint : ∀ x ∈ Set.Icc t (t + 1), h t ≤ h x + ∫ y : ℝ in t..t + 1, q y := by
    intro x hx
    have htx : t ≤ x := hx.1
    have hdist : ‖h x - h t‖ ≤ ∫ y : ℝ in t..x, q y := by
      apply norm_sub_le_integral_of_norm_deriv_le_of_le htx hhCont.continuousOn
      · intro y _hy
        exact (hg y).hasDerivAt.norm_sq.differentiableAt.differentiableWithinAt
      · exact Filter.Eventually.of_forall fun y _hy => hderivBound y
      · exact hqCont.intervalIntegrable (μ := MeasureTheory.volume) t x
    have hmono : (∫ y : ℝ in t..x, q y) ≤ ∫ y : ℝ in t..t + 1, q y := by
      apply intervalIntegral.integral_mono_interval le_rfl htx hx.2
      · exact Filter.Eventually.of_forall fun y => by change 0 ≤ q y; dsimp [q]; positivity
      · exact hqCont.intervalIntegrable (μ := MeasureTheory.volume) t (t + 1)
    have hbasic : h t ≤ h x + ‖h x - h t‖ := by
      rw [Real.norm_eq_abs]; linarith [neg_le_abs (h x - h t)]
    exact hbasic.trans (by simpa [add_comm] using add_le_add_left (hdist.trans hmono) (h x))
  let Q : ℝ := ∫ y : ℝ in t..t + 1, q y
  have hfInt : IntervalIntegrable (fun _ : ℝ => h t) MeasureTheory.volume t (t + 1) :=
    continuous_const.intervalIntegrable (μ := MeasureTheory.volume) t (t + 1)
  have hgInt : IntervalIntegrable (fun x => h x + Q) MeasureTheory.volume t (t + 1) :=
    (hhCont.add continuous_const).intervalIntegrable (μ := MeasureTheory.volume) t (t + 1)
  have hmonoInt := intervalIntegral.integral_mono_on (show t ≤ t + 1 by linarith)
    hfInt hgInt (by simpa [Q] using hpoint)
  dsimp [h] at hmonoInt ⊢
  rw [intervalIntegral.integral_const] at hmonoInt
  norm_num at hmonoInt
  dsimp [Q, q] at hmonoInt
  refine hmonoInt.trans_eq ?_
  have hgSqInt : IntervalIntegrable (fun x : ℝ => ‖g x‖ ^ 2) MeasureTheory.volume t (t + 1) :=
    (Continuous.pow hg.continuous.norm 2).intervalIntegrable (μ := MeasureTheory.volume) t (t + 1)
  have hgdSqInt : IntervalIntegrable (fun x : ℝ => ‖deriv g x‖ ^ 2) MeasureTheory.volume t (t + 1) :=
    (Continuous.pow hgd.norm 2).intervalIntegrable (μ := MeasureTheory.volume) t (t + 1)
  rw [intervalIntegral.integral_add hgSqInt
    (continuous_const.intervalIntegrable (μ := MeasureTheory.volume) t (t + 1))]
  rw [intervalIntegral.integral_const]
  norm_num
  rw [intervalIntegral.integral_add hgSqInt hgdSqInt, ← add_assoc,
    ← intervalIntegral.integral_add hgSqInt hgSqInt,
    ← intervalIntegral.integral_add (hgSqInt.add hgSqInt) hgdSqInt]
  congr 1
  funext x
  ring_nf

private lemma sum_local_intervalIntegrals_le (T : ℝ) (W : Finset ℝ) (q : ℝ → ℝ)
    (hSep : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → 1 ≤ dist x y)
    (hBase : ∀ x ∈ W, 0 ≤ x ∧ x ≤ T)
    (hT : 0 ≤ T) (hqCont : Continuous q) (hqNonneg : ∀ x, 0 ≤ q x) :
    (∑ t ∈ W, ∫ x : ℝ in t..t + 1, q x) ≤ ∫ x : ℝ in 0..T + 1, q x := by
  let A : ℝ → Set ℝ := fun t => Set.Ioc t (t + 1)
  have hPair : Set.Pairwise (↑W : Set ℝ) (Function.onFun Disjoint A) := by
    intro x hx y hy hxy
    change Disjoint (A x) (A y)
    rw [Set.disjoint_left]
    intro z hzx hzy
    have hdist := hSep x hx y hy hxy
    rw [Real.dist_eq] at hdist
    rcases lt_or_gt_of_ne hxy with hxylt | hyxlt
    · have : 1 ≤ y - x := by
        rw [abs_of_nonpos (sub_nonpos.mpr hxylt.le)] at hdist
        simpa only [neg_sub] using hdist
      linarith [hzx.2, hzy.1]
    · have : 1 ≤ x - y := by
        rw [abs_of_nonneg (sub_nonneg.mpr hyxlt.le)] at hdist
        exact hdist
      linarith [hzy.2, hzx.1]
  have hUnionSubset : (⋃ t ∈ W, A t) ⊆ Set.Ioc 0 (T + 1) := by
    intro z hz
    rw [Set.mem_iUnion] at hz
    obtain ⟨t, hz⟩ := hz
    rw [Set.mem_iUnion] at hz
    obtain ⟨htW, hzt⟩ := hz
    have htBase := hBase t htW
    exact ⟨lt_of_le_of_lt htBase.1 hzt.1, by linarith [hzt.2, htBase.2]⟩
  have hUnionEq : (∫ x in ⋃ t ∈ W, A t, q x) = ∑ t ∈ W, ∫ x in A t, q x := by
    apply MeasureTheory.integral_biUnion_finset W
    · intro _t _ht; exact measurableSet_Ioc
    · exact hPair
    · intro t _ht; exact (hqCont.intervalIntegrable (μ := MeasureTheory.volume) t (t + 1)).1
  have hMono : (∫ x in ⋃ t ∈ W, A t, q x) ≤ ∫ x in Set.Ioc 0 (T + 1), q x := by
    apply MeasureTheory.setIntegral_mono_set
    · exact hqCont.intervalIntegrable (μ := MeasureTheory.volume) 0 (T + 1) |>.1
    · exact Filter.Eventually.of_forall fun x => hqNonneg x
    · exact hUnionSubset.eventuallyLE
  rw [hUnionEq] at hMono
  calc
    (∑ t ∈ W, ∫ x : ℝ in t..t + 1, q x) = ∑ t ∈ W, ∫ x in A t, q x := by
      apply Finset.sum_congr rfl
      intro t _ht
      exact intervalIntegral.integral_of_le (by linarith : t ≤ t + 1)
    _ ≤ ∫ x in Set.Ioc 0 (T + 1), q x := hMono
    _ = ∫ x : ℝ in 0..T + 1, q x := (intervalIntegral.integral_of_le (by linarith)).symm

private lemma abs_log_ratio_le_one (N n : ℕ) (hN : 0 < N) (hn : n ∈ Finset.Ioc N (2 * N)) :
    |Real.log N - Real.log n| ≤ 1 := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hnR : (0 : ℝ) < n := by exact_mod_cast (lt_trans hN (Finset.mem_Ioc.mp hn).1)
  have hNn : (N : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Ioc.mp hn).1.le
  have hn2N : (n : ℝ) ≤ 2 * N := by exact_mod_cast (Finset.mem_Ioc.mp hn).2
  have hlogNn : Real.log N ≤ Real.log n := Real.log_le_log hNR hNn
  have hlogn2N : Real.log n ≤ Real.log (2 * N) := Real.log_le_log hnR hn2N
  have hlogTwo : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (x := (2 : ℝ)) (by norm_num)
    norm_num at h ⊢
    exact h
  rw [abs_of_nonpos (sub_nonpos.mpr hlogNn)]
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by exact_mod_cast hN.ne')] at hlogn2N
  linarith

private lemma nat_cpow_neg_mul_I_eq (n : ℕ) (t : ℝ) (hn : 0 < n) :
    (n : ℂ) ^ (-(t : ℂ) * Complex.I) =
      Complex.exp (-(Complex.I * (t : ℂ) * (Real.log n : ℂ))) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hn.ne')]
  rw [← Complex.natCast_log]
  congr 1
  ring

private theorem montgomery_mean_value_estimate (N : ℕ) (T : ℝ) (W : Finset ℝ) (a : ℕ → ℂ)
    (hN : 0 < N) (hT : 1 ≤ T)
    (hSep : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → 1 ≤ dist x y)
    (hBase : ∀ x ∈ W, 0 ≤ x ∧ x ≤ T) :
    (∑ t ∈ W, ‖∑ n ∈ Finset.Ioc N (2 * N),
      a n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2) ≤
      (3 * (2 + 2 * (5 * Real.pi + 1))) * (T + (N : ℝ)) *
        ∑ n ∈ Finset.Ioc N (2 * N), ‖a n‖ ^ 2 := by
  let cDir : (ℕ → ℂ) → ℝ → ℂ := fun c t =>
    ∑ n ∈ Finset.Ioc N (2 * N),
      c n * Complex.exp (Complex.I * (t : ℂ) * ((Real.log N - Real.log n : ℝ) : ℂ))
  let b : ℕ → ℂ := fun n => a n * (Complex.I * ((Real.log N - Real.log n : ℝ) : ℂ))
  let g : ℝ → ℂ := cDir a
  let q : ℝ → ℝ := fun x => 2 * ‖g x‖ ^ 2 + ‖deriv g x‖ ^ 2
  let S : ℝ := ∑ n ∈ Finset.Ioc N (2 * N), ‖a n‖ ^ 2
  let K : ℝ := 2 * (5 * Real.pi + 1)
  let U : ℝ := T + 1
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hHasDeriv : ∀ (c : ℕ → ℂ) (t : ℝ),
      HasDerivAt (cDir c) (cDir (fun n => c n * (Complex.I * ((Real.log N - Real.log n : ℝ) : ℂ))) t) t := by
    intro c t
    dsimp [cDir]
    apply HasDerivAt.fun_sum
    intro n _hn
    let α : ℂ := Complex.I * ((Real.log N - Real.log n : ℝ) : ℂ)
    have h1 : HasDerivAt (fun x : ℝ => α * (x : ℂ)) (α * 1) t :=
      ((hasDerivAt_id t).ofReal_comp).const_mul α
    have hexp : HasDerivAt (fun x : ℝ => Complex.exp (α * (x : ℂ)))
        (Complex.exp (α * (t : ℂ)) * (α * 1)) t :=
      (Complex.hasDerivAt_exp (α * (t : ℂ))).comp t h1
    have hfun : (fun x : ℝ => c n * Complex.exp (Complex.I * (x : ℂ) * ((Real.log N - Real.log n : ℝ) : ℂ))) =
        (fun x : ℝ => c n * Complex.exp (α * (x : ℂ))) := by
      funext y; dsimp [α]; ring_nf
    rw [hfun]
    exact (hexp.const_mul (c n)).congr_deriv (by dsimp [α]; ring)
  have hNormCDir : ∀ (c : ℕ → ℂ) (t : ℝ),
      ‖cDir c t‖ = ‖∑ n ∈ Finset.Ioc N (2 * N),
        c n * Complex.exp (-(Complex.I * (t : ℂ) * (Real.log n : ℂ)))‖ := by
    intro c t
    have hEq : cDir c t = Complex.exp (Complex.I * (t : ℂ) * (Real.log N : ℂ)) *
        ∑ n ∈ Finset.Ioc N (2 * N),
          c n * Complex.exp (-(Complex.I * (t : ℂ) * (Real.log n : ℂ))) := by
      dsimp [cDir]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n _hn
      rw [show Complex.exp (Complex.I * (t : ℂ) * (Real.log N : ℂ)) *
          (c n * Complex.exp (-(Complex.I * (t : ℂ) * (Real.log n : ℂ)))) =
        c n * (Complex.exp (Complex.I * (t : ℂ) * (Real.log N : ℂ)) *
          Complex.exp (-(Complex.I * (t : ℂ) * (Real.log n : ℂ)))) by ring,
        ← Complex.exp_add]
      congr 1; push_cast; ring_nf
    rw [hEq, norm_mul, Complex.norm_exp]
    have hre : (Complex.I * (t : ℂ) * (Real.log N : ℂ)).re = 0 := by
      simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im]
      ring_nf
    rw [hre, Real.exp_zero, one_mul]
  have hgDiff : Differentiable ℝ g := fun t => (hHasDeriv a t).differentiableAt
  have hgDerivEq : deriv g = cDir b := by
    funext t; exact (hHasDeriv a t).deriv
  have hgdCont : Continuous (deriv g) := by
    rw [hgDerivEq]
    exact (show Differentiable ℝ (cDir b) from fun t => (hHasDeriv b t).differentiableAt).continuous
  have hqCont : Continuous q :=
    ((Continuous.pow hgDiff.continuous.norm 2).const_mul 2).add (Continuous.pow hgdCont.norm 2)
  have hqNonneg : ∀ x, 0 ≤ q x := fun x => by dsimp [q]; positivity
  have hDisjoint := sum_local_intervalIntegrals_le T W q hSep hBase
    (by linarith : 0 ≤ T) hqCont hqNonneg
  have hMain : (∫ x : ℝ in 0..U, ‖g x‖ ^ 2) ≤ (U + K * (N : ℝ)) * S := by
    dsimp [g, U, K, S]
    simp_rw [hNormCDir]
    exact integral_norm_sq_dirichletTime_le N (T + 1) a hN (by linarith)
  have hbL2 : (∑ n ∈ Finset.Ioc N (2 * N), ‖b n‖ ^ 2) ≤ S := by
    dsimp [b, S]
    apply Finset.sum_le_sum
    intro n hn
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have hlog := abs_log_ratio_le_one N n hN hn
    have hmul : ‖a n‖ * |Real.log N - Real.log n| ≤ ‖a n‖ :=
      mul_le_of_le_one_right (norm_nonneg _) hlog
    exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (abs_nonneg _)) hmul 2
  have hDeriv : (∫ x : ℝ in 0..U, ‖deriv g x‖ ^ 2) ≤ (U + K * (N : ℝ)) * S := by
    have hRaw : (∫ x : ℝ in 0..U, ‖deriv g x‖ ^ 2) ≤
        (U + K * (N : ℝ)) * ∑ n ∈ Finset.Ioc N (2 * N), ‖b n‖ ^ 2 := by
      rw [hgDerivEq]
      dsimp [U, K]
      simp_rw [hNormCDir]
      exact integral_norm_sq_dirichletTime_le N (T + 1) b hN (by linarith)
    exact hRaw.trans (mul_le_mul_of_nonneg_left hbL2 (by dsimp [U, K]; positivity))
  have hGlobal : (∫ x : ℝ in 0..U, q x) ≤ 3 * (U + K * (N : ℝ)) * S := by
    dsimp [q]
    have hg2Int : IntervalIntegrable (fun x : ℝ => 2 * ‖g x‖ ^ 2) MeasureTheory.volume 0 U :=
      ((Continuous.pow hgDiff.continuous.norm 2).const_mul 2).intervalIntegrable (μ := MeasureTheory.volume) 0 U
    have hgd2Int : IntervalIntegrable (fun x : ℝ => ‖deriv g x‖ ^ 2) MeasureTheory.volume 0 U :=
      (Continuous.pow hgdCont.norm 2).intervalIntegrable (μ := MeasureTheory.volume) 0 U
    rw [intervalIntegral.integral_add hg2Int hgd2Int, intervalIntegral.integral_const_mul]
    calc
      2 * (∫ x : ℝ in 0..U, ‖g x‖ ^ 2) + ∫ x : ℝ in 0..U, ‖deriv g x‖ ^ 2 ≤
          2 * ((U + K * (N : ℝ)) * S) + (U + K * (N : ℝ)) * S :=
        add_le_add (mul_le_mul_of_nonneg_left hMain (by norm_num)) hDeriv
      _ = 3 * (U + K * (N : ℝ)) * S := by ring
  have hScale : U + K * (N : ℝ) ≤ (2 + K) * (T + (N : ℝ)) := by
    have hNR : (0 : ℝ) < N := by exact_mod_cast hN
    dsimp [U, K]
    nlinarith [Real.pi_pos]
  calc
    (∑ t ∈ W, ‖∑ n ∈ Finset.Ioc N (2 * N),
        a n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2) =
        ∑ t ∈ W, ‖g t‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro t _ht
      dsimp [g]
      rw [hNormCDir]
      congr 2
      apply Finset.sum_congr rfl
      intro n hn
      rw [nat_cpow_neg_mul_I_eq n t (lt_trans hN (Finset.mem_Ioc.mp hn).1)]
    _ ≤ ∑ t ∈ W, ∫ x : ℝ in t..t + 1, q x :=
      Finset.sum_le_sum (fun t _ht => local_sample_le_energy g t hgDiff hgdCont)
    _ ≤ ∫ x : ℝ in 0..T + 1, q x := hDisjoint
    _ ≤ 3 * (U + K * (N : ℝ)) * S := by simpa [U] using hGlobal
    _ ≤ 3 * ((2 + K) * (T + (N : ℝ))) * S :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hScale (by norm_num)) hS
    _ = (3 * (2 + 2 * (5 * Real.pi + 1))) * (T + (N : ℝ)) *
        ∑ n ∈ Finset.Ioc N (2 * N), ‖a n‖ ^ 2 := by dsimp [K, S]; ring

private theorem halasz_montgomery_bound (N : ℕ) (T V : ℝ) (W : Finset ℝ) (a : ℕ → ℂ)
    (hN : 0 < N) (hT : 1 ≤ T) (hV : 0 < V)
    (hSep : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → 1 ≤ dist x y)
    (hBase : ∀ x ∈ W, 0 ≤ x ∧ x ≤ T)
    (hBound : ∀ t ∈ W, V ≤ ‖∑ n ∈ Finset.Ioc N (2 * N), a n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖) :
    (W.card : ℝ) ≤
      (3 * (2 + 2 * (5 * Real.pi + 1))) * (T + (N : ℝ)) * V ^ (-2 : ℝ) *
        ∑ n ∈ Finset.Ioc N (2 * N), ‖a n‖ ^ 2 := by
  have hMean := montgomery_mean_value_estimate N T W a hN hT hSep hBase
  have hSq : (W.card : ℝ) * V ^ 2 ≤
      ∑ t ∈ W, ‖∑ n ∈ Finset.Ioc N (2 * N), a n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2 := by
    calc
      (W.card : ℝ) * V ^ 2 = ∑ _t ∈ W, V ^ 2 := by simp [nsmul_eq_mul]
      _ ≤ ∑ t ∈ W, ‖∑ n ∈ Finset.Ioc N (2 * N), a n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro t ht
        have htB := hBound t ht
        nlinarith [hV.le]
  have hComb := hSq.trans hMean
  have hInvPos : 0 < V ^ (-2 : ℝ) := Real.rpow_pos_of_pos hV (-2)
  have hMul := mul_le_mul_of_nonneg_right hComb hInvPos.le
  have hCancel : V ^ 2 * V ^ (-2 : ℝ) = 1 := by
    rw [← Real.rpow_two, ← Real.rpow_add hV]
    norm_num
  rw [mul_assoc, hCancel, mul_one] at hMul
  simpa only [mul_assoc, mul_left_comm, mul_comm] using hMul

private theorem norm_sourceDirichletPoly_conj (N : ℕ) (a : ℕ → ℂ) (t : ℝ) :
    ‖∑ n ∈ Finset.Ioc N (2 * N), star (a n) * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖ =
      ‖∑ n ∈ Finset.Ioc N (2 * N), a n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ := by
  have hstar :
      star (∑ n ∈ Finset.Ioc N (2 * N), star (a n) * (n : ℂ) ^ ((t : ℂ) * Complex.I)) =
        ∑ n ∈ Finset.Ioc N (2 * N), a n * (n : ℂ) ^ (-(t : ℂ) * Complex.I) := by
    rw [star_sum]
    apply Finset.sum_congr rfl
    intro n _hn
    rw [star_mul, star_star, mul_comm (star ((n : ℂ) ^ ((t : ℂ) * Complex.I))) (a n)]
    congr 1
    have hnArg : ((n : ℂ)).arg ≠ Real.pi := by
      change ((((n : ℝ) : ℂ)).arg ≠ Real.pi)
      rw [Complex.arg_ofReal_of_nonneg (by positivity : (0 : ℝ) ≤ n)]
      exact Real.pi_ne_zero.symm
    have hnCast : (n : ℂ) = ((n : ℝ) : ℂ) := by norm_num
    rw [hnCast]
    have hConj := Complex.cpow_conj (((n : ℝ) : ℂ)) ((t : ℂ) * Complex.I) hnArg
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I] at hConj
    change (starRingEnd ℂ) (((n : ℝ) : ℂ) ^ ((t : ℂ) * Complex.I)) = _
    rw [← hConj]
    congr 1
    ring
  rw [← hstar, norm_star]
end

section
open Complex Finset Filter
open scoped BigOperators
private lemma pigeonhole_real_sum_2A (n : ℕ) (a : ℕ → ℝ) (S : ℝ)
    (hS : S ≤ ∑ i ∈ Finset.range n, a i) (hn : 0 < n) :
    ∃ i ∈ Finset.range n, S / n ≤ a i := by
  by_contra h
  push Not at h
  have h_sum : ∑ i ∈ Finset.range n, a i < ∑ _i ∈ Finset.range n, (S / n) := by
    apply Finset.sum_lt_sum
    · intro i hi
      exact le_of_lt (h i hi)
    · exact ⟨0, Finset.mem_range.mpr hn, h 0 (Finset.mem_range.mpr hn)⟩
  have h_sum_eq : ∑ _i ∈ Finset.range n, (S / n) = S := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hn_real : (n : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hn
    exact mul_div_cancel₀ S hn_real
  rw [h_sum_eq] at h_sum
  linarith

private lemma exponent_succ_le_const_mul_two_rpow (eps : ℝ) (heps : 0 < eps) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ a : ℕ,
      ((a + 1 : ℕ) : ℝ) ≤ K * (2 : ℝ) ^ (eps * (a : ℝ)) := by
  let c : ℝ := eps * Real.log 2
  have hc : 0 < c := mul_pos heps (Real.log_pos one_lt_two)
  refine ⟨c⁻¹ + 1, by have : 0 ≤ c⁻¹ := inv_nonneg.mpr hc.le; linarith, ?_⟩
  intro a
  have hca : 0 ≤ c * (a : ℝ) := mul_nonneg hc.le (Nat.cast_nonneg a)
  have hmul : c * (a : ℝ) ≤ Real.exp (c * (a : ℝ)) :=
    le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp _)
  have ha : (a : ℝ) ≤ c⁻¹ * Real.exp (c * (a : ℝ)) := by
    rw [inv_mul_eq_div, le_div_iff₀ hc]
    simpa [mul_comm] using hmul
  have hone : (1 : ℝ) ≤ Real.exp (c * (a : ℝ)) := Real.one_le_exp hca
  have hsum : (a : ℝ) + 1 ≤ (c⁻¹ + 1) * Real.exp (c * (a : ℝ)) := by nlinarith
  calc
    ((a + 1 : ℕ) : ℝ) = (a : ℝ) + 1 := by norm_num
    _ ≤ (c⁻¹ + 1) * Real.exp (c * (a : ℝ)) := hsum
    _ = (c⁻¹ + 1) * (2 : ℝ) ^ (eps * (a : ℝ)) := by
      congr 1
      rw [Real.rpow_def_of_pos zero_lt_two]
      congr 1
      dsimp [c]
      ring

private lemma exponent_succ_le_large_prime_rpow (eps : ℝ) (p a : ℕ)
    (hlarge : (2 : ℝ) ≤ (p : ℝ) ^ eps) :
    ((a + 1 : ℕ) : ℝ) ≤ (p : ℝ) ^ (eps * (a : ℝ)) := by
  have htwo : ((a + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ a := by
    have h := one_add_mul_le_pow (a := (1 : ℝ)) (by norm_num) a
    norm_num at h
    simpa [add_comm] using h
  calc
    ((a + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ a := htwo
    _ ≤ ((p : ℝ) ^ eps) ^ a := by gcongr
    _ = (p : ℝ) ^ (eps * (a : ℝ)) := by
      rw [← Real.rpow_mul_natCast (Nat.cast_nonneg p) eps a]

private theorem divisor_count_bound (eps : ℝ) (heps : 0 < eps) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ eps := by
  obtain ⟨K, hK, hsmall⟩ := exponent_succ_le_const_mul_two_rpow eps heps
  have htendsto :
      Filter.Tendsto (fun p : ℕ => (p : ℝ) ^ eps) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop heps).comp tendsto_natCast_atTop_atTop
  have hevent : ∀ᶠ p : ℕ in Filter.atTop, (2 : ℝ) ≤ (p : ℝ) ^ eps :=
    htendsto.eventually (eventually_ge_atTop 2)
  obtain ⟨B, hB⟩ := eventually_atTop.1 hevent
  refine ⟨K ^ B, pow_pos (lt_of_lt_of_le zero_lt_one hK) B, ?_⟩
  intro n hn
  have hn0 : n ≠ 0 := Nat.ne_of_gt hn
  let smallFactors := n.primeFactors.filter (fun p => p < B)
  have hsmall_card : smallFactors.card ≤ B := by
    have hsubset : smallFactors ⊆ Finset.range B := fun p hp =>
      Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
    simpa using Finset.card_le_card hsubset
  have hKpow : K ^ smallFactors.card ≤ K ^ B := pow_le_pow_right₀ (by linarith) hsmall_card
  have hfactor (p : ℕ) (hp : p ∈ n.primeFactors) :
      (n.factorization p : ℝ) + 1 ≤
        (if p < B then K else 1) * (p : ℝ) ^ (eps * (n.factorization p : ℝ)) := by
    have hpPrime : p.Prime := Nat.prime_of_mem_primeFactors hp
    split_ifs with hpB
    · have hpTwo : (2 : ℝ) ≤ p := by exact_mod_cast hpPrime.two_le
      have hexp : 0 ≤ eps * (n.factorization p : ℝ) := mul_nonneg heps.le (Nat.cast_nonneg _)
      have hs' : (n.factorization p : ℝ) + 1 ≤ K * (2 : ℝ) ^ (eps * (n.factorization p : ℝ)) := by
        simpa using hsmall (n.factorization p)
      exact hs'.trans <| mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by norm_num) hpTwo hexp) (by linarith)
    · simpa using exponent_succ_le_large_prime_rpow eps p (n.factorization p)
        (hB p (Nat.le_of_not_gt hpB))
  have hprimeProduct :
      (∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1)) ≤
        K ^ smallFactors.card * (n : ℝ) ^ eps := by
    calc
      (∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1)) ≤
          ∏ p ∈ n.primeFactors,
            ((if p < B then K else 1) * (p : ℝ) ^ (eps * (n.factorization p : ℝ))) :=
        Finset.prod_le_prod (fun _ _ => by positivity) hfactor
      _ = (∏ p ∈ n.primeFactors, (if p < B then K else 1)) *
          ∏ p ∈ n.primeFactors, (p : ℝ) ^ (eps * (n.factorization p : ℝ)) :=
        Finset.prod_mul_distrib
      _ = K ^ smallFactors.card * (n : ℝ) ^ eps := by
        congr 1
        · rw [Finset.prod_ite]; simp [smallFactors]
        · have hreconstruct : (∏ p ∈ n.primeFactors, p ^ n.factorization p) = n := by
            simpa [Nat.prod_factorization_eq_prod_primeFactors] using
              Nat.prod_factorization_pow_eq_self hn0
          calc
            (∏ p ∈ n.primeFactors, (p : ℝ) ^ (eps * (n.factorization p : ℝ))) =
                ∏ p ∈ n.primeFactors, ((p : ℝ) ^ n.factorization p) ^ eps := by
              apply Finset.prod_congr rfl
              intro p _hp
              rw [mul_comm, Real.rpow_mul (Nat.cast_nonneg p), Real.rpow_natCast]
            _ = (∏ p ∈ n.primeFactors, (p : ℝ) ^ n.factorization p) ^ eps := by
              rw [Real.finsetProd_rpow]
              intro p _hp; positivity
            _ = (n : ℝ) ^ eps := by
              have hreconstructReal :
                  (∏ p ∈ n.primeFactors, (p : ℝ) ^ n.factorization p) = (n : ℝ) := by
                exact_mod_cast hreconstruct
              rw [hreconstructReal]
  rw [Nat.card_divisors hn0]
  push_cast
  exact hprimeProduct.trans <| mul_le_mul_of_nonneg_right hKpow (Real.rpow_nonneg (by positivity) _)

private theorem factorization_count_bound (k : ℕ) (eps : ℝ) (heps : 0 < eps) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 0 < m →
      (((Fintype.piFinset (fun (_ : Fin k) => Finset.Ioc 1 m)).filter
        (fun p => (∏ x : Fin k, p x) = m)).card : ℝ) ≤ C * (m : ℝ) ^ eps := by
  let delta : ℝ := eps / (k + 1 : ℕ)
  have hkOnePos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
  have hdelta : 0 < delta := div_pos heps hkOnePos
  obtain ⟨C, hC, hDivisor⟩ := divisor_count_bound delta hdelta
  refine ⟨C ^ k, pow_pos hC k, ?_⟩
  intro m hm
  let tuples :=
    (Fintype.piFinset (fun (_ : Fin k) => Finset.Ioc 1 m)).filter
      (fun p => (∏ x : Fin k, p x) = m)
  have htupleSubset : tuples ⊆ Fintype.piFinset (fun (_ : Fin k) => m.divisors) := by
    intro p hp
    have hpProduct := (Finset.mem_filter.mp hp).2
    rw [Fintype.mem_piFinset]
    intro i
    rw [Nat.mem_divisors]
    refine ⟨?_, Nat.ne_of_gt hm⟩
    have hi : p i ∣ ∏ j : Fin k, p j := dvd_prod_of_mem (fun j => p j) (Finset.mem_univ i)
    simpa [hpProduct] using hi
  have hcardNat : tuples.card ≤ m.divisors.card ^ k :=
    (Finset.card_le_card htupleSubset).trans_eq (Fintype.card_piFinset_const m.divisors k)
  have hcardReal : (tuples.card : ℝ) ≤ (m.divisors.card : ℝ) ^ k := by exact_mod_cast hcardNat
  have hdivisorReal : (m.divisors.card : ℝ) ≤ C * (m : ℝ) ^ delta := hDivisor m hm
  have hdeltaK : delta * (k : ℝ) ≤ eps := by
    have hkLe : (k : ℝ) ≤ (k + 1 : ℕ) := by norm_num
    have hratio : (k : ℝ) / (k + 1 : ℕ) ≤ 1 := (div_le_one hkOnePos).mpr hkLe
    calc
      delta * (k : ℝ) = eps * ((k : ℝ) / (k + 1 : ℕ)) := by dsimp [delta]; field_simp
      _ ≤ eps * 1 := mul_le_mul_of_nonneg_left hratio heps.le
      _ = eps := mul_one eps
  have hmOne : (1 : ℝ) ≤ m := by exact_mod_cast hm
  calc
    (tuples.card : ℝ) ≤ (m.divisors.card : ℝ) ^ k := hcardReal
    _ ≤ (C * (m : ℝ) ^ delta) ^ k := by gcongr
    _ = C ^ k * (m : ℝ) ^ (delta * (k : ℝ)) := by
      rw [mul_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg m)]
    _ ≤ C ^ k * (m : ℝ) ^ eps :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hmOne hdeltaK) (pow_nonneg hC.le k)

private theorem norm_smoothed_moebius_le_divisors (n : ℕ) (T : ℝ) (_hT : 1 ≤ T) :
    ‖((∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ 2 * T ^ (1 / 100 : ℝ)),
        (ArithmeticFunction.moebius d : ℂ)) *
      (Real.exp (-(n : ℝ) / T ^ (1 / 2 : ℝ)) : ℂ))‖ ≤ (n.divisors.card : ℝ) := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hexp : Real.exp (-(n : ℝ) / T ^ (1 / 2 : ℝ)) ≤ 1 := by
    have hnonpos : -(n : ℝ) / T ^ (1 / 2 : ℝ) ≤ 0 := by
      rw [neg_div]
      exact neg_nonpos.mpr (div_nonneg (Nat.cast_nonneg n) (by positivity))
    exact (Real.exp_le_exp.mpr hnonpos).trans_eq Real.exp_zero
  let S := n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ 2 * T ^ (1 / 100 : ℝ))
  have hmoeb : ‖∑ d ∈ S, (ArithmeticFunction.moebius d : ℂ)‖ ≤ (n.divisors.card : ℝ) := by
    calc
      ‖∑ d ∈ S, (ArithmeticFunction.moebius d : ℂ)‖ ≤
          ∑ d ∈ S, ‖(ArithmeticFunction.moebius d : ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ _d ∈ S, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro d _hd
        rw [Complex.norm_intCast]
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
      _ = (S.card : ℝ) := by simp
      _ ≤ (n.divisors.card : ℝ) := by
        dsimp [S]
        exact_mod_cast Finset.card_filter_le _ _
  exact (mul_le_mul hmoeb hexp (Real.exp_pos _).le (Nat.cast_nonneg _)).trans_eq (mul_one _)

private lemma pow_coeff_subset (N k m : ℕ) (hm : 0 < m) :
    (Fintype.piFinset (fun (_ : Fin k) => Finset.Ioc N (2 * N))).filter
        (fun p => (∏ x : Fin k, p x) = m) ⊆
      (Fintype.piFinset (fun (_ : Fin k) => Finset.Ioc 1 m)).filter
        (fun p => (∏ x : Fin k, p x) = m) := by
  intro p hp
  rw [Finset.mem_filter] at hp ⊢
  rcases hp with ⟨hp_pi, hp_prod⟩
  refine ⟨?_, hp_prod⟩
  rw [Fintype.mem_piFinset] at hp_pi ⊢
  intro x
  have hpx := Finset.mem_Ioc.mp (hp_pi x)
  rw [Finset.mem_Ioc]
  refine ⟨?_, ?_⟩
  · omega
  · exact Nat.le_of_dvd hm (by rw [← hp_prod]; exact dvd_prod_of_mem (fun y => p y) (Finset.mem_univ x))

private theorem uniform_powCoeff_bound_up_to_101 (δ : ℝ) (hδ : 0 < δ) :
    ∃ A : ℝ, 1 ≤ A ∧
      ∀ (k N m : ℕ) (d : ℕ → ℂ),
        k ≤ 101 → 0 < m →
        (∀ n : ℕ, 0 < n → ‖d n‖ ≤ (n.divisors.card : ℝ)) →
        ‖∑ p ∈ (Fintype.piFinset (fun (_ : Fin k) => Finset.Ioc N (2 * N))).filter
            (fun p => (∏ x : Fin k, p x) = m),
          ∏ x : Fin k, d (p x)‖ ≤ A * (m : ℝ) ^ δ := by
  classical
  have hHalf : 0 < δ / 2 := half_pos hδ
  obtain ⟨CDiv, hCDiv, hDivB⟩ := divisor_count_bound (δ / 2) hHalf
  have hEachK : ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ (N m : ℕ) (d : ℕ → ℂ), 0 < m →
        (∀ n : ℕ, 0 < n → ‖d n‖ ≤ (n.divisors.card : ℝ)) →
        ‖∑ p ∈ (Fintype.piFinset (fun (_ : Fin k) => Finset.Ioc N (2 * N))).filter
            (fun p => (∏ x : Fin k, p x) = m),
          ∏ x : Fin k, d (p x)‖ ≤ C * (m : ℝ) ^ δ := by
    intro k
    obtain ⟨BFac, hBFac, hFacB⟩ := factorization_count_bound k (δ / 2) hHalf
    refine ⟨BFac * CDiv ^ k, mul_pos hBFac (pow_pos hCDiv k), ?_⟩
    intro N m d hm hd
    let source := (Fintype.piFinset (fun (_ : Fin k) => Finset.Ioc N (2 * N))).filter
      (fun p => (∏ x : Fin k, p x) = m)
    let target := (Fintype.piFinset (fun (_ : Fin k) => Finset.Ioc 1 m)).filter
      (fun p => (∏ x : Fin k, p x) = m)
    have hsource : source ⊆ target := pow_coeff_subset N k m hm
    have hterm (p : Fin k → ℕ) (hp : p ∈ source) :
        ‖∏ x : Fin k, d (p x)‖ ≤ CDiv ^ k * (m : ℝ) ^ (δ / 2) := by
      rw [norm_prod]
      rcases Finset.mem_filter.mp hp with ⟨hp_pi, hp_prod⟩
      rw [Fintype.mem_piFinset] at hp_pi
      calc
        ∏ x : Fin k, ‖d (p x)‖ ≤ ∏ x : Fin k, CDiv * (p x : ℝ) ^ (δ / 2) := by
          apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
          intro x _
          have hpx : 0 < p x := lt_of_le_of_lt (Nat.zero_le N) (Finset.mem_Ioc.mp (hp_pi x)).1
          exact (hd (p x) hpx).trans (hDivB (p x) hpx)
        _ = (∏ _x : Fin k, CDiv) * (∏ x : Fin k, (p x : ℝ) ^ (δ / 2)) := Finset.prod_mul_distrib
        _ = CDiv ^ k * (m : ℝ) ^ (δ / 2) := by
          rw [Real.finsetProd_rpow Finset.univ (fun x => (p x : ℝ)) (fun _ _ => by positivity)]
          have hp_prod_real : ∏ x : Fin k, (p x : ℝ) = (m : ℝ) := by exact_mod_cast hp_prod
          rw [hp_prod_real]
          simp
    have hmreal : (0 : ℝ) < m := by exact_mod_cast hm
    calc
      ‖∑ p ∈ source, ∏ x : Fin k, d (p x)‖ ≤ ∑ p ∈ source, ‖∏ x : Fin k, d (p x)‖ := norm_sum_le _ _
      _ ≤ ∑ _p ∈ source, CDiv ^ k * (m : ℝ) ^ (δ / 2) := Finset.sum_le_sum hterm
      _ = (source.card : ℝ) * (CDiv ^ k * (m : ℝ) ^ (δ / 2)) := by simp
      _ ≤ (target.card : ℝ) * (CDiv ^ k * (m : ℝ) ^ (δ / 2)) := by gcongr
      _ ≤ (BFac * (m : ℝ) ^ (δ / 2)) * (CDiv ^ k * (m : ℝ) ^ (δ / 2)) := by
        gcongr
        simpa [target] using hFacB m hm
      _ = (BFac * CDiv ^ k) * (m : ℝ) ^ δ := by
        calc
          (BFac * (m : ℝ) ^ (δ / 2)) * (CDiv ^ k * (m : ℝ) ^ (δ / 2)) =
              (BFac * CDiv ^ k) * ((m : ℝ) ^ (δ / 2) * (m : ℝ) ^ (δ / 2)) := by ring
          _ = (BFac * CDiv ^ k) * (m : ℝ) ^ (δ / 2 + δ / 2) := by rw [Real.rpow_add hmreal]
          _ = (BFac * CDiv ^ k) * (m : ℝ) ^ δ := by congr 2; ring
  let cK (k : ℕ) : ℝ := Classical.choose (hEachK k)
  have hcK (k : ℕ) := Classical.choose_spec (hEachK k)
  let A := 1 + ∑ k ∈ Finset.range 102, cK k
  have hA : 1 ≤ A := by
    dsimp [A]
    have hSum : 0 ≤ ∑ k ∈ Finset.range 102, cK k :=
      Finset.sum_nonneg (fun k _ => (hcK k).1.le)
    linarith
  refine ⟨A, hA, ?_⟩
  intro k N m d hk hm hd
  have hkMem : k ∈ Finset.range 102 := Finset.mem_range.mpr (by omega)
  have hCkLe : cK k ≤ A := by
    dsimp [A]
    have hLe := Finset.single_le_sum (fun i _ => (hcK i).1.le) hkMem
    linarith
  exact ((hcK k).2 N m d hm hd).trans
    (mul_le_mul_of_nonneg_right hCkLe (Real.rpow_nonneg (Nat.cast_nonneg m) _))

private lemma prod_natCast_cpow_eq {k : ℕ} (p : Fin k → ℕ) (s : ℂ) :
    (∏ x : Fin k, (p x : ℂ) ^ s) = ((∏ x : Fin k, p x : ℕ) : ℂ) ^ s := by
  classical
  induction (Finset.univ : Finset (Fin k)) using Finset.induction_on with
  | empty => simp
  | @insert a u ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, Nat.cast_mul,
        Complex.natCast_mul_natCast_cpow, ih]

private lemma polynomial_power_identity_Ioc_gen (N k : ℕ) (d : ℕ → ℂ) (s : ℂ)
    (hN : 0 < N) (hk : 0 < k) :
    (∑ n ∈ Finset.Ioc N (2 * N), d n * (n : ℂ) ^ (-s)) ^ k =
      ∑ m ∈ Finset.Ioc (N ^ k) ((2 * N) ^ k),
        (∑ p ∈ (Fintype.piFinset (fun (_ : Fin k) => Finset.Ioc N (2 * N))).filter
            (fun p => (∏ x : Fin k, p x) = m),
          ∏ x : Fin k, d (p x)) * (m : ℂ) ^ (-s) := by
  classical
  let tuples := Fintype.piFinset (fun (_ : Fin k) => Finset.Ioc N (2 * N))
  have hsupport : ∀ p ∈ tuples,
      (∏ x : Fin k, p x) ∈ Finset.Icc (N ^ k) ((2 * N) ^ k) := by
    intro p hp
    rw [Fintype.mem_piFinset] at hp
    rw [Finset.mem_Icc]
    refine ⟨?_, ?_⟩
    · calc
        N ^ k = ∏ _x : Fin k, N := by simp
        _ ≤ ∏ x : Fin k, p x :=
          Finset.prod_le_prod (fun _ _ => Nat.zero_le N) (fun x _ => (Finset.mem_Ioc.mp (hp x)).1.le)
    · calc
        ∏ x : Fin k, p x ≤ ∏ _x : Fin k, 2 * N :=
          Finset.prod_le_prod (fun x _ => Nat.zero_le (p x)) (fun x _ => (Finset.mem_Ioc.mp (hp x)).2)
        _ = (2 * N) ^ k := by simp
  have hIcc :
      (∑ n ∈ Finset.Ioc N (2 * N), d n * (n : ℂ) ^ (-s)) ^ k =
        ∑ m ∈ Finset.Icc (N ^ k) ((2 * N) ^ k),
          (∑ p ∈ tuples.filter (fun p => (∏ x : Fin k, p x) = m),
            ∏ x : Fin k, d (p x)) * (m : ℂ) ^ (-s) := by
    rw [Finset.sum_pow']
    change (∑ p ∈ tuples, ∏ x : Fin k, (d (p x) * (p x : ℂ) ^ (-s))) = _
    calc
      (∑ p ∈ tuples, ∏ x : Fin k, (d (p x) * (p x : ℂ) ^ (-s))) =
          ∑ p ∈ tuples, (∏ x : Fin k, d (p x)) * ((∏ x : Fin k, p x : ℕ) : ℂ) ^ (-s) := by
        apply Finset.sum_congr rfl
        intro p _hp
        rw [Finset.prod_mul_distrib, prod_natCast_cpow_eq]
      _ = ∑ m ∈ Finset.Icc (N ^ k) ((2 * N) ^ k),
          ∑ p ∈ tuples with (∏ x : Fin k, p x) = m,
            (∏ x : Fin k, d (p x)) * ((∏ x : Fin k, p x : ℕ) : ℂ) ^ (-s) :=
        (Finset.sum_fiberwise_of_maps_to hsupport _).symm
      _ = ∑ m ∈ Finset.Icc (N ^ k) ((2 * N) ^ k),
          (∑ p ∈ tuples.filter (fun p => (∏ x : Fin k, p x) = m),
            ∏ x : Fin k, d (p x)) * (m : ℂ) ^ (-s) := by
        apply Finset.sum_congr rfl
        intro m _hm
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro p hp
        rw [(Finset.mem_filter.mp hp).2]
  have hZero :
      (∑ p ∈ tuples.filter (fun p => (∏ x : Fin k, p x) = N ^ k),
        ∏ x : Fin k, d (p x)) = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpSupport, hpProd⟩
    rw [Fintype.mem_piFinset] at hpSupport
    have hLower : (N + 1) ^ k ≤ ∏ x : Fin k, p x := by
      calc
        (N + 1) ^ k = ∏ _x : Fin k, (N + 1) := by simp
        _ ≤ ∏ x : Fin k, p x := Finset.prod_le_prod (fun _ _ => by omega) (fun x _ => by
          have hx := (Finset.mem_Ioc.mp (hpSupport x)).1; omega)
    have hStrict : N ^ k < (N + 1) ^ k := Nat.pow_lt_pow_left (Nat.lt_succ_self N) hk.ne'
    omega
  rw [hIcc, Finset.Icc_eq_cons_Ioc (Nat.pow_le_pow_left (by omega : N ≤ 2 * N) k)]
  simp [hZero, tuples]

private lemma wide_eq_sum_dyadic_blocks (Q k : ℕ) (a : ℕ → ℂ) (t : ℝ) :
    (∑ m ∈ Finset.Ioc Q (2 ^ k * Q), a m * (m : ℂ) ^ (-(t : ℂ) * Complex.I)) =
      ∑ r ∈ Finset.range k,
        ∑ m ∈ Finset.Ioc (2 ^ r * Q) (2 * (2 ^ r * Q)),
          a m * (m : ℂ) ^ (-(t : ℂ) * Complex.I) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hQ : Q ≤ 2 ^ k * Q := Nat.le_mul_of_pos_left Q (pow_pos (by omega : 0 < 2) k)
    have hBlock : 2 ^ k * Q ≤ 2 ^ (k + 1) * Q := by
      calc
        2 ^ k * Q ≤ 2 * (2 ^ k * Q) := Nat.le_mul_of_pos_left (2 ^ k * Q) (by omega)
        _ = 2 ^ (k + 1) * Q := by rw [pow_succ]; ring
    rw [← Finset.Ioc_union_Ioc_eq_Ioc hQ hBlock,
      Finset.sum_union (Finset.Ioc_disjoint_Ioc_of_le le_rfl),
      ih, Finset.sum_range_succ]
    congr 1
    have hEnd : 2 ^ (k + 1) * Q = 2 * (2 ^ k * Q) := by rw [pow_succ]; ring
    rw [hEnd]

private theorem powered_dyadic_block_pigeonhole
    (N k : ℕ) (σ c A δ L : ℝ) (W : Finset ℝ) (d : ℕ → ℂ)
    (hN : 0 < N) (hk : 0 < k) (hσ : 0 ≤ σ)
    (hA : 0 < A) (hδ : 0 < δ) (hL : 0 ≤ L)
    (hCoeff : ∀ m : ℕ, 0 < m →
      ‖∑ p ∈ (Fintype.piFinset (fun (_ : Fin k) => Finset.Ioc N (2 * N))).filter
          (fun p => (∏ x : Fin k, p x) = m),
        ∏ x : Fin k, d (p x)‖ ≤ A * (m : ℝ) ^ δ)
    (hDetect : ∀ u ∈ W,
      L ≤ ‖∑ n ∈ Finset.Ioc N (2 * N),
        d n * (n : ℂ) ^ (-((σ : ℂ) + Complex.I * ((u + c : ℝ) : ℂ)))‖) :
    ∃ r < k, ∃ W' ⊆ W, ∃ b : ℕ → ℂ,
      (W.card : ℝ) ≤ (k : ℝ) * (W'.card : ℝ) ∧
      (∀ n : ℕ, ‖b n‖ ≤ 1) ∧
      (∀ u ∈ W',
        ((((N ^ k : ℕ) : ℝ) ^ σ * L ^ k /
          (A * ((2 ^ k * N ^ k : ℕ) : ℝ) ^ δ)) / (k : ℝ)) ≤
          ‖∑ m ∈ Finset.Ioc (2 ^ r * N ^ k) (2 * (2 ^ r * N ^ k)),
            b m * (m : ℂ) ^ (-(u : ℂ) * Complex.I)‖) := by
  classical
  let Q : ℕ := N ^ k
  have hQPos : 0 < Q := pow_pos hN k
  have hQRealPos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQPos
  let denom : ℝ := A * ((2 ^ k * Q : ℕ) : ℝ) ^ δ
  have hUpperPos : 0 < 2 ^ k * Q := mul_pos (pow_pos (by omega) k) hQPos
  have hDenomPos : 0 < denom := by
    dsimp [denom]
    exact mul_pos hA (Real.rpow_pos_of_pos (by exact_mod_cast hUpperPos) δ)
  let powC (m : ℕ) : ℂ :=
    ∑ p ∈ (Fintype.piFinset (fun (_ : Fin k) => Finset.Ioc N (2 * N))).filter
        (fun p => (∏ x : Fin k, p x) = m),
      ∏ x : Fin k, d (p x)
  let a (m : ℕ) : ℂ :=
    if m = 0 then 0 else
      ((((Q : ℝ) : ℂ) ^ (σ : ℂ) * (powC m * (m : ℂ) ^ (-(σ : ℂ)))) / (denom : ℂ)) *
        (m : ℂ) ^ (-(c : ℂ) * Complex.I)
  have haNorm : ∀ m ∈ Finset.Ioc Q (2 ^ k * Q), ‖a m‖ ≤ 1 := by
    intro m hm
    rcases Finset.mem_Ioc.mp hm with ⟨hmLow, hmHigh⟩
    have hmPos : 0 < m := lt_trans hQPos hmLow
    have hmRealPos : (0 : ℝ) < m := by exact_mod_cast hmPos
    dsimp [a]
    rw [if_neg hmPos.ne', norm_mul, norm_div, norm_mul, norm_mul]
    have hPhaseNorm : ‖(m : ℂ) ^ (-(c : ℂ) * Complex.I)‖ = 1 := by
      change ‖((m : ℝ) : ℂ) ^ (-(c : ℂ) * Complex.I)‖ = 1
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hmRealPos]
      simp
    have hQNorm : ‖(Q : ℂ) ^ (σ : ℂ)‖ = (Q : ℝ) ^ σ := by
      change ‖((Q : ℝ) : ℂ) ^ (σ : ℂ)‖ = _
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hQRealPos]; rfl
    have hmNorm : ‖(m : ℂ) ^ (-(σ : ℂ))‖ = (m : ℝ) ^ (-σ) := by
      change ‖((m : ℝ) : ℂ) ^ (-(σ : ℂ))‖ = _
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hmRealPos]; rfl
    have hDenomNorm : ‖(denom : ℂ)‖ = denom := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hDenomPos]
    rw [hPhaseNorm, mul_one, hQNorm, hmNorm, hDenomNorm, div_le_one hDenomPos]
    have hQm : (Q : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmLow.le
    have hScale : (Q : ℝ) ^ σ * (m : ℝ) ^ (-σ) ≤ 1 := by
      rw [Real.rpow_neg hmRealPos.le, ← div_eq_mul_inv]
      exact (div_le_one (Real.rpow_pos_of_pos hmRealPos σ)).2
        (Real.rpow_le_rpow hQRealPos.le hQm hσ)
    have hRpow : (m : ℝ) ^ δ ≤ ((2 ^ k * Q : ℕ) : ℝ) ^ δ :=
      Real.rpow_le_rpow hmRealPos.le (by exact_mod_cast hmHigh) hδ.le
    calc
      (Q : ℝ) ^ σ * (‖powC m‖ * (m : ℝ) ^ (-σ)) =
          ((Q : ℝ) ^ σ * (m : ℝ) ^ (-σ)) * ‖powC m‖ := by ring
      _ ≤ 1 * ‖powC m‖ := by gcongr
      _ = ‖powC m‖ := one_mul _
      _ ≤ A * (m : ℝ) ^ δ := hCoeff m hmPos
      _ ≤ A * ((2 ^ k * Q : ℕ) : ℝ) ^ δ := mul_le_mul_of_nonneg_left hRpow hA.le
  let V : ℝ := (Q : ℝ) ^ σ * L ^ k / denom
  have hWide : ∀ u ∈ W,
      V ≤ ‖∑ m ∈ Finset.Ioc Q (2 ^ k * Q), a m * (m : ℂ) ^ (-(u : ℂ) * Complex.I)‖ := by
    intro u hu
    have hId :
        (∑ m ∈ Finset.Ioc Q (2 ^ k * Q), a m * (m : ℂ) ^ (-(u : ℂ) * Complex.I)) =
          (((Q : ℝ) : ℂ) ^ (σ : ℂ) *
            (∑ n ∈ Finset.Ioc N (2 * N),
              d n * (n : ℂ) ^ (-((σ : ℂ) + Complex.I * ((u + c : ℝ) : ℂ)))) ^ k) /
            (denom : ℂ) := by
      rw [polynomial_power_identity_Ioc_gen N k d
        ((σ : ℂ) + Complex.I * ((u + c : ℝ) : ℂ)) hN hk]
      have hUpper : (2 * N) ^ k = 2 ^ k * Q := by dsimp [Q]; rw [mul_pow]
      rw [show N ^ k = Q from rfl, hUpper, Finset.mul_sum, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro m hm
      have hmPos : 0 < m := lt_trans hQPos (Finset.mem_Ioc.mp hm).1
      have hmNe : (m : ℂ) ≠ 0 := by exact_mod_cast hmPos.ne'
      dsimp [a, powC]
      rw [if_neg hmPos.ne']
      have hexpEq :
          (m : ℂ) ^ (-(σ : ℂ)) * (m : ℂ) ^ (-(c : ℂ) * Complex.I) *
              (m : ℂ) ^ (-(u : ℂ) * Complex.I) =
            (m : ℂ) ^ (-((σ : ℂ) + Complex.I * ((u + c : ℝ) : ℂ))) := by
        rw [← Complex.cpow_add _ _ hmNe, ← Complex.cpow_add _ _ hmNe]
        congr 1; push_cast; ring
      calc
        ((((Q : ℝ) : ℂ) ^ (σ : ℂ) * (powC m * (m : ℂ) ^ (-(σ : ℂ)))) / (denom : ℂ)) *
            (m : ℂ) ^ (-(c : ℂ) * Complex.I) * (m : ℂ) ^ (-(u : ℂ) * Complex.I) =
          (((Q : ℝ) : ℂ) ^ (σ : ℂ) * (powC m *
            ((m : ℂ) ^ (-(σ : ℂ)) * (m : ℂ) ^ (-(c : ℂ) * Complex.I) *
              (m : ℂ) ^ (-(u : ℂ) * Complex.I)))) / (denom : ℂ) := by ring
        _ = (((Q : ℝ) : ℂ) ^ (σ : ℂ) *
            (powC m * (m : ℂ) ^ (-((σ : ℂ) + Complex.I * ((u + c : ℝ) : ℂ))))) / (denom : ℂ) := by
          rw [hexpEq]
    rw [hId, norm_div, norm_mul, norm_pow]
    have hQNorm : ‖((Q : ℝ) : ℂ) ^ (σ : ℂ)‖ = (Q : ℝ) ^ σ := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hQRealPos]; rfl
    have hDenomNorm : ‖(denom : ℂ)‖ = denom := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hDenomPos]
    rw [hQNorm, hDenomNorm]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL (hDetect u hu) k) (Real.rpow_nonneg hQRealPos.le σ))
      hDenomPos.le
  have hEach : ∀ u ∈ W, ∃ r ∈ Finset.range k,
      V / (k : ℝ) ≤ ‖∑ m ∈ Finset.Ioc (2 ^ r * Q) (2 * (2 ^ r * Q)),
        a m * (m : ℂ) ^ (-(u : ℂ) * Complex.I)‖ := by
    intro u hu
    have hTri : V ≤ ∑ r ∈ Finset.range k,
        ‖∑ m ∈ Finset.Ioc (2 ^ r * Q) (2 * (2 ^ r * Q)),
          a m * (m : ℂ) ^ (-(u : ℂ) * Complex.I)‖ := by
      refine (hWide u hu).trans ?_
      rw [wide_eq_sum_dyadic_blocks Q k a u]
      exact norm_sum_le _ _
    exact pigeonhole_real_sum_2A k _ V hTri hk
  let idx (u : ℝ) : ℕ := if hu : u ∈ W then Classical.choose (hEach u hu) else 0
  have hIdxMem : ∀ u ∈ W, idx u ∈ Finset.range k := by
    intro u hu; simp only [idx, dif_pos hu]; exact (Classical.choose_spec (hEach u hu)).1
  have hIdxLarge : ∀ u ∈ W,
      V / (k : ℝ) ≤ ‖∑ m ∈ Finset.Ioc (2 ^ idx u * Q) (2 * (2 ^ idx u * Q)),
        a m * (m : ℂ) ^ (-(u : ℂ) * Complex.I)‖ := by
    intro u hu; simp only [idx, dif_pos hu]; exact (Classical.choose_spec (hEach u hu)).2
  have hCardReal : (W.card : ℝ) = ∑ r ∈ Finset.range k,
      ((W.filter fun u => idx u = r).card : ℝ) := by
    exact_mod_cast Finset.card_eq_sum_card_fiberwise hIdxMem
  obtain ⟨r, hr, hrLarge⟩ := pigeonhole_real_sum_2A k
    (fun r => ((W.filter fun u => idx u = r).card : ℝ)) (W.card : ℝ) (by rw [hCardReal]) hk
  have hrLt : r < k := Finset.mem_range.mp hr
  let M : ℕ := 2 ^ r * Q
  let b (n : ℕ) : ℂ := if n ∈ Finset.Ioc M (2 * M) then a n else 0
  refine ⟨r, hrLt, W.filter (fun u => idx u = r), Finset.filter_subset _ _, b, ?_, ?_, ?_⟩
  · have hkReal : (0 : ℝ) < k := by exact_mod_cast hk
    calc
      (W.card : ℝ) = (k : ℝ) * ((W.card : ℝ) / (k : ℝ)) := by field_simp
      _ ≤ (k : ℝ) * ((W.filter fun u => idx u = r).card : ℝ) := by gcongr
  · intro n
    dsimp [b]
    split_ifs with hn
    · apply haNorm n
      rcases Finset.mem_Ioc.mp hn with ⟨hn1, hn2⟩
      rw [Finset.mem_Ioc]
      refine ⟨lt_of_le_of_lt (Nat.le_mul_of_pos_left Q (pow_pos (by omega) r)) hn1, ?_⟩
      calc
        n ≤ 2 * (2 ^ r * Q) := hn2
        _ = 2 ^ (r + 1) * Q := by rw [pow_succ]; ring
        _ ≤ 2 ^ k * Q := Nat.mul_le_mul_right Q (pow_le_pow_right₀ (by omega) (by omega))
    · simp
  · intro u hu
    rcases Finset.mem_filter.mp hu with ⟨huW, huEq⟩
    have hEqSum :
        (∑ m ∈ Finset.Ioc M (2 * M), b m * (m : ℂ) ^ (-(u : ℂ) * Complex.I)) =
          ∑ m ∈ Finset.Ioc M (2 * M), a m * (m : ℂ) ^ (-(u : ℂ) * Complex.I) := by
      apply Finset.sum_congr rfl
      intro m hm
      dsimp [b]
      rw [if_pos hm]
    dsimp [Q, denom, V, M] at hEqSum hIdxLarge ⊢
    rw [hEqSum]
    simpa [huEq] using hIdxLarge u huW
end

section
open Complex Filter Set MeasureTheory Asymptotics Finset PhragmenLindelof MeromorphicOn
open scoped BigOperators Topology ArithmeticFunction.Moebius ComplexOrder
private theorem norm_riemannZeta_le_five_mul_norm {s : ℂ} (hre : (1 / 4 : ℝ) ≤ s.re)
    (him : 1 ≤ |s.im|) :
    ‖riemannZeta s‖ ≤ 5 * ‖s‖ := by
  let ker : ℝ → ℂ := fun x => if 1 < x then ((Int.fract x : ℝ) : ℂ) else 0
  have hKerNorm : ∀ x : ℝ, ‖ker x‖ ≤ 1 := by
    intro x
    dsimp [ker]
    split_ifs with hx
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg x)]
      exact (Int.fract_lt_one x).le
    · simp
  have hKerMeas : Measurable ker :=
    Measurable.ite measurableSet_Ioi (Complex.measurable_ofReal.comp measurable_fract) measurable_const
  have hKerLoc : LocallyIntegrableOn ker (Ioi 0) := by
    rw [locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed]
    intro k _hk hkCompact
    exact IntegrableOn.of_bound hkCompact.measure_lt_top hKerMeas.aestronglyMeasurable.restrict 1
      (Filter.Eventually.of_forall hKerNorm)
  have hKerTop : ker =O[atTop] (fun x : ℝ => x ^ (0 : ℝ)) := by
    apply IsBigO.of_bound 1
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x _hx
    rw [Real.rpow_zero, norm_one, one_mul]
    exact hKerNorm x
  have hKerZero : ∀ b : ℝ, ker =O[𝓝[>] (0 : ℝ)] (fun x : ℝ => x ^ (-b)) := by
    intro b
    apply IsBigO.of_bound 1
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with x hx
    have hle : ¬ 1 < x := not_lt.mpr hx.2.le
    dsimp [ker]
    rw [if_neg hle, norm_zero]
    positivity
  let rem : ℂ → ℂ := fun z => mellin ker (-z)
  have hMellinConv : ∀ {z : ℂ}, 0 < z.re → MellinConvergent ker (-z) := by
    intro z hz
    exact mellinConvergent_of_isBigO_rpow (a := 0) (b := -z.re - 1)
      hKerLoc (by simpa using hKerTop) (by simpa using hz) (hKerZero (-z.re - 1)) (by simp)
  have hRemDiff : ∀ {z : ℂ}, 0 < z.re → DifferentiableAt ℂ rem z := by
    intro z hz
    have hM : DifferentiableAt ℂ (mellin ker) (-z) :=
      mellin_differentiableAt_of_isBigO_rpow (a := 0) (b := -z.re - 1)
        hKerLoc (by simpa using hKerTop) (by simpa using hz) (hKerZero (-z.re - 1)) (by simp)
    exact hM.comp z (hasDerivAt_neg z).differentiableAt
  have hRemIntEq : ∀ {z : ℂ}, 0 < z.re →
      rem z = ∫ t in Ioi (1 : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(z + 1)) := by
    intro z hz
    let F : ℝ → ℂ := fun t => (t : ℂ) ^ (-z - 1) * ker t
    have hF : IntegrableOn F (Ioi (0 : ℝ)) := by
      simpa [MellinConvergent, F, smul_eq_mul] using hMellinConv hz
    have hFleft : IntegrableOn F (Ioc (0 : ℝ) 1) :=
      hF.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi (by norm_num)))
    have hFright : IntegrableOn F (Ioi (1 : ℝ)) :=
      hF.mono_set (Ioi_subset_Ioi (by norm_num))
    dsimp [rem]
    rw [mellin]
    change (∫ t in Ioi (0 : ℝ), F t) = _
    rw [← Ioc_union_Ioi_eq_Ioi (show (0 : ℝ) ≤ 1 by norm_num),
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hFleft hFright]
    have hLeft : ∫ t in Ioc (0 : ℝ) 1, F t = 0 := by
      rw [show (∫ t in Ioc (0 : ℝ) 1, F t) = ∫ _t in Ioc (0 : ℝ) 1, (0 : ℂ) by
        apply setIntegral_congr_fun measurableSet_Ioc
        intro t ht
        dsimp [F, ker]
        rw [if_neg (not_lt.mpr ht.2), mul_zero]]
      simp
    rw [hLeft, zero_add]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have ht1 : 1 < t := ht
    dsimp [F, ker]
    rw [if_pos ht1, mul_comm]
    congr 1; ring_nf
  have hRemIntegrand : ∀ {z : ℂ}, 0 < z.re →
      IntegrableOn (fun t : ℝ => ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(z + 1))) (Ioi (1 : ℝ)) := by
    intro z hz
    have hF : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-z - 1) * ker t) (Ioi (0 : ℝ)) := by
      simpa [MellinConvergent, smul_eq_mul] using hMellinConv hz
    have hF' := hF.mono_set (Ioi_subset_Ioi (show (0 : ℝ) ≤ 1 by norm_num))
    rw [integrableOn_congr_fun (s := Ioi (1 : ℝ))
      (g := fun t : ℝ => (t : ℂ) ^ (-z - 1) * ker t) (fun t ht => by
        have ht1 : 1 < t := ht
        dsimp [ker]
        rw [if_pos ht1, mul_comm]
        congr 1; ring_nf) measurableSet_Ioi]
    exact hF'
  let regZ : ℂ → ℂ := Function.update (fun z : ℂ => (z - 1) * riemannZeta z) 1 1
  let regA : ℂ → ℂ := fun z => z - z * (z - 1) * rem z
  have hRegZDiff : ∀ z : ℂ, DifferentiableAt ℂ regZ z := by
    intro z
    dsimp [regZ]
    by_cases hz : z = 1
    · subst z
      refine (analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_).differentiableAt
      · filter_upwards [self_mem_nhdsWithin] with w hw
        have hbase : DifferentiableAt ℂ (fun u : ℂ => (u - 1) * riemannZeta u) w :=
          (differentiableAt_id.sub_const 1).mul (differentiableAt_riemannZeta hw)
        apply hbase.congr_of_eventuallyEq
        filter_upwards [eventually_ne_nhds hw] with u hu
        simpa using Function.update_of_ne (f := fun u : ℂ => (u - 1) * riemannZeta u) (v := (1 : ℂ)) hu
      · rw [continuousAt_update_same]
        exact riemannZeta_residue_one
    · have hbase : DifferentiableAt ℂ (fun u : ℂ => (u - 1) * riemannZeta u) z :=
        (differentiableAt_id.sub_const 1).mul (differentiableAt_riemannZeta hz)
      apply hbase.congr_of_eventuallyEq
      filter_upwards [eventually_ne_nhds hz] with u hu
      simpa using Function.update_of_ne (f := fun u : ℂ => (u - 1) * riemannZeta u) (v := (1 : ℂ)) hu
  have hRegADiff : ∀ {z : ℂ}, 0 < z.re → DifferentiableAt ℂ regA z := by
    intro z hz
    dsimp [regA]
    exact differentiableAt_id.sub
      ((differentiableAt_id.mul (differentiableAt_id.sub_const 1)).mul (hRemDiff hz))
  have hSumBigO : (fun n : ℕ => ∑ _k ∈ Finset.Icc 1 n, (1 : ℂ)) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ (1 : ℝ)) := by
    apply IsBigO.of_bound 1
    filter_upwards with n
    simp
  have hZetaGtOne : ∀ {z : ℂ}, 1 < z.re → riemannZeta z = z * (1 / (z - 1) - rem z) := by
    intro z hz
    have hSeries := LSeries_eq_mul_integral (1 : ℕ → ℂ) zero_le_one hz
      (LSeriesSummable_one_iff.mpr hz) hSumBigO
    rw [LSeries_one_eq_riemannZeta hz] at hSeries
    have hPower : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-z)) (Ioi (1 : ℝ)) :=
      integrableOn_Ioi_cpow_of_lt (by simp; linarith) zero_lt_one
    have hRemI := hRemIntegrand (zero_lt_one.trans hz)
    rw [hSeries]
    congr 1
    calc
      (∫ t in Ioi (1 : ℝ), (∑ _k ∈ Finset.Icc 1 ⌊t⌋₊, (1 : ℂ)) * (t : ℂ) ^ (-(z + 1))) =
          ∫ t in Ioi (1 : ℝ),
            ((t : ℂ) ^ (-z) - ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(z + 1))) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro t ht
        dsimp only
        have hfloor : ((⌊t⌋₊ : ℕ) : ℂ) = (t : ℂ) - ((Int.fract t : ℝ) : ℂ) := by
          have hf : (⌊t⌋₊ : ℝ) = t - Int.fract t := by
            rw [natCast_floor_eq_intCast_floor (zero_le_one.trans ht.le)]
            linarith [Int.floor_add_fract t]
          exact_mod_cast hf
        have hsum1 : ∑ _k ∈ Finset.Icc 1 ⌊t⌋₊, (1 : ℂ) = (⌊t⌋₊ : ℂ) := by simp
        rw [hsum1, hfloor, sub_mul]
        congr 1
        have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr (ne_of_gt (zero_lt_one.trans ht))
        calc
          (t : ℂ) * (t : ℂ) ^ (-(z + 1)) = (t : ℂ) ^ (1 : ℂ) * (t : ℂ) ^ (-(z + 1)) := by rw [cpow_one]
          _ = (t : ℂ) ^ ((1 : ℂ) + (-(z + 1))) := (cpow_add _ _ ht0).symm
          _ = (t : ℂ) ^ (-z) := by congr 1; ring
      _ = (∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (-z)) -
          ∫ t in Ioi (1 : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(z + 1)) :=
        integral_sub hPower hRemI
      _ = 1 / (z - 1) - rem z := by
        rw [integral_Ioi_cpow_of_lt (by simp; linarith) zero_lt_one, hRemIntEq (zero_lt_one.trans hz)]
        simp only [ofReal_one, one_cpow]
        rw [show -z + 1 = -(z - 1) by ring, neg_div_neg_eq]
  have hrePos : 0 < s.re := lt_of_lt_of_le (by norm_num) hre
  have hs1 : s ≠ 1 := by
    intro h; subst s; norm_num at him
  have hRegEq : regZ s = regA s := by
    let U : Set ℂ := {z | 0 < z.re}
    have hUOpen : IsOpen U := isOpen_lt continuous_const continuous_re
    have hZD : DifferentiableOn ℂ regZ U := fun z _hz => (hRegZDiff z).differentiableWithinAt
    have hAD : DifferentiableOn ℂ regA U := fun z hz => (hRegADiff hz).differentiableWithinAt
    have hZAn : AnalyticOnNhd ℂ regZ U := hZD.analyticOnNhd hUOpen
    have hAAn : AnalyticOnNhd ℂ regA U := hAD.analyticOnNhd hUOpen
    have hEv : regZ =ᶠ[𝓝 (2 : ℂ)] regA := by
      have hOpen1 : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const continuous_re
      filter_upwards [hOpen1.mem_nhds (by norm_num : (2 : ℂ) ∈ {z : ℂ | 1 < z.re})] with z hz
      have hz1 : z ≠ 1 := ne_of_apply_ne re (by simp; linarith)
      dsimp [regZ, regA]
      rw [Function.update_of_ne hz1, hZetaGtOne hz]
      have hsub : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
      field_simp [hsub]
    exact hZAn.eqOn_of_preconnected_of_eventuallyEq hAAn
      (convex_halfSpace_re_gt 0).isPreconnected (by change (0 : ℝ) < 2; norm_num) hEv hrePos
  have hZetaS : riemannZeta s = s / (s - 1) - s * rem s := by
    dsimp [regZ, regA] at hRegEq
    rw [Function.update_of_ne hs1] at hRegEq
    have hsub : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    field_simp [hsub] at hRegEq ⊢
    linear_combination hRegEq
  have hRemNorm : ‖rem s‖ ≤ 4 := by
    have hInt := hRemIntegrand hrePos
    have hPow : IntegrableOn (fun t : ℝ => t ^ (-s.re - 1)) (Ioi (1 : ℝ)) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
    have hLe : ‖rem s‖ ≤ 1 / s.re := by
      rw [hRemIntEq hrePos]
      calc
        ‖∫ t in Ioi (1 : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))‖ ≤
            ∫ t in Ioi (1 : ℝ), ‖((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))‖ :=
          norm_integral_le_integral_norm _
        _ ≤ ∫ t in Ioi (1 : ℝ), t ^ (-s.re - 1) := by
          apply setIntegral_mono_on hInt.norm hPow measurableSet_Ioi
          intro t ht
          rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg t),
            norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans ht)]
          change Int.fract t * t ^ (-(s.re + 1)) ≤ t ^ (-s.re - 1)
          rw [show -(s.re + 1) = -s.re - 1 by ring]
          exact mul_le_of_le_one_left (Real.rpow_nonneg (zero_lt_one.trans ht).le _) (Int.fract_lt_one t).le
        _ = 1 / s.re := by
          rw [integral_Ioi_rpow_of_lt (by linarith) zero_lt_one, Real.one_rpow]
          rw [show -s.re - 1 + 1 = -s.re by ring, neg_div_neg_eq]
    exact hLe.trans ((div_le_iff₀ hrePos).2 (by nlinarith))
  have hDen : 1 ≤ ‖s - 1‖ := (by simpa using him : 1 ≤ |(s - 1).im|).trans (abs_im_le_norm _)
  rw [hZetaS]
  calc
    ‖s / (s - 1) - s * rem s‖ ≤ ‖s / (s - 1)‖ + ‖s * rem s‖ := norm_sub_le _ _
    _ = ‖s‖ / ‖s - 1‖ + ‖s‖ * ‖rem s‖ := by rw [norm_div, norm_mul]
    _ ≤ ‖s‖ + ‖s‖ * 4 := by gcongr; exact div_le_self (norm_nonneg s) hDen
    _ = 5 * ‖s‖ := by ring

private theorem euler_product_lower_bound_2 (t : ℝ) :
    (0.6 : ℝ) ≤ ‖riemannZeta (2 + Complex.I * (t + 1 / 2))‖ := by
  let s : ℂ := 2 + Complex.I * (t + 1 / 2)
  have hsRe : s.re = 2 := by simp [s]
  have hs : 1 < s.re := by rw [hsRe]; norm_num
  have hprod :
      riemannZeta s * LSeries (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) s = 1 := by
    rw [← LSeries_one_eq_riemannZeta hs]
    exact LSeries_one_mul_Lseries_moebius hs
  have hnormprod := congrArg norm hprod
  rw [norm_mul, norm_one] at hnormprod
  have hSumM : LSeriesSummable (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) s :=
    ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs
  have hSumTwo : LSeriesSummable 1 (2 : ℂ) := LSeriesSummable_one_iff.mpr (by norm_num)
  have hM : ‖LSeries (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) s‖ ≤ 5 / 3 := by
    rw [LSeries]
    calc
      ‖∑' n, LSeries.term (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) s n‖ ≤
          ∑' n, ‖LSeries.term (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) s n‖ :=
        norm_tsum_le_tsum_norm hSumM.norm
      _ ≤ ∑' n, ‖LSeries.term 1 (2 : ℂ) n‖ := by
        apply hSumM.norm.tsum_le_tsum _ hSumTwo.norm
        intro n
        have hmoeb : ‖((ArithmeticFunction.moebius n : ℤ) : ℂ)‖ ≤ ‖(1 : ℂ)‖ := by
          rw [Complex.norm_intCast, norm_one]
          exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
        calc
          ‖LSeries.term (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) s n‖ ≤
              ‖LSeries.term 1 s n‖ := LSeries.norm_term_le s hmoeb
          _ = ‖LSeries.term 1 (2 : ℂ) n‖ := by
            rw [LSeries.norm_term_eq, LSeries.norm_term_eq, hsRe]; norm_num
      _ = (LSeries 1 (2 : ℂ)).re := by
        rw [LSeries, Complex.re_tsum hSumTwo]
        apply tsum_congr
        intro n
        have hn : (0 : ℂ) ≤ LSeries.term 1 (2 : ℝ) n := LSeries.term_nonneg (by simp) 2
        simpa using congrArg Complex.re (Complex.norm_of_nonneg' hn)
      _ = Real.pi ^ 2 / 6 := by
        rw [LSeries_one_eq_riemannZeta (by norm_num), riemannZeta_two]
        norm_cast
      _ ≤ 5 / 3 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have hone : (1 : ℝ) ≤ ‖riemannZeta s‖ * (5 / 3) := by
    calc
      (1 : ℝ) = ‖riemannZeta s‖ *
          ‖LSeries (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) s‖ := hnormprod.symm
      _ ≤ ‖riemannZeta s‖ * (5 / 3) := by gcongr
  change (0.6 : ℝ) ≤ ‖riemannZeta s‖
  nlinarith [norm_nonneg (riemannZeta s)]

private theorem zeta_jensen_sphere_bound (T t : ℝ) (hT : 8 ≤ T)
    (ht : t ∈ Set.Icc (T - 1) (2 * T)) :
    ∀ z ∈ Metric.sphere (2 + Complex.I * (t + 1 / 2)) (7 / 4),
      ‖riemannZeta z‖ ≤ 100 * T ^ (3 : ℝ) := by
  intro z hz
  rw [Metric.mem_sphere, dist_eq_norm] at hz
  let c : ℂ := 2 + Complex.I * (t + 1 / 2)
  have hzc : ‖z - c‖ = 7 / 4 := by simpa [c] using hz
  have hreDiff : |z.re - 2| ≤ 7 / 4 :=
    (by simp [c] : |z.re - 2| = |(z - c).re|).trans_le ((abs_re_le_norm _).trans_eq hzc)
  have himDiff : |z.im - (t + 1 / 2)| ≤ 7 / 4 :=
    (by simp [c] : |z.im - (t + 1 / 2)| = |(z - c).im|).trans_le ((abs_im_le_norm _).trans_eq hzc)
  have hre : (1 / 4 : ℝ) ≤ z.re := by linarith [(abs_le.mp hreDiff).1]
  have himPos : 1 ≤ z.im := by linarith [(abs_le.mp himDiff).1, ht.1]
  have him : 1 ≤ |z.im| := himPos.trans (le_abs_self z.im)
  have hcNorm : ‖c‖ ≤ t + 5 / 2 := by
    calc
      ‖c‖ ≤ ‖(2 : ℂ)‖ + ‖Complex.I * ((t + 1 / 2 : ℝ) : ℂ)‖ := by
        simpa [c] using norm_add_le (2 : ℂ) (Complex.I * ((t + 1 / 2 : ℝ) : ℂ))
      _ = 2 + ‖((t + 1 / 2 : ℝ) : ℂ)‖ := by simp
      _ = 2 + |t + 1 / 2| := by rw [Complex.norm_real, Real.norm_eq_abs]
      _ = t + 5 / 2 := by rw [abs_of_nonneg (by linarith [ht.1])]; ring
  have hzNorm : ‖z‖ ≤ 3 * T := by
    calc
      ‖z‖ = ‖(z - c) + c‖ := by rw [sub_add_cancel]
      _ ≤ ‖z - c‖ + ‖c‖ := norm_add_le _ _
      _ ≤ 7 / 4 + (t + 5 / 2) := by rw [hzc]; gcongr
      _ ≤ 3 * T := by linarith [ht.2]
  calc
    ‖riemannZeta z‖ ≤ 5 * ‖z‖ := norm_riemannZeta_le_five_mul_norm hre him
    _ ≤ 15 * T := by nlinarith [norm_nonneg z]
    _ ≤ 100 * T ^ (3 : ℝ) := by
      norm_num [Real.rpow_natCast]
      have hT2 : 1 ≤ T ^ (2 : ℕ) := by nlinarith
      calc
        15 * T ≤ 100 * T := by nlinarith
        _ ≤ 100 * T * T ^ (2 : ℕ) := by nlinarith
        _ = 100 * T ^ (3 : ℕ) := by ring

private theorem finset_analyticOrder_le_finsum_divisor {f : ℂ → ℂ} {U : Set ℂ}
    (hf : AnalyticOnNhd ℂ f U) (hU : IsCompact U) (hpre : IsPreconnected U)
    {c : ℂ} (hc : c ∈ U) (hcOrder : analyticOrderAt f c ≠ ⊤)
    (S : Finset ℂ) (hSU : ∀ u ∈ S, u ∈ U) :
    ((∑ u ∈ S, analyticOrderNatAt f u : ℕ) : ℝ) ≤
      ((∑ᶠ u, MeromorphicOn.divisor f U u : ℤ) : ℝ) := by
  let g : ℂ → ℝ := fun u => if u ∈ S then (analyticOrderNatAt f u : ℝ) else 0
  let d : ℂ → ℝ := fun u => (MeromorphicOn.divisor f U u : ℝ)
  have hgFin : Function.HasFiniteSupport g := by
    apply Set.Finite.subset S.finite_toSet
    intro u hu
    simp only [Function.mem_support, ne_eq] at hu
    by_contra huS
    have huS' : u ∉ S := by simpa using huS
    exact hu (by simp [g, huS'])
  have hdFin : Function.HasFiniteSupport d := by
    refine ((MeromorphicOn.divisor f U).finiteSupport hU).subset ?_
    intro u hu
    simpa only [Function.mem_support, d, Int.cast_eq_zero, ne_eq] using hu
  have hgd : g ≤ d := by
    intro u
    by_cases huS : u ∈ S
    · have huU := hSU u huS
      have huOrder := hf.analyticOrderAt_ne_top_of_isPreconnected hpre hc huU hcOrder
      simp only [g, d, if_pos huS]
      rw [hf.divisor_apply huU, ← Nat.cast_analyticOrderNatAt huOrder]
      simp
    · simp only [g, if_neg huS]
      change 0 ≤ (MeromorphicOn.divisor f U u : ℝ)
      exact_mod_cast hf.divisor_nonneg u
  have hle := finsum_le_finsum' hgFin hdFin hgd
  have hgSum : ∑ᶠ u, g u = ∑ u ∈ S, g u :=
    finsum_eq_sum_of_support_subset g (by
      intro u hu
      simp only [Function.mem_support, ne_eq] at hu
      by_contra huS
      have huS' : u ∉ S := by simpa using huS
      exact hu (by simp [g, huS']))
  have hdSum : ((∑ᶠ u, MeromorphicOn.divisor f U u : ℤ) : ℝ) = ∑ᶠ u, d u := by
    simpa [d] using map_finsum (Int.castRingHom ℝ) ((MeromorphicOn.divisor f U).finiteSupport hU)
  calc
    ((∑ u ∈ S, analyticOrderNatAt f u : ℕ) : ℝ) = ∑ u ∈ S, g u := by simp [g]
    _ = ∑ᶠ u, g u := hgSum.symm
    _ ≤ ∑ᶠ u, d u := hle
    _ = ((∑ᶠ u, MeromorphicOn.divisor f U u : ℤ) : ℝ) := hdSum.symm

private theorem unit_bin_jensen_bound (σ T : ℝ) (S : Finset ℂ) (z : ℤ)
    (hσLower : 7 / 10 ≤ σ) (hT : 8 ≤ T)
    (hS : ∀ ρ ∈ S, σ ≤ ρ.re ∧ ρ.re ≤ 1 ∧ T ≤ ρ.im ∧ ρ.im ≤ 2 * T) :
    ((∑ ρ ∈ S.filter (fun ρ => (z : ℝ) ≤ ρ.im ∧ ρ.im < (z : ℝ) + 1),
        analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ) ≤
      Real.log ((100 * T ^ (3 : ℝ)) / (0.6 : ℝ)) /
        Real.log ((7 / 4 : ℝ) / (3 / 2 : ℝ)) := by
  let B := S.filter (fun ρ => (z : ℝ) ≤ ρ.im ∧ ρ.im < (z : ℝ) + 1)
  by_cases hBEmpty : B = ∅
  · change ((∑ ρ ∈ B, analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ) ≤ _
    rw [hBEmpty]
    simp only [Finset.sum_empty, Nat.cast_zero]
    have hLogDen : 0 < Real.log ((7 / 4 : ℝ) / (3 / 2 : ℝ)) := Real.log_pos (by norm_num)
    have hM : 1 ≤ 100 * T ^ (3 : ℝ) := by
      norm_num [Real.rpow_natCast]
      have hT2 : 1 ≤ T ^ (2 : ℕ) := by nlinarith
      nlinarith
    exact div_nonneg (Real.log_nonneg (by norm_num at hM ⊢; nlinarith)) hLogDen.le
  · obtain ⟨ρ₀, hρ₀⟩ := Finset.nonempty_iff_ne_empty.mpr hBEmpty
    rcases Finset.mem_filter.mp hρ₀ with ⟨hρ₀S, hρ₀Bin⟩
    have hρ₀Rect := hS ρ₀ hρ₀S
    have hzRange : (z : ℝ) ∈ Set.Icc (T - 1) (2 * T) :=
      ⟨by linarith [hρ₀Rect.2.2.1, hρ₀Bin.2], by linarith [hρ₀Rect.2.2.2, hρ₀Bin.1]⟩
    let c : ℂ := 2 + Complex.I * (((z : ℝ) + 1 / 2 : ℝ) : ℂ)
    let U : Set ℂ := Metric.closedBall c (7 / 4 : ℝ)
    have hUAnalytic : AnalyticOnNhd ℂ riemannZeta U := by
      apply analyticOn_riemannZeta.mono
      intro w hw
      have hwNorm : ‖w - c‖ ≤ 7 / 4 := by simpa [U, Metric.mem_closedBall, dist_eq_norm] using hw
      have hwImDiff : |w.im - ((z : ℝ) + 1 / 2)| ≤ 7 / 4 :=
        (by simp [c] : |w.im - ((z : ℝ) + 1 / 2)| = |(w - c).im|).trans_le
          ((abs_im_le_norm _).trans hwNorm)
      have hwIm : 1 < w.im := by linarith [(abs_le.mp hwImDiff).1, hzRange.1]
      intro hwOne; subst w; norm_num at hwIm
    have hcLower : (0.6 : ℝ) ≤ ‖riemannZeta c‖ := by
      simpa [c] using euler_product_lower_bound_2 (z : ℝ)
    have hcNe : riemannZeta c ≠ 0 := by
      intro hcZero; rw [hcZero, norm_zero] at hcLower; norm_num at hcLower
    have hcOrder : analyticOrderAt riemannZeta c ≠ ⊤ := by
      rw [analyticOrderAt_eq_zero.mpr (Or.inr hcNe)]; exact ENat.natCast_ne_top 0
    let V : Set ℂ := Metric.closedBall c (3 / 2 : ℝ)
    have hBV : ∀ ρ ∈ B, ρ ∈ V := by
      intro ρ hρ
      rcases Finset.mem_filter.mp hρ with ⟨hρS, hρBin⟩
      have hρR := hS ρ hρS
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hreLower : -(13 / 10 : ℝ) ≤ (ρ - c).re := by norm_num [c]; linarith [hσLower, hρR.1]
      have hreUpper : (ρ - c).re ≤ 0 := by norm_num [c]; linarith [hρR.2.1]
      have himLower : -(1 / 2 : ℝ) ≤ (ρ - c).im := by norm_num [c]; linarith [hρBin.1]
      have himUpper : (ρ - c).im ≤ 1 / 2 := by norm_num [c]; linarith [hρBin.2]
      rw [mul_self_le_mul_self_iff (norm_nonneg _) (by norm_num),
        Complex.norm_mul_self_eq_normSq, normSq_apply]
      nlinarith [sq_nonneg ((ρ - c).re + 13 / 10), sq_nonneg ((ρ - c).im + 1 / 2),
        sq_nonneg ((ρ - c).im - 1 / 2)]
    have hVAnalytic : AnalyticOnNhd ℂ riemannZeta V :=
      hUAnalytic.mono (Metric.closedBall_subset_closedBall (by norm_num : (3 / 2 : ℝ) ≤ 7 / 4))
    have hcV : c ∈ V := by simp only [V, Metric.mem_closedBall, dist_self]; norm_num
    have hBridge := finset_analyticOrder_le_finsum_divisor hVAnalytic
      (isCompact_closedBall c (3 / 2 : ℝ)) (convex_closedBall c (3 / 2 : ℝ)).isPreconnected
      hcV hcOrder B hBV
    have hM : 1 ≤ 100 * T ^ (3 : ℝ) := by
      norm_num [Real.rpow_natCast]
      have hT2 : 1 ≤ T ^ (2 : ℕ) := by nlinarith
      nlinarith
    have hUAnalyticAbs : AnalyticOnNhd ℂ riemannZeta (Metric.closedBall c |(7 / 4 : ℝ)|) := by
      simpa [U, abs_of_pos (by norm_num : (0 : ℝ) < 7 / 4)] using hUAnalytic
    have hJensen := hUAnalyticAbs.sum_divisor_le
      (r := (3 / 2 : ℝ)) (R := (7 / 4 : ℝ)) (M := 100 * T ^ (3 : ℝ))
      (by norm_num) (by norm_num) hM hcNe (fun w hw =>
        zeta_jensen_sphere_bound T (z : ℝ) hT hzRange w
          (by simpa [c, abs_of_pos (by norm_num : (0 : ℝ) < 7 / 4)] using hw))
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)] at hJensen
    change ((∑ ρ ∈ B, analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ) ≤ _
    refine hBridge.trans (le_trans (by simpa [c, V] using hJensen) ?_)
    have hLogDen : 0 < Real.log ((7 / 4 : ℝ) / (3 / 2 : ℝ)) := Real.log_pos (by norm_num)
    apply div_le_div_of_nonneg_right _ hLogDen.le
    have hMPos : 0 < 100 * T ^ (3 : ℕ) := by positivity
    have hcNormPos : 0 < ‖riemannZeta c‖ := norm_pos_iff.mpr hcNe
    have hRatioLe : (100 * T ^ (3 : ℕ)) / ‖riemannZeta c‖ ≤ (100 * T ^ (3 : ℕ)) / (0.6 : ℝ) :=
      div_le_div_of_nonneg_left hMPos.le (by norm_num) hcLower
    exact Real.log_le_log (div_pos hMPos (by simpa [c] using hcNormPos))
      (by simpa [c] using hRatioLe)

private theorem local_multiplicity_bound_gen :
    ∃ CL TL : ℝ, 0 < CL ∧ Real.exp 2 ≤ TL ∧
      ∀ (σ T : ℝ) (S : Finset ℂ),
        7 / 10 ≤ σ → TL ≤ T →
        (∀ ρ ∈ S, σ ≤ ρ.re ∧ ρ.re ≤ 1 ∧ T ≤ ρ.im ∧ ρ.im ≤ 2 * T) →
        ∃ L : ℕ, (L : ℝ) ≤ CL * Real.log T ∧
          ∀ z : ℤ,
            ∑ ρ ∈ S.filter (fun ρ => (z : ℝ) ≤ ρ.im ∧ ρ.im < (z : ℝ) + 1),
              analyticOrderNatAt riemannZeta ρ ≤ L := by
  let D : ℝ := Real.log ((7 / 4 : ℝ) / (3 / 2 : ℝ))
  let K : ℝ := 100 / D
  have hD : 0 < D := Real.log_pos (by norm_num)
  have hK : 0 < K := div_pos (by norm_num) hD
  refine ⟨K + 1, max (Real.exp 2) 8, by linarith, le_max_left _ _, ?_⟩
  intro σ T S hσLower hT hS
  have hTExp : Real.exp 2 ≤ T := (le_max_left _ _).trans hT
  have hTEight : 8 ≤ T := (le_max_right _ _).trans hT
  have hTPos : 0 < T := by linarith
  have hLogTwo : 2 ≤ Real.log T := by simpa using Real.log_le_log (Real.exp_pos 2) hTExp
  let L : ℕ := ⌈K * Real.log T⌉₊
  refine ⟨L, ?_, ?_⟩
  · have hCeil : (L : ℝ) < K * Real.log T + 1 := Nat.ceil_lt_add_one (mul_nonneg hK.le (by linarith))
    nlinarith
  · intro z
    have hRaw := unit_bin_jensen_bound σ T S z hσLower hTEight hS
    have hNum : Real.log ((100 * T ^ (3 : ℝ)) / (0.6 : ℝ)) ≤ 100 * Real.log T := by
      have hConst := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 500 / 3 by norm_num)
      calc
        Real.log ((100 * T ^ (3 : ℝ)) / (0.6 : ℝ)) =
            Real.log ((500 / 3 : ℝ) * T ^ (3 : ℝ)) := by congr 1; ring
        _ = Real.log (500 / 3 : ℝ) + Real.log (T ^ (3 : ℝ)) :=
          Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hTPos 3).ne'
        _ = Real.log (500 / 3 : ℝ) + 3 * Real.log T := by rw [Real.log_rpow hTPos]
        _ ≤ 100 * Real.log T := by nlinarith
    have hCount :
        ((∑ ρ ∈ S.filter (fun ρ => (z : ℝ) ≤ ρ.im ∧ ρ.im < (z : ℝ) + 1),
            analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ) ≤ K * Real.log T := by
      calc
        _ ≤ Real.log ((100 * T ^ (3 : ℝ)) / (0.6 : ℝ)) / D := by simpa [D] using hRaw
        _ ≤ (100 * Real.log T) / D := div_le_div_of_nonneg_right hNum hD.le
        _ = K * Real.log T := by dsimp [K]; field_simp
    exact_mod_cast hCount.trans (Nat.le_ceil (K * Real.log T))

private theorem exists_nearby_large_value_gen
    (N k : ℕ) (z : ℂ) (H R A a : ℝ) (d : ℕ → ℂ)
    (hH : 0 < H) (hR : 0 < R) (hA : 0 < A) (hz : 0 ≤ z.re) (ha : 0 ≤ a)
    (hLarge : A ≤ ‖∑ n ∈ Finset.Ioc N (2 * N), d n * (n : ℂ) ^ (-(z + (a : ℂ)))‖)
    (hFactor : 3 / 4 < ‖((H : ℂ) / ((H : ℂ) + (a : ℂ))) ^ k‖)
    (hExterior : (∑ n ∈ Finset.Ioc N (2 * N), ‖d n‖) * (H / R) ^ k < (3 / 4) * A) :
    ∃ y : ℝ, |y| ≤ R ∧
      (3 / 4) * A ≤ ‖∑ n ∈ Finset.Ioc N (2 * N),
        d n * (n : ℂ) ^ (-(z + (y : ℂ) * Complex.I))‖ := by
  by_contra! hNo
  let D : ℂ → ℂ := fun s => ∑ n ∈ Finset.Ioc N (2 * N), d n * (n : ℂ) ^ (-s)
  let M : ℝ := ∑ n ∈ Finset.Ioc N (2 * N), ‖d n‖
  let loc : ℂ → ℂ := fun w => (((H : ℂ) / ((H : ℂ) + w)) ^ k) * D (z + w)
  have hDLeM : ∀ s : ℂ, 0 ≤ s.re → ‖D s‖ ≤ M := by
    intro s hs
    dsimp [D, M]
    calc
      ‖∑ n ∈ Finset.Ioc N (2 * N), d n * (n : ℂ) ^ (-s)‖ ≤
          ∑ n ∈ Finset.Ioc N (2 * N), ‖d n * (n : ℂ) ^ (-s)‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.Ioc N (2 * N), ‖d n‖ := by
        gcongr with n hn
        have hnPos : 0 < n := lt_of_le_of_lt (Nat.zero_le N) (Finset.mem_Ioc.mp hn).1
        rw [norm_mul, Complex.norm_natCast_cpow_of_pos hnPos]
        exact mul_le_of_le_one_right (norm_nonneg _)
          (Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hnPos) (by simp [hs]))
  have hLocNorm1 : ∀ w : ℂ, 0 ≤ w.re → ‖((H : ℂ) / ((H : ℂ) + w)) ^ k‖ ≤ 1 := by
    intro w hw
    rw [norm_pow, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hH]
    have hden : H ≤ ‖(H : ℂ) + w‖ := by
      calc
        H ≤ |H + w.re| := by rw [abs_of_nonneg (by linarith)]; linarith
        _ = |((H : ℂ) + w).re| := by simp
        _ ≤ ‖(H : ℂ) + w‖ := abs_re_le_norm _
    exact pow_le_one₀ (by positivity) ((div_le_one (hH.trans_le hden)).mpr hden)
  have hLocLeM : ∀ w : ℂ, 0 ≤ w.re → ‖loc w‖ ≤ M := by
    intro w hw
    dsimp [loc]
    rw [norm_mul]
    calc
      ‖((H : ℂ) / ((H : ℂ) + w)) ^ k‖ * ‖D (z + w)‖ ≤ 1 * M := by
        gcongr
        · exact hLocNorm1 w hw
        · exact hDLeM (z + w) (by simp; linarith)
      _ = M := one_mul _
  have hDDiff : Differentiable ℂ (fun w : ℂ => D (z + w)) := by
    intro w
    dsimp [D]
    apply DifferentiableAt.fun_sum
    intro n hn
    have hnPos : 0 < n := lt_of_le_of_lt (Nat.zero_le N) (Finset.mem_Ioc.mp hn).1
    have hnMem : (n : ℂ) ∈ Complex.slitPlane := Complex.natCast_mem_slitPlane.mpr hnPos.ne'
    exact differentiableAt_const _ |>.mul
      ((differentiableAt_const _).cpow ((differentiableAt_const z).add differentiableAt_id).neg hnMem)
  have hBoundary : ∀ y : ℝ, ‖loc ((y : ℂ) * Complex.I)‖ ≤ (3 / 4) * A := by
    intro y
    dsimp [loc]
    rw [norm_mul]
    by_cases hy : |y| ≤ R
    · calc
        ‖((H : ℂ) / ((H : ℂ) + (y : ℂ) * Complex.I)) ^ k‖ * ‖D (z + (y : ℂ) * Complex.I)‖
            ≤ 1 * ((3 / 4) * A) := by
          gcongr
          · exact hLocNorm1 ((y : ℂ) * Complex.I) (by simp)
          · exact (hNo y hy).le
        _ = (3 / 4) * A := one_mul _
    · have hyR : R ≤ |y| := (lt_of_not_ge hy).le
      have hBndLoc : ‖((H : ℂ) / ((H : ℂ) + (y : ℂ) * Complex.I)) ^ k‖ ≤ (H / R) ^ k := by
        rw [norm_pow, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hH]
        have hden : |y| ≤ ‖(H : ℂ) + (y : ℂ) * Complex.I‖ :=
          (by simp : |y| = |((H : ℂ) + (y : ℂ) * Complex.I).im|).trans_le (abs_im_le_norm _)
        exact pow_le_pow_left₀ (by positivity)
          (div_le_div_of_nonneg_left hH.le hR (hyR.trans hden)) k
      calc
        ‖((H : ℂ) / ((H : ℂ) + (y : ℂ) * Complex.I)) ^ k‖ * ‖D (z + (y : ℂ) * Complex.I)‖
            ≤ (H / R) ^ k * M :=
          mul_le_mul hBndLoc (hDLeM (z + (y : ℂ) * Complex.I) (by simp [hz]))
            (norm_nonneg _) (by positivity)
        _ = M * (H / R) ^ k := by ring
        _ ≤ (3 / 4) * A := hExterior.le
  have hPL : ‖loc (a : ℂ)‖ ≤ (3 / 4) * A := by
    apply PhragmenLindelof.right_half_plane_of_bounded_on_real (f := loc)
    · apply DifferentiableOn.diffContOnCl
      intro u hu
      rw [Complex.closure_setOfPred_lt_re] at hu
      change 0 ≤ u.re at hu
      have hne : (H : ℂ) + u ≠ 0 := by
        intro h; have hre0 := congrArg Complex.re h
        simp only [add_re, ofReal_re, zero_re] at hre0; linarith
      dsimp [loc]
      exact ((((differentiableAt_const (c := (H : ℂ))).div
        ((differentiableAt_const (c := (H : ℂ))).add differentiableAt_id) hne).pow k).mul
          (hDDiff u)).differentiableWithinAt
    · refine ⟨1, by norm_num, 0, ?_⟩
      apply Asymptotics.IsBigO.of_bound M
      have hopen : ∀ᶠ u in (Bornology.cobounded ℂ ⊓ Filter.principal {u : ℂ | 0 < u.re}),
          0 < u.re := Filter.le_principal_iff.mp inf_le_right
      filter_upwards [hopen] with u hu
      simp only [zero_mul, Real.exp_zero, norm_one, mul_one]
      exact hLocLeM u hu.le
    · refine ⟨M, ?_⟩
      rw [eventually_map]
      exact Filter.eventually_atTop.mpr ⟨0, fun x hx => hLocLeM (x : ℂ) (by simpa using hx)⟩
    · exact hBoundary
    · simpa using ha
  dsimp [loc, D] at hPL
  rw [norm_mul] at hPL
  have hStrict : (3 / 4) * A <
      ‖((H : ℂ) / ((H : ℂ) + (a : ℂ))) ^ k‖ *
        ‖∑ n ∈ Finset.Ioc N (2 * N), d n * (n : ℂ) ^ (-(z + (a : ℂ)))‖ := by
    calc
      (3 / 4) * A < ‖((H : ℂ) / ((H : ℂ) + (a : ℂ))) ^ k‖ * A := by gcongr
      _ ≤ ‖((H : ℂ) / ((H : ℂ) + (a : ℂ))) ^ k‖ *
          ‖∑ n ∈ Finset.Ioc N (2 * N), d n * (n : ℂ) ^ (-(z + (a : ℂ)))‖ := by gcongr
  exact (not_lt_of_ge hPL) hStrict

private theorem beta_shift_pointwise (δ : ℝ) (hδ : 0 < δ) :
    ∃ T₀ : ℝ, Real.exp 2 ≤ T₀ ∧
      ∀ (σ T : ℝ) (j : ℕ) (ρ : ℂ),
        7 / 10 ≤ σ → σ ≤ 4 / 5 → T₀ ≤ T →
        (2 : ℝ) ^ j ≤ T ^ (1 / 2 : ℝ) * (Real.log T) ^ 2 →
        σ ≤ ρ.re → ρ.re ≤ 1 →
        1 / (3 * Real.log T) ≤
          ‖∑ n ∈ Finset.Ioc ((2 : ℕ) ^ j) (2 * (2 : ℕ) ^ j),
            ((∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ 2 * T ^ (1 / 100 : ℝ)),
              (ArithmeticFunction.moebius d : ℂ)) *
              (Real.exp (-(n : ℝ) / T ^ (1 / 2 : ℝ)) : ℂ)) *
            (n : ℂ) ^ (-ρ)‖ →
        ∃ γ' : ℝ, |ρ.im - γ'| ≤ T ^ δ ∧
          1 / (4 * Real.log T) ≤
            ‖∑ n ∈ Finset.Ioc ((2 : ℕ) ^ j) (2 * (2 : ℕ) ^ j),
              ((∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ 2 * T ^ (1 / 100 : ℝ)),
                (ArithmeticFunction.moebius d : ℂ)) *
                (Real.exp (-(n : ℝ) / T ^ (1 / 2 : ℝ)) : ℂ)) *
              (n : ℂ) ^ (-((σ : ℂ) + Complex.I * (γ' : ℂ)))‖ := by
  classical
  obtain ⟨k, hk⟩ := exists_nat_gt (18 / δ)
  have hExponent : 18 < δ * (k : ℝ) := by rw [div_lt_iff₀ hδ] at hk; nlinarith
  have hEventually : ∀ᶠ T : ℝ in atTop, 4 * (k : ℝ) < T ^ (δ / 2) :=
    (tendsto_rpow_atTop (by positivity)).eventually (eventually_gt_atTop (4 * (k : ℝ)))
  obtain ⟨Tfactor, hTfactor⟩ := eventually_atTop.mp hEventually
  refine ⟨max (Real.exp 4) Tfactor,
    (Real.exp_monotone (by norm_num : (2 : ℝ) ≤ 4)).trans (le_max_left _ _), ?_⟩
  intro σ T j ρ hσLower _hσUpper hT hjUpper hρReLow hρReHigh hDetect
  have hT4 : Real.exp 4 ≤ T := (le_max_left _ _).trans hT
  have hTFac : Tfactor ≤ T := (le_max_right _ _).trans hT
  have hTpos : 0 < T := (Real.exp_pos 4).trans_le hT4
  have hT1 : 1 ≤ T := by
    have : (1 : ℝ) ≤ Real.exp 4 := by rw [← Real.exp_zero]; exact Real.exp_monotone (by norm_num)
    exact this.trans hT4
  have hTFour : 4 < T := by
    have : (4 : ℝ) < Real.exp 4 := by
      calc (4 : ℝ) < 4 + 1 := by norm_num
      _ < Real.exp 4 := Real.add_one_lt_exp (by norm_num)
    exact this.trans_le hT4
  have hLogPos : 0 < Real.log T := Real.log_pos (by linarith)
  let detC : ℕ → ℂ := fun n =>
    (∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ 2 * T ^ (1 / 100 : ℝ)),
      (ArithmeticFunction.moebius d : ℂ)) *
      (Real.exp (-(n : ℝ) / T ^ (1 / 2 : ℝ)) : ℂ)
  let N : ℕ := 2 ^ j
  have hMass : ∑ n ∈ Finset.Ioc N (2 * N), ‖detC n‖ ≤ T ^ (7 : ℕ) := by
    let cut : ℕ := ⌊2 * T ^ (1 / 100 : ℝ)⌋₊ + 1
    have hCutBnd : ∀ n : ℕ, ‖detC n‖ ≤ (cut : ℝ) := by
      intro n
      dsimp [detC]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have hexp : Real.exp (-(n : ℝ) / T ^ (1 / 2 : ℝ)) ≤ 1 := by
        have hnp : -(n : ℝ) / T ^ (1 / 2 : ℝ) ≤ 0 := by
          rw [neg_div]; exact neg_nonpos.mpr (div_nonneg (Nat.cast_nonneg n) (by positivity))
        exact (Real.exp_le_exp.mpr hnp).trans_eq Real.exp_zero
      let S := n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ 2 * T ^ (1 / 100 : ℝ))
      have hSub : S ⊆ Finset.range cut := by
        intro d hd
        rw [Finset.mem_range]
        have hdle := (Finset.mem_filter.mp hd).2
        have hdlt : (d : ℝ) < (⌊2 * T ^ (1 / 100 : ℝ)⌋₊ : ℝ) + 1 :=
          hdle.trans_lt (Nat.lt_floor_add_one _)
        exact_mod_cast hdlt
      have hMoeb : ‖∑ d ∈ S, (ArithmeticFunction.moebius d : ℂ)‖ ≤ (cut : ℝ) := by
        calc
          ‖∑ d ∈ S, (ArithmeticFunction.moebius d : ℂ)‖ ≤
              ∑ d ∈ S, ‖(ArithmeticFunction.moebius d : ℂ)‖ := norm_sum_le _ _
          _ ≤ ∑ _d ∈ S, (1 : ℝ) := Finset.sum_le_sum (fun d _ => by
            rw [Complex.norm_intCast]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d))
          _ = (S.card : ℝ) := by simp
          _ ≤ (cut : ℝ) := by exact_mod_cast (Finset.card_le_card hSub).trans_eq (Finset.card_range cut)
      exact (mul_le_mul hMoeb hexp (Real.exp_pos _).le (Nat.cast_nonneg _)).trans_eq (mul_one _)
    have hCut3T : (cut : ℝ) ≤ 3 * T := by
      have hpow : T ^ (1 / 100 : ℝ) ≤ T :=
        (Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num : (1 / 100 : ℝ) ≤ 1)).trans_eq (Real.rpow_one T)
      dsimp [cut]; push_cast
      have hfl : (⌊2 * T ^ (1 / 100 : ℝ)⌋₊ : ℝ) ≤ 2 * T ^ (1 / 100 : ℝ) := Nat.floor_le (by positivity)
      linarith
    have hNUpper : (N : ℝ) ≤ T ^ (3 : ℕ) := by
      have hLogT : Real.log T ≤ T := Real.log_le_self hTpos.le
      have hLogSq : (Real.log T) ^ 2 ≤ T ^ (2 : ℕ) := by nlinarith [Real.log_nonneg hT1]
      have hScale : T ^ (1 / 2 : ℝ) * (Real.log T) ^ 2 ≤ T ^ (3 : ℕ) := by
        calc
          T ^ (1 / 2 : ℝ) * (Real.log T) ^ 2 ≤ T ^ (1 / 2 : ℝ) * T ^ (2 : ℕ) :=
            mul_le_mul_of_nonneg_left hLogSq (by positivity)
          _ = T ^ (5 / 2 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_add hTpos]; norm_num
          _ ≤ T ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num)
          _ = T ^ (3 : ℕ) := by norm_num
      exact (by simpa [N] using hjUpper : (N : ℝ) ≤ _).trans hScale
    calc
      ∑ n ∈ Finset.Ioc N (2 * N), ‖detC n‖ ≤ ∑ _n ∈ Finset.Ioc N (2 * N), (cut : ℝ) :=
        Finset.sum_le_sum (fun n _ => hCutBnd n)
      _ = (N : ℝ) * (cut : ℝ) := by
        have hc : (Finset.Ioc N (2 * N)).card = N := by rw [Nat.card_Ioc]; omega
        simp [hc]
      _ ≤ T ^ (3 : ℕ) * (3 * T) := by gcongr
      _ ≤ T ^ (3 : ℕ) * T ^ (4 : ℕ) := by
        gcongr
        nlinarith [sq_nonneg T, hTFour]
      _ = T ^ (7 : ℕ) := by ring
  let a : ℝ := ρ.re - σ
  let z : ℂ := (σ : ℂ) + Complex.I * (ρ.im : ℂ)
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have haOne : a ≤ 1 := by dsimp [a]; linarith
  have hz : 0 ≤ z.re := by dsimp [z]; simp; linarith
  have hza : z + (a : ℂ) = ρ := by
    apply Complex.ext <;> simp [z, a]
  have hHpos : 0 < T ^ (δ / 2) := Real.rpow_pos_of_pos hTpos (δ / 2)
  have hRpos : 0 < T ^ δ := Real.rpow_pos_of_pos hTpos δ
  have hFactor : 3 / 4 <
      ‖(((T ^ (δ / 2) : ℝ) : ℂ) / (((T ^ (δ / 2) : ℝ) : ℂ) + (a : ℂ))) ^ k‖ := by
    let H : ℝ := T ^ (δ / 2)
    have hH : 0 < H := hHpos
    have hHa : 0 < H + a := by linarith
    rw [norm_pow, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hHpos,
      ← ofReal_add, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hHa]
    let r : ℝ := H / (H + a)
    have hr0 : 0 ≤ r := by dsimp [r]; positivity
    have hBern : 1 + (k : ℝ) * (r - 1) ≤ r ^ k := one_add_mul_sub_le_pow (by linarith) k
    have hHk : 4 * (k : ℝ) < H := hTfactor T hTFac
    have hDiv : (k : ℝ) * a / (H + a) < 1 / 4 := by
      have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
      have h1 : (k : ℝ) * a / (H + a) ≤ (k : ℝ) / H := by
        rw [div_le_div_iff₀ hHa hH]
        nlinarith [mul_nonneg (mul_nonneg hk0 hH.le) (sub_nonneg.mpr haOne), mul_nonneg hk0 ha]
      have h2 : (k : ℝ) / H < 1 / 4 := by rw [div_lt_iff₀ hH]; linarith
      exact h1.trans_lt h2
    have hrSub : r - 1 = -a / (H + a) := by dsimp [r]; field_simp; ring
    rw [hrSub] at hBern
    have hStrict : 3 / 4 < 1 + (k : ℝ) * (-a / (H + a)) := by
      rw [show (k : ℝ) * (-a / (H + a)) = -((k : ℝ) * a / (H + a)) by ring]
      linarith
    exact hStrict.trans_le hBern
  have hExt : (∑ n ∈ Finset.Ioc N (2 * N), ‖detC n‖) * (T ^ (δ / 2) / T ^ δ) ^ k <
      (3 / 4) * (1 / (3 * Real.log T)) := by
    have hRatio : (T ^ (δ / 2) / T ^ δ) ^ k = T ^ ((-(δ / 2)) * (k : ℝ)) := by
      rw [← Real.rpow_sub hTpos, show δ / 2 - δ = -(δ / 2) by ring,
        ← Real.rpow_natCast, ← Real.rpow_mul hTpos.le]
    have hPow : T ^ (7 : ℕ) * (T ^ (δ / 2) / T ^ δ) ^ k ≤ T ^ (-2 : ℝ) := by
      rw [hRatio, ← Real.rpow_natCast, ← Real.rpow_add hTpos]
      exact Real.rpow_le_rpow_of_exponent_le hT1 (by nlinarith)
    have hDenom : 4 * Real.log T < T ^ 2 := by
      have hLogB : Real.log T ≤ T - 1 := Real.log_le_sub_one_of_pos hTpos
      nlinarith [sq_nonneg (T - 2)]
    have hRecip : T ^ (-2 : ℝ) < 1 / (4 * Real.log T) := by
      have hInv := one_div_lt_one_div_of_lt (mul_pos (by norm_num) hLogPos) hDenom
      rw [Real.rpow_neg hTpos.le, Real.rpow_two]
      simpa [one_div] using hInv
    have hThresh : (3 / 4) * (1 / (3 * Real.log T)) = 1 / (4 * Real.log T) := by field_simp
    rw [hThresh]
    calc
      (∑ n ∈ Finset.Ioc N (2 * N), ‖detC n‖) * (T ^ (δ / 2) / T ^ δ) ^ k ≤
          T ^ (7 : ℕ) * (T ^ (δ / 2) / T ^ δ) ^ k :=
        mul_le_mul_of_nonneg_right hMass (pow_nonneg (by positivity) k)
      _ ≤ T ^ (-2 : ℝ) := hPow
      _ < 1 / (4 * Real.log T) := hRecip
  obtain ⟨y, hy, hyLarge⟩ := exists_nearby_large_value_gen N k z
    (T ^ (δ / 2)) (T ^ δ) (1 / (3 * Real.log T)) a detC
    hHpos hRpos (by positivity) hz ha (by rw [hza]; exact hDetect) hFactor hExt
  refine ⟨ρ.im + y, by simpa only [sub_add_cancel_left, abs_neg] using hy, ?_⟩
  have hPt : z + (y : ℂ) * Complex.I = (σ : ℂ) + Complex.I * ((ρ.im + y : ℝ) : ℂ) := by
    dsimp [z]; rw [ofReal_add]; ring
  have hThresh : (3 / 4) * (1 / (3 * Real.log T)) = 1 / (4 * Real.log T) := by field_simp
  rw [← hPt, ← hThresh]
  exact hyLarge

private theorem weighted_separated_selection_gen
    (S : Finset ℝ) (weight : ℝ → ℕ) (L : ℕ)
    (hL : ∀ z : ℤ,
      ∑ t ∈ S.filter (fun u => (z : ℝ) ≤ u ∧ u < (z : ℝ) + 1), weight t ≤ L) :
    ∃ W ⊆ S, (∀ x ∈ W, ∀ y ∈ W, x ≠ y → 1 ≤ dist x y) ∧
      ∑ t ∈ S, weight t ≤ 2 * L * W.card := by
  classical
  let S_even := S.filter (fun t => Even ⌊t⌋)
  let S_odd := S.filter (fun t => Odd ⌊t⌋)
  have hDisjoint : Disjoint S_even S_odd := by
    rw [Finset.disjoint_filter]
    intro x _hx ⟨k, hk⟩ ⟨m, hm⟩; omega
  have hUnion : S_even ∪ S_odd = S := by
    ext a; dsimp [S_even, S_odd]; simp only [Finset.mem_union, Finset.mem_filter]
    have hParity : Even ⌊a⌋ ∨ Odd ⌊a⌋ := Int.even_or_odd ⌊a⌋; tauto
  have hHeavy :
      (∑ t ∈ S, weight t) ≤ 2 * (∑ t ∈ S_even, weight t) ∨
        (∑ t ∈ S, weight t) ≤ 2 * (∑ t ∈ S_odd, weight t) := by
    have hWSplit : (∑ t ∈ S_even, weight t) + (∑ t ∈ S_odd, weight t) = ∑ t ∈ S, weight t := by
      rw [← Finset.sum_union hDisjoint, hUnion]
    omega
  have hBinWeight : ∀ z : ℤ, ∑ t ∈ S.filter (fun u => ⌊u⌋ = z), weight t ≤ L := by
    intro z
    have hEq : S.filter (fun u => ⌊u⌋ = z) =
        S.filter (fun u => (z : ℝ) ≤ u ∧ u < (z : ℝ) + 1) := by
      ext a; simp only [Finset.mem_filter]; exact and_congr_right' Int.floor_eq_iff
    rw [hEq]; exact hL z
  let rep (A : Finset ℝ) (z : ℤ) : ℝ :=
    if h : (A.filter (fun t => ⌊t⌋ = z)).Nonempty then
      (A.filter (fun t => ⌊t⌋ = z)).max' h
    else 0
  let chooseBins (A : Finset ℝ) : Finset ℝ :=
    (A.image (fun t => ⌊t⌋)).image (rep A)
  have rep_mem (A : Finset ℝ) (z : ℤ) (hz : z ∈ A.image (fun t => ⌊t⌋)) : rep A z ∈ A := by
    dsimp [rep]
    rcases Finset.mem_image.mp hz with ⟨t, ht, rfl⟩
    have hNE : (A.filter (fun u => ⌊u⌋ = ⌊t⌋)).Nonempty := ⟨t, Finset.mem_filter.mpr ⟨ht, rfl⟩⟩
    rw [dif_pos hNE]
    exact (Finset.mem_filter.mp (Finset.max'_mem _ hNE)).1
  have rep_floor (A : Finset ℝ) (z : ℤ) (hz : z ∈ A.image (fun t => ⌊t⌋)) : ⌊rep A z⌋ = z := by
    dsimp [rep]
    rcases Finset.mem_image.mp hz with ⟨t, ht, rfl⟩
    have hNE : (A.filter (fun u => ⌊u⌋ = ⌊t⌋)).Nonempty := ⟨t, Finset.mem_filter.mpr ⟨ht, rfl⟩⟩
    rw [dif_pos hNE]
    exact (Finset.mem_filter.mp (Finset.max'_mem _ hNE)).2
  have chooseBins_subset (A : Finset ℝ) : chooseBins A ⊆ A := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨z, hz, rfl⟩
    exact rep_mem A z hz
  have chooseBins_floor (A : Finset ℝ) :
      ∀ x ∈ chooseBins A, ⌊x⌋ ∈ A.image (fun t => ⌊t⌋) ∧ x = rep A ⌊x⌋ := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨z, hz, rfl⟩
    rw [rep_floor A z hz]
    exact ⟨hz, rfl⟩
  have chooseBins_card (A : Finset ℝ) :
      (chooseBins A).card = (A.image (fun t => ⌊t⌋)).card := by
    apply Finset.card_image_of_injOn
    intro z₁ hz₁ z₂ hz₂ hEq
    have h₁ := rep_floor A z₁ hz₁
    have h₂ := rep_floor A z₂ hz₂
    rw [hEq] at h₁
    exact h₁.symm.trans h₂
  have sep_of_parity (A : Finset ℝ)
      (hParity : (∀ x ∈ A, Even ⌊x⌋) ∨ (∀ x ∈ A, Odd ⌊x⌋)) :
      ∀ x ∈ chooseBins A, ∀ y ∈ chooseBins A, x ≠ y → 1 ≤ dist x y := by
    intro x hx y hy hxy
    have hxD := chooseBins_floor A x hx
    have hyD := chooseBins_floor A y hy
    have hFlNe : ⌊x⌋ ≠ ⌊y⌋ := fun hEq => hxy (by rw [hxD.2, hyD.2, hEq])
    have hxM := chooseBins_subset A hx
    have hyM := chooseBins_subset A hy
    have hxB : (⌊x⌋ : ℝ) ≤ x ∧ x < (⌊x⌋ : ℝ) + 1 := ⟨Int.floor_le x, Int.lt_floor_add_one x⟩
    have hyB : (⌊y⌋ : ℝ) ≤ y ∧ y < (⌊y⌋ : ℝ) + 1 := ⟨Int.floor_le y, Int.lt_floor_add_one y⟩
    rw [Real.dist_eq]
    by_cases hle : ⌊x⌋ ≤ ⌊y⌋
    · have hInt : 2 ≤ ⌊y⌋ - ⌊x⌋ := by
        rcases hParity with hE | hO
        · rcases hE x hxM with ⟨kx, hkx⟩; rcases hE y hyM with ⟨ky, hky⟩; omega
        · rcases hO x hxM with ⟨kx, hkx⟩; rcases hO y hyM with ⟨ky, hky⟩; omega
      have hReal : (2 : ℝ) ≤ (⌊y⌋ : ℝ) - (⌊x⌋ : ℝ) := by exact_mod_cast hInt
      rw [abs_sub_comm]
      exact (by linarith : 1 ≤ y - x).trans (le_abs_self _)
    · have hInt : 2 ≤ ⌊x⌋ - ⌊y⌋ := by
        rcases hParity with hE | hO
        · rcases hE x hxM with ⟨kx, hkx⟩; rcases hE y hyM with ⟨ky, hky⟩; omega
        · rcases hO x hxM with ⟨kx, hkx⟩; rcases hO y hyM with ⟨ky, hky⟩; omega
      have hReal : (2 : ℝ) ≤ (⌊x⌋ : ℝ) - (⌊y⌋ : ℝ) := by exact_mod_cast hInt
      exact (by linarith : 1 ≤ x - y).trans (le_abs_self _)
  have weighted_by_bins (A : Finset ℝ) (hAS : A ⊆ S) :
      ∑ t ∈ A, weight t ≤ L * (chooseBins A).card := by
    have hAll : A.filter (fun t => ⌊t⌋ ∈ A.image (fun u => ⌊u⌋)) = A :=
      Finset.filter_eq_self.mpr (fun t ht => Finset.mem_image.mpr ⟨t, ht, rfl⟩)
    have hFib := Finset.sum_fiberwise_eq_sum_filter A (A.image (fun t => ⌊t⌋)) (fun t => ⌊t⌋) weight
    rw [hAll] at hFib
    rw [← hFib, chooseBins_card]
    calc
      (∑ z ∈ A.image (fun t => ⌊t⌋), ∑ t ∈ A.filter (fun u => ⌊u⌋ = z), weight t) ≤
          ∑ _z ∈ A.image (fun t => ⌊t⌋), L := by
        apply Finset.sum_le_sum
        intro z _hz
        refine (Finset.sum_le_sum_of_subset_of_nonneg (fun t ht => ?_) (fun _ _ _ => Nat.zero_le _)).trans
          (hBinWeight z)
        simp only [Finset.mem_filter] at ht ⊢
        exact ⟨hAS ht.1, ht.2⟩
      _ = L * (A.image (fun t => ⌊t⌋)).card := by simp [mul_comm]
  rcases hHeavy with hEven | hOdd
  · refine ⟨chooseBins S_even, (chooseBins_subset S_even).trans (Finset.filter_subset _ _),
      sep_of_parity S_even (Or.inl fun x hx => (Finset.mem_filter.mp hx).2), ?_⟩
    calc
      ∑ t ∈ S, weight t ≤ 2 * ∑ t ∈ S_even, weight t := hEven
      _ ≤ 2 * (L * (chooseBins S_even).card) :=
        Nat.mul_le_mul_left 2 (weighted_by_bins S_even (Finset.filter_subset _ _))
      _ = 2 * L * (chooseBins S_even).card := by ring
  · refine ⟨chooseBins S_odd, (chooseBins_subset S_odd).trans (Finset.filter_subset _ _),
      sep_of_parity S_odd (Or.inr fun x hx => (Finset.mem_filter.mp hx).2), ?_⟩
    calc
      ∑ t ∈ S, weight t ≤ 2 * ∑ t ∈ S_odd, weight t := hOdd
      _ ≤ 2 * (L * (chooseBins S_odd).card) :=
        Nat.mul_le_mul_left 2 (weighted_by_bins S_odd (Finset.filter_subset _ _))
      _ = 2 * L * (chooseBins S_odd).card := by ring

private theorem shifted_bin_weight_le_of_unit_bin_weight {α : Type*} [DecidableEq α]
    (S : Finset α) (weight : α → ℕ) (ordinate shift : α → ℝ) (H : ℝ) (L : ℕ)
    (hShift : ∀ x ∈ S, |ordinate x - shift x| ≤ H)
    (hLocal : ∀ z : ℤ,
      ∑ x ∈ S.filter (fun y => (z : ℝ) ≤ ordinate y ∧ ordinate y < (z : ℝ) + 1),
        weight x ≤ L)
    (z : ℤ) :
    ∑ t ∈ (S.image shift).filter (fun u => (z : ℝ) ≤ u ∧ u < (z : ℝ) + 1),
        ∑ x ∈ S.filter (fun y => shift y = t), weight x ≤
      (2 * ⌈H⌉₊ + 1) * L := by
  let A := S.filter (fun x => (z : ℝ) ≤ shift x ∧ shift x < (z : ℝ) + 1)
  let k : ℕ := ⌈H⌉₊
  let J : Finset ℤ := Finset.Icc (z - (k : ℤ)) (z + (k : ℤ))
  have hShiftFiber :
      ∑ t ∈ (S.image shift).filter (fun u => (z : ℝ) ≤ u ∧ u < (z : ℝ) + 1),
          ∑ x ∈ S.filter (fun y => shift y = t), weight x =
        ∑ x ∈ A, weight x := by
    have hFiber := Finset.sum_fiberwise_eq_sum_filter S
      ((S.image shift).filter (fun u => (z : ℝ) ≤ u ∧ u < (z : ℝ) + 1)) shift weight
    have hFilter : S.filter (fun x =>
        shift x ∈ (S.image shift).filter (fun u => (z : ℝ) ≤ u ∧ u < (z : ℝ) + 1)) = A := by
      apply Finset.filter_congr
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_image]
      exact ⟨fun h => h.2, fun hz => ⟨⟨x, hx, rfl⟩, hz⟩⟩
    rw [hFilter] at hFiber
    exact hFiber
  have hFloors : ∀ x ∈ A, ⌊ordinate x⌋ ∈ J := by
    intro x hx
    have hxData := Finset.mem_filter.mp hx
    have hDisp := abs_le.mp (hShift x hxData.1)
    have hk : H ≤ (k : ℝ) := Nat.le_ceil H
    rw [Finset.mem_Icc]
    refine ⟨?_, ?_⟩
    · rw [Int.le_floor]
      have hCast : ((z - (k : ℤ) : ℤ) : ℝ) = (z : ℝ) - (k : ℝ) := by norm_num
      rw [hCast]; linarith [hxData.2.1, hDisp.1]
    · have hFloorLt : ⌊ordinate x⌋ < z + (k : ℤ) + 1 := by
        rw [Int.floor_lt]
        have hCast : ((z + (k : ℤ) + 1 : ℤ) : ℝ) = (z : ℝ) + (k : ℝ) + 1 := by norm_num
        rw [hCast]; linarith [hxData.2.2, hDisp.2]
      omega
  have hAll : A.filter (fun x => ⌊ordinate x⌋ ∈ J) = A := Finset.filter_eq_self.mpr hFloors
  have hFloorFiber := Finset.sum_fiberwise_eq_sum_filter A J (fun x => ⌊ordinate x⌋) weight
  rw [hAll] at hFloorFiber
  rw [hShiftFiber, ← hFloorFiber]
  calc
    ∑ j ∈ J, ∑ x ∈ A.filter (fun y => ⌊ordinate y⌋ = j), weight x ≤ ∑ _j ∈ J, L := by
      apply Finset.sum_le_sum
      intro j _hj
      refine (Finset.sum_le_sum_of_subset fun x hx => ?_).trans (hLocal j)
      rw [Finset.mem_filter] at hx ⊢
      exact ⟨(Finset.mem_filter.mp hx.1).1, Int.floor_eq_iff.mp hx.2⟩
    _ = J.card * L := by simp
    _ = (2 * k + 1) * L := by
      congr 1
      change (Finset.Icc (z - (k : ℤ)) (z + (k : ℤ))).card = 2 * k + 1
      rw [Int.card_Icc]; omega

set_option maxHeartbeats 800000 in
private theorem extract_separated_typeI_band (η : ℝ) (hη : 0 < η) :
    ∃ CE TE : ℝ, 0 < CE ∧ Real.exp 2 ≤ TE ∧
      ∀ (σ T : ℝ), 7 / 10 ≤ σ → σ ≤ 4 / 5 → TE ≤ T →
        (Complex.zeroCountOn riemannZeta
          {z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ T < z.im ∧ z.im ≤ 2 * T ∧
            ∃ j : ℕ, T ^ (1 / 100 : ℝ) ≤ (2 : ℝ) ^ j ∧
              (2 : ℝ) ^ j ≤ T ^ (1 / 2 : ℝ) * (Real.log T) ^ 2 ∧
              1 / (3 * Real.log T) ≤
                ‖∑ n ∈ Finset.Ioc ((2 : ℕ) ^ j) (2 * (2 : ℕ) ^ j),
                  ((∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ 2 * T ^ (1 / 100 : ℝ)),
                    (ArithmeticFunction.moebius d : ℂ)) *
                    (Real.exp (-(n : ℝ) / T ^ (1 / 2 : ℝ)) : ℂ)) *
                  (n : ℂ) ^ (-z)‖} = 0) ∨
        ∃ (W : Finset ℝ) (j : ℕ) (c : ℝ),
          T ^ (1 / 100 : ℝ) ≤ (2 : ℝ) ^ j ∧
          (2 : ℝ) ^ j ≤ T ^ (1 / 2 : ℝ) * (Real.log T) ^ 2 ∧
          (∀ x ∈ W, ∀ y ∈ W, x ≠ y → 1 ≤ dist x y) ∧
          (∀ x ∈ W, 0 ≤ x ∧ x ≤ 3 * T) ∧
          (∀ u ∈ W,
            1 / (4 * Real.log T) ≤
              ‖∑ n ∈ Finset.Ioc ((2 : ℕ) ^ j) (2 * (2 : ℕ) ^ j),
                ((∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ 2 * T ^ (1 / 100 : ℝ)),
                  (ArithmeticFunction.moebius d : ℂ)) *
                  (Real.exp (-(n : ℝ) / T ^ (1 / 2 : ℝ)) : ℂ)) *
                (n : ℂ) ^ (-((σ : ℂ) + Complex.I * ((u + c : ℝ) : ℂ)))‖) ∧
          (Complex.zeroCountOn riemannZeta
            {z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ T < z.im ∧ z.im ≤ 2 * T ∧
              ∃ j : ℕ, T ^ (1 / 100 : ℝ) ≤ (2 : ℝ) ^ j ∧
                (2 : ℝ) ^ j ≤ T ^ (1 / 2 : ℝ) * (Real.log T) ^ 2 ∧
                1 / (3 * Real.log T) ≤
                  ‖∑ n ∈ Finset.Ioc ((2 : ℕ) ^ j) (2 * (2 : ℕ) ^ j),
                    ((∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ 2 * T ^ (1 / 100 : ℝ)),
                      (ArithmeticFunction.moebius d : ℂ)) *
                      (Real.exp (-(n : ℝ) / T ^ (1 / 2 : ℝ)) : ℂ)) *
                    (n : ℂ) ^ (-z)‖} : ℝ) ≤
            CE * T ^ η * (W.card : ℝ) := by
  classical
  let δ := min (η / 4) (1 / 2)
  have hδ : 0 < δ := lt_min (div_pos hη (by norm_num)) (by norm_num)
  have hδEta : δ ≤ η / 4 := min_le_left _ _
  have hδOne : δ ≤ 1 := (min_le_right _ _).trans (by norm_num)
  obtain ⟨Tβ, hTβBase, hBetaAll⟩ := beta_shift_pointwise δ hδ
  obtain ⟨CL, TL, hCL, hTLBase, hLocalAll⟩ := local_multiplicity_bound_gen
  let K : ℝ := (5 / 2 : ℝ) / Real.log 2 + 1 / 2
  have hK : 0 < K := by
    dsimp [K]; have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity
  let q := η / 4
  have hq : 0 < q := div_pos hη (by norm_num)
  refine ⟨(10 * K * CL) * q⁻¹ ^ 2, max Tβ TL, by positivity, le_max_of_le_left hTβBase, ?_⟩
  intro σ T hσLower hσUpper hT
  have hTβ : Tβ ≤ T := (le_max_left _ _).trans hT
  have hTL : TL ≤ T := (le_max_right _ _).trans hT
  have hTBase : Real.exp 2 ≤ T := hTLBase.trans hTL
  have hTOne : 1 ≤ T := by
    have : (1 : ℝ) < Real.exp 2 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by norm_num)
    exact (this.trans_le hTBase).le
  have hTPos : 0 < T := lt_of_lt_of_le zero_lt_one hTOne
  let detC : ℕ → ℂ := fun n =>
    (∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ 2 * T ^ (1 / 100 : ℝ)),
      (ArithmeticFunction.moebius d : ℂ)) *
      (Real.exp (-(n : ℝ) / T ^ (1 / 2 : ℝ)) : ℂ)
  let typeISet : Set ℂ :=
    {z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ T < z.im ∧ z.im ≤ 2 * T ∧
      ∃ j : ℕ, T ^ (1 / 100 : ℝ) ≤ (2 : ℝ) ^ j ∧
        (2 : ℝ) ^ j ≤ T ^ (1 / 2 : ℝ) * (Real.log T) ^ 2 ∧
        1 / (3 * Real.log T) ≤
          ‖∑ n ∈ Finset.Ioc ((2 : ℕ) ^ j) (2 * (2 : ℕ) ^ j), detC n * (n : ℂ) ^ (-z)‖}
  have hFinSupport : (typeISet ∩ Function.support (analyticOrderNatAt riemannZeta)).Finite := by
    refine (DensityHypothesis.zetaZeroSet_finite σ (2 * T)).subset fun z hz => ?_
    rcases hz.1 with ⟨hre1, hre2, him1, him2, _⟩
    have hzero : riemannZeta z = 0 := by
      by_contra hn
      exact hz.2 (Complex.analyticOrderNatAt_eq_zero_of_ne_zero hn)
    exact ⟨hre1, hre2, hTPos.trans him1, him2, hzero⟩
  let S : Finset ℂ := hFinSupport.toFinset
  have hCountEq : Complex.zeroCountOn riemannZeta typeISet =
      ∑ ρ ∈ S, analyticOrderNatAt riemannZeta ρ := by
    unfold Complex.zeroCountOn
    exact finsum_mem_eq_sum _ hFinSupport
  by_cases hSEmpty : S = ∅
  · left
    change Complex.zeroCountOn riemannZeta typeISet = 0
    rw [hCountEq, hSEmpty, Finset.sum_empty]
  · right
    have hSNonempty : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hSEmpty
    have hSRect : ∀ ρ ∈ S, σ ≤ ρ.re ∧ ρ.re ≤ 1 ∧ T ≤ ρ.im ∧ ρ.im ≤ 2 * T := by
      intro ρ hρ
      have hMem := (hFinSupport.mem_toFinset.mp hρ).1
      exact ⟨hMem.1, hMem.2.1, hMem.2.2.1.le, hMem.2.2.2.1⟩
    let upperScale : ℝ := T ^ (1 / 2 : ℝ) * (Real.log T) ^ 2
    let idxBound : ℕ := ⌊Real.logb 2 upperScale⌋₊ + 1
    let J : Finset ℕ := (Finset.range idxBound).filter
      (fun j => T ^ (1 / 100 : ℝ) ≤ (2 : ℝ) ^ j ∧ (2 : ℝ) ^ j ≤ upperScale)
    have hMemJ : ∀ j : ℕ,
        (T ^ (1 / 100 : ℝ) ≤ (2 : ℝ) ^ j ∧ (2 : ℝ) ^ j ≤ upperScale) ↔ j ∈ J := by
      intro j
      constructor
      · intro hj
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hj⟩
        have hUpPos : 0 < upperScale := lt_of_lt_of_le (by positivity : (0 : ℝ) < (2 : ℝ) ^ j) hj.2
        have hjLog : (j : ℝ) ≤ Real.logb 2 upperScale := by
          rw [Real.le_logb_iff_rpow_le (by norm_num) hUpPos, Real.rpow_natCast]
          exact hj.2
        exact Nat.lt_succ_of_le (Nat.le_floor hjLog)
      · intro hj
        exact (Finset.mem_filter.mp hj).2
    have hSEx : ∀ ρ ∈ S, ∃ j ∈ J,
        1 / (3 * Real.log T) ≤
          ‖∑ n ∈ Finset.Ioc (2 ^ j) (2 * 2 ^ j), detC n * (n : ℂ) ^ (-ρ)‖ := by
      intro ρ hρ
      rcases (hFinSupport.mem_toFinset.mp hρ).1.2.2.2.2 with ⟨j, hj1, hj2, hjDet⟩
      exact ⟨j, (hMemJ j).mp ⟨hj1, hj2⟩, hjDet⟩
    let sc (ρ : ℂ) : ℕ := if hρ : ρ ∈ S then Classical.choose (hSEx ρ hρ) else 0
    have hScJ : ∀ ρ ∈ S, sc ρ ∈ J := by
      intro ρ hρ; simp only [sc, dif_pos hρ]; exact (Classical.choose_spec (hSEx ρ hρ)).1
    have hScDet : ∀ ρ ∈ S,
        1 / (3 * Real.log T) ≤
          ‖∑ n ∈ Finset.Ioc (2 ^ sc ρ) (2 * 2 ^ sc ρ), detC n * (n : ℂ) ^ (-ρ)‖ := by
      intro ρ hρ; simp only [sc, dif_pos hρ]; exact (Classical.choose_spec (hSEx ρ hρ)).2
    have hBetaPt : ∀ ρ ∈ S, ∃ γ' : ℝ,
        |ρ.im - γ'| ≤ T ^ δ ∧
        1 / (4 * Real.log T) ≤
          ‖∑ n ∈ Finset.Ioc (2 ^ sc ρ) (2 * 2 ^ sc ρ),
            detC n * (n : ℂ) ^ (-((σ : ℂ) + Complex.I * (γ' : ℂ)))‖ := by
      intro ρ hρ
      have hj2 : (2 : ℝ) ^ sc ρ ≤ upperScale := ((hMemJ (sc ρ)).mpr (hScJ ρ hρ)).2
      have hRect := hSRect ρ hρ
      exact hBetaAll σ T (sc ρ) ρ hσLower hσUpper hTβ hj2 hRect.1 hRect.2.1 (hScDet ρ hρ)
    let sh (ρ : ℂ) : ℝ := if hρ : ρ ∈ S then Classical.choose (hBetaPt ρ hρ) else ρ.im
    have hShDist : ∀ ρ ∈ S, |ρ.im - sh ρ| ≤ T ^ δ := by
      intro ρ hρ; simp only [sh, dif_pos hρ]; exact (Classical.choose_spec (hBetaPt ρ hρ)).1
    have hShLarge : ∀ ρ ∈ S,
        1 / (4 * Real.log T) ≤
          ‖∑ n ∈ Finset.Ioc (2 ^ sc ρ) (2 * 2 ^ sc ρ),
            detC n * (n : ℂ) ^ (-((σ : ℂ) + Complex.I * (sh ρ : ℂ)))‖ := by
      intro ρ hρ; simp only [sh, dif_pos hρ]; exact (Classical.choose_spec (hBetaPt ρ hρ)).2
    obtain ⟨L₀, hL₀Size, hUnitBins⟩ := hLocalAll σ T S hσLower hTL hSRect
    let km : ℕ := ⌈T ^ δ⌉₊
    let L : ℕ := (2 * km + 1) * L₀
    have hJNonempty : J.Nonempty := by
      rcases hSNonempty with ⟨ρ₀, hρ₀⟩; exact ⟨sc ρ₀, hScJ ρ₀ hρ₀⟩
    let fibW (j : ℕ) : ℕ := ∑ ρ ∈ S.filter (fun y => sc y = j), analyticOrderNatAt riemannZeta ρ
    obtain ⟨j, hj, hMaxJ⟩ := Finset.exists_max_image J fibW hJNonempty
    have hPigeon : ∑ ρ ∈ S, analyticOrderNatAt riemannZeta ρ ≤ J.card * fibW j := by
      have hAll : S.filter (fun ρ => sc ρ ∈ J) = S := Finset.filter_eq_self.mpr hScJ
      have hFib := Finset.sum_fiberwise_eq_sum_filter S J sc (analyticOrderNatAt riemannZeta)
      rw [hAll] at hFib
      rw [← hFib]
      calc
        ∑ i ∈ J, fibW i ≤ ∑ _i ∈ J, fibW j := Finset.sum_le_sum (fun i hi => hMaxJ i hi)
        _ = J.card * fibW j := by simp
    let A := S.filter (fun y => sc y = j)
    let shWeight (t : ℝ) : ℕ := ∑ ρ ∈ A.filter (fun y => sh y = t), analyticOrderNatAt riemannZeta ρ
    have hSelLocal : ∀ z : ℤ,
        ∑ t ∈ (A.image sh).filter (fun u => (z : ℝ) ≤ u ∧ u < (z : ℝ) + 1), shWeight t ≤ L := by
      intro z
      refine shifted_bin_weight_le_of_unit_bin_weight A (analyticOrderNatAt riemannZeta)
        Complex.im sh (T ^ δ) L₀ (fun ρ hρ => hShDist ρ (Finset.mem_filter.mp hρ).1) ?_ z
      intro u
      refine (Finset.sum_le_sum_of_subset fun ρ hρ => ?_).trans (hUnitBins u)
      rw [Finset.mem_filter] at hρ ⊢
      exact ⟨(Finset.mem_filter.mp hρ.1).1, hρ.2⟩
    obtain ⟨W₀, hW₀Sub, hW₀Sep, hW₀Weight⟩ :=
      weighted_separated_selection_gen (A.image sh) shWeight L hSelLocal
    have hAFiber : ∑ t ∈ A.image sh, shWeight t = fibW j := by
      have hAll : A.filter (fun ρ => sh ρ ∈ A.image sh) = A :=
        Finset.filter_eq_self.mpr (fun ρ hρ => Finset.mem_image.mpr ⟨ρ, hρ, rfl⟩)
      have hF := Finset.sum_fiberwise_eq_sum_filter A (A.image sh) sh (analyticOrderNatAt riemannZeta)
      rw [hAll] at hF
      exact hF
    rw [hAFiber] at hW₀Weight
    let H : ℝ := T ^ δ
    let c : ℝ := T - H
    let W : Finset ℝ := W₀.image (fun t => t - c)
    have hWCard : W.card = W₀.card := by
      apply Finset.card_image_of_injective
      intro x y hxy; linarith
    have hjAdm := (hMemJ j).mpr hj
    refine ⟨W, j, c, hjAdm.1, hjAdm.2, ?_, ?_, ?_, ?_⟩
    · intro x hx y hy hxy
      rcases Finset.mem_image.mp hx with ⟨x', hx', rfl⟩
      rcases Finset.mem_image.mp hy with ⟨y', hy', rfl⟩
      have hne : x' ≠ y' := fun h => hxy (by rw [h])
      have hd : dist (x' - c) (y' - c) = dist x' y' := by rw [Real.dist_eq, Real.dist_eq]; ring_nf
      rw [hd]
      exact hW₀Sep x' hx' y' hy' hne
    · intro u hu
      rcases Finset.mem_image.mp hu with ⟨t, htW₀, rfl⟩
      rcases Finset.mem_image.mp (hW₀Sub htW₀) with ⟨ρ, hρA, rfl⟩
      have hρS := (Finset.mem_filter.mp hρA).1
      have hRect := hSRect ρ hρS
      have hDisp := abs_le.mp (hShDist ρ hρS)
      have hHT : H ≤ T := by
        simpa [H, Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hTOne hδOne
      dsimp [c, H] at hHT ⊢
      constructor <;> linarith [hRect.2.2.1, hRect.2.2.2, hDisp.1, hDisp.2, hHT]
    · intro u hu
      rcases Finset.mem_image.mp hu with ⟨t, htW₀, rfl⟩
      rcases Finset.mem_image.mp (hW₀Sub htW₀) with ⟨ρ, hρA, rfl⟩
      have hρData := Finset.mem_filter.mp hρA
      have hLarge := hShLarge ρ hρData.1
      rw [hρData.2] at hLarge
      simpa only [sub_add_cancel] using hLarge
    · have hLogTwo : 2 ≤ Real.log T := by simpa using Real.log_le_log (Real.exp_pos 2) hTBase
      have hLogTwoPos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hUpLe : upperScale ≤ T ^ (5 / 2 : ℝ) := by
        have hLogT : Real.log T ≤ T := Real.log_le_self hTPos.le
        have hSq : (Real.log T) ^ 2 ≤ T ^ (2 : ℕ) := by nlinarith [Real.log_nonneg hTOne]
        calc
          upperScale = T ^ (1 / 2 : ℝ) * (Real.log T) ^ 2 := rfl
          _ ≤ T ^ (1 / 2 : ℝ) * T ^ (2 : ℕ) := mul_le_mul_of_nonneg_left hSq (by positivity)
          _ = T ^ (5 / 2 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_add hTPos]; norm_num
      have hUpOne : 1 ≤ upperScale := by
        have h1 : 1 ≤ T ^ (1 / 2 : ℝ) := Real.one_le_rpow hTOne (by norm_num)
        have h2 : 1 ≤ (Real.log T) ^ 2 := by nlinarith
        dsimp [upperScale]; nlinarith
      have hLogbNonneg : 0 ≤ Real.logb 2 upperScale :=
        div_nonneg (Real.log_nonneg hUpOne) hLogTwoPos.le
      have hLogbUp : Real.logb 2 upperScale ≤ (5 / 2 : ℝ) * Real.logb 2 T :=
        (Real.logb_le_logb_of_le (by norm_num) (lt_of_lt_of_le zero_lt_one hUpOne) hUpLe).trans_eq
          (Real.logb_rpow_eq_mul_logb_of_pos hTPos)
      have hJCard : (J.card : ℝ) ≤ K * Real.log T := by
        have hNat : J.card ≤ idxBound := (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
        calc
          (J.card : ℝ) ≤ (idxBound : ℝ) := by exact_mod_cast hNat
          _ = (⌊Real.logb 2 upperScale⌋₊ : ℝ) + 1 := by dsimp [idxBound]; push_cast; rfl
          _ ≤ Real.logb 2 upperScale + 1 := by gcongr; exact Nat.floor_le hLogbNonneg
          _ ≤ (5 / 2 : ℝ) * Real.logb 2 T + 1 := by linarith
          _ = ((5 / 2 : ℝ) / Real.log 2) * Real.log T + 1 := by rw [Real.logb]; field_simp
          _ ≤ ((5 / 2 : ℝ) / Real.log 2) * Real.log T + (1 / 2 : ℝ) * Real.log T := by linarith
          _ = K * Real.log T := by dsimp [K]; ring
      have hLSize : (L : ℝ) ≤ 5 * CL * T ^ δ * Real.log T := by
        have hPowOne : 1 ≤ T ^ δ := Real.one_le_rpow hTOne hδ.le
        have hkmLt : (km : ℝ) < T ^ δ + 1 := Nat.ceil_lt_add_one (by positivity)
        have hCov : ((2 * km + 1 : ℕ) : ℝ) ≤ 5 * T ^ δ := by push_cast; linarith
        calc
          (L : ℝ) = ((2 * km + 1 : ℕ) : ℝ) * (L₀ : ℝ) := by dsimp [L]; push_cast; rfl
          _ ≤ (5 * T ^ δ) * (L₀ : ℝ) := mul_le_mul_of_nonneg_right hCov (Nat.cast_nonneg L₀)
          _ ≤ (5 * T ^ δ) * (CL * Real.log T) := by gcongr
          _ = 5 * CL * T ^ δ * Real.log T := by ring
      have hTotNat : ∑ ρ ∈ S, analyticOrderNatAt riemannZeta ρ ≤ 2 * J.card * L * W₀.card := by
        calc
          ∑ ρ ∈ S, analyticOrderNatAt riemannZeta ρ ≤ J.card * fibW j := hPigeon
          _ ≤ J.card * (2 * L * W₀.card) := Nat.mul_le_mul_left _ hW₀Weight
          _ = 2 * J.card * L * W₀.card := by ring
      have hLoss : T ^ δ * (Real.log T) ^ 2 ≤ q⁻¹ ^ 2 * T ^ η := by
        have hLogQ : Real.log T ≤ T ^ q / q := Real.log_le_rpow_div hTPos.le hq
        have hLogNonneg : 0 ≤ Real.log T := Real.log_nonneg hTOne
        have hQuotNonneg : 0 ≤ T ^ q / q := by positivity
        have hLogSq : (Real.log T) ^ 2 ≤ (T ^ q / q) ^ 2 := by
          nlinarith [mul_nonneg (sub_nonneg.mpr hLogQ) (add_nonneg hQuotNonneg hLogNonneg)]
        have hExpLe : δ + q + q ≤ η := by dsimp [q]; linarith
        calc
          T ^ δ * (Real.log T) ^ 2 ≤ T ^ δ * (T ^ q / q) ^ 2 := by gcongr
          _ = q⁻¹ ^ 2 * T ^ (δ + q + q) := by
            rw [div_eq_mul_inv]
            calc
              T ^ δ * (T ^ q * q⁻¹) ^ 2 = q⁻¹ ^ 2 * ((T ^ δ * T ^ q) * T ^ q) := by ring
              _ = q⁻¹ ^ 2 * T ^ (δ + q + q) := by
                rw [← Real.rpow_add hTPos δ q, ← Real.rpow_add hTPos (δ + q) q]
          _ ≤ q⁻¹ ^ 2 * T ^ η :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hTOne hExpLe) (by positivity)
      change (Complex.zeroCountOn riemannZeta typeISet : ℝ) ≤ _
      rw [hCountEq, hWCard]
      have hTotReal : ((∑ ρ ∈ S, analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ) ≤
          2 * (J.card : ℝ) * (L : ℝ) * (W₀.card : ℝ) := by exact_mod_cast hTotNat
      have hStep1 : 2 * (J.card : ℝ) * (L : ℝ) ≤
          2 * (K * Real.log T) * (5 * CL * T ^ δ * Real.log T) := by
        have hJL : (J.card : ℝ) * (L : ℝ) ≤ (K * Real.log T) * (5 * CL * T ^ δ * Real.log T) :=
          mul_le_mul hJCard hLSize (Nat.cast_nonneg L) (mul_nonneg hK.le (Real.log_nonneg hTOne))
        linarith
      calc
        ((∑ ρ ∈ S, analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ) ≤
            2 * (J.card : ℝ) * (L : ℝ) * (W₀.card : ℝ) := hTotReal
        _ ≤ (2 * (K * Real.log T) * (5 * CL * T ^ δ * Real.log T)) * (W₀.card : ℝ) :=
          mul_le_mul_of_nonneg_right hStep1 (Nat.cast_nonneg _)
        _ = (10 * K * CL) * (T ^ δ * (Real.log T) ^ 2) * (W₀.card : ℝ) := by ring
        _ ≤ (10 * K * CL) * (q⁻¹ ^ 2 * T ^ η) * (W₀.card : ℝ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hLoss (by positivity))
            (Nat.cast_nonneg _)
        _ = ((10 * K * CL) * q⁻¹ ^ 2) * T ^ η * (W₀.card : ℝ) := by ring
end

section
open Complex Filter Asymptotics Finset
open scoped BigOperators
private lemma denom_pos (σ : ℝ) (hσ : 7 / 10 ≤ σ) : 0 < 6 + 10 * σ := by linarith

private lemma central_denominators_pos (σ : ℝ)
    (hσLower : 7 / 10 ≤ σ) (hσUpper : σ ≤ 4 / 5) :
    0 < 3 + 5 * σ ∧ 0 < 18 / 5 - 4 * σ := ⟨by linarith, by linarith⟩

private theorem k_selection (N T σ : ℝ)
    (hN : 1 < N) (hT : 1 < T) (hσLower : 7 / 10 ≤ σ)
    (hScaleLower : T ^ (1 / 100 : ℝ) ≤ N)
    (hScaleUpper : N ^ (2 : ℝ) ≤ T ^ (15 / (6 + 10 * σ))) :
    ∃ k : ℕ, 2 ≤ k ∧ k ≤ 101 ∧
      T ^ (10 / (6 + 10 * σ)) ≤ N ^ (k : ℝ) ∧
      N ^ (k : ℝ) ≤ T ^ (15 / (6 + 10 * σ)) := by
  let d := 6 + 10 * σ
  have hd : 0 < d := denom_pos σ hσLower
  have hTpos : 0 < T := by linarith
  have hNpos : 0 < N := by linarith
  have hlogN : 0 < Real.log N := Real.log_pos hN
  have hlogT : 0 < Real.log T := Real.log_pos hT
  have hLowerLog : (1 / 100 : ℝ) * Real.log T ≤ Real.log N := by
    have hLog := (Real.log_le_log_iff (Real.rpow_pos_of_pos hTpos _) hNpos).2 hScaleLower
    simpa [Real.log_rpow hTpos] using hLog
  by_cases hSmall : N ≤ T ^ (5 / d)
  · have hSmallLog : Real.log N ≤ (5 / d) * Real.log T := by
      have hLog := (Real.log_le_log_iff hNpos (Real.rpow_pos_of_pos hTpos _)).2 hSmall
      simpa [Real.log_rpow hTpos] using hLog
    let B := (10 / d) * Real.log T / Real.log N
    have hBNonneg : 0 ≤ B := by dsimp [B]; positivity
    have hBTwo : (2 : ℝ) ≤ B := by
      rw [le_div_iff₀ hlogN]
      calc
        2 * Real.log N ≤ 2 * ((5 / d) * Real.log T) := by gcongr
        _ = (10 / d) * Real.log T := by ring
    have hLogRatio : Real.log T / Real.log N ≤ 100 := by
      rw [div_le_iff₀ hlogN]; linarith
    have hTenDivLe : 10 / d ≤ 1 := (div_le_one hd).2 (by dsimp [d]; linarith)
    have hBHundred : B ≤ 100 := by
      dsimp [B]; rw [mul_div_assoc]
      calc
        (10 / d) * (Real.log T / Real.log N) ≤ 1 * (Real.log T / Real.log N) := by gcongr
        _ ≤ 100 := by simpa using hLogRatio
    let k := ⌈B⌉₊
    have hBLeK : B ≤ (k : ℝ) := Nat.le_ceil B
    have hkLt : (k : ℝ) < B + 1 := Nat.ceil_lt_add_one hBNonneg
    have hkLower : 2 ≤ k := by exact_mod_cast hBTwo.trans hBLeK
    have hkUpper : k ≤ 101 := by
      have hkReal : (k : ℝ) < 101 := by linarith
      exact_mod_cast hkReal.le
    have hBmul : B * Real.log N = (10 / d) * Real.log T := by dsimp [B]; field_simp
    have hLowerPower : T ^ (10 / d) ≤ N ^ (k : ℝ) := by
      apply (Real.log_le_log_iff (Real.rpow_pos_of_pos hTpos _) (Real.rpow_pos_of_pos hNpos _)).1
      rw [Real.log_rpow hTpos, Real.log_rpow hNpos]
      calc
        (10 / d) * Real.log T = B * Real.log N := hBmul.symm
        _ ≤ (k : ℝ) * Real.log N := by gcongr
    have hUpperLog : (k : ℝ) * Real.log N ≤ (15 / d) * Real.log T := by
      have hkMul : (k : ℝ) * Real.log N < (B + 1) * Real.log N := by gcongr
      rw [add_mul, hBmul] at hkMul
      calc
        (k : ℝ) * Real.log N ≤ (10 / d) * Real.log T + Real.log N := by
          simpa only [one_mul] using hkMul.le
        _ ≤ (10 / d) * Real.log T + (5 / d) * Real.log T := by gcongr
        _ = (15 / d) * Real.log T := by ring
    have hUpperPower : N ^ (k : ℝ) ≤ T ^ (15 / d) := by
      apply (Real.log_le_log_iff (Real.rpow_pos_of_pos hNpos _) (Real.rpow_pos_of_pos hTpos _)).1
      simpa [Real.log_rpow hNpos, Real.log_rpow hTpos] using hUpperLog
    exact ⟨k, hkLower, hkUpper, hLowerPower, hUpperPower⟩
  · have hLarge : T ^ (5 / d) < N := lt_of_not_ge hSmall
    have hLowerPower : T ^ (10 / d) ≤ N ^ (2 : ℝ) := by
      have hSq := Real.rpow_lt_rpow (Real.rpow_nonneg hTpos.le _) hLarge (by norm_num : (0 : ℝ) < 2)
      have hId : (T ^ (5 / d)) ^ (2 : ℝ) = T ^ (10 / d) := by
        rw [← Real.rpow_mul hTpos.le]; congr 1; ring
      rw [hId] at hSq
      exact hSq.le
    exact ⟨2, by norm_num, by norm_num, hLowerPower, hScaleUpper⟩

private theorem eventually_detectorScaleUpper_sq_le (σ : ℝ)
    (hσLower : 7 / 10 ≤ σ) (hσUpper : σ ≤ 4 / 5) :
    ∀ᶠ T : ℝ in atTop,
      (T ^ (1 / 2 : ℝ) * (Real.log T) ^ 2) ^ (2 : ℕ) ≤ T ^ (15 / (6 + 10 * σ)) := by
  have hLittle := isLittleO_log_rpow_rpow_atTop (4 : ℝ) (by norm_num : (0 : ℝ) < 1 / 14)
  have hLogEv : ∀ᶠ T : ℝ in atTop, (Real.log T) ^ (4 : ℕ) ≤ T ^ (1 / 14 : ℝ) := by
    filter_upwards [hLittle.eventuallyLE, eventually_ge_atTop (1 : ℝ)] with T hLog hT
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hT) _),
      Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hLog
    rw [← Real.rpow_natCast]
    exact hLog
  filter_upwards [hLogEv, eventually_ge_atTop (1 : ℝ)] with T hLog hT
  have hTpos : 0 < T := lt_of_lt_of_le zero_lt_one hT
  have hdPos : 0 < 6 + 10 * σ := denom_pos σ hσLower
  have hExponent : (15 / 14 : ℝ) ≤ 15 / (6 + 10 * σ) := by
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 14) hdPos]; nlinarith
  calc
    (T ^ (1 / 2 : ℝ) * (Real.log T) ^ 2) ^ (2 : ℕ) = T ^ (1 : ℝ) * (Real.log T) ^ (4 : ℕ) := by
      have hTpow : (T ^ (1 / 2 : ℝ)) ^ (2 : ℕ) = T ^ (1 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hTpos.le]
        norm_num
      rw [mul_pow, hTpow]
      ring
    _ ≤ T ^ (1 : ℝ) * T ^ (1 / 14 : ℝ) := by gcongr
    _ = T ^ (15 / 14 : ℝ) := by rw [← Real.rpow_add hTpos]; congr 1; norm_num
    _ ≤ T ^ (15 / (6 + 10 * σ)) := Real.rpow_le_rpow_of_exponent_le hT hExponent

private theorem large_values_terms_le (σ T Q : ℝ)
    (hσLower : 7 / 10 ≤ σ) (hσUpper : σ ≤ 4 / 5)
    (hT : 1 ≤ T) (hQ : 0 ≤ Q)
    (hLower : T ^ (10 / (6 + 10 * σ)) ≤ Q)
    (hUpper : Q ≤ T ^ (15 / (6 + 10 * σ)))
    (hSmall : Q ≤ T ^ (15 * (1 - σ) / ((3 + 5 * σ) * (18 / 5 - 4 * σ)))) :
    Q ^ (2 - 2 * σ) + Q ^ (18 / 5 - 4 * σ) + 3 * T * Q ^ (12 / 5 - 4 * σ) ≤
      5 * T ^ (15 * (1 - σ) / (3 + 5 * σ)) := by
  have hTpos : 0 < T := lt_of_lt_of_le zero_lt_one hT
  rcases central_denominators_pos σ hσLower hσUpper with ⟨hDen1, hDen2⟩
  have hFirst : Q ^ (2 - 2 * σ) ≤ T ^ (15 * (1 - σ) / (3 + 5 * σ)) := by
    calc
      Q ^ (2 - 2 * σ) ≤ (T ^ (15 / (6 + 10 * σ))) ^ (2 - 2 * σ) :=
        Real.rpow_le_rpow hQ hUpper (by linarith)
      _ = T ^ ((15 / (6 + 10 * σ)) * (2 - 2 * σ)) := by rw [← Real.rpow_mul hTpos.le]
      _ = T ^ (15 * (1 - σ) / (3 + 5 * σ)) := by congr 1; field_simp; ring
  have hSecond : Q ^ (18 / 5 - 4 * σ) ≤ T ^ (15 * (1 - σ) / (3 + 5 * σ)) := by
    let α := 15 * (1 - σ) / ((3 + 5 * σ) * (18 / 5 - 4 * σ))
    have hDen2Ne : 18 - σ * 5 * 4 ≠ 0 := by linarith
    calc
      Q ^ (18 / 5 - 4 * σ) ≤ (T ^ α) ^ (18 / 5 - 4 * σ) :=
        Real.rpow_le_rpow hQ hSmall hDen2.le
      _ = T ^ (α * (18 / 5 - 4 * σ)) := by rw [← Real.rpow_mul hTpos.le]
      _ = T ^ (15 * (1 - σ) / (3 + 5 * σ)) := by
        congr 1; dsimp [α]; field_simp [hDen1.ne', hDen2.ne', hDen2Ne]
  have hThird : T * Q ^ (12 / 5 - 4 * σ) ≤ T ^ (15 * (1 - σ) / (3 + 5 * σ)) := by
    have hPow : Q ^ (12 / 5 - 4 * σ) ≤ (T ^ (10 / (6 + 10 * σ))) ^ (12 / 5 - 4 * σ) :=
      Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hTpos _) hLower (by linarith)
    calc
      T * Q ^ (12 / 5 - 4 * σ) ≤ T * (T ^ (10 / (6 + 10 * σ))) ^ (12 / 5 - 4 * σ) := by gcongr
      _ = T ^ (1 + (10 / (6 + 10 * σ)) * (12 / 5 - 4 * σ)) := by
        rw [← Real.rpow_mul hTpos.le]
        nth_rewrite 1 [← Real.rpow_one T]
        exact (Real.rpow_add hTpos _ _).symm
      _ = T ^ (15 * (1 - σ) / (3 + 5 * σ)) := by congr 1; field_simp; ring
  linarith

private theorem mean_value_terms_le (σ T Q : ℝ)
    (hσLower : 7 / 10 ≤ σ) (hσUpper : σ ≤ 4 / 5)
    (hT : 1 ≤ T) (hQ : 0 ≤ Q)
    (hUpper : Q ≤ T ^ (15 / (6 + 10 * σ)))
    (hLarge : T ^ (15 * (1 - σ) / ((3 + 5 * σ) * (18 / 5 - 4 * σ))) ≤ Q) :
    Q ^ (2 - 2 * σ) + T * Q ^ (1 - 2 * σ) ≤
      2 * T ^ (15 * (1 - σ) / (3 + 5 * σ)) := by
  have hTpos : 0 < T := lt_of_lt_of_le zero_lt_one hT
  rcases central_denominators_pos σ hσLower hσUpper with ⟨hDen1, hDen2⟩
  have hFirst : Q ^ (2 - 2 * σ) ≤ T ^ (15 * (1 - σ) / (3 + 5 * σ)) := by
    calc
      Q ^ (2 - 2 * σ) ≤ (T ^ (15 / (6 + 10 * σ))) ^ (2 - 2 * σ) :=
        Real.rpow_le_rpow hQ hUpper (by linarith)
      _ = T ^ ((15 / (6 + 10 * σ)) * (2 - 2 * σ)) := by rw [← Real.rpow_mul hTpos.le]
      _ = T ^ (15 * (1 - σ) / (3 + 5 * σ)) := by congr 1; field_simp; ring
  let α := 15 * (1 - σ) / ((3 + 5 * σ) * (18 / 5 - 4 * σ))
  have hExpLe : 1 + α * (1 - 2 * σ) ≤ 15 * (1 - σ) / (3 + 5 * σ) := by
    rw [le_div_iff₀ hDen1]
    have hRew : (1 + α * (1 - 2 * σ)) * (3 + 5 * σ) =
        (3 + 5 * σ) + 15 * (1 - σ) * (1 - 2 * σ) / (18 / 5 - 4 * σ) := by
      dsimp [α]; field_simp [hDen1.ne', hDen2.ne']
    rw [hRew]
    have hFrac : 15 * (1 - σ) * (1 - 2 * σ) / (18 / 5 - 4 * σ) ≤ 15 * (1 - σ) - (3 + 5 * σ) := by
      rw [div_le_iff₀ hDen2]; nlinarith [sq_nonneg (σ - 3 / 4)]
    linarith
  have hSecond : T * Q ^ (1 - 2 * σ) ≤ T ^ (15 * (1 - σ) / (3 + 5 * σ)) := by
    have hPow : Q ^ (1 - 2 * σ) ≤ (T ^ α) ^ (1 - 2 * σ) :=
      Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hTpos _) hLarge (by linarith)
    calc
      T * Q ^ (1 - 2 * σ) ≤ T * (T ^ α) ^ (1 - 2 * σ) := by gcongr
      _ = T ^ (1 + α * (1 - 2 * σ)) := by
        rw [← Real.rpow_mul hTpos.le]
        nth_rewrite 1 [← Real.rpow_one T]
        exact (Real.rpow_add hTpos _ _).symm
      _ ≤ T ^ (15 * (1 - σ) / (3 + 5 * σ)) := Real.rpow_le_rpow_of_exponent_le hT hExpLe
  linarith

private theorem inverse_normalized_threshold_sq
    (Q P V σ : ℝ) (hQ : 0 < Q) (hP : 0 < P) (hV : Q ^ σ / P ≤ V) :
    V ^ (-2 : ℝ) ≤ P ^ (2 : ℕ) * Q ^ (-2 * σ) := by
  calc
    V ^ (-2 : ℝ) ≤ (Q ^ σ / P) ^ (-2 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (div_pos (Real.rpow_pos_of_pos hQ _) hP) hV (by norm_num)
    _ = P ^ (2 : ℕ) * Q ^ (-2 * σ) := by
      rw [Real.div_rpow (Real.rpow_nonneg hQ.le _) hP.le,
        Real.rpow_neg (Real.rpow_nonneg hQ.le _) 2, Real.rpow_neg hP.le 2]
      have hQexp : Q ^ (-2 * σ) = ((Q ^ σ) ^ (2 : ℕ))⁻¹ := by
        rw [show -2 * σ = -(σ * 2) by ring, Real.rpow_neg hQ.le, Real.rpow_mul hQ.le]
        simp only [Real.rpow_two]
      rw [hQexp]
      field_simp [ne_of_gt hP, ne_of_gt (Real.rpow_pos_of_pos hQ σ)]
      simp only [Real.rpow_two]

private theorem inverse_normalized_threshold_fourth
    (Q P V σ : ℝ) (hQ : 0 < Q) (hP : 0 < P) (hV : Q ^ σ / P ≤ V) :
    V ^ (-4 : ℝ) ≤ P ^ (4 : ℕ) * Q ^ (-4 * σ) := by
  have hVpos : 0 < V := lt_of_lt_of_le (div_pos (Real.rpow_pos_of_pos hQ _) hP) hV
  have hSq := inverse_normalized_threshold_sq Q P V σ hQ hP hV
  have hPow := pow_le_pow_left₀ (Real.rpow_nonneg hVpos.le _) hSq 2
  have hVexp : V ^ (-4 : ℝ) = (V ^ (-2 : ℝ)) ^ (2 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hVpos.le]; congr 1; ring
  have hQexp : Q ^ (-4 * σ) = (Q ^ (-2 * σ)) ^ (2 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hQ.le]; congr 1; ring
  rw [← hVexp, mul_pow, ← hQexp] at hPow
  have hPpow : (P ^ (2 : ℕ)) ^ (2 : ℕ) = P ^ (4 : ℕ) := by ring
  rw [hPpow] at hPow
  exact hPow

private lemma eventually_log_pow_le_rpow (n : ℕ) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ T : ℝ in atTop, (Real.log T) ^ n ≤ T ^ η := by
  have hLittle := isLittleO_log_rpow_rpow_atTop (n : ℝ) hη
  filter_upwards [hLittle.eventuallyLE, eventually_ge_atTop (1 : ℝ)] with T hLog hT
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hT) _),
    Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hLog
  rw [← Real.rpow_natCast]
  exact hLog

private theorem eventually_section13Loss_fourth_bound
    (A ε : ℝ) (hA : 0 < A) (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ (k : ℕ) (Q : ℝ),
      2 ≤ k → k ≤ 101 → 1 ≤ Q → Q ≤ T ^ (2 : ℕ) →
      (A * (((2 : ℝ) ^ k) * Q) ^ (ε / 100) * (k : ℝ) * (4 * Real.log T) ^ k) ^ (4 : ℕ) ≤
        (A ^ (4 : ℕ) * ((2 : ℝ) ^ 101) ^ (4 * (ε / 100)) *
          (101 : ℝ) ^ (4 : ℕ) * (((4 : ℝ) ^ (202 : ℕ)) ^ (2 : ℕ))) *
          T ^ (ε / 10) := by
  filter_upwards [eventually_log_pow_le_rpow 404 (ε / 100) (by linarith),
    eventually_ge_atTop (Real.exp 1)] with T hLog hT k Q hkLower hkUpper hQOne hQT
  have hTOne : 1 ≤ T := by
    have : (1 : ℝ) < Real.exp 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by norm_num)
    exact (this.trans_le hT).le
  have hLogOne : 1 ≤ Real.log T := by simpa using Real.log_le_log (Real.exp_pos 1) hT
  have hkPow : ((2 : ℝ) ^ k) ≤ (2 : ℝ) ^ 101 := pow_le_pow_right₀ (by norm_num) hkUpper
  have hBase : ((2 : ℝ) ^ k) * Q ≤ ((2 : ℝ) ^ 101) * T ^ (2 : ℕ) := by gcongr
  have hLogBase : 1 ≤ 4 * Real.log T := by nlinarith
  have hLogNat : (4 * Real.log T) ^ (4 * k) ≤ (4 * Real.log T) ^ (404 : ℕ) :=
    pow_le_pow_right₀ hLogBase (by omega)
  have hLogLoss : ((4 * Real.log T) ^ k) ^ (4 : ℕ) ≤
      (((4 : ℝ) ^ (202 : ℕ)) ^ (2 : ℕ)) * T ^ (ε / 100) := by
    calc
      ((4 * Real.log T) ^ k) ^ (4 : ℕ) = (4 * Real.log T) ^ (4 * k) := by
        rw [← pow_mul]; congr 1; omega
      _ ≤ (4 * Real.log T) ^ (404 : ℕ) := hLogNat
      _ = (((4 : ℝ) ^ (202 : ℕ)) ^ (2 : ℕ)) * (Real.log T) ^ (404 : ℕ) := by
        rw [mul_pow]; congr 1; rw [← pow_mul]
      _ ≤ (((4 : ℝ) ^ (202 : ℕ)) ^ (2 : ℕ)) * T ^ (ε / 100) := by gcongr
  have hkReal : (k : ℝ) ≤ 101 := by exact_mod_cast hkUpper
  have hkLoss : (k : ℝ) ^ (4 : ℕ) ≤ (101 : ℝ) ^ (4 : ℕ) := by gcongr
  have hRpowFourth : ((((2 : ℝ) ^ k) * Q) ^ (ε / 100)) ^ (4 : ℕ) ≤
      (((2 : ℝ) ^ 101) ^ (4 * (ε / 100))) * T ^ (8 * (ε / 100)) := by
    have hKPower : ((((2 : ℝ) ^ 101) ^ (ε / 100)) ^ (4 : ℕ)) =
        ((2 : ℝ) ^ 101) ^ (4 * (ε / 100)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ (2 : ℝ) ^ 101)]; congr 1; ring
    have hTPower : (((T ^ (2 : ℕ)) ^ (ε / 100)) ^ (4 : ℕ)) = T ^ (8 * (ε / 100)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ T ^ (2 : ℕ)),
        ← Real.rpow_two T, ← Real.rpow_mul (by linarith : 0 ≤ T)]
      congr 1; ring
    calc
      ((((2 : ℝ) ^ k) * Q) ^ (ε / 100)) ^ (4 : ℕ)
          ≤ ((((2 : ℝ) ^ 101) * T ^ (2 : ℕ)) ^ (ε / 100)) ^ (4 : ℕ) := by gcongr
      _ = (((2 : ℝ) ^ 101) ^ (4 * (ε / 100))) * T ^ (8 * (ε / 100)) := by
        rw [Real.mul_rpow (by positivity) (by positivity), mul_pow, hKPower, hTPower]
  have hHeight : T ^ (8 * (ε / 100)) * T ^ (ε / 100) ≤ T ^ (ε / 10) := by
    rw [← Real.rpow_add (by linarith : 0 < T)]
    exact Real.rpow_le_rpow_of_exponent_le hTOne (by linarith)
  rw [mul_pow, mul_pow, mul_pow]
  calc
    A ^ (4 : ℕ) * ((((2 : ℝ) ^ k * Q) ^ (ε / 100)) ^ (4 : ℕ)) *
          (k : ℝ) ^ (4 : ℕ) * ((4 * Real.log T) ^ k) ^ (4 : ℕ)
        ≤ A ^ (4 : ℕ) * (((2 : ℝ) ^ 101) ^ (4 * (ε / 100)) * T ^ (8 * (ε / 100))) *
          (101 : ℝ) ^ (4 : ℕ) * ((((4 : ℝ) ^ (202 : ℕ)) ^ (2 : ℕ)) * T ^ (ε / 100)) := by gcongr
    _ = (A ^ (4 : ℕ) * ((2 : ℝ) ^ 101) ^ (4 * (ε / 100)) *
          (101 : ℝ) ^ (4 : ℕ) * (((4 : ℝ) ^ (202 : ℕ)) ^ (2 : ℕ))) *
          (T ^ (8 * (ε / 100)) * T ^ (ε / 100)) := by ring
    _ ≤ (A ^ (4 : ℕ) * ((2 : ℝ) ^ 101) ^ (4 * (ε / 100)) *
          (101 : ℝ) ^ (4 : ℕ) * (((4 : ℝ) ^ (202 : ℕ)) ^ (2 : ℕ))) * T ^ (ε / 10) := by gcongr

private theorem selected_block_large_value_terms_le
    (σ T Q M : ℝ) (hQ : 0 < Q) (hT : 0 ≤ T) (hM : 0 ≤ M) (hMUpper : M ≤ (2 : ℝ) ^ 101 * Q) :
    M ^ (2 : ℕ) * Q ^ (-2 * σ) + M ^ (18 / 5 : ℝ) * Q ^ (-4 * σ) + T * M ^ (12 / 5 : ℝ) * Q ^ (-4 * σ) ≤
      ((2 : ℝ) ^ 101) ^ (4 : ℕ) *
        (Q ^ (2 - 2 * σ) + Q ^ (18 / 5 - 4 * σ) + T * Q ^ (12 / 5 - 4 * σ)) := by
  let K : ℝ := (2 : ℝ) ^ 101
  have hKOne : 1 ≤ K := by dsimp [K]; norm_num
  have hKPos : 0 < K := lt_of_lt_of_le zero_lt_one hKOne
  have hM2 : M ^ (2 : ℕ) ≤ K ^ (4 : ℕ) * Q ^ (2 : ℝ) := by
    calc
      M ^ (2 : ℕ) = M ^ (2 : ℝ) := by rw [Real.rpow_two]
      _ ≤ (K * Q) ^ (2 : ℝ) := Real.rpow_le_rpow hM hMUpper (by norm_num)
      _ = K ^ (2 : ℝ) * Q ^ (2 : ℝ) := Real.mul_rpow hKPos.le hQ.le
      _ ≤ K ^ (4 : ℕ) * Q ^ (2 : ℝ) := by
        gcongr; rw [Real.rpow_two]; exact pow_le_pow_right₀ hKOne (by norm_num)
  have hM18 : M ^ (18 / 5 : ℝ) ≤ K ^ (4 : ℕ) * Q ^ (18 / 5 : ℝ) := by
    calc
      M ^ (18 / 5 : ℝ) ≤ (K * Q) ^ (18 / 5 : ℝ) := Real.rpow_le_rpow hM hMUpper (by norm_num)
      _ = K ^ (18 / 5 : ℝ) * Q ^ (18 / 5 : ℝ) := Real.mul_rpow hKPos.le hQ.le
      _ ≤ K ^ (4 : ℕ) * Q ^ (18 / 5 : ℝ) := by
        gcongr; rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hKOne (by norm_num)
  have hM12 : M ^ (12 / 5 : ℝ) ≤ K ^ (4 : ℕ) * Q ^ (12 / 5 : ℝ) := by
    calc
      M ^ (12 / 5 : ℝ) ≤ (K * Q) ^ (12 / 5 : ℝ) := Real.rpow_le_rpow hM hMUpper (by norm_num)
      _ = K ^ (12 / 5 : ℝ) * Q ^ (12 / 5 : ℝ) := Real.mul_rpow hKPos.le hQ.le
      _ ≤ K ^ (4 : ℕ) * Q ^ (12 / 5 : ℝ) := by
        gcongr; rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hKOne (by norm_num)
  have hC2 : Q ^ (2 : ℝ) * Q ^ (-2 * σ) = Q ^ (2 - 2 * σ) := by rw [← Real.rpow_add hQ]; congr 1; ring
  have hC18 : Q ^ (18 / 5 : ℝ) * Q ^ (-4 * σ) = Q ^ (18 / 5 - 4 * σ) := by
    rw [← Real.rpow_add hQ]; congr 1; ring
  have hC12 : Q ^ (12 / 5 : ℝ) * Q ^ (-4 * σ) = Q ^ (12 / 5 - 4 * σ) := by
    rw [← Real.rpow_add hQ]; congr 1; ring
  dsimp [K] at hM2 hM18 hM12 ⊢
  calc
    M ^ (2 : ℕ) * Q ^ (-2 * σ) + M ^ (18 / 5 : ℝ) * Q ^ (-4 * σ) + T * M ^ (12 / 5 : ℝ) * Q ^ (-4 * σ)
        ≤ (((2 : ℝ) ^ 101) ^ (4 : ℕ) * Q ^ (2 : ℝ)) * Q ^ (-2 * σ) +
          (((2 : ℝ) ^ 101) ^ (4 : ℕ) * Q ^ (18 / 5 : ℝ)) * Q ^ (-4 * σ) +
          T * (((2 : ℝ) ^ 101) ^ (4 : ℕ) * Q ^ (12 / 5 : ℝ)) * Q ^ (-4 * σ) := by gcongr
    _ = ((2 : ℝ) ^ 101) ^ (4 : ℕ) * (Q ^ (2 : ℝ) * Q ^ (-2 * σ)) +
        ((2 : ℝ) ^ 101) ^ (4 : ℕ) * (Q ^ (18 / 5 : ℝ) * Q ^ (-4 * σ)) +
        T * ((2 : ℝ) ^ 101) ^ (4 : ℕ) * (Q ^ (12 / 5 : ℝ) * Q ^ (-4 * σ)) := by ring
    _ = ((2 : ℝ) ^ 101) ^ (4 : ℕ) *
        (Q ^ (2 - 2 * σ) + Q ^ (18 / 5 - 4 * σ) + T * Q ^ (12 / 5 - 4 * σ)) := by
      rw [hC2, hC18, hC12]; ring

private theorem selected_block_mean_value_terms_le
    (σ T Q M : ℝ) (hQ : 0 < Q) (_hT : 0 ≤ T) (hM : 0 ≤ M) (hMUpper : M ≤ (2 : ℝ) ^ 101 * Q) :
    (3 * T + M) * M * Q ^ (-2 * σ) ≤
      3 * ((2 : ℝ) ^ 101) ^ (2 : ℕ) * (Q ^ (2 - 2 * σ) + T * Q ^ (1 - 2 * σ)) := by
  let K : ℝ := (2 : ℝ) ^ 101
  have hKOne : 1 ≤ K := by dsimp [K]; norm_num
  have hKPos : 0 < K := lt_of_lt_of_le zero_lt_one hKOne
  have hM2 : M ^ (2 : ℕ) ≤ K ^ (2 : ℕ) * Q ^ (2 : ℝ) := by
    calc
      M ^ (2 : ℕ) = M ^ (2 : ℝ) := by rw [Real.rpow_two]
      _ ≤ (K * Q) ^ (2 : ℝ) := Real.rpow_le_rpow hM hMUpper (by norm_num)
      _ = K ^ (2 : ℝ) * Q ^ (2 : ℝ) := Real.mul_rpow hKPos.le hQ.le
      _ = K ^ (2 : ℕ) * Q ^ (2 : ℝ) := by rw [Real.rpow_two]
  have hKLeK2 : K ≤ K ^ (2 : ℕ) := by
    simpa only [pow_one] using pow_le_pow_right₀ hKOne (by norm_num : 1 ≤ 2)
  have hMLin : M ≤ K ^ (2 : ℕ) * Q := hMUpper.trans (by gcongr)
  have hC2 : Q ^ (2 : ℝ) * Q ^ (-2 * σ) = Q ^ (2 - 2 * σ) := by rw [← Real.rpow_add hQ]; congr 1; ring
  have hC1 : Q * Q ^ (-2 * σ) = Q ^ (1 - 2 * σ) := by
    nth_rewrite 1 [← Real.rpow_one Q]; rw [← Real.rpow_add hQ]; congr 1; ring
  have hTNonneg : 0 ≤ 3 * T := by linarith [_hT]
  dsimp [K] at hM2 hMLin ⊢
  calc
    (3 * T + M) * M * Q ^ (-2 * σ) = (3 * T * M + M ^ (2 : ℕ)) * Q ^ (-2 * σ) := by ring
    _ ≤ (3 * T * (((2 : ℝ) ^ 101) ^ (2 : ℕ) * Q) +
        ((2 : ℝ) ^ 101) ^ (2 : ℕ) * Q ^ (2 : ℝ)) * Q ^ (-2 * σ) := by gcongr
    _ = ((2 : ℝ) ^ 101) ^ (2 : ℕ) * (Q ^ (2 : ℝ) * Q ^ (-2 * σ)) +
        3 * T * ((2 : ℝ) ^ 101) ^ (2 : ℕ) * (Q * Q ^ (-2 * σ)) := by ring
    _ = ((2 : ℝ) ^ 101) ^ (2 : ℕ) * Q ^ (2 - 2 * σ) +
        3 * T * ((2 : ℝ) ^ 101) ^ (2 : ℕ) * Q ^ (1 - 2 * σ) := by rw [hC2, hC1]
    _ ≤ 3 * ((2 : ℝ) ^ 101) ^ (2 : ℕ) * (Q ^ (2 - 2 * σ) + T * Q ^ (1 - 2 * σ)) := by
      have hFirstPos : 0 ≤ ((2 : ℝ) ^ 101) ^ (2 : ℕ) * Q ^ (2 - 2 * σ) := by positivity
      nlinarith

set_option maxHeartbeats 800000 in
private theorem central_typeI_band_bound
    (hHM : ∀ (N : ℕ) (T V : ℝ) (W : Finset ℝ) (a : ℕ → ℂ),
      0 < N → 1 ≤ T → 0 < V →
      (∀ x ∈ W, ∀ y ∈ W, x ≠ y → 1 ≤ dist x y) →
      (∀ x ∈ W, 0 ≤ x ∧ x ≤ T) →
      (∀ t ∈ W, V ≤ ‖∑ n ∈ Finset.Ioc N (2 * N), a n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖) →
      (W.card : ℝ) ≤
        (3 * (2 + 2 * (5 * Real.pi + 1))) * (T + (N : ℝ)) * V ^ (-2 : ℝ) *
          ∑ n ∈ Finset.Ioc N (2 * N), ‖a n‖ ^ 2)
    (hConj : ∀ (N : ℕ) (a : ℕ → ℂ) (t : ℝ),
      ‖∑ n ∈ Finset.Ioc N (2 * N), star (a n) * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖ =
        ‖∑ n ∈ Finset.Ioc N (2 * N), a n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖)
    (hSmoothed : ∀ (n : ℕ) (T : ℝ), 1 ≤ T →
      ‖((∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ 2 * T ^ (1 / 100 : ℝ)),
          (ArithmeticFunction.moebius d : ℂ)) *
        (Real.exp (-(n : ℝ) / T ^ (1 / 2 : ℝ)) : ℂ))‖ ≤ (n.divisors.card : ℝ))
    (hPow101 : ∀ (δ : ℝ), 0 < δ →
      ∃ A : ℝ, 1 ≤ A ∧
        ∀ (k N m : ℕ) (d : ℕ → ℂ),
          k ≤ 101 → 0 < m →
          (∀ n : ℕ, 0 < n → ‖d n‖ ≤ (n.divisors.card : ℝ)) →
          ‖∑ p ∈ (Fintype.piFinset (fun (_ : Fin k) => Finset.Ioc N (2 * N))).filter
              (fun p => (∏ x : Fin k, p x) = m),
            ∏ x : Fin k, d (p x)‖ ≤ A * (m : ℝ) ^ δ)
    (hPigeon : ∀ (N k : ℕ) (σ c A δ L : ℝ) (W : Finset ℝ) (d : ℕ → ℂ),
      0 < N → 0 < k → 0 ≤ σ → 0 < A → 0 < δ → 0 ≤ L →
      (∀ m : ℕ, 0 < m →
        ‖∑ p ∈ (Fintype.piFinset (fun (_ : Fin k) => Finset.Ioc N (2 * N))).filter
            (fun p => (∏ x : Fin k, p x) = m),
          ∏ x : Fin k, d (p x)‖ ≤ A * (m : ℝ) ^ δ) →
      (∀ u ∈ W,
        L ≤ ‖∑ n ∈ Finset.Ioc N (2 * N),
          d n * (n : ℂ) ^ (-((σ : ℂ) + Complex.I * ((u + c : ℝ) : ℂ)))‖) →
      ∃ r < k, ∃ W' ⊆ W, ∃ b : ℕ → ℂ,
        (W.card : ℝ) ≤ (k : ℝ) * (W'.card : ℝ) ∧
        (∀ n : ℕ, ‖b n‖ ≤ 1) ∧
        (∀ u ∈ W',
          ((((N ^ k : ℕ) : ℝ) ^ σ * L ^ k /
            (A * ((2 ^ k * N ^ k : ℕ) : ℝ) ^ δ)) / (k : ℝ)) ≤
            ‖∑ m ∈ Finset.Ioc (2 ^ r * N ^ k) (2 * (2 ^ r * N ^ k)),
              b m * (m : ℂ) ^ (-(u : ℂ) * Complex.I)‖))
    (hExtract : ∀ (η : ℝ), 0 < η →
      ∃ CE TE : ℝ, 0 < CE ∧ Real.exp 2 ≤ TE ∧
        ∀ (σ T : ℝ), 7 / 10 ≤ σ → σ ≤ 4 / 5 → TE ≤ T →
          (Complex.zeroCountOn riemannZeta
            {z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ T < z.im ∧ z.im ≤ 2 * T ∧
              ∃ j : ℕ, T ^ (1 / 100 : ℝ) ≤ (2 : ℝ) ^ j ∧
                (2 : ℝ) ^ j ≤ T ^ (1 / 2 : ℝ) * (Real.log T) ^ 2 ∧
                1 / (3 * Real.log T) ≤
                  ‖∑ n ∈ Finset.Ioc ((2 : ℕ) ^ j) (2 * (2 : ℕ) ^ j),
                    ((∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ 2 * T ^ (1 / 100 : ℝ)),
                      (ArithmeticFunction.moebius d : ℂ)) *
                      (Real.exp (-(n : ℝ) / T ^ (1 / 2 : ℝ)) : ℂ)) *
                    (n : ℂ) ^ (-z)‖} = 0) ∨
          ∃ (W : Finset ℝ) (j : ℕ) (c : ℝ),
            T ^ (1 / 100 : ℝ) ≤ (2 : ℝ) ^ j ∧
            (2 : ℝ) ^ j ≤ T ^ (1 / 2 : ℝ) * (Real.log T) ^ 2 ∧
            (∀ x ∈ W, ∀ y ∈ W, x ≠ y → 1 ≤ dist x y) ∧
            (∀ x ∈ W, 0 ≤ x ∧ x ≤ 3 * T) ∧
            (∀ u ∈ W,
              1 / (4 * Real.log T) ≤
                ‖∑ n ∈ Finset.Ioc ((2 : ℕ) ^ j) (2 * (2 : ℕ) ^ j),
                  ((∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ 2 * T ^ (1 / 100 : ℝ)),
                    (ArithmeticFunction.moebius d : ℂ)) *
                    (Real.exp (-(n : ℝ) / T ^ (1 / 2 : ℝ)) : ℂ)) *
                  (n : ℂ) ^ (-((σ : ℂ) + Complex.I * ((u + c : ℝ) : ℂ)))‖) ∧
            (Complex.zeroCountOn riemannZeta
              {z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ T < z.im ∧ z.im ≤ 2 * T ∧
                ∃ j : ℕ, T ^ (1 / 100 : ℝ) ≤ (2 : ℝ) ^ j ∧
                  (2 : ℝ) ^ j ≤ T ^ (1 / 2 : ℝ) * (Real.log T) ^ 2 ∧
                  1 / (3 * Real.log T) ≤
                    ‖∑ n ∈ Finset.Ioc ((2 : ℕ) ^ j) (2 * (2 : ℕ) ^ j),
                      ((∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ 2 * T ^ (1 / 100 : ℝ)),
                        (ArithmeticFunction.moebius d : ℂ)) *
                        (Real.exp (-(n : ℝ) / T ^ (1 / 2 : ℝ)) : ℂ)) *
                      (n : ℂ) ^ (-z)‖} : ℝ) ≤
              CE * T ^ η * (W.card : ℝ))
    (hGM : ∀ ε : ℝ, 0 < ε →
      ∃ C T₀ : ℝ, 0 < C ∧ 1 ≤ T₀ ∧
        ∀ (N : ℕ) (V T : ℝ) (b : ℕ → ℂ) (W : Finset ℝ),
          0 < N → T₀ ≤ T → 0 < V →
          (∀ n, ‖b n‖ ≤ 1) →
          (∀ x ∈ W, ∀ y ∈ W, x ≠ y → 1 ≤ dist x y) →
          (∀ x ∈ W, 0 ≤ x ∧ x ≤ T) →
          (∀ t ∈ W, V ≤ ‖∑ n ∈ Finset.Ioc N (2 * N), b n * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖) →
          (W.card : ℝ) ≤ C * T ^ ε *
            ((N : ℝ) ^ (2 : ℕ) * V ^ (-2 : ℝ) +
              (N : ℝ) ^ (18 / 5 : ℝ) * V ^ (-4 : ℝ) +
              T * (N : ℝ) ^ (12 / 5 : ℝ) * V ^ (-4 : ℝ)))
    (σ ε : ℝ) (hσLower : 7 / 10 ≤ σ) (hσUpper : σ ≤ 4 / 5) (hε : 0 < ε) :
    ∃ C_I T_I : ℝ, 0 < C_I ∧ 1 ≤ T_I ∧ ∀ T ≥ T_I,
      (Complex.zeroCountOn riemannZeta
        {z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ T < z.im ∧ z.im ≤ 2 * T ∧
          ∃ j : ℕ, T ^ (1 / 100 : ℝ) ≤ (2 : ℝ) ^ j ∧
            (2 : ℝ) ^ j ≤ T ^ (1 / 2 : ℝ) * (Real.log T) ^ 2 ∧
            1 / (3 * Real.log T) ≤
              ‖∑ n ∈ Finset.Ioc ((2 : ℕ) ^ j) (2 * (2 : ℕ) ^ j),
                ((∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ 2 * T ^ (1 / 100 : ℝ)),
                  (ArithmeticFunction.moebius d : ℂ)) *
                  (Real.exp (-(n : ℝ) / T ^ (1 / 2 : ℝ)) : ℂ)) *
                (n : ℂ) ^ (-z)‖} : ℝ) ≤
        C_I * T ^ (15 * (1 - σ) / (3 + 5 * σ) + ε) := by
  let η := ε / 100
  let δ := ε / 100
  have hη : 0 < η := by dsimp [η]; linarith
  have hδ : 0 < δ := by dsimp [δ]; linarith
  obtain ⟨A, hAOne, hCoeff101⟩ := hPow101 δ hδ
  have hA : 0 < A := lt_of_lt_of_le zero_lt_one hAOne
  obtain ⟨CE, TE, hCE, _hTE, hExtractAll⟩ := hExtract η hη
  obtain ⟨CG, TG, hCG, _hTG, hGMAll⟩ := hGM η hη
  let CM : ℝ := 3 * (2 + 2 * (5 * Real.pi + 1))
  have hCM : 0 < CM := by dsimp [CM]; positivity
  obtain ⟨TScale, hScale⟩ := eventually_atTop.mp (eventually_detectorScaleUpper_sq_le σ hσLower hσUpper)
  obtain ⟨TLoss, hLoss⟩ := eventually_atTop.mp (eventually_section13Loss_fourth_bound A ε hA hε)
  let lossConst := A ^ (4 : ℕ) * ((2 : ℝ) ^ 101) ^ (4 * (ε / 100)) *
    (101 : ℝ) ^ (4 : ℕ) * (((4 : ℝ) ^ (202 : ℕ)) ^ (2 : ℕ))
  have hLossConstPos : 0 < lossConst := by dsimp [lossConst]; positivity
  let totalConst := CE * 101 * lossConst *
    (CG * 3 ^ η * ((2 : ℝ) ^ 101) ^ (4 : ℕ) * 5 + CM * 6 * ((2 : ℝ) ^ 101) ^ (2 : ℕ))
  have hTotalPos : 0 < totalConst := by dsimp [totalConst]; positivity
  let T_I := max (max TE TG) (max (max TScale TLoss) (Real.exp 2))
  have hExp2Lt : 1 < Real.exp 2 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by norm_num)
  have hTIOne : 1 ≤ T_I := hExp2Lt.le.trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨totalConst, T_I, hTotalPos, hTIOne, ?_⟩
  intro T hT
  have hTE' : TE ≤ T := (le_max_left _ _).trans ((le_max_left _ _).trans hT)
  have hTG' : TG ≤ 3 * T := by
    have : TG ≤ T := (le_max_right _ _).trans ((le_max_left _ _).trans hT)
    linarith [hTIOne.trans hT]
  have hTScale : TScale ≤ T := (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hT))
  have hTLoss : TLoss ≤ T := (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hT))
  have hTExp2 : Real.exp 2 ≤ T := (le_max_right _ _).trans ((le_max_right _ _).trans hT)
  have hTStrict : 1 < T := hExp2Lt.trans_le hTExp2
  have hTOne : 1 ≤ T := hTStrict.le
  have hTpos : 0 < T := lt_of_lt_of_le zero_lt_one hTOne
  have hThreeT : 1 ≤ 3 * T := by linarith
  have hLogPos : 0 < Real.log T := Real.log_pos hTStrict
  let fExp := 15 * (1 - σ) / (3 + 5 * σ)
  rcases hExtractAll σ T hσLower hσUpper hTE' with hZero | hData
  · rw [hZero, Nat.cast_zero]
    positivity
  · rcases hData with ⟨W, j, c, hjLow, hjHigh, hWSep, hWBase, hWDet, hTypeCount⟩
    let N₀ : ℕ := (2 : ℕ) ^ j
    have hN₀Pos : 0 < N₀ := pow_pos (by omega) j
    have hN₀Real : (N₀ : ℝ) = (2 : ℝ) ^ j := by simp [N₀]
    have hN₀Gt1 : 1 < (N₀ : ℝ) := by
      rw [hN₀Real]
      exact lt_of_lt_of_le (Real.one_lt_rpow hTStrict (by norm_num)) hjLow
    have hN₀Sq : (N₀ : ℝ) ^ (2 : ℝ) ≤ T ^ (15 / (6 + 10 * σ)) := by
      rw [hN₀Real, Real.rpow_two]
      exact (pow_le_pow_left₀ (by positivity) hjHigh 2).trans (hScale T hTScale)
    obtain ⟨k, hkLower, hkUpper, hEqLow, hEqHigh⟩ :=
      k_selection (N₀ : ℝ) T σ hN₀Gt1 hTStrict hσLower
        (by simpa [hN₀Real] using hjLow) hN₀Sq
    have hkPos : 0 < k := by omega
    let Qn : ℕ := N₀ ^ k
    let Q : ℝ := (Qn : ℝ)
    have hQnPos : 0 < Qn := pow_pos hN₀Pos k
    have hQ : 0 < Q := by dsimp [Q]; exact_mod_cast hQnPos
    have hQOne : 1 ≤ Q := by dsimp [Q]; exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hQnPos.ne')
    have hQFormula : Q = (N₀ : ℝ) ^ (k : ℝ) := by
      dsimp [Q, Qn]; rw [Nat.cast_pow, Real.rpow_natCast]
    have hEqLowQ : T ^ (10 / (6 + 10 * σ)) ≤ Q := by simpa [hQFormula] using hEqLow
    have hEqHighQ : Q ≤ T ^ (15 / (6 + 10 * σ)) := by simpa [hQFormula] using hEqHigh
    have hQTSq : Q ≤ T ^ (2 : ℕ) := by
      have hUp2 : 15 / (6 + 10 * σ) ≤ 2 := by
        rw [div_le_iff₀ (denom_pos σ hσLower)]; linarith
      calc
        Q ≤ T ^ (15 / (6 + 10 * σ)) := hEqHighQ
        _ ≤ T ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hTOne hUp2
        _ = T ^ (2 : ℕ) := by rw [Real.rpow_two]
    let detC : ℕ → ℂ := fun n =>
      (∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ 2 * T ^ (1 / 100 : ℝ)),
        (ArithmeticFunction.moebius d : ℂ)) *
        (Real.exp (-(n : ℝ) / T ^ (1 / 2 : ℝ)) : ℂ)
    have hCoeffK : ∀ m : ℕ, 0 < m →
        ‖∑ p ∈ (Fintype.piFinset (fun (_ : Fin k) => Finset.Ioc N₀ (2 * N₀))).filter
            (fun p => (∏ x : Fin k, p x) = m),
          ∏ x : Fin k, detC (p x)‖ ≤ A * (m : ℝ) ^ δ :=
      fun m hm => hCoeff101 k N₀ m detC hkUpper hm (fun n _hn => hSmoothed n T hTOne)
    obtain ⟨r, hrLt, W', hW'Sub, b, hWCard, hbNorm, hBlockB⟩ :=
      hPigeon N₀ k σ c A δ (1 / (4 * Real.log T)) W detC
        hN₀Pos hkPos (by linarith) hA hδ (by positivity) hCoeffK hWDet
    let M : ℕ := 2 ^ r * Qn
    let P : ℝ := A * (((2 : ℝ) ^ k) * Q) ^ δ * (k : ℝ) * (4 * Real.log T) ^ k
    have hPPos : 0 < P := by dsimp [P]; positivity
    have hPOne : 1 ≤ P := by
      have hLogOne : 1 ≤ 4 * Real.log T := by
        have hExpOne : Real.exp 1 ≤ T :=
          (Real.exp_monotone (by norm_num : (1 : ℝ) ≤ 2)).trans hTExp2
        have hL : 1 ≤ Real.log T := by simpa using Real.log_le_log (Real.exp_pos 1) hExpOne
        nlinarith
      have hScaleOne : 1 ≤ ((2 : ℝ) ^ k) * Q := by
        have h2k : (1 : ℝ) ≤ (2 : ℝ) ^ k :=
          by simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.zero_le k)
        nlinarith
      have hScaleRpow : 1 ≤ (((2 : ℝ) ^ k) * Q) ^ δ := Real.one_le_rpow hScaleOne hδ.le
      have hkReal1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
      have hLogPow : 1 ≤ (4 * Real.log T) ^ k := pow_le_pow_right₀ hLogOne (Nat.zero_le k)
      dsimp [P]
      calc
        (1 : ℝ) = 1 * 1 * 1 * 1 := by ring
        _ ≤ A * (((2 : ℝ) ^ k * Q) ^ δ) * (k : ℝ) * (4 * Real.log T) ^ k := by gcongr
    have hThresh : ∀ u ∈ W',
        Q ^ σ / P ≤ ‖∑ m ∈ Finset.Ioc M (2 * M), b m * (m : ℂ) ^ (-(u : ℂ) * Complex.I)‖ := by
      intro u hu
      have hId :
          (((N₀ ^ k : ℕ) : ℝ) ^ σ * (1 / (4 * Real.log T)) ^ k /
            (A * ((2 ^ k * N₀ ^ k : ℕ) : ℝ) ^ δ)) / (k : ℝ) = Q ^ σ / P := by
        have hCast : ((2 ^ k * N₀ ^ k : ℕ) : ℝ) = (2 : ℝ) ^ k * Q := by
          simp [Q, Qn, Nat.cast_mul, Nat.cast_pow]
        have hCastQ : ((N₀ ^ k : ℕ) : ℝ) = Q := rfl
        rw [hCast, hCastQ]
        dsimp [P]
        have hkReal : (0 : ℝ) < k := by exact_mod_cast hkPos
        have hScPos : 0 < (2 : ℝ) ^ k * Q := by positivity
        rw [one_div, inv_pow]
        field_simp [hA.ne', hQ.ne', hLogPos.ne', hkReal.ne', hScPos.ne',
          (Real.rpow_pos_of_pos hScPos δ).ne']
      rw [← hId]
      simpa [M, Qn] using hBlockB u hu
    have hInv2 := inverse_normalized_threshold_sq Q P (Q ^ σ / P) σ hQ hPPos le_rfl
    have hInv4 := inverse_normalized_threshold_fourth Q P (Q ^ σ / P) σ hQ hPPos le_rfl
    have hMPos : 0 < M := by dsimp [M]; positivity
    have hMNonneg : (0 : ℝ) ≤ M := Nat.cast_nonneg _
    have hMUpper : (M : ℝ) ≤ (2 : ℝ) ^ 101 * Q := by
      have hp : ((2 : ℕ) ^ r : ℝ) ≤ ((2 : ℕ) ^ 101 : ℝ) := by
        exact_mod_cast pow_le_pow_right₀ (by omega : (1 : ℕ) ≤ 2) (by omega : r ≤ 101)
      dsimp [M]; push_cast
      exact mul_le_mul_of_nonneg_right (by simpa using hp) hQ.le
    have hLossNow : P ^ (4 : ℕ) ≤ lossConst * T ^ (ε / 10) :=
      hLoss T hTLoss k Q hkLower hkUpper hQOne hQTSq
    have hW'Sep : ∀ x ∈ W', ∀ y ∈ W', x ≠ y → 1 ≤ dist x y :=
      fun x hx y hy hxy => hWSep x (hW'Sub hx) y (hW'Sub hy) hxy
    have hW'Base : ∀ u ∈ W', 0 ≤ u ∧ u ≤ 3 * T :=
      fun u hu => hWBase u (hW'Sub hu)
    let α := 15 * (1 - σ) / ((3 + 5 * σ) * (18 / 5 - 4 * σ))
    have hBranch : (W'.card : ℝ) ≤
        lossConst *
          (CG * 3 ^ η * ((2 : ℝ) ^ 101) ^ (4 : ℕ) * 5 + CM * 6 * ((2 : ℝ) ^ 101) ^ (2 : ℕ)) *
          T ^ (ε / 10 + η) * T ^ fExp := by
      by_cases hSmall : Q ≤ T ^ α
      · have hVPos : 0 < Q ^ σ / P := by positivity
        have hGMNeg : (W'.card : ℝ) ≤ CG * (3 * T) ^ η *
            ((M : ℝ) ^ (2 : ℕ) * (Q ^ σ / P) ^ (-2 : ℝ) +
              (M : ℝ) ^ (18 / 5 : ℝ) * (Q ^ σ / P) ^ (-4 : ℝ) +
              3 * T * (M : ℝ) ^ (12 / 5 : ℝ) * (Q ^ σ / P) ^ (-4 : ℝ)) := by
          refine hGMAll M (Q ^ σ / P) (3 * T) (fun n => star (b n)) W'
            hMPos hTG' hVPos (fun n => by rw [norm_star]; exact hbNorm n) hW'Sep hW'Base ?_
          intro t ht
          rw [hConj M b t]
          exact hThresh t ht
        have hP2Le4 : P ^ (2 : ℕ) ≤ P ^ (4 : ℕ) := pow_le_pow_right₀ hPOne (by norm_num)
        have hRawTerms :
            (M : ℝ) ^ (2 : ℕ) * (Q ^ σ / P) ^ (-2 : ℝ) +
              (M : ℝ) ^ (18 / 5 : ℝ) * (Q ^ σ / P) ^ (-4 : ℝ) +
              3 * T * (M : ℝ) ^ (12 / 5 : ℝ) * (Q ^ σ / P) ^ (-4 : ℝ) ≤
            P ^ (4 : ℕ) * ((2 : ℝ) ^ 101) ^ (4 : ℕ) * 5 * T ^ fExp := by
          have hT5 := large_values_terms_le σ T Q hσLower hσUpper hTOne hQ.le hEqLowQ hEqHighQ hSmall
          have hSelB := selected_block_large_value_terms_le σ (3 * T) Q M hQ (by positivity) hMNonneg hMUpper
          calc
            _ ≤ (M : ℝ) ^ (2 : ℕ) * (P ^ (2 : ℕ) * Q ^ (-2 * σ)) +
                (M : ℝ) ^ (18 / 5 : ℝ) * (P ^ (4 : ℕ) * Q ^ (-4 * σ)) +
                3 * T * (M : ℝ) ^ (12 / 5 : ℝ) * (P ^ (4 : ℕ) * Q ^ (-4 * σ)) := by gcongr
            _ ≤ (M : ℝ) ^ (2 : ℕ) * (P ^ (4 : ℕ) * Q ^ (-2 * σ)) +
                (M : ℝ) ^ (18 / 5 : ℝ) * (P ^ (4 : ℕ) * Q ^ (-4 * σ)) +
                3 * T * (M : ℝ) ^ (12 / 5 : ℝ) * (P ^ (4 : ℕ) * Q ^ (-4 * σ)) := by gcongr
            _ = P ^ (4 : ℕ) * ((M : ℝ) ^ (2 : ℕ) * Q ^ (-2 * σ) +
                (M : ℝ) ^ (18 / 5 : ℝ) * Q ^ (-4 * σ) +
                3 * T * (M : ℝ) ^ (12 / 5 : ℝ) * Q ^ (-4 * σ)) := by ring
            _ ≤ P ^ (4 : ℕ) * (((2 : ℝ) ^ 101) ^ (4 : ℕ) *
                (Q ^ (2 - 2 * σ) + Q ^ (18 / 5 - 4 * σ) + 3 * T * Q ^ (12 / 5 - 4 * σ))) :=
              mul_le_mul_of_nonneg_left hSelB (pow_nonneg hPPos.le 4)
            _ = (P ^ (4 : ℕ) * ((2 : ℝ) ^ 101) ^ (4 : ℕ)) *
                (Q ^ (2 - 2 * σ) + Q ^ (18 / 5 - 4 * σ) + 3 * T * Q ^ (12 / 5 - 4 * σ)) := by ring
            _ ≤ (P ^ (4 : ℕ) * ((2 : ℝ) ^ 101) ^ (4 : ℕ)) * (5 * T ^ fExp) :=
              mul_le_mul_of_nonneg_left hT5 (by positivity)
            _ = P ^ (4 : ℕ) * ((2 : ℝ) ^ 101) ^ (4 : ℕ) * 5 * T ^ fExp := by ring
        have hExtra : 0 ≤ CM * 6 * ((2 : ℝ) ^ 101) ^ (2 : ℕ) := by positivity
        rw [Real.rpow_add hTpos]
        calc
          (W'.card : ℝ) ≤ CG * (3 * T) ^ η *
              (P ^ (4 : ℕ) * ((2 : ℝ) ^ 101) ^ (4 : ℕ) * 5 * T ^ fExp) :=
            hGMNeg.trans (mul_le_mul_of_nonneg_left hRawTerms (by positivity))
          _ = (P ^ (4 : ℕ)) * (CG * 3 ^ η * ((2 : ℝ) ^ 101) ^ (4 : ℕ) * 5) * T ^ η * T ^ fExp := by
            rw [Real.mul_rpow (by norm_num) hTpos.le]; ring
          _ ≤ (lossConst * T ^ (ε / 10)) *
              (CG * 3 ^ η * ((2 : ℝ) ^ 101) ^ (4 : ℕ) * 5 + CM * 6 * ((2 : ℝ) ^ 101) ^ (2 : ℕ)) *
              T ^ η * T ^ fExp := by
            have hMid : (P ^ (4 : ℕ)) * (CG * 3 ^ η * ((2 : ℝ) ^ 101) ^ (4 : ℕ) * 5) ≤
                (lossConst * T ^ (ε / 10)) *
                  (CG * 3 ^ η * ((2 : ℝ) ^ 101) ^ (4 : ℕ) * 5 + CM * 6 * ((2 : ℝ) ^ 101) ^ (2 : ℕ)) :=
              mul_le_mul hLossNow (le_add_of_nonneg_right hExtra) (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hMid (by positivity)) (by positivity)
          _ = lossConst *
              (CG * 3 ^ η * ((2 : ℝ) ^ 101) ^ (4 : ℕ) * 5 + CM * 6 * ((2 : ℝ) ^ 101) ^ (2 : ℕ)) *
              (T ^ (ε / 10) * T ^ η) * T ^ fExp := by ring
      · have hLargeQ : T ^ α ≤ Q := (not_le.mp hSmall).le
        have hVPos : 0 < Q ^ σ / P := by positivity
        have hRaw := hHM M (3 * T) (Q ^ σ / P) W' b hMPos hThreeT hVPos hW'Sep hW'Base hThresh
        have hCoeffSum : ∑ n ∈ Finset.Ioc M (2 * M), ‖b n‖ ^ 2 ≤ (M : ℝ) := by
          calc
            ∑ n ∈ Finset.Ioc M (2 * M), ‖b n‖ ^ 2 ≤ ∑ _n ∈ Finset.Ioc M (2 * M), (1 : ℝ) :=
              Finset.sum_le_sum (fun n _ => by nlinarith [hbNorm n, norm_nonneg (b n)])
            _ = (M : ℝ) := by simp [Nat.card_Ioc]; omega
        have hMeanT := mean_value_terms_le σ T Q hσLower hσUpper hTOne hQ.le hEqHighQ hLargeQ
        have hBlockM := selected_block_mean_value_terms_le σ T Q M hQ hTpos.le hMNonneg hMUpper
        have hP24 : P ^ (2 : ℕ) ≤ P ^ (4 : ℕ) := pow_le_pow_right₀ hPOne (by norm_num)
        have hStepM : (W'.card : ℝ) ≤
            P ^ (4 : ℕ) * (CM * 6 * ((2 : ℝ) ^ 101) ^ (2 : ℕ)) * T ^ fExp := by
          calc
            (W'.card : ℝ) ≤ CM * (3 * T + (M : ℝ)) * (Q ^ σ / P) ^ (-2 : ℝ) *
                ∑ n ∈ Finset.Ioc M (2 * M), ‖b n‖ ^ 2 := hRaw
            _ ≤ CM * (3 * T + (M : ℝ)) * (P ^ (2 : ℕ) * Q ^ (-2 * σ)) * (M : ℝ) := by
              have h1 := mul_le_mul_of_nonneg_left hInv2 (show 0 ≤ CM * (3 * T + (M : ℝ)) by positivity)
              exact (mul_le_mul h1 hCoeffSum (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans_eq
                (by ring)
            _ = CM * (P ^ (2 : ℕ) * ((3 * T + (M : ℝ)) * (M : ℝ) * Q ^ (-2 * σ))) := by ring
            _ ≤ CM * (P ^ (4 : ℕ) * (3 * ((2 : ℝ) ^ 101) ^ (2 : ℕ) *
                (Q ^ (2 - 2 * σ) + T * Q ^ (1 - 2 * σ)))) := by
              apply mul_le_mul_of_nonneg_left _ hCM.le
              exact mul_le_mul hP24 hBlockM (by positivity) (pow_nonneg hPPos.le 4)
            _ = (CM * P ^ (4 : ℕ) * (3 * ((2 : ℝ) ^ 101) ^ (2 : ℕ))) *
                (Q ^ (2 - 2 * σ) + T * Q ^ (1 - 2 * σ)) := by ring
            _ ≤ (CM * P ^ (4 : ℕ) * (3 * ((2 : ℝ) ^ 101) ^ (2 : ℕ))) * (2 * T ^ fExp) :=
              mul_le_mul_of_nonneg_left hMeanT (by positivity)
            _ = P ^ (4 : ℕ) * (CM * 6 * ((2 : ℝ) ^ 101) ^ (2 : ℕ)) * T ^ fExp := by ring
        have hExtra : 0 ≤ CG * 3 ^ η * ((2 : ℝ) ^ 101) ^ (4 : ℕ) * 5 := by positivity
        have hEtaOne : 1 ≤ T ^ η := Real.one_le_rpow hTOne hη.le
        rw [Real.rpow_add hTpos]
        calc
          (W'.card : ℝ) ≤ P ^ (4 : ℕ) * (CM * 6 * ((2 : ℝ) ^ 101) ^ (2 : ℕ)) * T ^ fExp := hStepM
          _ ≤ (lossConst * T ^ (ε / 10)) *
              (CG * 3 ^ η * ((2 : ℝ) ^ 101) ^ (4 : ℕ) * 5 + CM * 6 * ((2 : ℝ) ^ 101) ^ (2 : ℕ)) *
              1 * T ^ fExp := by
            have hMid : P ^ (4 : ℕ) * (CM * 6 * ((2 : ℝ) ^ 101) ^ (2 : ℕ)) ≤
                (lossConst * T ^ (ε / 10)) *
                  (CG * 3 ^ η * ((2 : ℝ) ^ 101) ^ (4 : ℕ) * 5 + CM * 6 * ((2 : ℝ) ^ 101) ^ (2 : ℕ)) :=
              mul_le_mul hLossNow (le_add_of_nonneg_left hExtra) (by positivity) (by positivity)
            simpa only [mul_one] using mul_le_mul_of_nonneg_right hMid (by positivity)
          _ ≤ (lossConst * T ^ (ε / 10)) *
              (CG * 3 ^ η * ((2 : ℝ) ^ 101) ^ (4 : ℕ) * 5 + CM * 6 * ((2 : ℝ) ^ 101) ^ (2 : ℕ)) *
              T ^ η * T ^ fExp := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hEtaOne (by positivity)) (by positivity)
          _ = lossConst *
              (CG * 3 ^ η * ((2 : ℝ) ^ 101) ^ (4 : ℕ) * 5 + CM * 6 * ((2 : ℝ) ^ 101) ^ (2 : ℕ)) *
              (T ^ (ε / 10) * T ^ η) * T ^ fExp := by ring
    have hkReal101 : (k : ℝ) ≤ 101 := by exact_mod_cast hkUpper
    have hExpComb : η + (ε / 10 + η) ≤ ε := by dsimp [η]; linarith
    have hPowComb : T ^ η * T ^ (ε / 10 + η) ≤ T ^ ε := by
      rw [← Real.rpow_add hTpos]
      exact Real.rpow_le_rpow_of_exponent_le hTOne hExpComb
    calc
      _ ≤ CE * T ^ η * (W.card : ℝ) := hTypeCount
      _ ≤ CE * T ^ η * ((k : ℝ) * (W'.card : ℝ)) :=
        mul_le_mul_of_nonneg_left hWCard (by positivity)
      _ ≤ CE * T ^ η * (101 * (W'.card : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hkReal101 (Nat.cast_nonneg _)) (by positivity)
      _ ≤ CE * T ^ η * (101 * (lossConst *
          (CG * 3 ^ η * ((2 : ℝ) ^ 101) ^ (4 : ℕ) * 5 + CM * 6 * ((2 : ℝ) ^ 101) ^ (2 : ℕ)) *
          T ^ (ε / 10 + η) * T ^ fExp)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hBranch (by norm_num)) (by positivity)
      _ = totalConst * (T ^ η * T ^ (ε / 10 + η)) * T ^ fExp := by dsimp [totalConst]; ring
      _ ≤ totalConst * T ^ ε * T ^ fExp :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPowComb hTotalPos.le) (by positivity)
      _ = totalConst * T ^ (fExp + ε) := by
        rw [mul_assoc, ← Real.rpow_add hTpos, add_comm]

private theorem band_zeroCount_split (σ T : ℝ) (hT : 0 < T) :
    Complex.zeroCountOn riemannZeta
        {z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ T < z.im ∧ z.im ≤ 2 * T} =
      Complex.zeroCountOn riemannZeta
        {z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ T < z.im ∧ z.im ≤ 2 * T ∧
          ∃ j : ℕ, T ^ (1 / 100 : ℝ) ≤ (2 : ℝ) ^ j ∧
            (2 : ℝ) ^ j ≤ T ^ (1 / 2 : ℝ) * (Real.log T) ^ 2 ∧
            1 / (3 * Real.log T) ≤
              ‖∑ n ∈ Finset.Ioc ((2 : ℕ) ^ j) (2 * (2 : ℕ) ^ j),
                ((∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ 2 * T ^ (1 / 100 : ℝ)),
                  (ArithmeticFunction.moebius d : ℂ)) *
                  (Real.exp (-(n : ℝ) / T ^ (1 / 2 : ℝ)) : ℂ)) *
                (n : ℂ) ^ (-z)‖} +
      Complex.zeroCountOn riemannZeta
        {z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ T < z.im ∧ z.im ≤ 2 * T ∧
          ∀ j : ℕ, T ^ (1 / 100 : ℝ) ≤ (2 : ℝ) ^ j →
            (2 : ℝ) ^ j ≤ T ^ (1 / 2 : ℝ) * (Real.log T) ^ 2 →
            ‖∑ n ∈ Finset.Ioc ((2 : ℕ) ^ j) (2 * (2 : ℕ) ^ j),
              ((∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ 2 * T ^ (1 / 100 : ℝ)),
                (ArithmeticFunction.moebius d : ℂ)) *
                (Real.exp (-(n : ℝ) / T ^ (1 / 2 : ℝ)) : ℂ)) *
              (n : ℂ) ^ (-z)‖ < 1 / (3 * Real.log T)} := by
  let P : ℂ → Prop := fun z =>
    ∃ j : ℕ, T ^ (1 / 100 : ℝ) ≤ (2 : ℝ) ^ j ∧
      (2 : ℝ) ^ j ≤ T ^ (1 / 2 : ℝ) * (Real.log T) ^ 2 ∧
      1 / (3 * Real.log T) ≤
        ‖∑ n ∈ Finset.Ioc ((2 : ℕ) ^ j) (2 * (2 : ℕ) ^ j),
          ((∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ 2 * T ^ (1 / 100 : ℝ)),
            (ArithmeticFunction.moebius d : ℂ)) *
            (Real.exp (-(n : ℝ) / T ^ (1 / 2 : ℝ)) : ℂ)) *
          (n : ℂ) ^ (-z)‖
  let Q : ℂ → Prop := fun z =>
    ∀ j : ℕ, T ^ (1 / 100 : ℝ) ≤ (2 : ℝ) ^ j →
      (2 : ℝ) ^ j ≤ T ^ (1 / 2 : ℝ) * (Real.log T) ^ 2 →
      ‖∑ n ∈ Finset.Ioc ((2 : ℕ) ^ j) (2 * (2 : ℕ) ^ j),
        ((∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ 2 * T ^ (1 / 100 : ℝ)),
          (ArithmeticFunction.moebius d : ℂ)) *
          (Real.exp (-(n : ℝ) / T ^ (1 / 2 : ℝ)) : ℂ)) *
        (n : ℂ) ^ (-z)‖ < 1 / (3 * Real.log T)
  let C := {z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ T < z.im ∧ z.im ≤ 2 * T}
  let A := {z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ T < z.im ∧ z.im ≤ 2 * T ∧ P z}
  let B := {z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ T < z.im ∧ z.im ≤ 2 * T ∧ Q z}
  have hFinC : (C ∩ Function.support (analyticOrderNatAt riemannZeta)).Finite := by
    refine (DensityHypothesis.zetaZeroSet_finite σ (2 * T)).subset fun z hz => ?_
    have hzero : riemannZeta z = 0 := by
      by_contra hn; exact hz.2 (Complex.analyticOrderNatAt_eq_zero_of_ne_zero hn)
    exact ⟨hz.1.1, hz.1.2.1, hT.trans hz.1.2.2.1, hz.1.2.2.2, hzero⟩
  have hAC : A ⊆ C := fun z hz => ⟨hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.1⟩
  have hBC : B ⊆ C := fun z hz => ⟨hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.1⟩
  have hC : C = A ∪ B := by
    ext z
    constructor
    · intro hz
      by_cases hPz : P z
      · exact Or.inl ⟨hz.1, hz.2.1, hz.2.2.1, hz.2.2.2, hPz⟩
      · refine Or.inr ⟨hz.1, hz.2.1, hz.2.2.1, hz.2.2.2, ?_⟩
        intro j hj1 hj2
        exact lt_of_not_ge (fun hge => hPz ⟨j, hj1, hj2, hge⟩)
    · rintro (hz | hz)
      · exact hAC hz
      · exact hBC hz
  have hAB : Disjoint A B := Set.disjoint_left.mpr fun z ha hb => by
    rcases ha.2.2.2.2 with ⟨j, hj1, hj2, hjGe⟩
    exact (not_lt_of_ge hjGe) (hb.2.2.2.2 j hj1 hj2)
  change Complex.zeroCountOn riemannZeta C =
    Complex.zeroCountOn riemannZeta A + Complex.zeroCountOn riemannZeta B
  unfold Complex.zeroCountOn
  rw [hC, finsum_mem_union' hAB
    (hFinC.subset (Set.inter_subset_inter_left _ hAC))
    (hFinC.subset (Set.inter_subset_inter_left _ hBC))]

private theorem three_regime_assembly
    (hIngham : ∀ q : ℚ, 17 / 30 < q → q ≤ 7 / 10 → ∀ δ : ℝ, 0 < δ →
      ∃ C : ℝ, 0 < C ∧ ∃ K : ℕ, ∀ k ≥ K,
        (Complex.zeroCountOn riemannZeta
          {z : ℂ | (q : ℝ) ≤ z.re ∧ z.re ≤ 1 ∧
            (2 : ℝ) ^ k < z.im ∧ z.im ≤ (2 : ℝ) ^ (k + 1)} : ℝ) ≤
          C * ((2 : ℝ) ^ k) ^ (3 * (1 - (q : ℝ)) / (2 - (q : ℝ)) + δ))
    (hHuxley : ∀ q : ℚ, 4 / 5 ≤ q → q < 1 → ∀ δ : ℝ, 0 < δ →
      ∃ C : ℝ, 0 < C ∧ ∃ K : ℕ, ∀ k ≥ K,
        (Complex.zeroCountOn riemannZeta
          {z : ℂ | (q : ℝ) ≤ z.re ∧ z.re ≤ 1 ∧
            (2 : ℝ) ^ k < z.im ∧ z.im ≤ (2 : ℝ) ^ (k + 1)} : ℝ) ≤
          C * ((2 : ℝ) ^ k) ^ (3 * (1 - (q : ℝ)) / (3 * (q : ℝ) - 1) + δ))
    (hTypeIBand : ∀ (σ ε : ℝ), 7 / 10 ≤ σ → σ ≤ 4 / 5 → 0 < ε →
      ∃ C_I T_I : ℝ, 0 < C_I ∧ 1 ≤ T_I ∧ ∀ T ≥ T_I,
        (Complex.zeroCountOn riemannZeta
          {z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ T < z.im ∧ z.im ≤ 2 * T ∧
            ∃ j : ℕ, T ^ (1 / 100 : ℝ) ≤ (2 : ℝ) ^ j ∧
              (2 : ℝ) ^ j ≤ T ^ (1 / 2 : ℝ) * (Real.log T) ^ 2 ∧
              1 / (3 * Real.log T) ≤
                ‖∑ n ∈ Finset.Ioc ((2 : ℕ) ^ j) (2 * (2 : ℕ) ^ j),
                  ((∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ 2 * T ^ (1 / 100 : ℝ)),
                    (ArithmeticFunction.moebius d : ℂ)) *
                    (Real.exp (-(n : ℝ) / T ^ (1 / 2 : ℝ)) : ℂ)) *
                  (n : ℂ) ^ (-z)‖} : ℝ) ≤
          C_I * T ^ (15 * (1 - σ) / (3 + 5 * σ) + ε))
    (hResidual : ∀ q : ℚ, 7 / 10 < q → q < 4 / 5 → ∀ δ : ℝ, 0 < δ →
      ∃ C : ℝ, 0 < C ∧ ∃ K : ℕ, ∀ k ≥ K,
        (Complex.zeroCountOn riemannZeta
          {z : ℂ | (q : ℝ) ≤ z.re ∧ z.re ≤ 1 ∧
            (2 : ℝ) ^ k < z.im ∧ z.im ≤ (2 : ℝ) ^ (k + 1) ∧
            ∀ j : ℕ, ((2 : ℝ) ^ k) ^ (1 / 100 : ℝ) ≤ (2 : ℝ) ^ j →
              (2 : ℝ) ^ j ≤ ((2 : ℝ) ^ k) ^ (1 / 2 : ℝ) * (Real.log ((2 : ℝ) ^ k)) ^ 2 →
              ‖∑ n ∈ Finset.Ioc ((2 : ℕ) ^ j) (2 * (2 : ℕ) ^ j),
                ((∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ 2 * ((2 : ℝ) ^ k) ^ (1 / 100 : ℝ)),
                  (ArithmeticFunction.moebius d : ℂ)) *
                  (Real.exp (-(n : ℝ) / ((2 : ℝ) ^ k) ^ (1 / 2 : ℝ)) : ℂ)) *
                (n : ℂ) ^ (-z)‖ < 1 / (3 * Real.log ((2 : ℝ) ^ k))} : ℝ) ≤
          C * ((2 : ℝ) ^ k) ^ (2 - 2 * (q : ℝ) + δ)) :
    OMA.R_DensityHypothesis_guth_maynard_zero_density_R2.H2 := by
  intro q hqLow hqHigh δ hδ
  have hqRealLt1 : (q : ℝ) < 1 := by exact_mod_cast hqHigh
  have hOneSubNonneg : 0 ≤ 1 - (q : ℝ) := by linarith
  by_cases hLow : q ≤ 7 / 10
  · obtain ⟨C, hC, K, hK⟩ := hIngham q hqLow hLow δ hδ
    have hqLe : (q : ℝ) ≤ 7 / 10 := by simpa using (Rat.cast_le (K := ℝ)).mpr hLow
    have hExp : 3 * (1 - (q : ℝ)) / (2 - (q : ℝ)) + δ ≤ (30 / 13 : ℝ) * (1 - (q : ℝ)) + δ := by
      have hRatio : 3 / (2 - (q : ℝ)) ≤ (30 / 13 : ℝ) := (div_le_iff₀ (by linarith)).mpr (by linarith)
      have hMul := mul_le_mul_of_nonneg_right hRatio hOneSubNonneg
      linarith [show 3 * (1 - (q : ℝ)) / (2 - (q : ℝ)) = (3 / (2 - (q : ℝ))) * (1 - (q : ℝ)) by ring]
    refine ⟨C, hC, K, fun k hk => (hK k hk).trans ?_⟩
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) hExp) hC.le
  · by_cases hHigh : 4 / 5 ≤ q
    · obtain ⟨C, hC, K, hK⟩ := hHuxley q hHigh hqHigh δ hδ
      have hqGe : (4 / 5 : ℝ) ≤ (q : ℝ) := by simpa using (Rat.cast_le (K := ℝ)).mpr hHigh
      have hExp : 3 * (1 - (q : ℝ)) / (3 * (q : ℝ) - 1) + δ ≤ (30 / 13 : ℝ) * (1 - (q : ℝ)) + δ := by
        have hRatio : 3 / (3 * (q : ℝ) - 1) ≤ (30 / 13 : ℝ) :=
          (div_le_iff₀ (by linarith)).mpr (by linarith)
        have hMul := mul_le_mul_of_nonneg_right hRatio hOneSubNonneg
        linarith [show 3 * (1 - (q : ℝ)) / (3 * (q : ℝ) - 1) = (3 / (3 * (q : ℝ) - 1)) * (1 - (q : ℝ)) by ring]
      refine ⟨C, hC, K, fun k hk => (hK k hk).trans ?_⟩
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) hExp) hC.le
    · have hqGt710 : 7 / 10 < q := lt_of_not_ge hLow
      have hqLt45 : q < 4 / 5 := lt_of_not_ge hHigh
      have hσLow : (7 / 10 : ℝ) ≤ (q : ℝ) := by simpa using (Rat.cast_le (K := ℝ)).mpr hqGt710.le
      have hσHigh : (q : ℝ) ≤ 4 / 5 := by simpa using (Rat.cast_le (K := ℝ)).mpr hqLt45.le
      obtain ⟨C_I, T_I, hCI, _hTIOne, hBndI⟩ := hTypeIBand (q : ℝ) δ hσLow hσHigh hδ
      obtain ⟨K_I, hKI⟩ := pow_unbounded_of_one_lt T_I (by norm_num : (1 : ℝ) < 2)
      obtain ⟨C_R, hCR, K_R, hKR⟩ := hResidual q hqGt710 hqLt45 δ hδ
      have hExpI : 15 * (1 - (q : ℝ)) / (3 + 5 * (q : ℝ)) + δ ≤
          (30 / 13 : ℝ) * (1 - (q : ℝ)) + δ := by
        have hRatio : 15 / (3 + 5 * (q : ℝ)) ≤ (30 / 13 : ℝ) :=
          (div_le_iff₀ (by linarith)).mpr (by linarith)
        have hMul := mul_le_mul_of_nonneg_right hRatio hOneSubNonneg
        linarith [show 15 * (1 - (q : ℝ)) / (3 + 5 * (q : ℝ)) =
          (15 / (3 + 5 * (q : ℝ))) * (1 - (q : ℝ)) by ring]
      have hExpR : 2 - 2 * (q : ℝ) + δ ≤ (30 / 13 : ℝ) * (1 - (q : ℝ)) + δ := by linarith
      refine ⟨C_I + C_R, add_pos hCI hCR, max K_I K_R, ?_⟩
      intro k hk
      have hkI : K_I ≤ k := (le_max_left _ _).trans hk
      have hkR : K_R ≤ k := (le_max_right _ _).trans hk
      let T : ℝ := (2 : ℝ) ^ k
      have hTPos : 0 < T := by dsimp [T]; positivity
      have hTOne : 1 ≤ T := one_le_pow₀ (by norm_num)
      have hTGeTI : T_I ≤ T := hKI.le.trans (pow_le_pow_right₀ (by norm_num) hkI)
      have hTwoPowSucc : (2 : ℝ) ^ (k + 1) = 2 * T := by dsimp [T]; rw [pow_succ]; ring
      rw [hTwoPowSucc, band_zeroCount_split (q : ℝ) T hTPos, Nat.cast_add]
      have hPartI :
          (Complex.zeroCountOn riemannZeta
            {z : ℂ | (q : ℝ) ≤ z.re ∧ z.re ≤ 1 ∧ T < z.im ∧ z.im ≤ 2 * T ∧
              ∃ j : ℕ, T ^ (1 / 100 : ℝ) ≤ (2 : ℝ) ^ j ∧
                (2 : ℝ) ^ j ≤ T ^ (1 / 2 : ℝ) * (Real.log T) ^ 2 ∧
                1 / (3 * Real.log T) ≤
                  ‖∑ n ∈ Finset.Ioc ((2 : ℕ) ^ j) (2 * (2 : ℕ) ^ j),
                    ((∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ 2 * T ^ (1 / 100 : ℝ)),
                      (ArithmeticFunction.moebius d : ℂ)) *
                      (Real.exp (-(n : ℝ) / T ^ (1 / 2 : ℝ)) : ℂ)) *
                    (n : ℂ) ^ (-z)‖} : ℝ) ≤
            C_I * T ^ ((30 / 13 : ℝ) * (1 - (q : ℝ)) + δ) :=
        (hBndI T hTGeTI).trans
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hTOne hExpI) hCI.le)
      have hPartR :
          (Complex.zeroCountOn riemannZeta
            {z : ℂ | (q : ℝ) ≤ z.re ∧ z.re ≤ 1 ∧ T < z.im ∧ z.im ≤ 2 * T ∧
              ∀ j : ℕ, T ^ (1 / 100 : ℝ) ≤ (2 : ℝ) ^ j →
                (2 : ℝ) ^ j ≤ T ^ (1 / 2 : ℝ) * (Real.log T) ^ 2 →
                ‖∑ n ∈ Finset.Ioc ((2 : ℕ) ^ j) (2 * (2 : ℕ) ^ j),
                  ((∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ 2 * T ^ (1 / 100 : ℝ)),
                    (ArithmeticFunction.moebius d : ℂ)) *
                    (Real.exp (-(n : ℝ) / T ^ (1 / 2 : ℝ)) : ℂ)) *
                  (n : ℂ) ^ (-z)‖ < 1 / (3 * Real.log T)} : ℝ) ≤
            C_R * T ^ ((30 / 13 : ℝ) * (1 - (q : ℝ)) + δ) := by
        have hRawR := hKR k hkR
        rw [hTwoPowSucc] at hRawR
        exact hRawR.trans
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hTOne hExpR) hCR.le)
      calc
        _ ≤ C_I * T ^ ((30 / 13 : ℝ) * (1 - (q : ℝ)) + δ) +
            C_R * T ^ ((30 / 13 : ℝ) * (1 - (q : ℝ)) + δ) := add_le_add hPartI hPartR
        _ = (C_I + C_R) * T ^ ((30 / 13 : ℝ) * (1 - (q : ℝ)) + δ) := (add_mul _ _ _).symm
end

/-- Ingham's zero-density estimate on dyadic height bands for rational abscissae
`17/30 < q ≤ 7/10` (Ingham 1940): the number of zeros of `ζ(s)` with multiplicity
in `[q, 1] × (2^k, 2^(k+1)]` is bounded by `C * (2^k)^{3(1-q)/(2-q) + δ}`. -/
def H1 : Prop :=
  ∀ q : ℚ, 17 / 30 < q → q ≤ 7 / 10 → ∀ δ : ℝ, 0 < δ →
    ∃ C : ℝ, 0 < C ∧ ∃ K : ℕ, ∀ k ≥ K,
      (Complex.zeroCountOn riemannZeta
        {z : ℂ | (q : ℝ) ≤ z.re ∧ z.re ≤ 1 ∧
          (2 : ℝ) ^ k < z.im ∧ z.im ≤ (2 : ℝ) ^ (k + 1)} : ℝ) ≤
        C * ((2 : ℝ) ^ k) ^ (3 * (1 - (q : ℝ)) / (2 - (q : ℝ)) + δ)

/-- Huxley's zero-density estimate on dyadic height bands for rational abscissae
`4/5 ≤ q < 1` (Huxley 1972): the number of zeros of `ζ(s)` with multiplicity
in `[q, 1] × (2^k, 2^(k+1)]` is bounded by `C * (2^k)^{3(1-q)/(3q-1) + δ}`. -/
def H2 : Prop :=
  ∀ q : ℚ, 4 / 5 ≤ q → q < 1 → ∀ δ : ℝ, 0 < δ →
    ∃ C : ℝ, 0 < C ∧ ∃ K : ℕ, ∀ k ≥ K,
      (Complex.zeroCountOn riemannZeta
        {z : ℂ | (q : ℝ) ≤ z.re ∧ z.re ≤ 1 ∧
          (2 : ℝ) ^ k < z.im ∧ z.im ≤ (2 : ℝ) ^ (k + 1)} : ℝ) ≤
        C * ((2 : ℝ) ^ k) ^ (3 * (1 - (q : ℝ)) / (3 * (q : ℝ) - 1) + δ)

/-- Guth–Maynard large-values estimate for Dirichlet polynomials (Guth & Maynard
2024, Theorem 1.1): for any `1`-separated finite set `W ⊆ [0, T]` at which a
dyadic Dirichlet polynomial `∑_{N < n ≤ 2N} b_n n^{it}` with `‖b_n‖ ≤ 1` has
modulus at least `V`, `|W| ≤ C * T^ε * (N^2 V^{-2} + N^{18/5} V^{-4} + T N^{12/5} V^{-4})`. -/
def H3 : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ C T₀ : ℝ, 0 < C ∧ 1 ≤ T₀ ∧
      ∀ (N : ℕ) (V T : ℝ) (b : ℕ → ℂ) (W : Finset ℝ),
        0 < N → T₀ ≤ T → 0 < V →
        (∀ n, ‖b n‖ ≤ 1) →
        (∀ x ∈ W, ∀ y ∈ W, x ≠ y → 1 ≤ dist x y) →
        (∀ x ∈ W, 0 ≤ x ∧ x ≤ T) →
        (∀ t ∈ W, V ≤ ‖∑ n ∈ Finset.Ioc N (2 * N), b n * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖) →
        (W.card : ℝ) ≤ C * T ^ ε *
          ((N : ℝ) ^ (2 : ℕ) * V ^ (-2 : ℝ) +
            (N : ℝ) ^ (18 / 5 : ℝ) * V ^ (-4 : ℝ) +
            T * (N : ℝ) ^ (12 / 5 : ℝ) * V ^ (-4 : ℝ))

/-- Residual non-Type-I zero-density estimate in the central range `7/10 < q < 4/5`
(Guth & Maynard 2024, Section 13.1 & Appendix C): zeros in `[q, 1] × (2^k, 2^(k+1)]`
at which every admissible dyadic smoothed truncated Möbius detector polynomial is
smaller than `1 / (3 log(2^k))` satisfy the Type-II / twisted fourth-moment bound
`≤ C * (2^k)^{2 - 2q + δ}`. -/
def H4 : Prop :=
  ∀ q : ℚ, 7 / 10 < q → q < 4 / 5 → ∀ δ : ℝ, 0 < δ →
    ∃ C : ℝ, 0 < C ∧ ∃ K : ℕ, ∀ k ≥ K,
      (Complex.zeroCountOn riemannZeta
        {z : ℂ | (q : ℝ) ≤ z.re ∧ z.re ≤ 1 ∧
          (2 : ℝ) ^ k < z.im ∧ z.im ≤ (2 : ℝ) ^ (k + 1) ∧
          ∀ j : ℕ, ((2 : ℝ) ^ k) ^ (1 / 100 : ℝ) ≤ (2 : ℝ) ^ j →
            (2 : ℝ) ^ j ≤ ((2 : ℝ) ^ k) ^ (1 / 2 : ℝ) * (Real.log ((2 : ℝ) ^ k)) ^ 2 →
            ‖∑ n ∈ Finset.Ioc ((2 : ℕ) ^ j) (2 * (2 : ℕ) ^ j),
              ((∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ 2 * ((2 : ℝ) ^ k) ^ (1 / 100 : ℝ)),
                (ArithmeticFunction.moebius d : ℂ)) *
                (Real.exp (-(n : ℝ) / ((2 : ℝ) ^ k) ^ (1 / 2 : ℝ)) : ℂ)) *
              (n : ℂ) ^ (-z)‖ < 1 / (3 * Real.log ((2 : ℝ) ^ k))} : ℝ) ≤
        C * ((2 : ℝ) ^ k) ^ (2 - 2 * (q : ℝ) + δ)

theorem main : H1 → H2 → H3 → H4 → OMA.R_DensityHypothesis_guth_maynard_zero_density_R2.H2 := by
  intro h1 h2 h3 h4
  exact three_regime_assembly h1 h2
    (central_typeI_band_bound
      halasz_montgomery_bound
      norm_sourceDirichletPoly_conj
      norm_smoothed_moebius_le_divisors
      uniform_powCoeff_bound_up_to_101
      powered_dyadic_block_pigeonhole
      extract_separated_typeI_band
      h3)
    h4

end OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1
