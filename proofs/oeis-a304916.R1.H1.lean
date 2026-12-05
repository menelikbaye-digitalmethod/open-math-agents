import OMAReductions.R_oeis_a304916_R1
import Mathlib

/-!
# Large Prime-Square Divisor of Central Binomial Coefficients for n >= 2^1617 (oeis-a304916.R1.H1)

This file proves `OMA.R_oeis_a304916_R1.H1`: for every integer `n ≥ 2 ^ 1617`, there exists
a prime `p` with `n < p ^ 2` and `p ^ 2 ∣ n.centralBinom`.

The proof combines two elementary, unconditional components (no zeta function, sieves, or
explicit PNT):
1. An explicit reciprocal von Mangoldt exponential sum bound on `Finset.Ioc n.sqrt (2 * n).sqrt`
   via Kusmin-Landau, van der Corput second-difference bounds, Vaughan's identity at
   `U = V = 2 ^ (Nat.log 2 n / 10)`, and Weyl-van der Corput differencing on dyadic blocks.
2. The elementary four-scale Chebyshev von Mangoldt mass lower bound and two-frequency
   Kummer carry detector adapted from `reductions/oeis-a304916.R2.lean` in this repository
   (following Granville and Ramaré, Mathematika 43 (1996), 73-107).
-/

-- Credit: @carterleffen

namespace A304916ExpSum

open scoped ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius BigOperators
open Finset Real Complex

-- ### Section 1: Additive character `e(x) = exp(2πi x)` and cotangent identity

private noncomputable def e (x : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

private lemma e_norm (x : ℝ) : ‖e x‖ = 1 := by
  simpa [e] using Complex.norm_exp_ofReal_mul_I (2 * Real.pi * x)

private lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  simp only [e, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma e_neg (x : ℝ) : e (-x) = starRingEnd ℂ (e x) := by
  simp only [e, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

private lemma e_sub (x y : ℝ) : e (x - y) = e x * starRingEnd ℂ (e y) := by
  rw [sub_eq_add_neg, e_add, e_neg]

private lemma e_eq_exp_mul (h : ℝ) (k d : ℕ) :
    Complex.exp (((h * (2 * Real.pi * (k : ℝ) / (d : ℝ)) : ℝ) : ℂ) * Complex.I) =
      e (h * (k : ℝ) / (d : ℝ)) := by
  simp only [e]
  congr 1
  push_cast
  ring

private noncomputable def cotPi (x : ℝ) : ℝ :=
  Real.cos (Real.pi * x) / Real.sin (Real.pi * x)

private lemma cotPi_add_one (x : ℝ) : cotPi (x + 1) = cotPi x := by
  simp only [cotPi, mul_add, mul_one, Real.cos_add_pi, Real.sin_add_pi, neg_div_neg_eq]

private lemma cotPi_add_int (x : ℝ) (k : ℤ) : cotPi (x + (k : ℝ)) = cotPi x := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    push_cast
    rw [← add_assoc, cotPi_add_one]
    simpa using ih
  | pred n ih =>
    have h1 : cotPi (x - (n : ℝ) - 1 + 1) = cotPi (x - (n : ℝ) - 1) := cotPi_add_one _
    have h2 : x - (n : ℝ) - 1 + 1 = x - (n : ℝ) := by ring
    rw [h2] at h1
    push_cast
    rw [show x + (-(n : ℝ) - 1) = x - (n : ℝ) - 1 by ring, ← h1]
    simpa [sub_eq_add_neg] using ih

private lemma sin_pi_pos {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) : 0 < Real.sin (Real.pi * x) :=
  Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hx0)
    (by nlinarith [Real.pi_pos])

private lemma sin_pi_ge_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    2 * x ≤ Real.sin (Real.pi * x) := by
  have h := Real.mul_le_sin (mul_nonneg Real.pi_pos.le hx0) (by nlinarith [Real.pi_pos])
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have heq : 2 / Real.pi * (Real.pi * x) = 2 * x := by field_simp [hpi]
  linarith

private lemma cotPi_antitone {x y : ℝ} (hx0 : 0 < x) (hxy : x ≤ y) (hy1 : y < 1) :
    cotPi y ≤ cotPi x := by
  have hsx : 0 < Real.sin (Real.pi * x) := sin_pi_pos hx0 (lt_of_le_of_lt hxy hy1)
  have hsy : 0 < Real.sin (Real.pi * y) := sin_pi_pos (lt_of_lt_of_le hx0 hxy) hy1
  rw [cotPi, cotPi, div_le_div_iff₀ hsy hsx]
  have hsub : Real.sin (Real.pi * (y - x)) =
      Real.sin (Real.pi * y) * Real.cos (Real.pi * x) -
      Real.cos (Real.pi * y) * Real.sin (Real.pi * x) := by
    rw [mul_sub, Real.sin_sub]
  have hnn : 0 ≤ Real.sin (Real.pi * (y - x)) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hxy))
      (by nlinarith [Real.pi_pos])
  linarith

private lemma cotPi_one_sub (x : ℝ) : cotPi (1 - x) = -cotPi x := by
  simp only [cotPi, mul_sub, mul_one, Real.cos_pi_sub, Real.sin_pi_sub, neg_div]

private lemma abs_cotPi_le {x δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hxlo : δ ≤ x) (hxhi : x ≤ 1 - δ) : |cotPi x| ≤ 1 / (2 * δ) := by
  have hlo : -cotPi δ ≤ cotPi x := by
    rw [← cotPi_one_sub]
    exact cotPi_antitone (lt_of_lt_of_le hδ0 hxlo) hxhi (by linarith)
  have hhi : cotPi x ≤ cotPi δ :=
    cotPi_antitone hδ0 hxlo (by linarith)
  have hsin : 2 * δ ≤ Real.sin (Real.pi * δ) := sin_pi_ge_two_mul hδ0.le hδ1
  have hsin_pos : 0 < Real.sin (Real.pi * δ) := by linarith
  have hbound : cotPi δ ≤ 1 / (2 * δ) := by
    rw [cotPi, div_le_div_iff₀ hsin_pos (by positivity)]
    nlinarith [Real.cos_le_one (Real.pi * δ)]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma e_add_one_eq_neg_I_cotPi {θ : ℝ} (hsin : Real.sin (Real.pi * θ) ≠ 0) :
    e θ + 1 = -(Complex.I * ((cotPi θ : ℝ) : ℂ)) * (e θ - 1) := by
  have h2 : e θ = Complex.exp (((Real.pi * θ : ℝ) : ℂ) * Complex.I) *
      Complex.exp (((Real.pi * θ : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    simp only [e]
    congr 1
    push_cast
    ring
  set z := Complex.exp (((Real.pi * θ : ℝ) : ℂ) * Complex.I)
  set w := Complex.exp (-(((Real.pi * θ : ℝ) : ℂ) * Complex.I))
  have hzw : z * w = 1 := by
    simp only [z, w, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hz_add : z + w = 2 * ((Real.cos (Real.pi * θ) : ℝ) : ℂ) := by
    have hz : z = ((Real.cos (Real.pi * θ) : ℝ) : ℂ) + ((Real.sin (Real.pi * θ) : ℝ) : ℂ) * Complex.I := by
      dsimp only [z]; exact Complex.exp_ofReal_mul_I (Real.pi * θ)
    have hw : w = ((Real.cos (Real.pi * θ) : ℝ) : ℂ) - ((Real.sin (Real.pi * θ) : ℝ) : ℂ) * Complex.I := by
      dsimp only [w]
      rw [← neg_mul, ← Complex.ofReal_neg, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
      push_cast; ring
    rw [hz, hw]; ring
  have hz_sub : z - w = 2 * Complex.I * ((Real.sin (Real.pi * θ) : ℝ) : ℂ) := by
    have hz : z = ((Real.cos (Real.pi * θ) : ℝ) : ℂ) + ((Real.sin (Real.pi * θ) : ℝ) : ℂ) * Complex.I := by
      dsimp only [z]; exact Complex.exp_ofReal_mul_I (Real.pi * θ)
    have hw : w = ((Real.cos (Real.pi * θ) : ℝ) : ℂ) - ((Real.sin (Real.pi * θ) : ℝ) : ℂ) * Complex.I := by
      dsimp only [w]
      rw [← neg_mul, ← Complex.ofReal_neg, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
      push_cast; ring
    rw [hz, hw]; ring
  have he1 : e θ + 1 = z * (z + w) := by rw [h2, mul_add, hzw]
  have he2 : e θ - 1 = z * (z - w) := by rw [h2, mul_sub, hzw]
  rw [he1, he2, hz_add, hz_sub, cotPi, Complex.ofReal_div]
  have hsinC : ((Real.sin (Real.pi * θ) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin
  field_simp [hsinC]
  ring_nf
  simp [Complex.I_sq]

private lemma e_pair_eq_cotPi {u : ℕ → ℝ} {n : ℕ}
    (hsin : Real.sin (Real.pi * (u (n + 1) - u n)) ≠ 0) :
    e (u (n + 1)) + e (u n) =
      -(Complex.I * ((cotPi (u (n + 1) - u n) : ℝ) : ℂ)) * (e (u (n + 1)) - e (u n)) := by
  have hstep : e (u (n + 1)) = e (u (n + 1) - u n) * e (u n) := by
    rw [← e_add, sub_add_cancel]
  rw [hstep]
  calc
    e (u (n + 1) - u n) * e (u n) + e (u n)
        = (e (u (n + 1) - u n) + 1) * e (u n) := by ring
    _ = -(Complex.I * ((cotPi (u (n + 1) - u n) : ℝ) : ℂ)) *
          (e (u (n + 1) - u n) - 1) * e (u n) := by rw [e_add_one_eq_neg_I_cotPi hsin]
    _ = -(Complex.I * ((cotPi (u (n + 1) - u n) : ℝ) : ℂ)) *
          (e (u (n + 1) - u n) * e (u n) - e (u n)) := by ring

-- ### Section 2: Summation by parts and Kusmin-Landau inequality

private lemma abel_sum_diff (c : ℕ → ℝ) (f : ℕ → ℂ) {a b : ℕ} (hab : a < b) :
    ∑ n ∈ Ico a b, (c n : ℂ) * (f (n + 1) - f n) =
      (c (b - 1) : ℂ) * f b - (c a : ℂ) * f a -
        ∑ n ∈ Ico a (b - 1), ((c (n + 1) - c n : ℝ) : ℂ) * f (n + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hab
  induction k with
  | zero =>
    simp
    ring
  | succ k ih =>
    have h1 : a + (k + 1) + 1 - 1 = a + k + 1 := by omega
    have h2 : a + k + 1 - 1 = a + k := by omega
    rw [show a + (k + 1) + 1 = (a + k + 1) + 1 by omega,
      Finset.sum_Ico_succ_top (by omega : a ≤ a + k + 1), ih (by omega),
      show a + k + 1 + 1 - 1 = a + k + 1 by omega, h2,
      Finset.sum_Ico_succ_top (by omega : a ≤ a + k)]
    push_cast
    ring

private lemma sum_Ico_sub_telescope (c : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ n ∈ Ico a b, (c n - c (n + 1)) = c a - c b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show a + (k + 1) = (a + k) + 1 by omega,
      Finset.sum_Ico_succ_top (by omega : a ≤ a + k), ih (by omega)]
    ring

private lemma kusmin_landau {u : ℕ → ℝ} {a b : ℕ} (hab : a ≤ b) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) {k : ℤ}
    (hrange : ∀ n ∈ Ico a b, (k : ℝ) + δ ≤ u (n + 1) - u n ∧ u (n + 1) - u n ≤ (k : ℝ) + 1 - δ)
    (hmono : ∀ n ∈ Ico a (b - 1), u (n + 1) - u n ≤ u (n + 2) - u (n + 1)) :
    ‖∑ n ∈ Icc a b, e (u n)‖ ≤ 1 + 1 / δ := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp [e_norm]
    positivity
  · let c : ℕ → ℝ := fun n => cotPi (u (n + 1) - u n)
    have hshift : ∀ n ∈ Ico a b, δ ≤ (u (n + 1) - u n) - (k : ℝ) ∧
        (u (n + 1) - u n) - (k : ℝ) ≤ 1 - δ := by
      intro n hn
      have h := hrange n hn
      constructor <;> linarith
    have hc_eq : ∀ n ∈ Ico a b, c n = cotPi ((u (n + 1) - u n) - (k : ℝ)) := by
      intro n _
      dsimp only [c]
      rw [← cotPi_add_int ((u (n + 1) - u n) - (k : ℝ)) k, sub_add_cancel]
    have hsin : ∀ n ∈ Ico a b, Real.sin (Real.pi * (u (n + 1) - u n)) ≠ 0 := by
      intro n hn
      have hsh := hshift n hn
      have hpos : 0 < Real.sin (Real.pi * ((u (n + 1) - u n) - (k : ℝ))) :=
        sin_pi_pos (by linarith) (by linarith)
      intro hz
      have hper : Real.sin (Real.pi * ((u (n + 1) - u n) - (k : ℝ))) = 0 := by
        have hrew : Real.pi * ((u (n + 1) - u n) - (k : ℝ)) =
            Real.pi * (u (n + 1) - u n) + (-k : ℤ) * Real.pi := by push_cast; ring
        rw [hrew, Real.sin_add_int_mul_pi, hz]
        simp
      linarith
    have hc_bound : ∀ n ∈ Ico a b, |c n| ≤ 1 / (2 * δ) := by
      intro n hn
      rw [hc_eq n hn]
      exact abs_cotPi_le hδ0 hδ1 (hshift n hn).1 (hshift n hn).2
    have hc_anti : ∀ n ∈ Ico a (b - 1), c (n + 1) ≤ c n := by
      intro n hn
      have hn1 : n ∈ Ico a b := by
        simp only [mem_Ico] at hn ⊢; omega
      have hn2 : n + 1 ∈ Ico a b := by
        simp only [mem_Ico] at hn ⊢; omega
      rw [hc_eq n hn1, hc_eq (n + 1) hn2]
      have hm := hmono n hn
      exact cotPi_antitone (by linarith [(hshift n hn1).1]) (by linarith)
        (by linarith [(hshift (n + 1) hn2).2])
    have hdouble : (2 : ℂ) * ∑ n ∈ Icc a b, e (u n) =
        e (u a) + e (u b) + ∑ n ∈ Ico a b, (e (u (n + 1)) + e (u n)) := by
      have h1 : ∑ n ∈ Icc a b, e (u n) = (∑ n ∈ Ico a b, e (u n)) + e (u b) := by
        rw [← Finset.sum_Ico_add_eq_sum_Icc hab]
      have h2 : ∑ n ∈ Icc a b, e (u n) = e (u a) + ∑ n ∈ Ico a b, e (u (n + 1)) := by
        have hI : Icc a b = insert a (Ioc a b) := by
          ext x; simp only [mem_Icc, mem_insert, mem_Ioc]; omega
        rw [hI, Finset.sum_insert (by simp)]
        congr 1
        refine Finset.sum_bij (fun x _ => x - 1) ?_ ?_ ?_ ?_
        · intro x hx; simp only [mem_Ioc, mem_Ico] at hx ⊢; omega
        · intro x₁ hx₁ x₂ hx₂ heq; simp only [mem_Ioc] at hx₁ hx₂; omega
        · intro y hy
          refine ⟨y + 1, ?_, by omega⟩
          simp only [mem_Ico, mem_Ioc] at hy ⊢; omega
        · intro x hx; simp only [mem_Ioc] at hx; congr 2; omega
      rw [Finset.sum_add_distrib]
      linear_combination h1 + h2
    have hpair : ∑ n ∈ Ico a b, (e (u (n + 1)) + e (u n)) =
        -Complex.I * ∑ n ∈ Ico a b, (c n : ℂ) * (e (u (n + 1)) - e (u n)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [e_pair_eq_cotPi (hsin n hn)]
      dsimp only [c]
      ring
    rw [hpair, abel_sum_diff c (fun n => e (u n)) hlt] at hdouble
    have hnorm_double : ‖(2 : ℂ) * ∑ n ∈ Icc a b, e (u n)‖ ≤
        1 + 1 + (|c (b - 1)| + |c a| + ∑ n ∈ Ico a (b - 1), |c (n + 1) - c n|) := by
      rw [hdouble]
      have htr1 := norm_add_le (e (u a) + e (u b))
        (-Complex.I * ((c (b - 1) : ℂ) * e (u b) - (c a : ℂ) * e (u a) -
          ∑ n ∈ Ico a (b - 1), ((c (n + 1) - c n : ℝ) : ℂ) * e (u (n + 1))))
      have htr2 := norm_add_le (e (u a)) (e (u b))
      rw [e_norm, e_norm] at htr2
      have hnormI : ‖(-Complex.I : ℂ)‖ = 1 := by simp
      have hpart : ‖-Complex.I * ((c (b - 1) : ℂ) * e (u b) - (c a : ℂ) * e (u a) -
          ∑ n ∈ Ico a (b - 1), ((c (n + 1) - c n : ℝ) : ℂ) * e (u (n + 1)))‖ ≤
          |c (b - 1)| + |c a| + ∑ n ∈ Ico a (b - 1), |c (n + 1) - c n| := by
        rw [norm_mul, hnormI, one_mul]
        calc
          ‖(c (b - 1) : ℂ) * e (u b) - (c a : ℂ) * e (u a) -
              ∑ n ∈ Ico a (b - 1), ((c (n + 1) - c n : ℝ) : ℂ) * e (u (n + 1))‖
              ≤ ‖(c (b - 1) : ℂ) * e (u b) - (c a : ℂ) * e (u a)‖ +
                ‖∑ n ∈ Ico a (b - 1), ((c (n + 1) - c n : ℝ) : ℂ) * e (u (n + 1))‖ :=
            norm_sub_le _ _
          _ ≤ (‖(c (b - 1) : ℂ) * e (u b)‖ + ‖(c a : ℂ) * e (u a)‖) +
                ∑ n ∈ Ico a (b - 1), ‖((c (n + 1) - c n : ℝ) : ℂ) * e (u (n + 1))‖ := by
            gcongr
            · exact norm_sub_le _ _
            · exact norm_sum_le _ _
          _ = |c (b - 1)| + |c a| + ∑ n ∈ Ico a (b - 1), |c (n + 1) - c n| := by
            simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, e_norm, mul_one]
      linarith
    have htele : ∑ n ∈ Ico a (b - 1), |c (n + 1) - c n| = c a - c (b - 1) := by
      have hcongr : ∑ n ∈ Ico a (b - 1), |c (n + 1) - c n| =
          ∑ n ∈ Ico a (b - 1), (c n - c (n + 1)) := by
        refine Finset.sum_congr rfl fun n hn => ?_
        have hle := hc_anti n hn
        rw [abs_of_nonpos (sub_nonpos.mpr hle)]
        ring
      rw [hcongr, sum_Ico_sub_telescope c (by omega)]
    have ha_mem : a ∈ Ico a b := by simp [hlt]
    have hb_mem : b - 1 ∈ Ico a b := by simp; omega
    have hca := hc_bound a ha_mem
    have hcb := hc_bound (b - 1) hb_mem
    have hca_le : c a ≤ 1 / (2 * δ) := (abs_le.mp hca).2
    have hcb_ge : -(1 / (2 * δ)) ≤ c (b - 1) := (abs_le.mp hcb).1
    have hnorm2 : ‖(2 : ℂ) * ∑ n ∈ Icc a b, e (u n)‖ = 2 * ‖∑ n ∈ Icc a b, e (u n)‖ := by
      rw [norm_mul]; simp
    have h4 : 4 * (1 / (2 * δ)) = 2 / δ := by ring
    have h2d : 2 * (1 / δ) = 2 / δ := by ring
    linarith

-- ### Section 3: Van der Corput second-difference test and reciprocal phase bound

private lemma diff_step_lower {θ : ℕ → ℝ} {a b : ℕ} {lam : ℝ}
    (hstep : ∀ n ∈ Ico a (b - 1), lam ≤ θ (n + 1) - θ n)
    {x y : ℕ} (hx : a ≤ x) (hxy : x ≤ y) (hy : y < b) :
    ((y - x : ℕ) : ℝ) * lam ≤ θ y - θ x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hxy
  induction k with
  | zero => simp
  | succ k ih =>
    have hk : x + k ∈ Ico a (b - 1) := by simp only [mem_Ico]; omega
    have h1 := hstep (x + k) hk
    have h2 := ih (by omega) (by omega)
    have hsub1 : x + (k + 1) - x = (x + k - x) + 1 := by omega
    rw [hsub1, show x + (k + 1) = x + k + 1 by omega, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    linarith

private lemma card_filter_theta_le {θ : ℕ → ℝ} {a b : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (hstep : ∀ n ∈ Ico a (b - 1), lam ≤ θ (n + 1) - θ n)
    {lo hi : ℝ} (hlo : lo ≤ hi) (s : Finset ℕ) (hs : s ⊆ Ico a b)
    (hval : ∀ n ∈ s, lo ≤ θ n ∧ θ n ≤ hi) :
    (s.card : ℝ) ≤ (hi - lo) / lam + 1 := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
    positivity
  · let m := s.min' hne
    let M := s.max' hne
    have hm_mem : m ∈ s := s.min'_mem hne
    have hM_mem : M ∈ s := s.max'_mem hne
    have hm_Ico := mem_Ico.mp (hs hm_mem)
    have hM_Ico := mem_Ico.mp (hs hM_mem)
    have hmM : m ≤ M := s.min'_le M hM_mem
    have hsub : s ⊆ Icc m M := fun n hn =>
      mem_Icc.mpr ⟨s.min'_le n hn, s.le_max' n hn⟩
    have hcard : s.card ≤ M - m + 1 := by
      calc s.card ≤ (Icc m M).card := Finset.card_le_card hsub
        _ = M - m + 1 := by rw [Nat.card_Icc]; omega
    have hdiff := diff_step_lower hstep hm_Ico.1 hmM hM_Ico.2
    have hbound : ((M - m : ℕ) : ℝ) * lam ≤ hi - lo := by
      linarith [(hval m hm_mem).1, (hval M hM_mem).2]
    have hdiv : ((M - m : ℕ) : ℝ) ≤ (hi - lo) / lam :=
      (le_div_iff₀ hlam).mpr hbound
    have hcardR : (s.card : ℝ) ≤ ((M - m : ℕ) : ℝ) + 1 := by exact_mod_cast hcard
    linarith

private lemma vdc_second_diff {u : ℕ → ℝ} {a b : ℕ} (hab : a < b) {lam : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1 / 4)
    (hstep : ∀ n ∈ Ico a (b - 1), lam ≤ (u (n + 2) - u (n + 1)) - (u (n + 1) - u n)) :
    ‖∑ n ∈ Ico a b, e (u n)‖ ≤
      (((u b - u (b - 1)) - (u (a + 1) - u a)) + 2) * (5 / Real.sqrt lam) := by
  let θ : ℕ → ℝ := fun n => u (n + 1) - u n
  have hθstep : ∀ n ∈ Ico a (b - 1), lam ≤ θ (n + 1) - θ n := hstep
  have hθmono : ∀ {x y : ℕ}, a ≤ x → x ≤ y → y < b → θ x ≤ θ y := by
    intro x y hx hxy hy
    have h := diff_step_lower hθstep hx hxy hy
    have hnn : 0 ≤ ((y - x : ℕ) : ℝ) * lam := by positivity
    linarith
  let δ : ℝ := Real.sqrt lam
  have hδ0 : 0 < δ := Real.sqrt_pos.mpr hlam0
  have hδ1 : δ ≤ 1 / 2 := by
    rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by norm_num]
    exact Real.sqrt_le_sqrt hlam1
  have hδsq : δ * δ = lam := Real.mul_self_sqrt hlam0.le
  have hdivδ : δ / lam = 1 / δ := by
    field_simp [hδ0.ne', hlam0.ne']
    linarith
  let K : Finset ℤ := Finset.Icc ⌊θ a⌋ ⌊θ (b - 1)⌋
  have hmaps : ∀ n ∈ Ico a b, ⌊θ n⌋ ∈ K := by
    intro n hn
    rw [mem_Ico] at hn
    rw [mem_Icc]
    exact ⟨Int.floor_mono (hθmono le_rfl hn.1 (by omega)),
      Int.floor_mono (hθmono (by omega) (by omega) (by omega))⟩
  have hpart : ∑ n ∈ Ico a b, e (u n) =
      ∑ k ∈ K, ∑ n ∈ (Ico a b).filter (fun n => ⌊θ n⌋ = k), e (u n) := by
    exact (Finset.sum_fiberwise_of_maps_to hmaps _).symm
  have hper_k : ∀ k ∈ K,
      ‖∑ n ∈ (Ico a b).filter (fun n => ⌊θ n⌋ = k), e (u n)‖ ≤ 5 / δ := by
    intro k _
    let Sk := (Ico a b).filter (fun n => ⌊θ n⌋ = k)
    let Sleft := Sk.filter (fun n => θ n < (k : ℝ) + δ)
    let Smid := Sk.filter (fun n => (k : ℝ) + δ ≤ θ n ∧ θ n ≤ (k : ℝ) + 1 - δ)
    let Sright := Sk.filter (fun n => (k : ℝ) + 1 - δ < θ n)
    have hsplit : ∑ n ∈ Sk, e (u n) =
        (∑ n ∈ Sleft, e (u n)) + (∑ n ∈ Smid, e (u n)) + (∑ n ∈ Sright, e (u n)) := by
      have hunion : Sk = (Sleft ∪ Smid) ∪ Sright := by
        ext n
        simp only [Sleft, Smid, Sright, mem_union, mem_filter]
        constructor
        · intro hn
          by_cases h1 : θ n < (k : ℝ) + δ
          · exact Or.inl (Or.inl ⟨hn, h1⟩)
          · by_cases h2 : θ n ≤ (k : ℝ) + 1 - δ
            · exact Or.inl (Or.inr ⟨hn, not_lt.mp h1, h2⟩)
            · exact Or.inr ⟨hn, not_le.mp h2⟩
        · rintro ((⟨hn, _⟩ | ⟨hn, _⟩) | ⟨hn, _⟩) <;> exact hn
      have hd1 : Disjoint Sleft Smid := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by linarith
      have hd2 : Disjoint (Sleft ∪ Smid) Sright := by
        rw [Finset.disjoint_union_left]
        refine ⟨Finset.disjoint_filter.mpr fun _ _ h1 h2 => by linarith,
          Finset.disjoint_filter.mpr fun _ _ h1 h2 => by linarith⟩
      rw [hunion, Finset.sum_union hd2, Finset.sum_union hd1]
    have hleft : ‖∑ n ∈ Sleft, e (u n)‖ ≤ 1 / δ + 1 := by
      calc ‖∑ n ∈ Sleft, e (u n)‖
          ≤ ∑ n ∈ Sleft, ‖e (u n)‖ := norm_sum_le _ _
        _ = (Sleft.card : ℝ) := by simp [e_norm]
        _ ≤ (((k : ℝ) + δ) - (k : ℝ)) / lam + 1 := by
          apply card_filter_theta_le hlam0 hθstep (by linarith) Sleft
          · exact (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
          · intro n hn
            simp only [Sleft, Sk, mem_filter] at hn
            exact ⟨by rw [← hn.1.2]; exact Int.floor_le (θ n), hn.2.le⟩
        _ = 1 / δ + 1 := by rw [add_sub_cancel_left, hdivδ]
    have hright : ‖∑ n ∈ Sright, e (u n)‖ ≤ 1 / δ + 1 := by
      calc ‖∑ n ∈ Sright, e (u n)‖
          ≤ ∑ n ∈ Sright, ‖e (u n)‖ := norm_sum_le _ _
        _ = (Sright.card : ℝ) := by simp [e_norm]
        _ ≤ (((k : ℝ) + 1) - ((k : ℝ) + 1 - δ)) / lam + 1 := by
          apply card_filter_theta_le hlam0 hθstep (by linarith) Sright
          · exact (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
          · intro n hn
            simp only [Sright, Sk, mem_filter] at hn
            have hlt : θ n < (k : ℝ) + 1 := by
              rw [← hn.1.2]; exact Int.lt_floor_add_one (θ n)
            exact ⟨hn.2.le, hlt.le⟩
        _ = 1 / δ + 1 := by rw [show (k : ℝ) + 1 - ((k : ℝ) + 1 - δ) = δ by ring, hdivδ]
    have hmid : ‖∑ n ∈ Smid, e (u n)‖ ≤ 2 + 1 / δ := by
      rcases Smid.eq_empty_or_nonempty with hempty | hne
      · rw [hempty, Finset.sum_empty, norm_zero]
        positivity
      · let p := Smid.min' hne
        let q := Smid.max' hne
        have hp_mem : p ∈ Smid := Smid.min'_mem hne
        have hq_mem : q ∈ Smid := Smid.max'_mem hne
        have hp_flt := mem_filter.mp hp_mem
        have hq_flt := mem_filter.mp hq_mem
        have hp_Ico := mem_Ico.mp (mem_filter.mp hp_flt.1).1
        have hq_Ico := mem_Ico.mp (mem_filter.mp hq_flt.1).1
        have hpq : p ≤ q := Smid.min'_le q hq_mem
        have hSmid_eq : Smid = Icc p q := by
          ext n
          constructor
          · intro hn
            exact mem_Icc.mpr ⟨Smid.min'_le n hn, Smid.le_max' n hn⟩
          · intro hn
            rw [mem_Icc] at hn
            have hn_Ico : n ∈ Ico a b := mem_Ico.mpr ⟨le_trans hp_Ico.1 hn.1, lt_of_le_of_lt hn.2 hq_Ico.2⟩
            have hθlo : (k : ℝ) + δ ≤ θ n :=
              le_trans hp_flt.2.1 (hθmono hp_Ico.1 hn.1 (lt_of_le_of_lt hn.2 hq_Ico.2))
            have hθhi : θ n ≤ (k : ℝ) + 1 - δ :=
              le_trans (hθmono (le_trans hp_Ico.1 hn.1) hn.2 hq_Ico.2) hq_flt.2.2
            have hfl : ⌊θ n⌋ = k := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
            simp only [Smid, Sk, mem_filter]
            exact ⟨⟨hn_Ico, hfl⟩, hθlo, hθhi⟩
        rw [hSmid_eq]
        have hkl : ‖∑ n ∈ Icc p (q + 1), e (u n)‖ ≤ 1 + 1 / δ := by
          apply kusmin_landau (by omega : p ≤ q + 1) hδ0 hδ1 (k := k)
          · intro n hn
            rw [mem_Ico] at hn
            have hn_mem : n ∈ Smid := by rw [hSmid_eq, mem_Icc]; omega
            exact (mem_filter.mp hn_mem).2
          · intro n hn
            rw [mem_Ico] at hn
            exact hθmono (by omega) (by omega) (by omega)
        have hsplit1 : ∑ n ∈ Icc p (q + 1), e (u n) =
            (∑ n ∈ Icc p q, e (u n)) + e (u (q + 1)) := by
          rw [show Icc p (q + 1) = insert (q + 1) (Icc p q) by
            ext x; simp only [mem_Icc, mem_insert]; omega]
          rw [Finset.sum_insert (by simp), add_comm]
        have htri : ‖∑ n ∈ Icc p q, e (u n)‖ ≤
            ‖∑ n ∈ Icc p (q + 1), e (u n)‖ + ‖e (u (q + 1))‖ := by
          have heq : ∑ n ∈ Icc p q, e (u n) =
              (∑ n ∈ Icc p (q + 1), e (u n)) - e (u (q + 1)) := by rw [hsplit1]; ring
          rw [heq]
          exact norm_sub_le _ _
        rw [e_norm] at htri
        linarith
    have h4le : (4 : ℝ) ≤ 2 / δ := by
      rw [le_div_iff₀ hδ0]
      linarith
    have h5d : 1 / δ + 1 / δ + 1 / δ + 2 / δ = 5 / δ := by ring
    have htr_sk : ‖∑ n ∈ Sk, e (u n)‖ ≤
        ‖∑ n ∈ Sleft, e (u n)‖ + ‖∑ n ∈ Smid, e (u n)‖ + ‖∑ n ∈ Sright, e (u n)‖ := by
      rw [hsplit]
      have h1 := norm_add_le ((∑ n ∈ Sleft, e (u n)) + (∑ n ∈ Smid, e (u n))) (∑ n ∈ Sright, e (u n))
      have h2 := norm_add_le (∑ n ∈ Sleft, e (u n)) (∑ n ∈ Smid, e (u n))
      linarith
    linarith
  have hKcard : (K.card : ℝ) ≤ (θ (b - 1) - θ a) + 2 := by
    have hfl_le : ⌊θ a⌋ ≤ ⌊θ (b - 1)⌋ :=
      Int.floor_mono (hθmono le_rfl (by omega) (by omega))
    have hc : (K.card : ℤ) = ⌊θ (b - 1)⌋ + 1 - ⌊θ a⌋ := by
      dsimp only [K]
      rw [Int.card_Icc]
      omega
    have hcR : (K.card : ℝ) = (⌊θ (b - 1)⌋ : ℝ) + 1 - (⌊θ a⌋ : ℝ) := by exact_mod_cast hc
    have h1 : (⌊θ (b - 1)⌋ : ℝ) ≤ θ (b - 1) := Int.floor_le _
    have h2 : θ a - 1 < (⌊θ a⌋ : ℝ) := Int.sub_one_lt_floor _
    linarith
  have hθb : θ (b - 1) = u b - u (b - 1) := by
    dsimp only [θ]
    rw [Nat.sub_add_cancel (by omega : 1 ≤ b)]
  calc ‖∑ n ∈ Ico a b, e (u n)‖
      ≤ ∑ k ∈ K, ‖∑ n ∈ (Ico a b).filter (fun n => ⌊θ n⌋ = k), e (u n)‖ := by
        rw [hpart]; exact norm_sum_le _ _
    _ ≤ ∑ _k ∈ K, (5 / δ) := Finset.sum_le_sum hper_k
    _ = (K.card : ℝ) * (5 / δ) := by simp
    _ ≤ ((θ (b - 1) - θ a) + 2) * (5 / δ) :=
        mul_le_mul_of_nonneg_right hKcard (by positivity)
    _ = (((u b - u (b - 1)) - (u (a + 1) - u a)) + 2) * (5 / Real.sqrt lam) := by
        rw [hθb]

private lemma reciprocal_second_diff (α : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    (α / ((n + 2 : ℕ) : ℝ) - α / ((n + 1 : ℕ) : ℝ)) -
      (α / ((n + 1 : ℕ) : ℝ) - α / (n : ℝ)) =
      2 * α / ((n : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
  push_cast
  field_simp [hn0, hn1, hn2]
  ring

private lemma reciprocal_exp_sum_bound {α : ℝ} (hα : 0 < α) {a b : ℕ}
    (ha : 1 ≤ a) (hab : a ≤ b) :
    ‖∑ n ∈ Finset.Icc a b, e (α / (n : ℝ))‖ ≤
      5 * Real.sqrt (α * (b : ℝ) * ((b : ℝ) + 1) * ((b : ℝ) + 2) / 2) / (a : ℝ) ^ 2 +
        11 * Real.sqrt ((b : ℝ) * ((b : ℝ) + 1) * ((b : ℝ) + 2) / (2 * α)) := by
  set B3 : ℝ := (b : ℝ) * ((b : ℝ) + 1) * ((b : ℝ) + 2)
  have haR : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have habR : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
  have ha0 : (0 : ℝ) < (a : ℝ) := by linarith
  have hb0 : (0 : ℝ) < (b : ℝ) := by linarith
  have hB3_pos : 0 < B3 := by dsimp [B3]; positivity
  have hB3_ge : (b : ℝ) ^ 3 ≤ B3 := by
    dsimp [B3]; nlinarith
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp only [Finset.Icc_self, Finset.sum_singleton, e_norm]
    have hprod : (5 * Real.sqrt (α * B3 / 2) / (a : ℝ) ^ 2) *
        (11 * Real.sqrt (B3 / (2 * α))) =
        55 * (B3 / (2 * (a : ℝ) ^ 2)) := by
      have hsq : Real.sqrt (α * B3 / 2) * Real.sqrt (B3 / (2 * α)) = B3 / 2 := by
        rw [← Real.sqrt_mul (by positivity)]
        have heq : α * B3 / 2 * (B3 / (2 * α)) = (B3 / 2) ^ 2 := by field_simp [hα.ne']
        rw [heq, Real.sqrt_sq (by positivity)]
      calc
        (5 * Real.sqrt (α * B3 / 2) / (a : ℝ) ^ 2) * (11 * Real.sqrt (B3 / (2 * α)))
            = 55 * (Real.sqrt (α * B3 / 2) * Real.sqrt (B3 / (2 * α))) / (a : ℝ) ^ 2 := by ring
        _ = 55 * (B3 / 2) / (a : ℝ) ^ 2 := by rw [hsq]
        _ = 55 * (B3 / (2 * (a : ℝ) ^ 2)) := by ring
    have hB3a : (a : ℝ) ^ 2 ≤ B3 := by dsimp [B3]; nlinarith
    have hge1 : (1 : ℝ) ≤ 55 * (B3 / (2 * (a : ℝ) ^ 2)) := by
      have h1 : (1 : ℝ) ≤ B3 / (a : ℝ) ^ 2 := (one_le_div (by positivity)).mpr hB3a
      have h2 : B3 / (2 * (a : ℝ) ^ 2) = (B3 / (a : ℝ) ^ 2) / 2 := by ring
      linarith
    have hsum_ge : 1 ≤ 5 * Real.sqrt (α * B3 / 2) / (a : ℝ) ^ 2 +
        11 * Real.sqrt (B3 / (2 * α)) := by
      set x := 5 * Real.sqrt (α * B3 / 2) / (a : ℝ) ^ 2
      set y := 11 * Real.sqrt (B3 / (2 * α))
      have hx : 0 ≤ x := by positivity
      have hy : 0 ≤ y := by positivity
      nlinarith [sq_nonneg (x - y)]
    simpa only [B3, mul_assoc] using hsum_ge
  · set lam : ℝ := 2 * α / B3
    have hlam0 : 0 < lam := by positivity
    by_cases hbig : 1 / 4 < lam
    · have htriv : ‖∑ n ∈ Icc a b, e (α / (n : ℝ))‖ ≤ (b : ℝ) := by
        calc ‖∑ n ∈ Icc a b, e (α / (n : ℝ))‖
            ≤ ∑ n ∈ Icc a b, ‖e (α / (n : ℝ))‖ := norm_sum_le _ _
          _ = ((Icc a b).card : ℝ) := by simp [e_norm]
          _ ≤ (b : ℝ) := by
            rw [Nat.card_Icc]
            exact_mod_cast (show b + 1 - a ≤ b by omega)
      have hα_ge : B3 / 8 < α := by
        dsimp [lam] at hbig
        rw [div_lt_div_iff₀ (by norm_num) hB3_pos] at hbig
        linarith
      have hsq : B3 / 4 ≤ Real.sqrt (α * B3 / 2) := by
        rw [Real.le_sqrt (by positivity) (by positivity)]
        nlinarith
      have hmain : (b : ℝ) ≤ 5 * Real.sqrt (α * B3 / 2) / (a : ℝ) ^ 2 := by
        rw [le_div_iff₀ (by positivity)]
        have hab2 : (a : ℝ) ^ 2 ≤ (b : ℝ) ^ 2 := by nlinarith
        have hba : (b : ℝ) * (a : ℝ) ^ 2 ≤ (b : ℝ) ^ 3 := by nlinarith
        nlinarith
      have h2nd : 0 ≤ 11 * Real.sqrt (B3 / (2 * α)) := by positivity
      have hres : ‖∑ n ∈ Icc a b, e (α / (n : ℝ))‖ ≤
          5 * Real.sqrt (α * B3 / 2) / (a : ℝ) ^ 2 + 11 * Real.sqrt (B3 / (2 * α)) := by
        linarith
      simpa only [B3, mul_assoc] using hres
    · push Not at hbig
      have hstep : ∀ n ∈ Ico a (b - 1),
          lam ≤ (α / ((n + 2 : ℕ) : ℝ) - α / ((n + 1 : ℕ) : ℝ)) -
            (α / ((n + 1 : ℕ) : ℝ) - α / (n : ℝ)) := by
        intro n hn
        rw [mem_Ico] at hn
        rw [reciprocal_second_diff α n (by omega)]
        dsimp only [lam, B3]
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
        have hnb : (n : ℝ) ≤ (b : ℝ) := by exact_mod_cast (show n ≤ b by omega)
        have hden : (n : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + 2) ≤
            (b : ℝ) * ((b : ℝ) + 1) * ((b : ℝ) + 2) := by
          have h1 : (n : ℝ) ≤ (b : ℝ) := hnb
          have h2 : (n : ℝ) + 1 ≤ (b : ℝ) + 1 := by linarith
          have h3 : (n : ℝ) + 2 ≤ (b : ℝ) + 2 := by linarith
          gcongr
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      have hvdc := vdc_second_diff (u := fun n => α / (n : ℝ)) hlt hlam0 hbig hstep
      have hsplit : ∑ n ∈ Icc a b, e (α / (n : ℝ)) =
          (∑ n ∈ Ico a b, e (α / (n : ℝ))) + e (α / (b : ℝ)) := by
        rw [← Finset.sum_Ico_add_eq_sum_Icc hab]
      have htri : ‖∑ n ∈ Icc a b, e (α / (n : ℝ))‖ ≤
          ‖∑ n ∈ Ico a b, e (α / (n : ℝ))‖ + 1 := by
        rw [hsplit]
        exact (norm_add_le _ _).trans (by rw [e_norm])
      have hvar : (α / (b : ℝ) - α / ((b - 1 : ℕ) : ℝ)) -
          (α / ((a + 1 : ℕ) : ℝ) - α / (a : ℝ)) ≤ α / (a : ℝ) ^ 2 := by
        have hb1 : (b - 1 : ℕ) < b := by omega
        have hb1pos : (0 : ℝ) < ((b - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < b - 1 by omega)
        have hfirst : α / (b : ℝ) - α / ((b - 1 : ℕ) : ℝ) ≤ 0 := by
          have : α / (b : ℝ) ≤ α / ((b - 1 : ℕ) : ℝ) :=
            div_le_div_of_nonneg_left hα.le hb1pos (by exact_mod_cast hb1.le)
          linarith
        have hsecond : α / (a : ℝ) - α / ((a + 1 : ℕ) : ℝ) ≤ α / (a : ℝ) ^ 2 := by
          have ha0 : (a : ℝ) ≠ 0 := by positivity
          have ha1 : (a : ℝ) + 1 ≠ 0 := by positivity
          have heq : α / (a : ℝ) - α / ((a + 1 : ℕ) : ℝ) = α / ((a : ℝ) * ((a : ℝ) + 1)) := by
            push_cast; field_simp [ha0, ha1]; ring
          rw [heq]
          exact div_le_div_of_nonneg_left hα.le (by positivity) (by nlinarith)
        linarith
      have hsqrt_inv : 1 / Real.sqrt lam = Real.sqrt (B3 / (2 * α)) := by
        dsimp only [lam]
        rw [Real.sqrt_div (by positivity), one_div_div, ← Real.sqrt_div (by positivity)]
      have h1le : (1 : ℝ) ≤ 1 / Real.sqrt lam := by
        rw [one_le_div (Real.sqrt_pos.mpr hlam0)]
        have : Real.sqrt lam ≤ Real.sqrt (1 / 4) := Real.sqrt_le_sqrt hbig
        have h14 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by norm_num
        linarith
      have hterm1 : (α / (a : ℝ) ^ 2) * (5 / Real.sqrt lam) =
          5 * Real.sqrt (α * B3 / 2) / (a : ℝ) ^ 2 := by
        rw [show (5 : ℝ) / Real.sqrt lam = 5 * (1 / Real.sqrt lam) by ring, hsqrt_inv]
        have hsq : α * Real.sqrt (B3 / (2 * α)) = Real.sqrt (α * B3 / 2) := by
          calc α * Real.sqrt (B3 / (2 * α))
              = Real.sqrt (α ^ 2) * Real.sqrt (B3 / (2 * α)) := by rw [Real.sqrt_sq hα.le]
            _ = Real.sqrt (α ^ 2 * (B3 / (2 * α))) := (Real.sqrt_mul (sq_nonneg α) _).symm
            _ = Real.sqrt (α * B3 / 2) := by congr 1; field_simp [hα.ne']
        calc
          α / (a : ℝ) ^ 2 * (5 * Real.sqrt (B3 / (2 * α)))
              = 5 * (α * Real.sqrt (B3 / (2 * α))) / (a : ℝ) ^ 2 := by ring
          _ = 5 * Real.sqrt (α * B3 / 2) / (a : ℝ) ^ 2 := by rw [hsq]
      have hres : ‖∑ n ∈ Icc a b, e (α / (n : ℝ))‖ ≤
          5 * Real.sqrt (α * B3 / 2) / (a : ℝ) ^ 2 + 11 * Real.sqrt (B3 / (2 * α)) := by
        have hmul : (((α / (b : ℝ) - α / ((b - 1 : ℕ) : ℝ)) -
            (α / ((a + 1 : ℕ) : ℝ) - α / (a : ℝ))) + 2) * (5 / Real.sqrt lam) ≤
            (α / (a : ℝ) ^ 2 + 2) * (5 / Real.sqrt lam) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        have h10 : (α / (a : ℝ) ^ 2 + 2) * (5 / Real.sqrt lam) =
            (α / (a : ℝ) ^ 2) * (5 / Real.sqrt lam) + 10 * (1 / Real.sqrt lam) := by ring
        have hexp : (α / (a : ℝ) ^ 2 + 2) * (5 / Real.sqrt lam) + 1 ≤
            (α / (a : ℝ) ^ 2) * (5 / Real.sqrt lam) + 11 * (1 / Real.sqrt lam) := by
          linarith
        rw [hterm1, hsqrt_inv] at hexp
        linarith
      simpa only [B3, mul_assoc] using hres

private lemma reciprocal_exp_sum_subinterval {α : ℝ} (hα : 0 < α) {A B a b : ℕ}
    (hA : 1 ≤ A) (ha : A ≤ a) (hb : b ≤ B) :
    ‖∑ n ∈ Finset.Icc a b, e (α / (n : ℝ))‖ ≤
      5 * Real.sqrt (α * (B : ℝ) * ((B : ℝ) + 1) * ((B : ℝ) + 2) / 2) / (A : ℝ) ^ 2 +
        11 * Real.sqrt ((B : ℝ) * ((B : ℝ) + 1) * ((B : ℝ) + 2) / (2 * α)) := by
  by_cases hab : a ≤ b
  · have h := reciprocal_exp_sum_bound hα (le_trans hA ha) hab
    have hApos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (show 0 < A by omega)
    have haR : (A : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    have hbR : (b : ℝ) ≤ (B : ℝ) := by exact_mod_cast hb
    have hB3 : (b : ℝ) * ((b : ℝ) + 1) * ((b : ℝ) + 2) ≤
        (B : ℝ) * ((B : ℝ) + 1) * ((B : ℝ) + 2) := by gcongr
    have h1 : 5 * Real.sqrt (α * (b : ℝ) * ((b : ℝ) + 1) * ((b : ℝ) + 2) / 2) / (a : ℝ) ^ 2 ≤
        5 * Real.sqrt (α * (B : ℝ) * ((B : ℝ) + 1) * ((B : ℝ) + 2) / 2) / (A : ℝ) ^ 2 := by
      have hnum : α * (b : ℝ) * ((b : ℝ) + 1) * ((b : ℝ) + 2) / 2 ≤
          α * (B : ℝ) * ((B : ℝ) + 1) * ((B : ℝ) + 2) / 2 := by
        have : α * ((b : ℝ) * ((b : ℝ) + 1) * ((b : ℝ) + 2)) ≤
            α * ((B : ℝ) * ((B : ℝ) + 1) * ((B : ℝ) + 2)) :=
          mul_le_mul_of_nonneg_left hB3 hα.le
        linarith
      have hsq := Real.sqrt_le_sqrt hnum
      have hsq2 : (A : ℝ) ^ 2 ≤ (a : ℝ) ^ 2 := by gcongr
      exact div_le_div₀ (by positivity) (by linarith) (by positivity) hsq2
    have h2 : 11 * Real.sqrt ((b : ℝ) * ((b : ℝ) + 1) * ((b : ℝ) + 2) / (2 * α)) ≤
        11 * Real.sqrt ((B : ℝ) * ((B : ℝ) + 1) * ((B : ℝ) + 2) / (2 * α)) := by
      have hnum := div_le_div_of_nonneg_right hB3 (by positivity : (0 : ℝ) ≤ 2 * α)
      linarith [Real.sqrt_le_sqrt hnum]
    linarith
  · have hemp : Finset.Icc a b = ∅ := Finset.Icc_eq_empty hab
    rw [hemp, Finset.sum_empty, norm_zero]
    positivity

-- ### Section 4: Partial summation for `log` and elementary divisor-squared sum bound

private lemma abel_log_bound {a b : ℕ} (ha : 1 ≤ a) (f : ℕ → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hpref : ∀ b' ∈ Icc a b, ‖∑ n ∈ Icc a b', f n‖ ≤ B) :
    ‖∑ n ∈ Icc a b, ((Real.log (n : ℝ) : ℝ) : ℂ) * f n‖ ≤ 2 * Real.log (b : ℝ) * B := by
  by_cases hab : a ≤ b
  · let S : ℕ → ℂ := fun m => ∑ n ∈ Icc a m, f n
    have hid : ∑ n ∈ Icc a b, ((Real.log (n : ℝ) : ℝ) : ℂ) * f n =
        ((Real.log (b : ℝ) : ℝ) : ℂ) * S b -
          ∑ n ∈ Ico a b, ((Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) : ℝ) : ℂ) * S n := by
      clear hpref
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
      induction k with
      | zero => simp [S]
      | succ k ih =>
        have hIcc : Icc a (a + (k + 1)) = insert (a + k + 1) (Icc a (a + k)) := by
          ext x; simp only [mem_Icc, mem_insert]; omega
        have hnot : a + k + 1 ∉ Icc a (a + k) := by simp
        rw [hIcc, Finset.sum_insert hnot, ih (by omega)]
        rw [show a + (k + 1) = (a + k) + 1 by omega,
          Finset.sum_Ico_succ_top (by omega : a ≤ a + k)]
        have hSsucc : S (a + k + 1) = S (a + k) + f (a + k + 1) := by
          dsimp only [S]
          rw [show Icc a (a + k + 1) = insert (a + k + 1) (Icc a (a + k)) by
            ext x; simp only [mem_Icc, mem_insert]; omega,
            Finset.sum_insert hnot, add_comm]
        rw [hSsucc]
        push_cast
        ring
    rw [hid]
    have hlogb_nn : 0 ≤ Real.log (b : ℝ) := Real.log_nonneg (by exact_mod_cast (le_trans ha hab))
    have hloga_nn : 0 ≤ Real.log (a : ℝ) := Real.log_nonneg (by exact_mod_cast ha)
    have hSb : ‖((Real.log (b : ℝ) : ℝ) : ℂ) * S b‖ ≤ Real.log (b : ℝ) * B := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlogb_nn]
      exact mul_le_mul_of_nonneg_left (hpref b (mem_Icc.mpr ⟨hab, le_rfl⟩)) hlogb_nn
    have hsum : ‖∑ n ∈ Ico a b, ((Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) : ℝ) : ℂ) * S n‖ ≤
        (Real.log (b : ℝ) - Real.log (a : ℝ)) * B := by
      calc ‖∑ n ∈ Ico a b, ((Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) : ℝ) : ℂ) * S n‖
          ≤ ∑ n ∈ Ico a b, ‖((Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) : ℝ) : ℂ) * S n‖ :=
            norm_sum_le _ _
        _ ≤ ∑ n ∈ Ico a b, (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) * B := by
          refine Finset.sum_le_sum fun n hn => ?_
          rw [mem_Ico] at hn
          have hd_nn : 0 ≤ Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) := by
            have h1 : Real.log (n : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
              Real.log_le_log (by exact_mod_cast (show 0 < n by omega))
                (by exact_mod_cast (show n ≤ n + 1 by omega))
            linarith
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hd_nn]
          exact mul_le_mul_of_nonneg_left (hpref n (mem_Icc.mpr ⟨hn.1, hn.2.le⟩)) hd_nn
        _ = (∑ n ∈ Ico a b, (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ))) * B := by
          rw [Finset.sum_mul]
        _ = (Real.log (b : ℝ) - Real.log (a : ℝ)) * B := by
          have ht := sum_Ico_sub_telescope (fun n => -Real.log (n : ℝ)) hab
          have heq : ∑ n ∈ Ico a b, (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) =
              ∑ n ∈ Ico a b, (-Real.log (n : ℝ) - -Real.log ((n + 1 : ℕ) : ℝ)) := by
            refine Finset.sum_congr rfl fun _ _ => by ring
          rw [heq, ht]
          ring
    have htri := norm_sub_le (((Real.log (b : ℝ) : ℝ) : ℂ) * S b)
      (∑ n ∈ Ico a b, ((Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) : ℝ) : ℂ) * S n)
    have hlogaB : 0 ≤ Real.log (a : ℝ) * B := mul_nonneg hloga_nn hB
    linarith
  · have hemp : Finset.Icc a b = ∅ := Finset.Icc_eq_empty hab
    rw [hemp, Finset.sum_empty, norm_zero]
    have hlogb_nn : 0 ≤ Real.log (b : ℝ) := by
      rcases Nat.eq_zero_or_pos b with rfl | hbpos
      · simp
      · exact Real.log_nonneg (by exact_mod_cast hbpos)
    positivity

private lemma harmonic_le_log_add_one (X : ℕ) (hX : 1 ≤ X) :
    ∑ m ∈ Icc 1 X, (1 / (m : ℝ)) ≤ Real.log (X : ℝ) + 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hX
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : Icc 1 (1 + (k + 1)) = insert (1 + k + 1) (Icc 1 (1 + k)) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    rw [hstep, Finset.sum_insert (by simp)]
    have hih := ih (by omega)
    set n : ℕ := 1 + k
    have hn : (0 : ℝ) < (n : ℝ) := by positivity
    have hlog := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (n : ℝ) / ((n : ℝ) + 1) by positivity)
    rw [Real.log_div hn.ne' (by positivity)] at hlog
    have hdiff : 1 / ((n : ℝ) + 1) ≤ Real.log ((n : ℝ) + 1) - Real.log (n : ℝ) := by
      have heq : (n : ℝ) / ((n : ℝ) + 1) - 1 = -(1 / ((n : ℝ) + 1)) := by
        field_simp [show (n : ℝ) + 1 ≠ 0 by positivity]; ring
      linarith
    have hcast : ((1 + k + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by dsimp [n]; push_cast; ring
    have hcast2 : ((1 + (k + 1) : ℕ) : ℝ) = (n : ℝ) + 1 := by dsimp [n]; push_cast; ring
    rw [hcast, hcast2]
    linarith

private lemma sum_divisors_sq_le (X : ℕ) (hX : 1 ≤ X) :
    ∑ n ∈ Icc 1 X, ((n.divisors.card : ℝ) ^ 2) ≤ (X : ℝ) * (Real.log (X : ℝ) + 1) ^ 3 := by
  let S := Icc 1 X
  let Q := ((S ×ˢ S) ×ˢ (S ×ˢ S)).filter
    (fun q => q.1.1 * q.1.2 * q.2.1 * q.2.2 ≤ X)
  have hcard_le : ∑ n ∈ S, n.divisors.card ^ 2 ≤ Q.card := by
    let T := S.sigma (fun n => n.divisors ×ˢ n.divisors)
    have hT_card : T.card = ∑ n ∈ S, n.divisors.card ^ 2 := by
      dsimp only [T]
      rw [Finset.card_sigma]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Finset.card_product, sq]
    rw [← hT_card]
    let φ : Sigma (fun _ : ℕ => ℕ × ℕ) → (ℕ × ℕ) × (ℕ × ℕ) := fun x =>
      let n := x.1
      let a := x.2.1
      let b := x.2.2
      let g := Nat.gcd a b
      ((g, a / g), (b / g, n / Nat.lcm a b))
    refine Finset.card_le_card_of_injOn φ ?_ ?_
    · intro x hx
      rcases x with ⟨n, ⟨a, b⟩⟩
      simp only [Finset.mem_coe, T, Finset.mem_sigma, Finset.mem_product, Nat.mem_divisors] at hx
      obtain ⟨hnS, ⟨han, hn0⟩, ⟨hbn, _⟩⟩ := hx
      have hn1 : 1 ≤ n := (mem_Icc.mp hnS).1
      have hnX : n ≤ X := (mem_Icc.mp hnS).2
      have ha0 : 0 < a := Nat.pos_of_dvd_of_pos han (by omega)
      have hb0 : 0 < b := Nat.pos_of_dvd_of_pos hbn (by omega)
      have hg0 : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha0
      have hga : Nat.gcd a b ∣ a := Nat.gcd_dvd_left a b
      have hgb : Nat.gcd a b ∣ b := Nat.gcd_dvd_right a b
      have hlcm_dvd : Nat.lcm a b ∣ n := Nat.lcm_dvd han hbn
      have hlcm_pos : 0 < Nat.lcm a b := Nat.lcm_pos ha0 hb0
      have hprod_lcm : Nat.gcd a b * (a / Nat.gcd a b) * (b / Nat.gcd a b) = Nat.lcm a b := by
        have h1 : Nat.gcd a b * (a / Nat.gcd a b) = a := Nat.mul_div_cancel' hga
        have h2 : Nat.gcd a b * Nat.lcm a b = a * b := Nat.gcd_mul_lcm a b
        have h3 : Nat.gcd a b * (a * (b / Nat.gcd a b)) = a * b := by
          rw [mul_left_comm, Nat.mul_div_cancel' hgb]
        rw [h1]
        exact Nat.eq_of_mul_eq_mul_left hg0 (by rw [h3, h2])
      have hprod_n : Nat.gcd a b * (a / Nat.gcd a b) * (b / Nat.gcd a b) * (n / Nat.lcm a b) = n := by
        rw [hprod_lcm, Nat.mul_div_cancel' hlcm_dvd]
      have ha_le : a ≤ X := le_trans (Nat.le_of_dvd (by omega) han) hnX
      have hb_le : b ≤ X := le_trans (Nat.le_of_dvd (by omega) hbn) hnX
      simp only [Finset.mem_coe, Q, φ, mem_filter, mem_product, S, mem_Icc]
      refine ⟨⟨⟨⟨hg0, le_trans (Nat.gcd_le_left b ha0) ha_le⟩,
        ⟨Nat.div_pos (Nat.gcd_le_left b ha0) hg0, le_trans (Nat.div_le_self _ _) ha_le⟩⟩,
        ⟨⟨Nat.div_pos (Nat.gcd_le_right a hb0) hg0, le_trans (Nat.div_le_self _ _) hb_le⟩,
        ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hlcm_dvd) hlcm_pos,
          le_trans (Nat.div_le_self _ _) hnX⟩⟩⟩, ?_⟩
      rw [hprod_n]
      exact hnX
    · intro x₁ hx₁ x₂ hx₂ heq
      rcases x₁ with ⟨n₁, ⟨a₁, b₁⟩⟩
      rcases x₂ with ⟨n₂, ⟨a₂, b₂⟩⟩
      simp only [Finset.mem_coe, T, Finset.mem_sigma, Finset.mem_product, Nat.mem_divisors] at hx₁ hx₂
      obtain ⟨_, ⟨ha₁, _⟩, ⟨hb₁, _⟩⟩ := hx₁
      obtain ⟨_, ⟨ha₂, _⟩, ⟨hb₂, _⟩⟩ := hx₂
      simp only [φ, Prod.mk.injEq] at heq
      obtain ⟨⟨hg, ha'⟩, ⟨hb', hc'⟩⟩ := heq
      have hga₁ : Nat.gcd a₁ b₁ * (a₁ / Nat.gcd a₁ b₁) = a₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_left a₁ b₁)
      have hga₂ : Nat.gcd a₂ b₂ * (a₂ / Nat.gcd a₂ b₂) = a₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_left a₂ b₂)
      have hgb₁ : Nat.gcd a₁ b₁ * (b₁ / Nat.gcd a₁ b₁) = b₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_right a₁ b₁)
      have hgb₂ : Nat.gcd a₂ b₂ * (b₂ / Nat.gcd a₂ b₂) = b₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_right a₂ b₂)
      have ha_eq : a₁ = a₂ := by rw [← hga₁, ← hga₂, ha', hg]
      have hb_eq : b₁ = b₂ := by rw [← hgb₁, ← hgb₂, hb', hg]
      subst ha_eq; subst hb_eq
      have hn₁ : Nat.lcm a₁ b₁ * (n₁ / Nat.lcm a₁ b₁) = n₁ :=
        Nat.mul_div_cancel' (Nat.lcm_dvd ha₁ hb₁)
      have hn₂ : Nat.lcm a₁ b₁ * (n₂ / Nat.lcm a₁ b₁) = n₂ :=
        Nat.mul_div_cancel' (Nat.lcm_dvd ha₂ hb₂)
      have hn_eq : n₁ = n₂ := by rw [← hn₁, ← hn₂, hc']
      subst hn_eq
      rfl
  have hQ_card : Q.card = ∑ g ∈ S, ∑ a ∈ S, ∑ b ∈ S, (X / (g * a * b)) := by
    have hstep1 : Q.card = ∑ g ∈ S, ∑ a ∈ S, ∑ b ∈ S,
        (S.filter (fun c => g * a * b * c ≤ X)).card := by
      dsimp only [Q]
      rw [Finset.card_filter]
      simp_rw [Finset.sum_product, Finset.card_filter]
    rw [hstep1]
    refine Finset.sum_congr rfl fun g hg => Finset.sum_congr rfl fun a ha =>
      Finset.sum_congr rfl fun b hb => ?_
    have hg0 : 0 < g := (mem_Icc.mp hg).1
    have ha0 : 0 < a := (mem_Icc.mp ha).1
    have hb0 : 0 < b := (mem_Icc.mp hb).1
    have hp0 : 0 < g * a * b := Nat.mul_pos (Nat.mul_pos hg0 ha0) hb0
    have hflt : S.filter (fun c => g * a * b * c ≤ X) = Icc 1 (X / (g * a * b)) := by
      ext c
      simp only [S, mem_filter, mem_Icc]
      constructor
      · intro ⟨⟨hc1, _⟩, hmul⟩
        exact ⟨hc1, (Nat.le_div_iff_mul_le hp0).mpr (by rwa [mul_comm])⟩
      · intro ⟨hc1, hcdiv⟩
        have hmul : g * a * b * c ≤ X := by
          rw [mul_comm]; exact (Nat.le_div_iff_mul_le hp0).mp hcdiv
        exact ⟨⟨hc1, le_trans (Nat.le_mul_of_pos_left c hp0) hmul⟩, hmul⟩
    rw [hflt, Nat.card_Icc, Nat.add_sub_cancel]
  have hcard_R : (∑ n ∈ S, ((n.divisors.card : ℝ) ^ 2)) ≤
      ∑ g ∈ S, ∑ a ∈ S, ∑ b ∈ S, ((X / (g * a * b) : ℕ) : ℝ) := by
    exact_mod_cast (hcard_le.trans hQ_card.le)
  calc ∑ n ∈ S, ((n.divisors.card : ℝ) ^ 2)
      ≤ ∑ g ∈ S, ∑ a ∈ S, ∑ b ∈ S, ((X / (g * a * b) : ℕ) : ℝ) := hcard_R
    _ ≤ ∑ g ∈ S, ∑ a ∈ S, ∑ b ∈ S, ((X : ℝ) * (1 / (g : ℝ)) * (1 / (a : ℝ)) * (1 / (b : ℝ))) := by
      refine Finset.sum_le_sum fun g hg => Finset.sum_le_sum fun a ha =>
        Finset.sum_le_sum fun b hb => ?_
      have hg0 : (0 : ℝ) < g := by exact_mod_cast (mem_Icc.mp hg).1
      have ha0 : (0 : ℝ) < a := by exact_mod_cast (mem_Icc.mp ha).1
      have hb0 : (0 : ℝ) < b := by exact_mod_cast (mem_Icc.mp hb).1
      have hdiv : ((X / (g * a * b) : ℕ) : ℝ) ≤ (X : ℝ) / ((g * a * b : ℕ) : ℝ) :=
        Nat.cast_div_le
      have heq : (X : ℝ) / ((g * a * b : ℕ) : ℝ) =
          (X : ℝ) * (1 / (g : ℝ)) * (1 / (a : ℝ)) * (1 / (b : ℝ)) := by
        push_cast; field_simp [hg0.ne', ha0.ne', hb0.ne']
      linarith
    _ = (X : ℝ) * (∑ m ∈ S, (1 / (m : ℝ))) ^ 3 := by
      have h1 : ∀ g ∈ S, ∑ a ∈ S, ∑ b ∈ S, ((X : ℝ) * (1 / (g : ℝ)) * (1 / (a : ℝ)) * (1 / (b : ℝ))) =
          (X : ℝ) * (1 / (g : ℝ)) * (∑ m ∈ S, (1 / (m : ℝ))) ^ 2 := by
        intro g _
        calc ∑ a ∈ S, ∑ b ∈ S, ((X : ℝ) * (1 / (g : ℝ)) * (1 / (a : ℝ)) * (1 / (b : ℝ)))
            = ∑ a ∈ S, ((X : ℝ) * (1 / (g : ℝ)) * (1 / (a : ℝ))) * ∑ b ∈ S, (1 / (b : ℝ)) := by
              refine Finset.sum_congr rfl fun a _ => by rw [← Finset.mul_sum]
          _ = (∑ a ∈ S, ((X : ℝ) * (1 / (g : ℝ))) * (1 / (a : ℝ))) * ∑ b ∈ S, (1 / (b : ℝ)) := by
              rw [← Finset.sum_mul]
          _ = ((X : ℝ) * (1 / (g : ℝ)) * ∑ a ∈ S, (1 / (a : ℝ))) * ∑ b ∈ S, (1 / (b : ℝ)) := by
              rw [← Finset.mul_sum]
          _ = (X : ℝ) * (1 / (g : ℝ)) * (∑ m ∈ S, (1 / (m : ℝ))) ^ 2 := by ring
      rw [Finset.sum_congr rfl h1, ← Finset.sum_mul]
      have h2 : ∑ g ∈ S, (X : ℝ) * (1 / (g : ℝ)) = (X : ℝ) * ∑ g ∈ S, (1 / (g : ℝ)) := by
        rw [← Finset.mul_sum]
      rw [h2]; ring
    _ ≤ (X : ℝ) * (Real.log (X : ℝ) + 1) ^ 3 := by
      have hH := harmonic_le_log_add_one X hX
      have hHnn : 0 ≤ ∑ m ∈ S, (1 / (m : ℝ)) := Finset.sum_nonneg fun _ _ => by positivity
      gcongr

-- ### Section 5: Vaughan's identity

private noncomputable def vaughanC (U V m : ℕ) : ℝ :=
  ∑ a ∈ m.divisors with a ≤ U ∧ m / a ≤ V, Λ a * (μ (m / a) : ℝ)

private noncomputable def vaughanB (V n : ℕ) : ℝ :=
  ∑ c ∈ n.divisors with V < c, (μ c : ℝ)

private lemma abs_moebius_real_le_one (n : ℕ) : |(μ n : ℝ)| ≤ 1 := by
  have h : |μ n| ≤ 1 := ArithmeticFunction.abs_moebius_le_one
  exact_mod_cast h

private lemma sum_moebius_divisors_real (n : ℕ) :
    ∑ d ∈ n.divisors, (μ d : ℝ) = if n = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℤ => f n) ArithmeticFunction.moebius_mul_coe_zeta
  simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply,
    ArithmeticFunction.natCoe_apply] at h
  have hZ : ∑ d ∈ n.divisors, μ d = if n = 1 then 1 else 0 := by
    rw [← h, Nat.sum_divisorsAntidiagonal (fun a b => μ a * ((ArithmeticFunction.zeta b : ℕ) : ℤ))]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd_pos : 0 < n / d := by
      have ⟨hdvd, hn0⟩ := Nat.mem_divisors.mp hd
      exact Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdvd)
        (Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero hn0))
    simp [ArithmeticFunction.zeta_apply, hd_pos.ne']
  have hR : ((∑ d ∈ n.divisors, μ d : ℤ) : ℝ) = ((if n = 1 then (1 : ℤ) else 0 : ℤ) : ℝ) := by
    rw [hZ]
  simpa using hR

private lemma vaughanC_abs_le (U V m : ℕ) : |vaughanC U V m| ≤ Real.log (m : ℝ) := by
  calc |vaughanC U V m|
      ≤ ∑ a ∈ m.divisors with a ≤ U ∧ m / a ≤ V, |Λ a * (μ (m / a) : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a ∈ m.divisors with a ≤ U ∧ m / a ≤ V, Λ a := by
      refine Finset.sum_le_sum fun a _ => ?_
      rw [abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      calc Λ a * |(μ (m / a) : ℝ)| ≤ Λ a * 1 :=
            mul_le_mul_of_nonneg_left (abs_moebius_real_le_one _)
              ArithmeticFunction.vonMangoldt_nonneg
        _ = Λ a := mul_one _
    _ ≤ ∑ a ∈ m.divisors, Λ a :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    _ = Real.log (m : ℝ) := ArithmeticFunction.vonMangoldt_sum

private lemma vaughanB_abs_le (V n : ℕ) : |vaughanB V n| ≤ (n.divisors.card : ℝ) := by
  calc |vaughanB V n|
      ≤ ∑ c ∈ n.divisors with V < c, |(μ c : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ c ∈ n.divisors with V < c, (1 : ℝ) :=
        Finset.sum_le_sum fun c _ => abs_moebius_real_le_one c
    _ ≤ ∑ _c ∈ n.divisors, (1 : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by norm_num)
    _ = (n.divisors.card : ℝ) := by simp

private lemma vaughanB_eq_zero_of_le {V n : ℕ} (hn : n ≤ V) : vaughanB V n = 0 := by
  dsimp only [vaughanB]
  refine Finset.sum_eq_zero fun c hc => ?_
  rw [mem_filter, Nat.mem_divisors] at hc
  have hle : c ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hc.1.2) hc.1.1
  omega

private lemma vaughan_identity (U V d : ℕ) (hd : U < d) :
    Λ d =
      (∑ m ∈ d.divisors with m ≤ V, (μ m : ℝ) * Real.log ((d / m : ℕ) : ℝ)) -
      (∑ m ∈ d.divisors with m ≤ U * V, vaughanC U V m) +
      (∑ m ∈ d.divisors with U < m, Λ m * vaughanB V (d / m)) := by
  have hd0 : d ≠ 0 := by omega
  have hB_split : ∀ m ∈ d.divisors,
      vaughanB V (d / m) =
        (if d / m = 1 then (1 : ℝ) else 0) - ∑ c ∈ (d / m).divisors with c ≤ V, (μ c : ℝ) := by
    intro m _
    have hsum := sum_moebius_divisors_real (d / m)
    have hpart := Finset.sum_filter_add_sum_filter_not (d / m).divisors (fun c => c ≤ V)
      (fun c => (μ c : ℝ))
    have hgt : ((d / m).divisors.filter fun c => ¬c ≤ V) =
        (d / m).divisors.filter fun c => V < c := by
      ext c; simp only [mem_filter, not_le]
    rw [hgt] at hpart
    dsimp only [vaughanB]
    linarith
  have hT3_eq : ∑ m ∈ d.divisors with U < m, Λ m * vaughanB V (d / m) =
      Λ d - ∑ m ∈ d.divisors with U < m, Λ m * ∑ c ∈ (d / m).divisors with c ≤ V, (μ c : ℝ) := by
    have hcongr : ∑ m ∈ d.divisors with U < m, Λ m * vaughanB V (d / m) =
        ∑ m ∈ d.divisors with U < m,
          (Λ m * (if d / m = 1 then (1 : ℝ) else 0) -
            Λ m * ∑ c ∈ (d / m).divisors with c ≤ V, (μ c : ℝ)) := by
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [hB_split m (mem_filter.mp hm).1, mul_sub]
    rw [hcongr, Finset.sum_sub_distrib]
    congr 1
    have hd_mem : d ∈ d.divisors.filter (U < ·) := by
      rw [mem_filter, Nat.mem_divisors]
      exact ⟨⟨dvd_refl d, hd0⟩, hd⟩
    rw [Finset.sum_eq_single d]
    · simp [Nat.div_self (Nat.pos_of_ne_zero hd0)]
    · intro m hm hne
      rw [mem_filter, Nat.mem_divisors] at hm
      have hdiv_ne : d / m ≠ 1 := by
        intro h1
        have hmul : m * (d / m) = d := Nat.mul_div_cancel' hm.1.1
        rw [h1, mul_one] at hmul
        exact hne hmul
      simp [hdiv_ne]
    · intro h; exact absurd hd_mem h
  -- Rewrite the double sum over (m > U, c <= V) via (c <= V, m | d/c) minus (m <= U, c <= V)
  let P_all := (d.divisors.filter (· ≤ V)).sigma (fun c => (d / c).divisors)
  let P_gt := (d.divisors.filter (U < ·)).sigma (fun m => (d / m).divisors.filter (· ≤ V))
  let P_C := (d.divisors.filter (· ≤ U * V)).sigma
    (fun r => r.divisors.filter (fun m => m ≤ U ∧ r / m ≤ V))
  have hPall_sum : ∑ x ∈ P_all, Λ x.2 * (μ x.1 : ℝ) =
      ∑ c ∈ d.divisors with c ≤ V, (μ c : ℝ) * Real.log ((d / c : ℕ) : ℝ) := by
    dsimp only [P_all]
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← ArithmeticFunction.vonMangoldt_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => by ring
  have hPgt_sum : ∑ x ∈ P_gt, Λ x.1 * (μ x.2 : ℝ) =
      ∑ m ∈ d.divisors with U < m, Λ m * ∑ c ∈ (d / m).divisors with c ≤ V, (μ c : ℝ) := by
    dsimp only [P_gt]
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun m _ => by rw [Finset.mul_sum]
  have hPC_sum : ∑ x ∈ P_C, Λ x.2 * (μ (x.1 / x.2) : ℝ) =
      ∑ r ∈ d.divisors with r ≤ U * V, vaughanC U V r := by
    dsimp only [P_C, vaughanC]
    rw [Finset.sum_sigma]
  have hsplit_all : ∑ x ∈ P_all, Λ x.2 * (μ x.1 : ℝ) =
      (∑ x ∈ P_all with U < x.2, Λ x.2 * (μ x.1 : ℝ)) +
      (∑ x ∈ P_all with x.2 ≤ U, Λ x.2 * (μ x.1 : ℝ)) := by
    have h := (Finset.sum_filter_add_sum_filter_not P_all (fun x => U < x.2)
      (fun x => Λ x.2 * (μ x.1 : ℝ))).symm
    have hle : (P_all.filter fun x => ¬U < x.2) = P_all.filter fun x => x.2 ≤ U := by
      ext x; simp only [mem_filter, not_lt]
    rw [hle] at h
    exact h
  have hbij_gt : ∑ x ∈ P_all with U < x.2, Λ x.2 * (μ x.1 : ℝ) =
      ∑ x ∈ P_gt, Λ x.1 * (μ x.2 : ℝ) := by
    refine Finset.sum_bij (fun x _ => ⟨x.2, x.1⟩) ?_ ?_ ?_ ?_
    · intro ⟨c, m⟩ hx
      simp only [P_all, P_gt, mem_filter, mem_sigma, Nat.mem_divisors] at hx ⊢
      obtain ⟨⟨⟨⟨hcd, _⟩, hcV⟩, hmd, _⟩, hmU⟩ := hx
      have hmc_dvd : c * m ∣ d := by
        obtain ⟨k, hk⟩ := hmd
        refine ⟨k, ?_⟩
        have h1 : c * (d / c) = d := Nat.mul_div_cancel' hcd
        rw [hk] at h1
        linarith
      have hmd' : m ∣ d := dvd_trans (dvd_mul_left m c) hmc_dvd
      have hcm_div : c ∣ d / m := by
        obtain ⟨k, hk⟩ := hmc_dvd
        refine ⟨k, ?_⟩
        have hm0 : 0 < m := Nat.pos_of_dvd_of_pos hmd' (Nat.pos_of_ne_zero hd0)
        exact Nat.eq_of_mul_eq_mul_left hm0 (by rw [Nat.mul_div_cancel' hmd']; linarith)
      have hdm0 : d / m ≠ 0 :=
        (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) hmd')
          (Nat.pos_of_dvd_of_pos hmd' (Nat.pos_of_ne_zero hd0))).ne'
      exact ⟨⟨⟨hmd', hd0⟩, hmU⟩, ⟨hcm_div, hdm0⟩, hcV⟩
    · intro ⟨c₁, m₁⟩ _ ⟨c₂, m₂⟩ _ heq
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
      rcases heq with ⟨rfl, rfl⟩
      rfl
    · intro ⟨m, c⟩ hy
      simp only [P_gt, mem_sigma, mem_filter, Nat.mem_divisors] at hy
      obtain ⟨⟨⟨hmd, _⟩, hmU⟩, ⟨hcdm, _⟩, hcV⟩ := hy
      have hmc_dvd : m * c ∣ d := by
        obtain ⟨k, hk⟩ := hcdm
        refine ⟨k, ?_⟩
        have h1 : m * (d / m) = d := Nat.mul_div_cancel' hmd
        rw [hk] at h1
        linarith
      have hcd : c ∣ d := dvd_trans (dvd_mul_left c m) hmc_dvd
      have hmdc : m ∣ d / c := by
        obtain ⟨k, hk⟩ := hmc_dvd
        refine ⟨k, ?_⟩
        have hc0 : 0 < c := Nat.pos_of_dvd_of_pos hcd (Nat.pos_of_ne_zero hd0)
        exact Nat.eq_of_mul_eq_mul_left hc0 (by rw [Nat.mul_div_cancel' hcd]; linarith)
      have hdc0 : d / c ≠ 0 :=
        (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) hcd)
          (Nat.pos_of_dvd_of_pos hcd (Nat.pos_of_ne_zero hd0))).ne'
      refine ⟨⟨c, m⟩, ?_, rfl⟩
      simp only [P_all, mem_filter, mem_sigma, Nat.mem_divisors]
      exact ⟨⟨⟨⟨hcd, hd0⟩, hcV⟩, hmdc, hdc0⟩, hmU⟩
    · intro ⟨c, m⟩ _; rfl
  have hbij_C : ∑ x ∈ P_all with x.2 ≤ U, Λ x.2 * (μ x.1 : ℝ) =
      ∑ x ∈ P_C, Λ x.2 * (μ (x.1 / x.2) : ℝ) := by
    refine Finset.sum_bij (fun x _ => ⟨x.2 * x.1, x.2⟩) ?_ ?_ ?_ ?_
    · intro ⟨c, m⟩ hx
      simp only [P_all, P_C, mem_filter, mem_sigma, Nat.mem_divisors] at hx ⊢
      obtain ⟨⟨⟨⟨hcd, _⟩, hcV⟩, hmdc, hdc0⟩, hmU⟩ := hx
      have hm0 : 0 < m := Nat.pos_of_dvd_of_pos hmdc (Nat.pos_of_ne_zero hdc0)
      have hc0 : 0 < c := Nat.pos_of_dvd_of_pos hcd (Nat.pos_of_ne_zero hd0)
      have hmc_dvd : m * c ∣ d := by
        obtain ⟨k, hk⟩ := hmdc
        refine ⟨k, ?_⟩
        have h1 : c * (d / c) = d := Nat.mul_div_cancel' hcd
        rw [hk] at h1
        linarith
      refine ⟨⟨⟨hmc_dvd, hd0⟩, Nat.mul_le_mul hmU hcV⟩, ⟨dvd_mul_right m c, by positivity⟩, hmU, ?_⟩
      rwa [Nat.mul_div_cancel_left c hm0]
    · intro ⟨c₁, m₁⟩ hx₁ ⟨c₂, m₂⟩ hx₂ heq
      simp only [P_all, mem_filter, mem_sigma, Nat.mem_divisors] at hx₁ hx₂
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
      obtain ⟨hmul, hm_eq⟩ := heq
      subst hm_eq
      have hm0 : 0 < m₁ := Nat.pos_of_dvd_of_pos hx₁.1.2.1 (Nat.pos_of_ne_zero hx₁.1.2.2)
      have hc_eq : c₁ = c₂ := Nat.eq_of_mul_eq_mul_left hm0 hmul
      subst hc_eq
      rfl
    · intro ⟨r, m⟩ hy
      simp only [P_C, mem_sigma, mem_filter, Nat.mem_divisors] at hy
      obtain ⟨⟨⟨hrd, _⟩, _⟩, ⟨hmr, hr0⟩, hmU, hrmV⟩ := hy
      have hm0 : 0 < m := Nat.pos_of_dvd_of_pos hmr (Nat.pos_of_ne_zero hr0)
      have hmul : m * (r / m) = r := Nat.mul_div_cancel' hmr
      have hcd : r / m ∣ d := dvd_trans ⟨m, by rw [mul_comm]; exact hmul.symm⟩ hrd
      have hc0 : 0 < r / m := Nat.pos_of_dvd_of_pos hcd (Nat.pos_of_ne_zero hd0)
      have hmdc : m ∣ d / (r / m) := by
        obtain ⟨k, hk⟩ := hrd
        refine ⟨k, ?_⟩
        exact Nat.eq_of_mul_eq_mul_left hc0 (by
          rw [Nat.mul_div_cancel' hcd]
          calc d = r * k := hk
            _ = (m * (r / m)) * k := by rw [hmul]
            _ = r / m * (m * k) := by ring)
      have hdc0 : d / (r / m) ≠ 0 :=
        (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) hcd) hc0).ne'
      refine ⟨⟨r / m, m⟩, ?_, ?_⟩
      · simp only [P_all, mem_filter, mem_sigma, Nat.mem_divisors]
        exact ⟨⟨⟨⟨hcd, hd0⟩, hrmV⟩, hmdc, hdc0⟩, hmU⟩
      · simp only [Sigma.mk.inj_iff, heq_eq_eq, and_true]
        exact hmul
    · intro ⟨c, m⟩ hx
      simp only [P_all, mem_filter, mem_sigma, Nat.mem_divisors] at hx
      have hm0 : 0 < m := Nat.pos_of_dvd_of_pos hx.1.2.1 (Nat.pos_of_ne_zero hx.1.2.2)
      simp [Nat.mul_div_cancel_left c hm0]
  linarith

-- ### Section 6: Weyl-van der Corput inequality and master bilinear sum bound

private lemma weyl_van_der_corput {L₁ L₂ H : ℕ} (hH : 1 ≤ H) (f : ℕ → ℂ) :
    ‖∑ n ∈ Icc L₁ L₂, f n‖ ^ 2 ≤
      (((Icc L₁ L₂).card + H : ℕ) : ℝ) / (H : ℝ) *
        (∑ n ∈ Icc L₁ L₂, ‖f n‖ ^ 2 +
          2 * ∑ r ∈ Icc 1 (H - 1), (1 - (r : ℝ) / (H : ℝ)) *
            (∑ n ∈ (Icc L₁ L₂).filter (fun n => n + r ≤ L₂),
              f n * starRingEnd ℂ (f (n + r))).re) := by
  by_cases hle : L₁ ≤ L₂
  · let Sidx : Finset ℕ := Icc L₁ (L₂ + H - 1)
    let g : ℕ → ℕ → ℂ := fun s j => if L₁ + j ≤ s ∧ s ≤ L₂ + j then f (s - j) else 0
    have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
    have hsum_id : ∑ s ∈ Sidx, ∑ j ∈ range H, g s j = (H : ℂ) * ∑ n ∈ Icc L₁ L₂, f n := by
      rw [Finset.sum_comm]
      have hinner : ∀ j ∈ range H, ∑ s ∈ Sidx, g s j = ∑ n ∈ Icc L₁ L₂, f n := by
        intro j hj
        rw [mem_range] at hj
        dsimp only [g]
        rw [← Finset.sum_filter]
        have hflt : Sidx.filter (fun s => L₁ + j ≤ s ∧ s ≤ L₂ + j) = Icc (L₁ + j) (L₂ + j) := by
          ext s; simp only [Sidx, mem_filter, mem_Icc]; omega
        rw [hflt]
        refine Finset.sum_bij (fun s _ => s - j) ?_ ?_ ?_ ?_
        · intro s hs; simp only [mem_Icc] at hs ⊢; omega
        · intro s₁ hs₁ s₂ hs₂ heq; simp only [mem_Icc] at hs₁ hs₂; omega
        · intro n hn
          refine ⟨n + j, ?_, by omega⟩
          simp only [mem_Icc] at hn ⊢; omega
        · intro s _; rfl
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hcs : ((H : ℝ) * ‖∑ n ∈ Icc L₁ L₂, f n‖) ^ 2 ≤
        (Sidx.card : ℝ) * ∑ s ∈ Sidx, ‖∑ j ∈ range H, g s j‖ ^ 2 := by
      have h1 : (H : ℝ) * ‖∑ n ∈ Icc L₁ L₂, f n‖ = ‖∑ s ∈ Sidx, ∑ j ∈ range H, g s j‖ := by
        rw [hsum_id, norm_mul, Complex.norm_natCast]
      have h2 : ‖∑ s ∈ Sidx, ∑ j ∈ range H, g s j‖ ≤ ∑ s ∈ Sidx, ‖∑ j ∈ range H, g s j‖ :=
        norm_sum_le _ _
      have h3 : (∑ s ∈ Sidx, ‖∑ j ∈ range H, g s j‖) ^ 2 ≤
          (Sidx.card : ℝ) * ∑ s ∈ Sidx, ‖∑ j ∈ range H, g s j‖ ^ 2 := by
        simpa using Finset.sum_mul_sq_le_sq_mul_sq Sidx (fun _ => (1 : ℝ))
          (fun s => ‖∑ j ∈ range H, g s j‖)
      calc ((H : ℝ) * ‖∑ n ∈ Icc L₁ L₂, f n‖) ^ 2
          = ‖∑ s ∈ Sidx, ∑ j ∈ range H, g s j‖ ^ 2 := by rw [h1]
        _ ≤ (∑ s ∈ Sidx, ‖∑ j ∈ range H, g s j‖) ^ 2 := by
          exact pow_le_pow_left₀ (norm_nonneg _) h2 2
        _ ≤ (Sidx.card : ℝ) * ∑ s ∈ Sidx, ‖∑ j ∈ range H, g s j‖ ^ 2 := h3
    have hnorm_sq : ∀ s ∈ Sidx, ‖∑ j ∈ range H, g s j‖ ^ 2 =
        ∑ j₁ ∈ range H, ∑ j₂ ∈ range H, (g s j₁ * starRingEnd ℂ (g s j₂)).re := by
      intro s _
      have hmc : ((∑ j ∈ range H, g s j) * starRingEnd ℂ (∑ j ∈ range H, g s j)).re =
          ‖∑ j ∈ range H, g s j‖ ^ 2 := by
        rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      rw [← hmc, map_sum, Finset.sum_mul]
      simp_rw [Finset.mul_sum, Complex.re_sum]
    have hswap : ∑ s ∈ Sidx, ‖∑ j ∈ range H, g s j‖ ^ 2 =
        ∑ j₁ ∈ range H, ∑ j₂ ∈ range H,
          ∑ s ∈ Sidx, (g s j₁ * starRingEnd ℂ (g s j₂)).re := by
      rw [Finset.sum_congr rfl hnorm_sq]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_comm
    let T : ℕ → ℝ := fun r =>
      (∑ n ∈ (Icc L₁ L₂).filter (fun n => n + r ≤ L₂),
        f n * starRingEnd ℂ (f (n + r))).re
    have hdiag : ∀ j ∈ range H,
        ∑ s ∈ Sidx, (g s j * starRingEnd ℂ (g s j)).re = ∑ n ∈ Icc L₁ L₂, ‖f n‖ ^ 2 := by
      intro j hj
      rw [mem_range] at hj
      have hre : ∀ s, (g s j * starRingEnd ℂ (g s j)).re =
          if L₁ + j ≤ s ∧ s ≤ L₂ + j then ‖f (s - j)‖ ^ 2 else 0 := by
        intro s
        dsimp only [g]
        split_ifs
        · rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
        · simp
      simp_rw [hre, ← Finset.sum_filter]
      have hflt : Sidx.filter (fun s => L₁ + j ≤ s ∧ s ≤ L₂ + j) = Icc (L₁ + j) (L₂ + j) := by
        ext s; simp only [Sidx, mem_filter, mem_Icc]; omega
      rw [hflt]
      refine Finset.sum_bij (fun s _ => s - j) ?_ ?_ ?_ ?_
      · intro s hs; simp only [mem_Icc] at hs ⊢; omega
      · intro s₁ hs₁ s₂ hs₂ heq; simp only [mem_Icc] at hs₁ hs₂; omega
      · intro n hn
        refine ⟨n + j, ?_, by omega⟩
        simp only [mem_Icc] at hn ⊢; omega
      · intro s _; rfl
    have hoff_lt : ∀ j₁ ∈ range H, ∀ j₂ ∈ range H, j₁ < j₂ →
        ∑ s ∈ Sidx, (g s j₁ * starRingEnd ℂ (g s j₂)).re = T (j₂ - j₁) := by
      intro j₁ hj₁ j₂ hj₂ hlt
      rw [mem_range] at hj₁ hj₂
      have hterm : ∀ s, (g s j₁ * starRingEnd ℂ (g s j₂)).re =
          if L₁ + j₂ ≤ s ∧ s ≤ L₂ + j₁ then
            (f (s - j₂) * starRingEnd ℂ (f (s - j₁))).re else 0 := by
        intro s
        dsimp only [g]
        by_cases hcond : L₁ + j₂ ≤ s ∧ s ≤ L₂ + j₁
        · rw [if_pos (by omega), if_pos (by omega), if_pos hcond]
          have hconj : (f (s - j₁) * starRingEnd ℂ (f (s - j₂))).re =
              (starRingEnd ℂ (f (s - j₁) * starRingEnd ℂ (f (s - j₂)))).re := by
            rw [Complex.conj_re]
          rw [hconj, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
          simp [mul_comm]
        · rw [if_neg hcond]
          by_cases h1 : L₁ + j₁ ≤ s ∧ s ≤ L₂ + j₁
          · rw [if_pos h1, if_neg (by omega)]; simp
          · rw [if_neg h1]; simp
      simp_rw [hterm, ← Finset.sum_filter]
      have hflt : Sidx.filter (fun s => L₁ + j₂ ≤ s ∧ s ≤ L₂ + j₁) = Icc (L₁ + j₂) (L₂ + j₁) := by
        ext s; simp only [Sidx, mem_filter, mem_Icc]; omega
      rw [hflt]
      dsimp only [T]
      rw [Complex.re_sum]
      refine Finset.sum_bij (fun s _ => s - j₂) ?_ ?_ ?_ ?_
      · intro s hs; simp only [mem_Icc, mem_filter] at hs ⊢; omega
      · intro s₁ hs₁ s₂ hs₂ heq; simp only [mem_Icc] at hs₁ hs₂; omega
      · intro n hn
        simp only [mem_filter, mem_Icc] at hn
        refine ⟨n + j₂, ?_, by omega⟩
        simp only [mem_Icc]; omega
      · intro s hs
        simp only [mem_Icc] at hs
        have heq : s - j₁ = s - j₂ + (j₂ - j₁) := by omega
        rw [heq]
    have hoff_gt : ∀ j₁ ∈ range H, ∀ j₂ ∈ range H, j₂ < j₁ →
        ∑ s ∈ Sidx, (g s j₁ * starRingEnd ℂ (g s j₂)).re = T (j₁ - j₂) := by
      intro j₁ hj₁ j₂ hj₂ hlt
      rw [← hoff_lt j₂ hj₂ j₁ hj₁ hlt]
      refine Finset.sum_congr rfl fun s _ => ?_
      have hconj : (g s j₁ * starRingEnd ℂ (g s j₂)).re =
          (starRingEnd ℂ (g s j₁ * starRingEnd ℂ (g s j₂))).re := by rw [Complex.conj_re]
      rw [hconj, map_mul]
      simp [mul_comm]
    let F : ℕ × ℕ → ℝ := fun p => ∑ s ∈ Sidx, (g s p.1 * starRingEnd ℂ (g s p.2)).re
    have hpair_sum : ∑ j₁ ∈ range H, ∑ j₂ ∈ range H, F (j₁, j₂) =
        (H : ℝ) * ∑ n ∈ Icc L₁ L₂, ‖f n‖ ^ 2 +
          2 * ∑ r ∈ Icc 1 (H - 1), ((H - r : ℕ) : ℝ) * T r := by
      rw [← Finset.sum_product']
      let P := range H ×ˢ range H
      let P_eq := P.filter (fun p => p.1 = p.2)
      let P_lt := P.filter (fun p => p.1 < p.2)
      let P_gt := P.filter (fun p => p.2 < p.1)
      have hunion : P = (P_eq ∪ P_lt) ∪ P_gt := by
        ext ⟨j₁, j₂⟩
        simp only [P, P_eq, P_lt, P_gt, mem_union, mem_filter]
        constructor
        · intro h
          rcases lt_trichotomy j₁ j₂ with hlt | heq | hgt
          · exact Or.inl (Or.inr ⟨h, hlt⟩)
          · exact Or.inl (Or.inl ⟨h, heq⟩)
          · exact Or.inr ⟨h, hgt⟩
        · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      have hd1 : Disjoint P_eq P_lt := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
      have hd2 : Disjoint (P_eq ∪ P_lt) P_gt := by
        rw [Finset.disjoint_union_left]
        exact ⟨Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega,
          Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega⟩
      have hPe : ∑ p ∈ P_eq, F p = (H : ℝ) * ∑ n ∈ Icc L₁ L₂, ‖f n‖ ^ 2 := by
        have hbij : ∑ p ∈ P_eq, F p = ∑ j ∈ range H, F (j, j) := by
          refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
          · intro ⟨j₁, j₂⟩ hp; simp only [P_eq, P, mem_filter, mem_product] at hp; exact hp.1.1
          · intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
            simp only [P_eq, mem_filter] at h₁ h₂
            simp only [Prod.mk.injEq]; exact ⟨heq, by omega⟩
          · intro j hj
            refine ⟨(j, j), ?_, rfl⟩
            simp only [P_eq, P, mem_filter, mem_product]; exact ⟨⟨hj, hj⟩, trivial⟩
          · intro ⟨j₁, j₂⟩ hp
            simp only [P_eq, mem_filter] at hp
            rw [hp.2]
        rw [hbij]
        have hcongr : ∑ j ∈ range H, F (j, j) = ∑ _j ∈ range H, ∑ n ∈ Icc L₁ L₂, ‖f n‖ ^ 2 :=
          Finset.sum_congr rfl fun j hj => hdiag j hj
        rw [hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hPlt : ∑ p ∈ P_lt, F p = ∑ r ∈ Icc 1 (H - 1), ((H - r : ℕ) : ℝ) * T r := by
        have hmaps : ∀ p ∈ P_lt, p.2 - p.1 ∈ Icc 1 (H - 1) := by
          intro ⟨j₁, j₂⟩ hp
          simp only [P_lt, P, mem_filter, mem_product, mem_range, mem_Icc] at hp ⊢; omega
        rw [← Finset.sum_fiberwise_of_maps_to hmaps]
        refine Finset.sum_congr rfl fun r hr => ?_
        rw [mem_Icc] at hr
        have hcongr : ∑ p ∈ P_lt.filter (fun p => p.2 - p.1 = r), F p =
            ∑ _p ∈ P_lt.filter (fun p => p.2 - p.1 = r), T r := by
          refine Finset.sum_congr rfl fun p hp => ?_
          rcases p with ⟨j₁, j₂⟩
          simp only [P_lt, P, mem_filter, mem_product] at hp
          rw [← hp.2]
          exact hoff_lt j₁ hp.1.1.1 j₂ hp.1.1.2 hp.1.2
        rw [hcongr, Finset.sum_const, nsmul_eq_mul]
        congr 1
        have hcard : (P_lt.filter (fun p => p.2 - p.1 = r)).card = H - r := by
          rw [← Finset.card_range (H - r)]
          refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
          · intro ⟨j₁, j₂⟩ hp
            simp only [P_lt, P, mem_filter, mem_product, mem_range] at hp ⊢; omega
          · intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
            simp only [P_lt, mem_filter] at h₁ h₂
            simp only [Prod.mk.injEq]; exact ⟨heq, by omega⟩
          · intro j₁ hj₁
            rw [mem_range] at hj₁
            refine ⟨(j₁, j₁ + r), ?_, rfl⟩
            simp only [P_lt, P, mem_filter, mem_product, mem_range]; omega
        rw [hcard]
      have hPgt : ∑ p ∈ P_gt, F p = ∑ p ∈ P_lt, F p := by
        refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
        · intro ⟨j₁, j₂⟩ hp; simp only [P_gt, P_lt, P, mem_filter, mem_product] at hp ⊢
          exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
        · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ heq
          simp only [Prod.mk.injEq] at heq
          exact Prod.ext heq.2 heq.1
        · intro ⟨j₁, j₂⟩ hp
          simp only [P_lt, P, mem_filter, mem_product] at hp
          refine ⟨(j₂, j₁), ?_, rfl⟩
          simp only [P_gt, P, mem_filter, mem_product]
          exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
        · intro ⟨j₁, j₂⟩ hp
          simp only [P_gt, P, mem_filter, mem_product] at hp
          dsimp only [F]
          rw [hoff_gt j₁ hp.1.1 j₂ hp.1.2 hp.2, hoff_lt j₂ hp.1.2 j₁ hp.1.1 hp.2]
      calc ∑ p ∈ P, F p
          = (∑ p ∈ P_eq, F p) + (∑ p ∈ P_lt, F p) + ∑ p ∈ P_gt, F p := by
            rw [hunion, Finset.sum_union hd2, Finset.sum_union hd1]
        _ = (H : ℝ) * ∑ n ∈ Icc L₁ L₂, ‖f n‖ ^ 2 +
              2 * ∑ r ∈ Icc 1 (H - 1), ((H - r : ℕ) : ℝ) * T r := by
            rw [hPe, hPgt, hPlt]; ring
    have hnn_sum : 0 ≤ ∑ s ∈ Sidx, ‖∑ j ∈ range H, g s j‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hScard_le : (Sidx.card : ℝ) ≤ (((Icc L₁ L₂).card + H : ℕ) : ℝ) := by
      have hc : Sidx.card ≤ (Icc L₁ L₂).card + H := by
        dsimp only [Sidx]
        rw [Nat.card_Icc, Nat.card_Icc]
        omega
      exact_mod_cast hc
    have hstep1 : ((H : ℝ) * ‖∑ n ∈ Icc L₁ L₂, f n‖) ^ 2 ≤
        (((Icc L₁ L₂).card + H : ℕ) : ℝ) *
          ((H : ℝ) * ∑ n ∈ Icc L₁ L₂, ‖f n‖ ^ 2 +
            2 * ∑ r ∈ Icc 1 (H - 1), ((H - r : ℕ) : ℝ) * T r) := by
      calc ((H : ℝ) * ‖∑ n ∈ Icc L₁ L₂, f n‖) ^ 2
          ≤ (Sidx.card : ℝ) * ∑ s ∈ Sidx, ‖∑ j ∈ range H, g s j‖ ^ 2 := hcs
        _ ≤ (((Icc L₁ L₂).card + H : ℕ) : ℝ) * ∑ s ∈ Sidx, ‖∑ j ∈ range H, g s j‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hScard_le hnn_sum
        _ = (((Icc L₁ L₂).card + H : ℕ) : ℝ) *
              ((H : ℝ) * ∑ n ∈ Icc L₁ L₂, ‖f n‖ ^ 2 +
                2 * ∑ r ∈ Icc 1 (H - 1), ((H - r : ℕ) : ℝ) * T r) := by
            rw [hswap]; exact congrArg _ hpair_sum
    have hdiv_eq :
        ((H : ℝ) * ∑ n ∈ Icc L₁ L₂, ‖f n‖ ^ 2 +
          2 * ∑ r ∈ Icc 1 (H - 1), ((H - r : ℕ) : ℝ) * T r) / (H : ℝ) =
        ∑ n ∈ Icc L₁ L₂, ‖f n‖ ^ 2 +
          2 * ∑ r ∈ Icc 1 (H - 1), (1 - (r : ℝ) / (H : ℝ)) * T r := by
      rw [add_div, mul_div_cancel_left₀ _ hHpos.ne', mul_div_assoc, Finset.sum_div]
      congr 2
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [mem_Icc] at hr
      have hcast : ((H - r : ℕ) : ℝ) = (H : ℝ) - (r : ℝ) := Nat.cast_sub (by omega)
      rw [hcast, mul_div_right_comm]
      congr 1
      field_simp [hHpos.ne']
    have hH2pos : (0 : ℝ) < (H : ℝ) ^ 2 := sq_pos_of_pos hHpos
    rw [mul_pow] at hstep1
    have hstep2 := (le_div_iff₀' hH2pos).mpr hstep1
    have hrew : (((Icc L₁ L₂).card + H : ℕ) : ℝ) *
        ((H : ℝ) * ∑ n ∈ Icc L₁ L₂, ‖f n‖ ^ 2 +
          2 * ∑ r ∈ Icc 1 (H - 1), ((H - r : ℕ) : ℝ) * T r) / (H : ℝ) ^ 2 =
        (((Icc L₁ L₂).card + H : ℕ) : ℝ) / (H : ℝ) *
          (((H : ℝ) * ∑ n ∈ Icc L₁ L₂, ‖f n‖ ^ 2 +
            2 * ∑ r ∈ Icc 1 (H - 1), ((H - r : ℕ) : ℝ) * T r) / (H : ℝ)) := by
      field_simp [hHpos.ne']
    rw [hrew, hdiv_eq] at hstep2
    simpa only [T] using hstep2
  · have hemp : Icc L₁ L₂ = ∅ := Finset.Icc_eq_empty hle
    simp [hemp]

private lemma bilinear_inner_m_bound
    {X : ℝ} (hX : 0 < X) {N₀ N₁ M L₁ L₂ shift r n : ℕ}
    (hM : 2 ≤ M) (hL₁ : 1 ≤ L₁) (hr : 1 ≤ r) (hn1 : L₁ ≤ n) (hn2 : n + r ≤ L₂)
    (b : ℕ → ℝ) :
    let P : ℕ → ℕ → Prop := fun m t => N₀ < m * t ∧ m * t ≤ N₁ ∧ t + shift ≤ m
    let c : ℕ → ℕ → ℂ := fun m t =>
      if P m t then (b t : ℂ) * e (X / ((m : ℝ) * (t : ℝ))) else 0
    let Km := 15 * Real.sqrt (X / (M : ℝ)) / (L₁ : ℝ) +
      32 * (M : ℝ) * Real.sqrt ((M : ℝ) / X) * (L₂ : ℝ)
    ‖∑ m ∈ Ioc M (2 * M), c m n * starRingEnd ℂ (c m (n + r))‖ ≤
      |b n| * |b (n + r)| * (Km * Real.sqrt (r : ℝ)) := by
  intro P c Km
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hL₁pos : (0 : ℝ) < (L₁ : ℝ) := by exact_mod_cast (show 0 < L₁ by omega)
  have hL₂pos : (0 : ℝ) < (L₂ : ℝ) := by exact_mod_cast (show 0 < L₂ by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hnr_pos : (0 : ℝ) < ((n + r : ℕ) : ℝ) := by exact_mod_cast (show 0 < n + r by omega)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hB3_le : ((2 * M : ℕ) : ℝ) * (((2 * M : ℕ) : ℝ) + 1) * (((2 * M : ℕ) : ℝ) + 2) ≤
      16 * (M : ℝ) ^ 3 := by
    have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    push_cast
    nlinarith [sq_nonneg ((M : ℝ) - 2)]
  let α : ℝ := X * (r : ℝ) / ((n : ℝ) * ((n + r : ℕ) : ℝ))
  have hα_pos : 0 < α := by positivity
  let m_lo := max (max (M + 1) (N₀ / n + 1)) (n + r + shift)
  let m_hi := min (2 * M) (N₁ / (n + r))
  have hflt_eq : (Ioc M (2 * M)).filter (fun m => P m n ∧ P m (n + r)) = Icc m_lo m_hi := by
    ext m
    simp only [mem_filter, mem_Ioc, mem_Icc, P, m_lo, m_hi, max_le_iff, le_min_iff]
    have hn0 : 0 < n := by omega
    have hnr0 : 0 < n + r := by omega
    have hdiv1 : N₀ / n + 1 ≤ m ↔ N₀ < m * n := by
      rw [show N₀ / n + 1 ≤ m ↔ N₀ / n < m by omega, Nat.div_lt_iff_lt_mul hn0, mul_comm]
    have hdiv2 : m ≤ N₁ / (n + r) ↔ m * (n + r) ≤ N₁ := Nat.le_div_iff_mul_le hnr0
    constructor
    · intro ⟨⟨hM1, hM2⟩, ⟨h1, _, _⟩, ⟨_, h5, h6⟩⟩
      exact ⟨⟨⟨by omega, hdiv1.mpr h1⟩, h6⟩, hM2, hdiv2.mpr h5⟩
    · intro ⟨⟨⟨hM1, h1⟩, h6⟩, hM2, h5⟩
      have h1' := hdiv1.mp h1
      have h5' := hdiv2.mp h5
      have hmn_le : m * n ≤ m * (n + r) := Nat.mul_le_mul_left m (by omega)
      exact ⟨⟨by omega, hM2⟩, ⟨h1', le_trans hmn_le h5', by omega⟩,
        ⟨lt_of_lt_of_le h1' hmn_le, h5', h6⟩⟩
  have hterm_eq : ∑ m ∈ Ioc M (2 * M), c m n * starRingEnd ℂ (c m (n + r)) =
      ((b n * b (n + r) : ℝ) : ℂ) * ∑ m ∈ Icc m_lo m_hi, e (α / (m : ℝ)) := by
    have hpt : ∀ m ∈ Ioc M (2 * M),
        c m n * starRingEnd ℂ (c m (n + r)) =
          if P m n ∧ P m (n + r) then
            ((b n * b (n + r) : ℝ) : ℂ) * e (α / (m : ℝ))
          else 0 := by
      intro m hm
      have hmpos : (0 : ℝ) < (m : ℝ) := by
        rw [mem_Ioc] at hm; exact_mod_cast (show 0 < m by omega)
      dsimp only [c]
      by_cases h1 : P m n
      · by_cases h2 : P m (n + r)
        · rw [if_pos h1, if_pos h2, if_pos ⟨h1, h2⟩, map_mul, Complex.conj_ofReal]
          have hphase : X / ((m : ℝ) * (n : ℝ)) - X / ((m : ℝ) * ((n + r : ℕ) : ℝ)) =
              α / (m : ℝ) := by
            dsimp only [α]
            push_cast
            field_simp [hmpos.ne', hn_pos.ne', hnr_pos.ne']
            ring
          calc (b n : ℂ) * e (X / ((m : ℝ) * (n : ℝ))) *
                  ((b (n + r) : ℂ) * starRingEnd ℂ (e (X / ((m : ℝ) * ((n + r : ℕ) : ℝ)))))
              = ((b n * b (n + r) : ℝ) : ℂ) *
                  (e (X / ((m : ℝ) * (n : ℝ))) *
                    starRingEnd ℂ (e (X / ((m : ℝ) * ((n + r : ℕ) : ℝ))))) := by
                push_cast; ring
            _ = ((b n * b (n + r) : ℝ) : ℂ) * e (α / (m : ℝ)) := by
                rw [← e_sub, hphase]
        · simp [h1, h2]
      · simp [h1]
    rw [Finset.sum_congr rfl hpt, ← Finset.sum_filter, hflt_eq, Finset.mul_sum]
  rw [hterm_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hvdc := reciprocal_exp_sum_subinterval hα_pos (A := M) (B := 2 * M) (a := m_lo) (b := m_hi)
    (by omega) (le_trans (le_trans (by omega) (le_max_left (M + 1) _)) (le_max_left _ _))
    (min_le_left _ _)
  have hα_hi : α ≤ X * (r : ℝ) / (L₁ : ℝ) ^ 2 := by
    dsimp only [α]
    have hden : (L₁ : ℝ) ^ 2 ≤ (n : ℝ) * ((n + r : ℕ) : ℝ) := by
      have h1 : (L₁ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      have h2 : (L₁ : ℝ) ≤ ((n + r : ℕ) : ℝ) := by exact_mod_cast (show L₁ ≤ n + r by omega)
      nlinarith
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden
  have hα_lo : X * (r : ℝ) / (L₂ : ℝ) ^ 2 ≤ α := by
    dsimp only [α]
    have hden : (n : ℝ) * ((n + r : ℕ) : ℝ) ≤ (L₂ : ℝ) ^ 2 := by
      have h1 : (n : ℝ) ≤ (L₂ : ℝ) := by exact_mod_cast (show n ≤ L₂ by omega)
      have h2 : ((n + r : ℕ) : ℝ) ≤ (L₂ : ℝ) := by exact_mod_cast hn2
      nlinarith
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden
  have ht1 : 5 * Real.sqrt (α * ((2 * M : ℕ) : ℝ) * (((2 * M : ℕ) : ℝ) + 1) *
      (((2 * M : ℕ) : ℝ) + 2) / 2) / (M : ℝ) ^ 2 ≤
      15 * Real.sqrt (X / (M : ℝ)) / (L₁ : ℝ) * Real.sqrt (r : ℝ) := by
    have hrad : α * ((2 * M : ℕ) : ℝ) * (((2 * M : ℕ) : ℝ) + 1) *
        (((2 * M : ℕ) : ℝ) + 2) / 2 ≤
        9 * (X / (M : ℝ)) * (r : ℝ) * ((M : ℝ) ^ 2 / (L₁ : ℝ)) ^ 2 := by
      have h1 : α * (((2 * M : ℕ) : ℝ) * (((2 * M : ℕ) : ℝ) + 1) * (((2 * M : ℕ) : ℝ) + 2)) ≤
          (X * (r : ℝ) / (L₁ : ℝ) ^ 2) * (16 * (M : ℝ) ^ 3) :=
        mul_le_mul hα_hi hB3_le (by positivity) (by positivity)
      have h2 : (X * (r : ℝ) / (L₁ : ℝ) ^ 2) * (16 * (M : ℝ) ^ 3) / 2 =
          8 * (X / (M : ℝ)) * (r : ℝ) * ((M : ℝ) ^ 2 / (L₁ : ℝ)) ^ 2 := by
        field_simp [hMpos.ne', hL₁pos.ne']; ring
      have h3 : 0 ≤ (X / (M : ℝ)) * (r : ℝ) * ((M : ℝ) ^ 2 / (L₁ : ℝ)) ^ 2 := by positivity
      linarith
    have hsq : Real.sqrt (α * ((2 * M : ℕ) : ℝ) * (((2 * M : ℕ) : ℝ) + 1) *
        (((2 * M : ℕ) : ℝ) + 2) / 2) ≤
        3 * Real.sqrt (X / (M : ℝ)) * Real.sqrt (r : ℝ) * ((M : ℝ) ^ 2 / (L₁ : ℝ)) := by
      calc Real.sqrt _
          ≤ Real.sqrt (9 * (X / (M : ℝ)) * (r : ℝ) * ((M : ℝ) ^ 2 / (L₁ : ℝ)) ^ 2) :=
            Real.sqrt_le_sqrt hrad
        _ = Real.sqrt 9 * Real.sqrt (X / (M : ℝ)) * Real.sqrt (r : ℝ) *
              Real.sqrt (((M : ℝ) ^ 2 / (L₁ : ℝ)) ^ 2) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
              Real.sqrt_mul (by positivity)]
        _ = 3 * Real.sqrt (X / (M : ℝ)) * Real.sqrt (r : ℝ) * ((M : ℝ) ^ 2 / (L₁ : ℝ)) := by
            rw [show Real.sqrt (9 : ℝ) = 3 by norm_num, Real.sqrt_sq (by positivity)]
    calc 5 * Real.sqrt _ / (M : ℝ) ^ 2
        ≤ 5 * (3 * Real.sqrt (X / (M : ℝ)) * Real.sqrt (r : ℝ) *
            ((M : ℝ) ^ 2 / (L₁ : ℝ))) / (M : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ = 15 * Real.sqrt (X / (M : ℝ)) / (L₁ : ℝ) * Real.sqrt (r : ℝ) := by
          field_simp [hMpos.ne', hL₁pos.ne']; ring
  have ht2 : 11 * Real.sqrt (((2 * M : ℕ) : ℝ) * (((2 * M : ℕ) : ℝ) + 1) *
      (((2 * M : ℕ) : ℝ) + 2) / (2 * α)) ≤
      32 * (M : ℝ) * Real.sqrt ((M : ℝ) / X) * (L₂ : ℝ) * Real.sqrt (r : ℝ) := by
    have h1r : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hrad : ((2 * M : ℕ) : ℝ) * (((2 * M : ℕ) : ℝ) + 1) *
        (((2 * M : ℕ) : ℝ) + 2) / (2 * α) ≤
        8 * ((M : ℝ) * (L₂ : ℝ)) ^ 2 * ((M : ℝ) / X) * (r : ℝ) := by
      have h1 : ((2 * M : ℕ) : ℝ) * (((2 * M : ℕ) : ℝ) + 1) *
          (((2 * M : ℕ) : ℝ) + 2) / (2 * α) ≤
          (16 * (M : ℝ) ^ 3) / (2 * (X * (r : ℝ) / (L₂ : ℝ) ^ 2)) :=
        div_le_div₀ (by positivity) hB3_le (by positivity) (by linarith)
      have h2 : (16 * (M : ℝ) ^ 3) / (2 * (X * (r : ℝ) / (L₂ : ℝ) ^ 2)) =
          8 * ((M : ℝ) * (L₂ : ℝ)) ^ 2 * ((M : ℝ) / X) / (r : ℝ) := by
        field_simp [hX.ne', hr_pos.ne', hL₂pos.ne']; ring
      have h3 : 8 * ((M : ℝ) * (L₂ : ℝ)) ^ 2 * ((M : ℝ) / X) / (r : ℝ) ≤
          8 * ((M : ℝ) * (L₂ : ℝ)) ^ 2 * ((M : ℝ) / X) * (r : ℝ) := by
        rw [div_le_iff₀ hr_pos]
        have hnn : 0 ≤ 8 * ((M : ℝ) * (L₂ : ℝ)) ^ 2 * ((M : ℝ) / X) := by positivity
        have h1r2 : 1 ≤ (r : ℝ) * (r : ℝ) := by nlinarith
        nlinarith
      linarith
    have hsq : Real.sqrt (((2 * M : ℕ) : ℝ) * (((2 * M : ℕ) : ℝ) + 1) *
        (((2 * M : ℕ) : ℝ) + 2) / (2 * α)) ≤
        Real.sqrt 8 * ((M : ℝ) * (L₂ : ℝ)) * Real.sqrt ((M : ℝ) / X) * Real.sqrt (r : ℝ) := by
      calc Real.sqrt _
          ≤ Real.sqrt (8 * ((M : ℝ) * (L₂ : ℝ)) ^ 2 * ((M : ℝ) / X) * (r : ℝ)) :=
            Real.sqrt_le_sqrt hrad
        _ = Real.sqrt 8 * Real.sqrt (((M : ℝ) * (L₂ : ℝ)) ^ 2) *
              Real.sqrt ((M : ℝ) / X) * Real.sqrt (r : ℝ) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
              Real.sqrt_mul (by positivity)]
        _ = Real.sqrt 8 * ((M : ℝ) * (L₂ : ℝ)) * Real.sqrt ((M : ℝ) / X) * Real.sqrt (r : ℝ) := by
            rw [Real.sqrt_sq (by positivity)]
    have h11s8 : 11 * Real.sqrt 8 ≤ 32 := by
      have h8 : Real.sqrt 8 ≤ 32 / 11 := by
        rw [Real.sqrt_le_left (by norm_num)]; norm_num
      linarith
    calc 11 * Real.sqrt _
        ≤ (11 * Real.sqrt 8) * (((M : ℝ) * (L₂ : ℝ)) * Real.sqrt ((M : ℝ) / X) * Real.sqrt (r : ℝ)) := by
          nlinarith
      _ ≤ 32 * (((M : ℝ) * (L₂ : ℝ)) * Real.sqrt ((M : ℝ) / X) * Real.sqrt (r : ℝ)) :=
          mul_le_mul_of_nonneg_right h11s8 (by positivity)
      _ = 32 * (M : ℝ) * Real.sqrt ((M : ℝ) / X) * (L₂ : ℝ) * Real.sqrt (r : ℝ) := by ring
  calc ‖∑ m ∈ Icc m_lo m_hi, e (α / (m : ℝ))‖
      ≤ 5 * Real.sqrt (α * ((2 * M : ℕ) : ℝ) * (((2 * M : ℕ) : ℝ) + 1) *
          (((2 * M : ℕ) : ℝ) + 2) / 2) / (M : ℝ) ^ 2 +
        11 * Real.sqrt (((2 * M : ℕ) : ℝ) * (((2 * M : ℕ) : ℝ) + 1) *
          (((2 * M : ℕ) : ℝ) + 2) / (2 * α)) := hvdc
    _ ≤ 15 * Real.sqrt (X / (M : ℝ)) / (L₁ : ℝ) * Real.sqrt (r : ℝ) +
        32 * (M : ℝ) * Real.sqrt ((M : ℝ) / X) * (L₂ : ℝ) * Real.sqrt (r : ℝ) := by linarith
    _ = Km * Real.sqrt (r : ℝ) := by dsimp only [Km]; ring

private lemma bilinear_reciprocal_sum_bound
    {X : ℝ} (hX : 0 < X) {N₀ N₁ M L₁ L₂ shift H : ℕ}
    (hM : 2 ≤ M) (hL₁ : 1 ≤ L₁) (hH : 1 ≤ H)
    (a b : ℕ → ℝ) :
    ‖∑ m ∈ Ioc M (2 * M), (a m : ℂ) *
      ∑ n ∈ Icc L₁ L₂,
        if N₀ < m * n ∧ m * n ≤ N₁ ∧ n + shift ≤ m then
          (b n : ℂ) * e (X / ((m : ℝ) * (n : ℝ)))
        else 0‖ ^ 2 ≤
      (∑ m ∈ Ioc M (2 * M), (a m) ^ 2) * (∑ n ∈ Icc L₁ L₂, (b n) ^ 2) *
        ((((Icc L₁ L₂).card + H : ℕ) : ℝ) / (H : ℝ)) *
        ((M : ℝ) + 2 * (15 * Real.sqrt (X / (M : ℝ)) / (L₁ : ℝ) +
          32 * (M : ℝ) * Real.sqrt ((M : ℝ) / X) * (L₂ : ℝ)) *
          (H : ℝ) * Real.sqrt (H : ℝ)) := by
  set A₂ : ℝ := ∑ m ∈ Ioc M (2 * M), (a m) ^ 2
  set B₂ : ℝ := ∑ n ∈ Icc L₁ L₂, (b n) ^ 2
  set Km : ℝ := 15 * Real.sqrt (X / (M : ℝ)) / (L₁ : ℝ) +
    32 * (M : ℝ) * Real.sqrt ((M : ℝ) / X) * (L₂ : ℝ)
  have hA2_nn : 0 ≤ A₂ := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hB2_nn : 0 ≤ B₂ := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hKm_nn : 0 ≤ Km := by dsimp [Km]; positivity
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
  let P : ℕ → ℕ → Prop := fun m n => N₀ < m * n ∧ m * n ≤ N₁ ∧ n + shift ≤ m
  let c : ℕ → ℕ → ℂ := fun m n =>
    if P m n then (b n : ℂ) * e (X / ((m : ℝ) * (n : ℝ))) else 0
  let inner : ℕ → ℂ := fun m => ∑ n ∈ Icc L₁ L₂, c m n
  have hCS_m : ‖∑ m ∈ Ioc M (2 * M), (a m : ℂ) * inner m‖ ^ 2 ≤
      A₂ * ∑ m ∈ Ioc M (2 * M), ‖inner m‖ ^ 2 := by
    have htri : ‖∑ m ∈ Ioc M (2 * M), (a m : ℂ) * inner m‖ ≤
        ∑ m ∈ Ioc M (2 * M), |a m| * ‖inner m‖ := by
      calc ‖∑ m ∈ Ioc M (2 * M), (a m : ℂ) * inner m‖
          ≤ ∑ m ∈ Ioc M (2 * M), ‖(a m : ℂ) * inner m‖ := norm_sum_le _ _
        _ = ∑ m ∈ Ioc M (2 * M), |a m| * ‖inner m‖ := by
          refine Finset.sum_congr rfl fun m _ => by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Ioc M (2 * M)) (fun m => |a m|) (fun m => ‖inner m‖)
    have hA2_eq : ∑ m ∈ Ioc M (2 * M), |a m| ^ 2 = A₂ :=
      Finset.sum_congr rfl fun m _ => sq_abs _
    rw [hA2_eq] at hsq
    exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hsq
  have hstep1 : ∑ m ∈ Ioc M (2 * M), ‖inner m‖ ^ 2 ≤
      ((((Icc L₁ L₂).card + H : ℕ) : ℝ) / (H : ℝ)) *
        ((∑ m ∈ Ioc M (2 * M), ∑ n ∈ Icc L₁ L₂, ‖c m n‖ ^ 2) +
          2 * ∑ r ∈ Icc 1 (H - 1), (1 - (r : ℝ) / (H : ℝ)) *
            ∑ n ∈ (Icc L₁ L₂).filter (fun n => n + r ≤ L₂),
              (∑ m ∈ Ioc M (2 * M), c m n * starRingEnd ℂ (c m (n + r))).re) := by
    calc ∑ m ∈ Ioc M (2 * M), ‖inner m‖ ^ 2
        ≤ ∑ m ∈ Ioc M (2 * M),
            ((((Icc L₁ L₂).card + H : ℕ) : ℝ) / (H : ℝ)) *
              (∑ n ∈ Icc L₁ L₂, ‖c m n‖ ^ 2 +
                2 * ∑ r ∈ Icc 1 (H - 1), (1 - (r : ℝ) / (H : ℝ)) *
                  (∑ n ∈ (Icc L₁ L₂).filter (fun n => n + r ≤ L₂),
                    c m n * starRingEnd ℂ (c m (n + r))).re) :=
          Finset.sum_le_sum fun m _ => weyl_van_der_corput hH (c m)
      _ = ((((Icc L₁ L₂).card + H : ℕ) : ℝ) / (H : ℝ)) *
            ((∑ m ∈ Ioc M (2 * M), ∑ n ∈ Icc L₁ L₂, ‖c m n‖ ^ 2) +
              2 * ∑ r ∈ Icc 1 (H - 1), (1 - (r : ℝ) / (H : ℝ)) *
                ∑ n ∈ (Icc L₁ L₂).filter (fun n => n + r ≤ L₂),
                  (∑ m ∈ Ioc M (2 * M), c m n * starRingEnd ℂ (c m (n + r))).re) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
          congr 1; congr 1; congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [← Finset.mul_sum]
          congr 1
          simp_rw [Complex.re_sum]
          rw [Finset.sum_comm]
  have hdiag_le : ∑ m ∈ Ioc M (2 * M), ∑ n ∈ Icc L₁ L₂, ‖c m n‖ ^ 2 ≤ (M : ℝ) * B₂ := by
    have hpt : ∀ m ∈ Ioc M (2 * M), ∑ n ∈ Icc L₁ L₂, ‖c m n‖ ^ 2 ≤ B₂ := by
      intro m _
      refine Finset.sum_le_sum fun n _ => ?_
      dsimp only [c]
      split_ifs
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, e_norm, mul_one, sq_abs]
      · simp; exact sq_nonneg _
    calc ∑ m ∈ Ioc M (2 * M), ∑ n ∈ Icc L₁ L₂, ‖c m n‖ ^ 2
        ≤ ∑ _m ∈ Ioc M (2 * M), B₂ := Finset.sum_le_sum hpt
      _ = ((Ioc M (2 * M)).card : ℝ) * B₂ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = (M : ℝ) * B₂ := by rw [Nat.card_Ioc, show 2 * M - M = M by omega]
  have hoff_le : ∑ r ∈ Icc 1 (H - 1), (1 - (r : ℝ) / (H : ℝ)) *
        ∑ n ∈ (Icc L₁ L₂).filter (fun n => n + r ≤ L₂),
          (∑ m ∈ Ioc M (2 * M), c m n * starRingEnd ℂ (c m (n + r))).re ≤
      B₂ * Km * (H : ℝ) * Real.sqrt (H : ℝ) := by
    have hper_r : ∀ r ∈ Icc 1 (H - 1),
        (1 - (r : ℝ) / (H : ℝ)) *
          ∑ n ∈ (Icc L₁ L₂).filter (fun n => n + r ≤ L₂),
            (∑ m ∈ Ioc M (2 * M), c m n * starRingEnd ℂ (c m (n + r))).re ≤
        B₂ * Km * Real.sqrt (H : ℝ) := by
      intro r hr
      rw [mem_Icc] at hr
      have h1mr_nn : 0 ≤ 1 - (r : ℝ) / (H : ℝ) := by
        have hrH : (r : ℝ) ≤ (H : ℝ) := by exact_mod_cast (show r ≤ H by omega)
        have : (r : ℝ) / (H : ℝ) ≤ 1 := (div_le_one hHpos).mpr hrH
        linarith
      have h1mr_le : 1 - (r : ℝ) / (H : ℝ) ≤ 1 := by
        have : 0 ≤ (r : ℝ) / (H : ℝ) := by positivity
        linarith
      have hsum_n : ∑ n ∈ (Icc L₁ L₂).filter (fun n => n + r ≤ L₂),
            (∑ m ∈ Ioc M (2 * M), c m n * starRingEnd ℂ (c m (n + r))).re ≤
          B₂ * (Km * Real.sqrt (r : ℝ)) := by
        have h1 : ∑ n ∈ (Icc L₁ L₂).filter (fun n => n + r ≤ L₂),
              (∑ m ∈ Ioc M (2 * M), c m n * starRingEnd ℂ (c m (n + r))).re ≤
            ∑ n ∈ (Icc L₁ L₂).filter (fun n => n + r ≤ L₂),
              (|b n| * |b (n + r)|) * (Km * Real.sqrt (r : ℝ)) := by
          refine Finset.sum_le_sum fun n hn => ?_
          rw [mem_filter, mem_Icc] at hn
          exact (Complex.re_le_norm _).trans
            (bilinear_inner_m_bound hX hM hL₁ hr.1 hn.1.1 hn.2 b)
        have hcs_b : ∑ n ∈ (Icc L₁ L₂).filter (fun n => n + r ≤ L₂), |b n| * |b (n + r)| ≤ B₂ := by
          have hsq := Finset.sum_mul_sq_le_sq_mul_sq
            ((Icc L₁ L₂).filter (fun n => n + r ≤ L₂)) (fun n => |b n|) (fun n => |b (n + r)|)
          have hleft : ∑ n ∈ (Icc L₁ L₂).filter (fun n => n + r ≤ L₂), |b n| ^ 2 ≤ B₂ := by
            simp_rw [sq_abs]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ => sq_nonneg _)
          have hright : ∑ n ∈ (Icc L₁ L₂).filter (fun n => n + r ≤ L₂), |b (n + r)| ^ 2 ≤ B₂ := by
            simp_rw [sq_abs]
            have hbij : ∑ n ∈ (Icc L₁ L₂).filter (fun n => n + r ≤ L₂), (b (n + r)) ^ 2 =
                ∑ n ∈ (Icc L₁ L₂).filter (fun n => L₁ + r ≤ n), (b n) ^ 2 := by
              refine Finset.sum_bij (fun n _ => n + r) ?_ ?_ ?_ ?_
              · intro n hn; simp only [mem_filter, mem_Icc] at hn ⊢; omega
              · intro n₁ _ n₂ _ heq; omega
              · intro m hm
                simp only [mem_filter, mem_Icc] at hm
                refine ⟨m - r, ?_, by omega⟩
                simp only [mem_filter, mem_Icc]; omega
              · intro _ _; rfl
            rw [hbij]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ => sq_nonneg _)
          have hnn_sum : 0 ≤ ∑ n ∈ (Icc L₁ L₂).filter (fun n => n + r ≤ L₂), |b n| * |b (n + r)| :=
            Finset.sum_nonneg fun _ _ => by positivity
          nlinarith [mul_le_mul hleft hright (Finset.sum_nonneg fun _ _ => sq_nonneg _) hB2_nn]
        rw [← Finset.sum_mul] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right hcs_b (mul_nonneg hKm_nn (Real.sqrt_nonneg _)))
      have hsqr : Real.sqrt (r : ℝ) ≤ Real.sqrt (H : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast (show r ≤ H by omega))
      calc (1 - (r : ℝ) / (H : ℝ)) * _
          ≤ (1 - (r : ℝ) / (H : ℝ)) * (B₂ * (Km * Real.sqrt (r : ℝ))) :=
            mul_le_mul_of_nonneg_left hsum_n h1mr_nn
        _ ≤ 1 * (B₂ * (Km * Real.sqrt (r : ℝ))) :=
            mul_le_mul_of_nonneg_right h1mr_le
              (mul_nonneg hB2_nn (mul_nonneg hKm_nn (Real.sqrt_nonneg _)))
        _ ≤ B₂ * Km * Real.sqrt (H : ℝ) := by
            rw [one_mul, ← mul_assoc]
            exact mul_le_mul_of_nonneg_left hsqr (mul_nonneg hB2_nn hKm_nn)
    calc ∑ r ∈ Icc 1 (H - 1), _
        ≤ ∑ _r ∈ Icc 1 (H - 1), (B₂ * Km * Real.sqrt (H : ℝ)) := Finset.sum_le_sum hper_r
      _ = ((Icc 1 (H - 1)).card : ℝ) * (B₂ * Km * Real.sqrt (H : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (H : ℝ) * (B₂ * Km * Real.sqrt (H : ℝ)) := by
          have hc : ((Icc 1 (H - 1)).card : ℝ) ≤ (H : ℝ) := by
            rw [Nat.card_Icc]
            exact_mod_cast (show H - 1 + 1 - 1 ≤ H by omega)
          exact mul_le_mul_of_nonneg_right hc
            (mul_nonneg (mul_nonneg hB2_nn hKm_nn) (Real.sqrt_nonneg _))
      _ = B₂ * Km * (H : ℝ) * Real.sqrt (H : ℝ) := by ring
  have hfac_nn : 0 ≤ (((Icc L₁ L₂).card + H : ℕ) : ℝ) / (H : ℝ) := by positivity
  have hsum_inner : ∑ m ∈ Ioc M (2 * M), ‖inner m‖ ^ 2 ≤
      B₂ * ((((Icc L₁ L₂).card + H : ℕ) : ℝ) / (H : ℝ)) *
        ((M : ℝ) + 2 * Km * (H : ℝ) * Real.sqrt (H : ℝ)) := by
    calc ∑ m ∈ Ioc M (2 * M), ‖inner m‖ ^ 2
        ≤ ((((Icc L₁ L₂).card + H : ℕ) : ℝ) / (H : ℝ)) *
            ((M : ℝ) * B₂ + 2 * (B₂ * Km * (H : ℝ) * Real.sqrt (H : ℝ))) :=
          hstep1.trans (mul_le_mul_of_nonneg_left (by linarith) hfac_nn)
      _ = B₂ * ((((Icc L₁ L₂).card + H : ℕ) : ℝ) / (H : ℝ)) *
            ((M : ℝ) + 2 * Km * (H : ℝ) * Real.sqrt (H : ℝ)) := by ring
  calc ‖∑ m ∈ Ioc M (2 * M), (a m : ℂ) * inner m‖ ^ 2
      ≤ A₂ * ∑ m ∈ Ioc M (2 * M), ‖inner m‖ ^ 2 := hCS_m
    _ ≤ A₂ * (B₂ * ((((Icc L₁ L₂).card + H : ℕ) : ℝ) / (H : ℝ)) *
          ((M : ℝ) + 2 * Km * (H : ℝ) * Real.sqrt (H : ℝ))) :=
        mul_le_mul_of_nonneg_left hsum_inner hA2_nn
    _ = A₂ * B₂ * ((((Icc L₁ L₂).card + H : ℕ) : ℝ) / (H : ℝ)) *
          ((M : ℝ) + 2 * Km * (H : ℝ) * Real.sqrt (H : ℝ)) := by ring

-- ### Section 7: Type I, Type II dyadic assembly, and main theorem

private lemma nat_pow_two_beats_linear (n : ℕ) (hn : 32 ≤ n) :
    503 * (48 * n + 83) ≤ 2 ^ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hprev := ih (by omega)
    rw [show 32 + (k + 1) = (32 + k) + 1 by omega, pow_succ]
    omega

private lemma exp_margin_1617 (b : ℕ) (hb : 1617 ≤ b) :
    503 * b ≤ 2 ^ ((24 * ((b / 4 - 1) / 3) - b) / 48) := by
  set n := (24 * ((b / 4 - 1) / 3) - b) / 48
  have hn32 : 32 ≤ n := by dsimp [n]; omega
  have hble : b ≤ 48 * n + 83 := by dsimp [n]; omega
  exact le_trans (Nat.mul_le_mul_left 503 hble) (nat_pow_two_beats_linear n hn32)

private lemma pos_of_ge_pow1617 {k : ℕ} (hk : 2 ^ 1617 ≤ k) : 0 < k :=
  lt_of_lt_of_le (Nat.pow_pos (by decide)) hk

private lemma log_ge_of_pow {r k : ℕ} (hk : 2 ^ r ≤ k) : r ≤ Nat.log 2 k :=
  Nat.le_log_of_pow_le Nat.one_lt_two hk

private lemma log_ge_1617 {k : ℕ} (hk : 2 ^ 1617 ≤ k) : 1617 ≤ Nat.log 2 k :=
  log_ge_of_pow hk

private lemma sum_Ioc_divisors_swap (N₀ N₁ M₁ M₂ : ℕ) (hM₁ : 1 ≤ M₁) (F : ℕ → ℕ → ℂ) :
    ∑ d ∈ Ioc N₀ N₁, ∑ m ∈ d.divisors with M₁ ≤ m ∧ m ≤ M₂, F m (d / m) =
      ∑ m ∈ Icc M₁ M₂, ∑ n ∈ Icc (N₀ / m + 1) (N₁ / m), F m n := by
  have hL : ∑ d ∈ Ioc N₀ N₁, ∑ m ∈ d.divisors with M₁ ≤ m ∧ m ≤ M₂, F m (d / m) =
      ∑ x ∈ (Ioc N₀ N₁).sigma (fun d => d.divisors.filter (fun m => M₁ ≤ m ∧ m ≤ M₂)),
        F x.2 (x.1 / x.2) :=
    Finset.sum_sigma' (Ioc N₀ N₁) (fun d => d.divisors.filter (fun m => M₁ ≤ m ∧ m ≤ M₂))
      (fun d m => F m (d / m))
  have hR : ∑ m ∈ Icc M₁ M₂, ∑ n ∈ Icc (N₀ / m + 1) (N₁ / m), F m n =
      ∑ y ∈ (Icc M₁ M₂).sigma (fun m => Icc (N₀ / m + 1) (N₁ / m)), F y.1 y.2 :=
    Finset.sum_sigma' (Icc M₁ M₂) (fun m => Icc (N₀ / m + 1) (N₁ / m)) F
  rw [hL, hR]
  refine Finset.sum_bij (fun x _ => ⟨x.2, x.1 / x.2⟩) ?_ ?_ ?_ ?_
  · intro ⟨d, m⟩ hx
    simp only [mem_sigma, mem_Ioc, mem_filter, Nat.mem_divisors, mem_Icc] at hx ⊢
    obtain ⟨⟨hN0, hN1⟩, ⟨hmd, hd0⟩, hm1, hm2⟩ := hx
    have hm0 : 0 < m := by omega
    have hmul : m * (d / m) = d := Nat.mul_div_cancel' hmd
    have hlo : N₀ / m + 1 ≤ d / m := by
      have : N₀ / m < d / m := (Nat.div_lt_iff_lt_mul hm0).mpr (by rw [mul_comm, hmul]; exact hN0)
      omega
    have hhi : d / m ≤ N₁ / m := (Nat.le_div_iff_mul_le hm0).mpr (by rw [mul_comm, hmul]; exact hN1)
    exact ⟨⟨hm1, hm2⟩, hlo, hhi⟩
  · intro ⟨d₁, m₁⟩ hx₁ ⟨d₂, m₂⟩ hx₂ heq
    simp only [mem_sigma, mem_filter, Nat.mem_divisors] at hx₁ hx₂
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
    obtain ⟨hm_eq, hdiv_eq⟩ := heq
    subst hm_eq
    have hd1 : m₁ * (d₁ / m₁) = d₁ := Nat.mul_div_cancel' hx₁.2.1.1
    have hd2 : m₁ * (d₂ / m₁) = d₂ := Nat.mul_div_cancel' hx₂.2.1.1
    have hd_eq : d₁ = d₂ := by rw [← hd1, ← hd2, hdiv_eq]
    subst hd_eq
    rfl
  · intro ⟨m, n⟩ hy
    simp only [mem_sigma, mem_Icc] at hy
    obtain ⟨⟨hm1, hm2⟩, hn1, hn2⟩ := hy
    have hm0 : 0 < m := by omega
    have hlo : N₀ < m * n := by
      have : N₀ / m < n := by omega
      rw [mul_comm]; exact (Nat.div_lt_iff_lt_mul hm0).mp this
    have hhi : m * n ≤ N₁ := by
      rw [mul_comm]; exact (Nat.le_div_iff_mul_le hm0).mp hn2
    have hdiv : m * n / m = n := Nat.mul_div_cancel_left n hm0
    refine ⟨⟨m * n, m⟩, ?_, ?_⟩
    · simp only [mem_sigma, mem_Ioc, mem_filter, Nat.mem_divisors]
      exact ⟨⟨hlo, hhi⟩, ⟨dvd_mul_right m n, by omega⟩, hm1, hm2⟩
    · simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and]
      exact hdiv
  · intro ⟨d, m⟩ _; rfl

private lemma vaughan_exp_sum_split (X : ℝ) {U V N₀ N₁ : ℕ} (hU : U ≤ N₀) :
    ∑ d ∈ Ioc N₀ N₁, (Λ d : ℂ) * e (X / (d : ℝ)) =
      (∑ m ∈ Icc 1 V, ((μ m : ℝ) : ℂ) *
        ∑ n ∈ Icc (N₀ / m + 1) (N₁ / m),
          ((Real.log (n : ℝ) : ℝ) : ℂ) * e (X / ((m : ℝ) * (n : ℝ)))) -
      (∑ m ∈ Icc 1 (U * V), (vaughanC U V m : ℂ) *
        ∑ n ∈ Icc (N₀ / m + 1) (N₁ / m), e (X / ((m : ℝ) * (n : ℝ)))) +
      (∑ m ∈ Ioc U N₁, (Λ m : ℂ) *
        ∑ n ∈ Ioc V N₁,
          if N₀ < m * n ∧ m * n ≤ N₁ then
            (vaughanB V n : ℂ) * e (X / ((m : ℝ) * (n : ℝ)))
          else 0) := by
  have hpt : ∀ d ∈ Ioc N₀ N₁, (Λ d : ℂ) * e (X / (d : ℝ)) =
      (∑ m ∈ d.divisors with 1 ≤ m ∧ m ≤ V,
        ((μ m : ℝ) : ℂ) * ((Real.log ((d / m : ℕ) : ℝ) : ℝ) : ℂ) *
          e (X / ((m : ℝ) * ((d / m : ℕ) : ℝ)))) -
      (∑ m ∈ d.divisors with 1 ≤ m ∧ m ≤ U * V,
        (vaughanC U V m : ℂ) * e (X / ((m : ℝ) * ((d / m : ℕ) : ℝ)))) +
      (∑ m ∈ d.divisors with U + 1 ≤ m ∧ m ≤ N₁,
        (Λ m : ℂ) * (vaughanB V (d / m) : ℂ) * e (X / ((m : ℝ) * ((d / m : ℕ) : ℝ)))) := by
    intro d hd
    rw [mem_Ioc] at hd
    have hvid := vaughan_identity U V d (by omega)
    have hcast : (Λ d : ℂ) =
        ((∑ m ∈ d.divisors with m ≤ V, (μ m : ℝ) * Real.log ((d / m : ℕ) : ℝ) : ℝ) : ℂ) -
        ((∑ m ∈ d.divisors with m ≤ U * V, vaughanC U V m : ℝ) : ℂ) +
        ((∑ m ∈ d.divisors with U < m, Λ m * vaughanB V (d / m) : ℝ) : ℂ) := by
      rw [hvid]; push_cast; ring
    rw [hcast, add_mul, sub_mul]
    have hmul_eq : ∀ m ∈ d.divisors, ((m : ℝ) * ((d / m : ℕ) : ℝ)) = (d : ℝ) := by
      intro m hm
      have h1 : m * (d / m) = d := Nat.mul_div_cancel' (Nat.mem_divisors.mp hm).1
      exact_mod_cast h1
    have h1 : ((∑ m ∈ d.divisors with m ≤ V, (μ m : ℝ) * Real.log ((d / m : ℕ) : ℝ) : ℝ) : ℂ) *
          e (X / (d : ℝ)) =
        ∑ m ∈ d.divisors with 1 ≤ m ∧ m ≤ V,
          ((μ m : ℝ) : ℂ) * ((Real.log ((d / m : ℕ) : ℝ) : ℝ) : ℂ) *
            e (X / ((m : ℝ) * ((d / m : ℕ) : ℝ))) := by
      have hflt : (d.divisors.filter (· ≤ V)) = d.divisors.filter (fun m => 1 ≤ m ∧ m ≤ V) := by
        ext m; simp only [mem_filter, Nat.mem_divisors]
        constructor
        · intro ⟨⟨hmd, hd0⟩, hmV⟩
          exact ⟨⟨hmd, hd0⟩, Nat.pos_of_dvd_of_pos hmd (Nat.pos_of_ne_zero hd0), hmV⟩
        · intro ⟨h, _, hmV⟩; exact ⟨h, hmV⟩
      rw [hflt, Complex.ofReal_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [hmul_eq m (mem_filter.mp hm).1]; push_cast; ring
    have h2 : ((∑ m ∈ d.divisors with m ≤ U * V, vaughanC U V m : ℝ) : ℂ) * e (X / (d : ℝ)) =
        ∑ m ∈ d.divisors with 1 ≤ m ∧ m ≤ U * V,
          (vaughanC U V m : ℂ) * e (X / ((m : ℝ) * ((d / m : ℕ) : ℝ))) := by
      have hflt : (d.divisors.filter (· ≤ U * V)) = d.divisors.filter (fun m => 1 ≤ m ∧ m ≤ U * V) := by
        ext m; simp only [mem_filter, Nat.mem_divisors]
        constructor
        · intro ⟨⟨hmd, hd0⟩, hmV⟩
          exact ⟨⟨hmd, hd0⟩, Nat.pos_of_dvd_of_pos hmd (Nat.pos_of_ne_zero hd0), hmV⟩
        · intro ⟨h, _, hmV⟩; exact ⟨h, hmV⟩
      rw [hflt, Complex.ofReal_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [hmul_eq m (mem_filter.mp hm).1]
    have h3 : ((∑ m ∈ d.divisors with U < m, Λ m * vaughanB V (d / m) : ℝ) : ℂ) * e (X / (d : ℝ)) =
        ∑ m ∈ d.divisors with U + 1 ≤ m ∧ m ≤ N₁,
          (Λ m : ℂ) * (vaughanB V (d / m) : ℂ) * e (X / ((m : ℝ) * ((d / m : ℕ) : ℝ))) := by
      have hflt : (d.divisors.filter (U < ·)) = d.divisors.filter (fun m => U + 1 ≤ m ∧ m ≤ N₁) := by
        ext m; simp only [mem_filter, Nat.mem_divisors]
        constructor
        · intro ⟨⟨hmd, hd0⟩, hmU⟩
          have hle : m ≤ d := Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) hmd
          exact ⟨⟨hmd, hd0⟩, by omega, by omega⟩
        · intro ⟨h, hmU, _⟩; exact ⟨h, by omega⟩
      rw [hflt, Complex.ofReal_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [hmul_eq m (mem_filter.mp hm).1]; push_cast; ring
    rw [h1, h2, h3]
  rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hs1 : ∑ d ∈ Ioc N₀ N₁, ∑ m ∈ d.divisors with 1 ≤ m ∧ m ≤ V,
        ((μ m : ℝ) : ℂ) * ((Real.log ((d / m : ℕ) : ℝ) : ℝ) : ℂ) *
          e (X / ((m : ℝ) * ((d / m : ℕ) : ℝ))) =
      ∑ m ∈ Icc 1 V, ((μ m : ℝ) : ℂ) *
        ∑ n ∈ Icc (N₀ / m + 1) (N₁ / m),
          ((Real.log (n : ℝ) : ℝ) : ℂ) * e (X / ((m : ℝ) * (n : ℝ))) := by
    rw [sum_Ioc_divisors_swap N₀ N₁ 1 V le_rfl
      (fun m n => ((μ m : ℝ) : ℂ) * ((Real.log (n : ℝ) : ℝ) : ℂ) * e (X / ((m : ℝ) * (n : ℝ))))]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => by ring
  have hs2 : ∑ d ∈ Ioc N₀ N₁, ∑ m ∈ d.divisors with 1 ≤ m ∧ m ≤ U * V,
        (vaughanC U V m : ℂ) * e (X / ((m : ℝ) * ((d / m : ℕ) : ℝ))) =
      ∑ m ∈ Icc 1 (U * V), (vaughanC U V m : ℂ) *
        ∑ n ∈ Icc (N₀ / m + 1) (N₁ / m), e (X / ((m : ℝ) * (n : ℝ))) := by
    rw [sum_Ioc_divisors_swap N₀ N₁ 1 (U * V) le_rfl
      (fun m n => (vaughanC U V m : ℂ) * e (X / ((m : ℝ) * (n : ℝ))))]
    refine Finset.sum_congr rfl fun m _ => by rw [Finset.mul_sum]
  have hs3 : ∑ d ∈ Ioc N₀ N₁, ∑ m ∈ d.divisors with U + 1 ≤ m ∧ m ≤ N₁,
        (Λ m : ℂ) * (vaughanB V (d / m) : ℂ) * e (X / ((m : ℝ) * ((d / m : ℕ) : ℝ))) =
      ∑ m ∈ Ioc U N₁, (Λ m : ℂ) *
        ∑ n ∈ Ioc V N₁,
          if N₀ < m * n ∧ m * n ≤ N₁ then
            (vaughanB V n : ℂ) * e (X / ((m : ℝ) * (n : ℝ)))
          else 0 := by
    rw [sum_Ioc_divisors_swap N₀ N₁ (U + 1) N₁ (by omega)
      (fun m n => (Λ m : ℂ) * (vaughanB V n : ℂ) * e (X / ((m : ℝ) * (n : ℝ))))]
    have hI : Icc (U + 1) N₁ = Ioc U N₁ := by
      ext m; simp only [mem_Icc, mem_Ioc]; omega
    rw [hI]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [mem_Ioc] at hm
    have hm0 : 0 < m := by omega
    have hmul_sum : ∑ n ∈ Icc (N₀ / m + 1) (N₁ / m),
          (Λ m : ℂ) * (vaughanB V n : ℂ) * e (X / ((m : ℝ) * (n : ℝ))) =
        (Λ m : ℂ) * ∑ n ∈ Icc (N₀ / m + 1) (N₁ / m),
          (vaughanB V n : ℂ) * e (X / ((m : ℝ) * (n : ℝ))) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => by ring
    rw [hmul_sum]
    congr 1
    rw [← Finset.sum_filter]
    have hflt_sub : (Ioc V N₁).filter (fun n => N₀ < m * n ∧ m * n ≤ N₁) ⊆
        Icc (N₀ / m + 1) (N₁ / m) := by
      intro n hn
      simp only [mem_filter, mem_Ioc, mem_Icc] at hn ⊢
      have h1 : N₀ / m < n := (Nat.div_lt_iff_lt_mul hm0).mpr (by rw [mul_comm]; exact hn.2.1)
      have h2 : n ≤ N₁ / m := (Nat.le_div_iff_mul_le hm0).mpr (by rw [mul_comm]; exact hn.2.2)
      omega
    symm
    refine Finset.sum_subset hflt_sub fun n hn hnot => ?_
    simp only [mem_Icc] at hn
    have hlo : N₀ < m * n := by
      rw [mul_comm]; exact (Nat.div_lt_iff_lt_mul hm0).mp (by omega)
    have hhi : m * n ≤ N₁ := by
      rw [mul_comm]; exact (Nat.le_div_iff_mul_le hm0).mp hn.2
    have hn_le_N1 : n ≤ N₁ := le_trans (Nat.le_mul_of_pos_left n hm0) hhi
    have hn_le_V : n ≤ V := by
      by_contra hgt
      push Not at hgt
      apply hnot
      simp only [mem_filter, mem_Ioc]
      exact ⟨⟨hgt, hn_le_N1⟩, hlo, hhi⟩
    rw [vaughanB_eq_zero_of_le hn_le_V]
    simp
  rw [hs1, hs2, hs3]

private lemma scale_N0_lo {k : ℕ} (hk0 : k ≠ 0) :
    Real.sqrt ((2 : ℝ) ^ Nat.log 2 k) / 2 ≤ (k.sqrt : ℝ) := by
  set b := Nat.log 2 k
  have h2b : 2 ^ b ≤ k := Nat.pow_log_le_self 2 hk0
  have hsqN : 2 ^ (b / 2) ≤ k.sqrt := by
    apply Nat.le_sqrt'.mpr
    calc (2 ^ (b / 2)) ^ 2 = 2 ^ (2 * (b / 2)) := by rw [← pow_mul, mul_comm]
      _ ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ k := h2b
  have hsqR : ((2 : ℝ) ^ (b / 2)) ≤ (k.sqrt : ℝ) := by exact_mod_cast hsqN
  have hpow : (2 : ℝ) ^ b ≤ (2 * (2 : ℝ) ^ (b / 2)) ^ 2 := by
    have h1 : (2 * (2 : ℝ) ^ (b / 2)) ^ 2 = (2 : ℝ) ^ (2 * (b / 2) + 2) := by
      rw [mul_pow, ← pow_mul, show (2 : ℝ) ^ 2 = (2 : ℝ) ^ 2 by rfl]
      rw [← pow_add]; ring_nf
    rw [h1]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hrt : Real.sqrt ((2 : ℝ) ^ b) ≤ 2 * (2 : ℝ) ^ (b / 2) :=
    Real.sqrt_le_iff.mpr ⟨by positivity, hpow⟩
  linarith

private lemma scale_N1_hi {k : ℕ} :
    ((2 * k).sqrt : ℝ) ≤ 2 * Real.sqrt ((2 : ℝ) ^ Nat.log 2 k) := by
  set b := Nat.log 2 k
  have hk_lt : k < 2 ^ (b + 1) := Nat.lt_pow_succ_log_self (by norm_num) k
  have hN1_sq : ((2 * k).sqrt : ℝ) ^ 2 ≤ (2 * Real.sqrt ((2 : ℝ) ^ b)) ^ 2 := by
    have h1 : (2 * k).sqrt ^ 2 ≤ 2 * k := Nat.sqrt_le' (2 * k)
    have h2 : ((2 * k).sqrt : ℝ) ^ 2 ≤ 2 * (k : ℝ) := by exact_mod_cast h1
    have h3 : (k : ℝ) ≤ 2 * (2 : ℝ) ^ b := by
      have : k ≤ 2 ^ (b + 1) := hk_lt.le
      have hR : (k : ℝ) ≤ (2 : ℝ) ^ (b + 1) := by exact_mod_cast this
      rw [pow_succ'] at hR
      exact hR
    have h4 : (2 * Real.sqrt ((2 : ℝ) ^ b)) ^ 2 = 4 * (2 : ℝ) ^ b := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    linarith
  nlinarith [Real.sqrt_nonneg ((2 : ℝ) ^ b)]

private lemma scale_log_N1_le {k : ℕ} (hk : 2 ^ 1617 ≤ k) :
    Real.log (((2 * k).sqrt : ℕ) : ℝ) + 1 ≤ (Nat.log 2 k : ℝ) := by
  set b := Nat.log 2 k
  have hb : 1617 ≤ b := log_ge_1617 hk
  have hkpos : 0 < k := pos_of_ge_pow1617 hk
  have hN1_pos : (0 : ℝ) < ((2 * k).sqrt : ℝ) := by
    have : 1 ≤ (2 * k).sqrt := Nat.le_sqrt'.mpr (by omega)
    exact_mod_cast this
  have hN1_le : ((2 * k).sqrt : ℝ) ≤ (2 : ℝ) ^ (b / 2 + 2) := by
    have h1 := scale_N1_hi (k := k)
    have h2 : Real.sqrt ((2 : ℝ) ^ b) ≤ (2 : ℝ) ^ (b / 2 + 1) := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity, ?_⟩
      rw [← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    calc ((2 * k).sqrt : ℝ)
        ≤ 2 * Real.sqrt ((2 : ℝ) ^ b) := h1
      _ ≤ 2 * (2 : ℝ) ^ (b / 2 + 1) := by linarith
      _ = (2 : ℝ) ^ (b / 2 + 2) := by rw [← pow_succ']
  have hlog : Real.log (((2 * k).sqrt : ℕ) : ℝ) ≤ ((b / 2 + 2 : ℕ) : ℝ) * Real.log 2 := by
    calc Real.log (((2 * k).sqrt : ℕ) : ℝ)
        ≤ Real.log ((2 : ℝ) ^ (b / 2 + 2)) := Real.log_le_log hN1_pos hN1_le
      _ = ((b / 2 + 2 : ℕ) : ℝ) * Real.log 2 := Real.log_pow 2 (b / 2 + 2)
  have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hnat : ((b / 2 + 2 : ℕ) : ℝ) + 1 ≤ (b : ℝ) := by
    exact_mod_cast (show b / 2 + 2 + 1 ≤ b by omega)
  nlinarith [Real.log_two_gt_d9]

private lemma typeI_inner_bound {k h m B' : ℕ}
    (hk : 2 ^ 1617 ≤ k) (hh1 : 1 ≤ h) (hh2 : h ≤ 2)
    (hm1 : 1 ≤ m) (hm2 : m ≤ 2 ^ (2 * (Nat.log 2 k / 10)))
    (hB' : B' ≤ (2 * k).sqrt / m) :
    ‖∑ n ∈ Icc (k.sqrt / m + 1) B', e (((h : ℝ) * (k : ℝ)) / ((m : ℝ) * (n : ℝ)))‖ ≤
      255 * Real.sqrt (Real.sqrt ((2 : ℝ) ^ Nat.log 2 k)) := by
  set b := Nat.log 2 k
  set q := b / 10
  set N₀ := k.sqrt
  set N₁ := (2 * k).sqrt
  set X : ℝ := (h : ℝ) * (k : ℝ)
  set S2 : ℝ := Real.sqrt ((2 : ℝ) ^ b)
  set R : ℝ := Real.sqrt S2
  have hb : 1617 ≤ b := log_ge_1617 hk
  have hk0 : k ≠ 0 := (pos_of_ge_pow1617 hk).ne'
  clear hk
  have h2b_le : (2 : ℝ) ^ b ≤ (k : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 hk0
  have hk_le : (k : ℝ) ≤ 2 * (2 : ℝ) ^ b := by
    have : k ≤ 2 ^ (b + 1) := (Nat.lt_pow_succ_log_self (by norm_num) k).le
    have hR : (k : ℝ) ≤ (2 : ℝ) ^ (b + 1) := by exact_mod_cast this
    rw [pow_succ'] at hR; exact hR
  have hX_lo : (2 : ℝ) ^ b ≤ X := by
    dsimp only [X]
    have hh : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh1
    nlinarith
  have hX_hi : X ≤ 4 * (2 : ℝ) ^ b := by
    dsimp only [X]
    have hh : (h : ℝ) ≤ 2 := by exact_mod_cast hh2
    nlinarith
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hS2_pos : 0 < S2 := Real.sqrt_pos.mpr (by positivity)
  have hS2_sq : S2 ^ 2 = (2 : ℝ) ^ b := Real.sq_sqrt (by positivity)
  have hR_sq : R ^ 2 = S2 := Real.sq_sqrt hS2_pos.le
  have hrew : ∑ n ∈ Icc (N₀ / m + 1) B', e (X / ((m : ℝ) * (n : ℝ))) =
      ∑ n ∈ Icc (N₀ / m + 1) B', e ((X / (m : ℝ)) / (n : ℝ)) := by
    refine Finset.sum_congr rfl fun n _ => by rw [div_div]
  rw [hrew]
  have hα_pos : 0 < X / (m : ℝ) := by positivity
  set A := N₀ / m + 1
  set B := N₁ / m
  have hvdc := reciprocal_exp_sum_subinterval hα_pos (A := A) (B := B) (a := A) (b := B')
    (Nat.succ_pos _) le_rfl hB'
  have hA_lo : S2 / (2 * (m : ℝ)) ≤ (A : ℝ) := by
    have hlt : N₀ < A * m := by
      dsimp only [A]
      have := Nat.lt_div_mul_add (a := N₀) (b := m) (by omega)
      linarith
    have hltR : (N₀ : ℝ) ≤ (A : ℝ) * (m : ℝ) := by exact_mod_cast hlt.le
    have hN0 := scale_N0_lo hk0
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hB_hi : (B : ℝ) ≤ 2 * S2 / (m : ℝ) := by
    have h1 : (B : ℝ) ≤ (N₁ : ℝ) / (m : ℝ) := Nat.cast_div_le
    have h2 : (N₁ : ℝ) ≤ 2 * S2 := scale_N1_hi (k := k)
    exact h1.trans (div_le_div_of_nonneg_right h2 hmpos.le)
  have hB_ge1 : (1 : ℝ) ≤ (B : ℝ) := by
    have hN1_ge : 2 ^ (b / 2) ≤ N₁ := by
      apply Nat.le_sqrt'.mpr
      calc (2 ^ (b / 2)) ^ 2 = 2 ^ (2 * (b / 2)) := by rw [← pow_mul, mul_comm]
        _ ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ ≤ k := Nat.pow_log_le_self 2 hk0
        _ ≤ 2 * k := Nat.le_mul_of_pos_left k (by norm_num)
    have hm_le_N1 : m ≤ N₁ :=
      hm2.trans ((Nat.pow_le_pow_right (by norm_num) (by omega : 2 * q ≤ b / 2)).trans hN1_ge)
    have h1 : 1 ≤ B := Nat.div_pos hm_le_N1 (by omega)
    exact_mod_cast h1
  have hB3_le : (B : ℝ) * ((B : ℝ) + 1) * ((B : ℝ) + 2) ≤ 48 * S2 ^ 3 / (m : ℝ) ^ 3 := by
    have hB2 : (B : ℝ) ≤ (B : ℝ) ^ 2 := by nlinarith
    have h1 : (B : ℝ) * ((B : ℝ) + 1) * ((B : ℝ) + 2) ≤ 6 * (B : ℝ) ^ 3 := by nlinarith
    have h2 : (B : ℝ) ^ 3 ≤ (2 * S2 / (m : ℝ)) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hB_hi 3
    have h3 : 6 * (2 * S2 / (m : ℝ)) ^ 3 = 48 * S2 ^ 3 / (m : ℝ) ^ 3 := by ring
    linarith
  have ht1 : 5 * Real.sqrt ((X / (m : ℝ)) * (B : ℝ) * ((B : ℝ) + 1) * ((B : ℝ) + 2) / 2) / (A : ℝ) ^ 2 ≤
      200 * R := by
    have hrad : (X / (m : ℝ)) * (B : ℝ) * ((B : ℝ) + 1) * ((B : ℝ) + 2) / 2 ≤
        (10 * S2 ^ 2 * R / (m : ℝ) ^ 2) ^ 2 := by
      have h1 : (X / (m : ℝ)) * ((B : ℝ) * ((B : ℝ) + 1) * ((B : ℝ) + 2)) ≤
          (4 * S2 ^ 2 / (m : ℝ)) * (48 * S2 ^ 3 / (m : ℝ) ^ 3) := by
        apply mul_le_mul
        · exact div_le_div_of_nonneg_right (by linarith [hS2_sq]) hmpos.le
        · exact hB3_le
        · positivity
        · positivity
      have hrew2 : (X / (m : ℝ)) * (B : ℝ) * ((B : ℝ) + 1) * ((B : ℝ) + 2) =
          (X / (m : ℝ)) * ((B : ℝ) * ((B : ℝ) + 1) * ((B : ℝ) + 2)) := by ring
      have h2 : (4 * S2 ^ 2 / (m : ℝ)) * (48 * S2 ^ 3 / (m : ℝ) ^ 3) / 2 =
          96 * S2 ^ 5 / (m : ℝ) ^ 4 := by ring
      have h3 : (10 * S2 ^ 2 * R / (m : ℝ) ^ 2) ^ 2 = 100 * S2 ^ 5 / (m : ℝ) ^ 4 := by
        have : R ^ 2 = S2 := hR_sq
        calc (10 * S2 ^ 2 * R / (m : ℝ) ^ 2) ^ 2
            = 100 * S2 ^ 4 * R ^ 2 / (m : ℝ) ^ 4 := by ring
          _ = 100 * S2 ^ 4 * S2 / (m : ℝ) ^ 4 := by rw [this]
          _ = 100 * S2 ^ 5 / (m : ℝ) ^ 4 := by ring
      have h1' : (X / (m : ℝ)) * ((B : ℝ) * ((B : ℝ) + 1) * ((B : ℝ) + 2)) / 2 ≤
          (4 * S2 ^ 2 / (m : ℝ)) * (48 * S2 ^ 3 / (m : ℝ) ^ 3) / 2 :=
        div_le_div_of_nonneg_right h1 (by norm_num)
      have hnn : 0 ≤ S2 ^ 5 / (m : ℝ) ^ 4 := by positivity
      have h96 : 96 * S2 ^ 5 / (m : ℝ) ^ 4 = 96 * (S2 ^ 5 / (m : ℝ) ^ 4) := by ring
      have h100 : 100 * S2 ^ 5 / (m : ℝ) ^ 4 = 100 * (S2 ^ 5 / (m : ℝ) ^ 4) := by ring
      rw [hrew2]
      linarith
    have hsq : Real.sqrt ((X / (m : ℝ)) * (B : ℝ) * ((B : ℝ) + 1) * ((B : ℝ) + 2) / 2) ≤
        10 * S2 ^ 2 * R / (m : ℝ) ^ 2 := by
      calc Real.sqrt _
          ≤ Real.sqrt ((10 * S2 ^ 2 * R / (m : ℝ) ^ 2) ^ 2) := Real.sqrt_le_sqrt hrad
        _ = 10 * S2 ^ 2 * R / (m : ℝ) ^ 2 := Real.sqrt_sq (by positivity)
    have hA2 : (S2 / (2 * (m : ℝ))) ^ 2 ≤ (A : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hA_lo 2
    calc 5 * Real.sqrt _ / (A : ℝ) ^ 2
        ≤ 5 * (10 * S2 ^ 2 * R / (m : ℝ) ^ 2) / (S2 / (2 * (m : ℝ))) ^ 2 :=
          div_le_div₀ (by positivity) (by linarith) (by positivity) hA2
      _ = 200 * R := by field_simp [hS2_pos.ne', hmpos.ne']; ring
  have ht2 : 11 * Real.sqrt ((B : ℝ) * ((B : ℝ) + 1) * ((B : ℝ) + 2) / (2 * (X / (m : ℝ)))) ≤
      55 * R := by
    have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    have hrad : (B : ℝ) * ((B : ℝ) + 1) * ((B : ℝ) + 2) / (2 * (X / (m : ℝ))) ≤ (5 * R) ^ 2 := by
      have h1 : (B : ℝ) * ((B : ℝ) + 1) * ((B : ℝ) + 2) / (2 * (X / (m : ℝ))) ≤
          (48 * S2 ^ 3 / (m : ℝ) ^ 3) / (2 * (S2 ^ 2 / (m : ℝ))) := by
        apply div_le_div₀ (by positivity) hB3_le (by positivity)
        have : S2 ^ 2 / (m : ℝ) ≤ X / (m : ℝ) :=
          div_le_div_of_nonneg_right (by linarith [hS2_sq]) hmpos.le
        linarith
      have h2 : (48 * S2 ^ 3 / (m : ℝ) ^ 3) / (2 * (S2 ^ 2 / (m : ℝ))) = 24 * S2 / (m : ℝ) ^ 2 := by
        field_simp [hS2_pos.ne', hmpos.ne']; ring
      have h3 : 24 * S2 / (m : ℝ) ^ 2 ≤ 24 * S2 := by
        rw [div_le_iff₀ (by positivity)]
        have hm2R : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
        nlinarith
      have h4 : (5 * R) ^ 2 = 25 * S2 := by rw [mul_pow, hR_sq]; ring
      linarith
    have hsq : Real.sqrt ((B : ℝ) * ((B : ℝ) + 1) * ((B : ℝ) + 2) / (2 * (X / (m : ℝ)))) ≤ 5 * R := by
      calc Real.sqrt _
          ≤ Real.sqrt ((5 * R) ^ 2) := Real.sqrt_le_sqrt hrad
        _ = 5 * R := Real.sqrt_sq (by positivity)
    linarith
  linarith

private lemma typeI_total_bound {k h : ℕ} (hk : 2 ^ 1617 ≤ k) (hh1 : 1 ≤ h) (hh2 : h ≤ 2) :
    let b := Nat.log 2 k
    let q := b / 10
    let N₀ := k.sqrt
    let N₁ := (2 * k).sqrt
    let X : ℝ := (h : ℝ) * (k : ℝ)
    ‖∑ m ∈ Icc 1 (2 ^ q), ((μ m : ℝ) : ℂ) *
        ∑ n ∈ Icc (N₀ / m + 1) (N₁ / m),
          ((Real.log (n : ℝ) : ℝ) : ℂ) * e (X / ((m : ℝ) * (n : ℝ)))‖ +
    ‖∑ m ∈ Icc 1 (2 ^ q * 2 ^ q), (vaughanC (2 ^ q) (2 ^ q) m : ℂ) *
        ∑ n ∈ Icc (N₀ / m + 1) (N₁ / m), e (X / ((m : ℝ) * (n : ℝ)))‖ ≤
      765 * (b : ℝ) * ((2 : ℝ) ^ (2 * q)) * Real.sqrt (Real.sqrt ((2 : ℝ) ^ b)) := by
  intro b q N₀ N₁ X
  set R : ℝ := Real.sqrt (Real.sqrt ((2 : ℝ) ^ b))
  have hb : 1617 ≤ b := log_ge_1617 hk
  have hk0 : k ≠ 0 := (pos_of_ge_pow1617 hk).ne'
  have hlogN1 : Real.log (N₁ : ℝ) ≤ (b : ℝ) := by linarith [scale_log_N1_le hk]
  have h2q_eq : 2 ^ q * 2 ^ q = 2 ^ (2 * q) := by rw [← pow_add, two_mul]
  have hS1 : ‖∑ m ∈ Icc 1 (2 ^ q), ((μ m : ℝ) : ℂ) *
      ∑ n ∈ Icc (N₀ / m + 1) (N₁ / m),
        ((Real.log (n : ℝ) : ℝ) : ℂ) * e (X / ((m : ℝ) * (n : ℝ)))‖ ≤
      510 * (b : ℝ) * ((2 : ℝ) ^ q) * R := by
    calc ‖∑ m ∈ Icc 1 (2 ^ q), _‖
        ≤ ∑ m ∈ Icc 1 (2 ^ q), ‖((μ m : ℝ) : ℂ) *
            ∑ n ∈ Icc (N₀ / m + 1) (N₁ / m),
              ((Real.log (n : ℝ) : ℝ) : ℂ) * e (X / ((m : ℝ) * (n : ℝ)))‖ := norm_sum_le _ _
      _ ≤ ∑ _m ∈ Icc 1 (2 ^ q), (510 * (b : ℝ) * R) := by
          refine Finset.sum_le_sum fun m hm => ?_
          rw [mem_Icc] at hm
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have hmu : |(μ m : ℝ)| ≤ 1 := abs_moebius_real_le_one m
          have hm_le2 : m ≤ 2 ^ (2 * q) :=
            hm.2.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
          have habel := abel_log_bound (a := N₀ / m + 1) (b := N₁ / m) (Nat.succ_pos _)
            (fun n => e (X / ((m : ℝ) * (n : ℝ)))) (B := 255 * R) (by positivity)
            (fun B' hB' => typeI_inner_bound hk hh1 hh2 hm.1 hm_le2 (mem_Icc.mp hB').2)
          have hlog_div : Real.log ((N₁ / m : ℕ) : ℝ) ≤ (b : ℝ) := by
            rcases Nat.eq_zero_or_pos (N₁ / m) with h0 | hpos
            · rw [h0]; simp
            · exact (Real.log_le_log (by exact_mod_cast hpos)
                (by exact_mod_cast Nat.div_le_self N₁ m)).trans hlogN1
          have hinner : ‖∑ n ∈ Icc (N₀ / m + 1) (N₁ / m),
              ((Real.log (n : ℝ) : ℝ) : ℂ) * e (X / ((m : ℝ) * (n : ℝ)))‖ ≤
              510 * (b : ℝ) * R := by
            calc _ ≤ 2 * Real.log ((N₁ / m : ℕ) : ℝ) * (255 * R) := habel
              _ ≤ 2 * (b : ℝ) * (255 * R) := by gcongr
              _ = 510 * (b : ℝ) * R := by ring
          calc |(μ m : ℝ)| * ‖∑ n ∈ Icc (N₀ / m + 1) (N₁ / m), _‖
              ≤ 1 * (510 * (b : ℝ) * R) := mul_le_mul hmu hinner (norm_nonneg _) (by norm_num)
            _ = 510 * (b : ℝ) * R := one_mul _
      _ = ((Icc 1 (2 ^ q)).card : ℝ) * (510 * (b : ℝ) * R) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = 510 * (b : ℝ) * ((2 : ℝ) ^ q) * R := by
          rw [Nat.card_Icc, Nat.add_sub_cancel]; push_cast; ring
  have hS2 : ‖∑ m ∈ Icc 1 (2 ^ q * 2 ^ q), (vaughanC (2 ^ q) (2 ^ q) m : ℂ) *
      ∑ n ∈ Icc (N₀ / m + 1) (N₁ / m), e (X / ((m : ℝ) * (n : ℝ)))‖ ≤
      255 * (b : ℝ) * ((2 : ℝ) ^ (2 * q)) * R := by
    rw [h2q_eq]
    calc ‖∑ m ∈ Icc 1 (2 ^ (2 * q)), _‖
        ≤ ∑ m ∈ Icc 1 (2 ^ (2 * q)), ‖(vaughanC (2 ^ q) (2 ^ q) m : ℂ) *
            ∑ n ∈ Icc (N₀ / m + 1) (N₁ / m), e (X / ((m : ℝ) * (n : ℝ)))‖ := norm_sum_le _ _
      _ ≤ ∑ _m ∈ Icc 1 (2 ^ (2 * q)), (255 * (b : ℝ) * R) := by
          refine Finset.sum_le_sum fun m hm => ?_
          rw [mem_Icc] at hm
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have hc_le : |vaughanC (2 ^ q) (2 ^ q) m| ≤ (b : ℝ) := by
            have h1 := vaughanC_abs_le (2 ^ q) (2 ^ q) m
            have hm_le_N1 : m ≤ N₁ := by
              have hN1_ge : 2 ^ (b / 2) ≤ N₁ := by
                apply Nat.le_sqrt'.mpr
                calc (2 ^ (b / 2)) ^ 2 = 2 ^ (2 * (b / 2)) := by rw [← pow_mul, mul_comm]
                  _ ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega)
                  _ ≤ k := Nat.pow_log_le_self 2 hk0
                  _ ≤ 2 * k := Nat.le_mul_of_pos_left k (by norm_num)
              exact hm.2.trans ((Nat.pow_le_pow_right (by norm_num) (by omega)).trans hN1_ge)
            have h2 : Real.log (m : ℝ) ≤ Real.log (N₁ : ℝ) :=
              Real.log_le_log (by exact_mod_cast hm.1) (by exact_mod_cast hm_le_N1)
            linarith
          have hinner := typeI_inner_bound hk hh1 hh2 hm.1 hm.2 le_rfl
          calc |vaughanC (2 ^ q) (2 ^ q) m| * ‖∑ n ∈ Icc (N₀ / m + 1) (N₁ / m), _‖
              ≤ (b : ℝ) * (255 * R) := mul_le_mul hc_le hinner (norm_nonneg _) (by positivity)
            _ = 255 * (b : ℝ) * R := by ring
      _ = ((Icc 1 (2 ^ (2 * q))).card : ℝ) * (255 * (b : ℝ) * R) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = 255 * (b : ℝ) * ((2 : ℝ) ^ (2 * q)) * R := by
          rw [Nat.card_Icc, Nat.add_sub_cancel]; push_cast; ring
  have hpow_le : ((2 : ℝ) ^ q) ≤ ((2 : ℝ) ^ (2 * q)) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have h1' : 510 * (b : ℝ) * ((2 : ℝ) ^ q) * R ≤ 510 * (b : ℝ) * ((2 : ℝ) ^ (2 * q)) * R := by
    gcongr
  linarith

private lemma le_of_sq_le_sq_nonneg {x y : ℝ} (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  nlinarith

private lemma typeII_dyadic_block_bound
    {k h j shift : ℕ} (hk : 2 ^ 1617 ≤ k) (hh1 : 1 ≤ h) (hh2 : h ≤ 2)
    (hj1 : Nat.log 2 k / 4 - 1 ≤ j) (hj2 : j ≤ Nat.log 2 k / 2 - Nat.log 2 k / 10 + 2)
    (a b_w : ℕ → ℝ)
    (hAB : (∑ m ∈ Ioc (2 ^ j) (2 * 2 ^ j), (a m) ^ 2) *
        (∑ n ∈ Icc (k.sqrt / (2 * 2 ^ j) + 1) ((2 * k).sqrt / 2 ^ j), (b_w n) ^ 2) ≤
        4 * Real.sqrt ((2 : ℝ) ^ Nat.log 2 k) * (Nat.log 2 k : ℝ) ^ 5) :
    let b := Nat.log 2 k
    let N₀ := k.sqrt
    let N₁ := (2 * k).sqrt
    let M := 2 ^ j
    let X : ℝ := (h : ℝ) * (k : ℝ)
    ‖∑ m ∈ Ioc M (2 * M), (a m : ℂ) *
      ∑ n ∈ Icc (N₀ / (2 * M) + 1) (N₁ / M),
        if N₀ < m * n ∧ m * n ≤ N₁ ∧ n + shift ≤ m then
          (b_w n : ℂ) * e (X / ((m : ℝ) * (n : ℝ)))
        else 0‖ ≤
      100 * (b : ℝ) ^ 2 * Real.sqrt (b : ℝ) *
        Real.sqrt ((2 : ℝ) ^ (b - ((b / 4 - 1) / 3))) := by
  intro b N₀ N₁ M X
  set L₁ := N₀ / (2 * M) + 1
  set L₂ := N₁ / M
  set e_min := (b / 4 - 1) / 3
  have hb : 1617 ≤ b := log_ge_1617 hk
  have hk0 : k ≠ 0 := (pos_of_ge_pow1617 hk).ne'
  clear hk
  by_cases hL : L₁ ≤ L₂
  · set S2 : ℝ := Real.sqrt ((2 : ℝ) ^ b)
    have hS2_pos : 0 < S2 := Real.sqrt_pos.mpr (by positivity)
    have hS2_sq : S2 ^ 2 = (2 : ℝ) ^ b := Real.sq_sqrt (by positivity)
    have hM2 : 2 ≤ M := by
      dsimp only [M]
      exact le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
    have hL₁_pos : 1 ≤ L₁ := Nat.succ_pos _
    have hL₁_lo : S2 / (4 * (M : ℝ)) ≤ (L₁ : ℝ) := by
      have hlt : N₀ < L₁ * (2 * M) := by
        dsimp only [L₁]
        have := Nat.lt_div_mul_add (a := N₀) (b := 2 * M) (by omega)
        linarith
      have hltR : (N₀ : ℝ) ≤ (L₁ : ℝ) * (2 * (M : ℝ)) := by exact_mod_cast hlt.le
      have hN0 := scale_N0_lo hk0
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have hL₂_hi : (L₂ : ℝ) ≤ 2 * S2 / (M : ℝ) := by
      have h1 : (L₂ : ℝ) ≤ (N₁ : ℝ) / (M : ℝ) := Nat.cast_div_le
      have h2 : (N₁ : ℝ) ≤ 2 * S2 := scale_N1_hi (k := k)
      exact h1.trans (div_le_div_of_nonneg_right h2 hMpos.le)
    have hX_lo : (2 : ℝ) ^ b ≤ X := by
      dsimp only [X]
      have h1 : (2 : ℝ) ^ b ≤ (k : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 hk0
      have h2 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh1
      nlinarith
    have hX_hi : X ≤ 4 * (2 : ℝ) ^ b := by
      dsimp only [X]
      have hk_lt : (k : ℝ) ≤ 2 * (2 : ℝ) ^ b := by
        have : k ≤ 2 ^ (b + 1) := (Nat.lt_pow_succ_log_self (by norm_num) k).le
        have hR : (k : ℝ) ≤ (2 : ℝ) ^ (b + 1) := by exact_mod_cast this
        rw [pow_succ'] at hR; exact hR
      have h2 : (h : ℝ) ≤ 2 := by exact_mod_cast hh2
      nlinarith
    have hX_pos : 0 < X := lt_of_lt_of_le (by positivity) hX_lo
    set Km : ℝ := 15 * Real.sqrt (X / (M : ℝ)) / (L₁ : ℝ) +
      32 * (M : ℝ) * Real.sqrt ((M : ℝ) / X) * (L₂ : ℝ)
    have hKm_nn : 0 ≤ Km := by dsimp [Km]; positivity
    have hKm_le : Km ≤ 184 * Real.sqrt (M : ℝ) := by
      have h1 : 15 * Real.sqrt (X / (M : ℝ)) / (L₁ : ℝ) ≤ 120 * Real.sqrt (M : ℝ) := by
        have hsq : Real.sqrt (X / (M : ℝ)) ≤ 2 * S2 / Real.sqrt (M : ℝ) := by
          calc Real.sqrt (X / (M : ℝ))
              ≤ Real.sqrt (4 * (2 : ℝ) ^ b / (M : ℝ)) :=
                Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hX_hi hMpos.le)
            _ = Real.sqrt (4 * (2 : ℝ) ^ b) / Real.sqrt (M : ℝ) := Real.sqrt_div (by positivity) _
            _ = 2 * S2 / Real.sqrt (M : ℝ) := by
                rw [Real.sqrt_mul (by norm_num), show Real.sqrt (4 : ℝ) = 2 by norm_num]
        calc 15 * Real.sqrt (X / (M : ℝ)) / (L₁ : ℝ)
            ≤ 15 * (2 * S2 / Real.sqrt (M : ℝ)) / (S2 / (4 * (M : ℝ))) :=
              div_le_div₀ (by positivity) (by linarith) (by positivity) hL₁_lo
          _ = 120 * ((M : ℝ) / Real.sqrt (M : ℝ)) := by field_simp [hS2_pos.ne', hMpos.ne']; ring
          _ = 120 * Real.sqrt (M : ℝ) := by rw [Real.div_sqrt]
      have h2 : 32 * (M : ℝ) * Real.sqrt ((M : ℝ) / X) * (L₂ : ℝ) ≤ 64 * Real.sqrt (M : ℝ) := by
        have hsq : Real.sqrt ((M : ℝ) / X) ≤ Real.sqrt (M : ℝ) / S2 := by
          calc Real.sqrt ((M : ℝ) / X)
              ≤ Real.sqrt ((M : ℝ) / (2 : ℝ) ^ b) :=
                Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hMpos.le (by positivity) hX_lo)
            _ = Real.sqrt (M : ℝ) / S2 := Real.sqrt_div hMpos.le _
        calc 32 * (M : ℝ) * Real.sqrt ((M : ℝ) / X) * (L₂ : ℝ)
            ≤ 32 * (M : ℝ) * (Real.sqrt (M : ℝ) / S2) * (2 * S2 / (M : ℝ)) := by gcongr
          _ = 64 * Real.sqrt (M : ℝ) := by field_simp [hS2_pos.ne', hMpos.ne']; ring
      linarith
    have hcard_le : ((Icc L₁ L₂).card : ℝ) ≤ (L₂ : ℝ) := by
      rw [Nat.card_Icc]
      exact_mod_cast (show L₂ + 1 - L₁ ≤ L₂ by omega)
    have hAB_nn : 0 ≤ (∑ m ∈ Ioc M (2 * M), (a m) ^ 2) * (∑ n ∈ Icc L₁ L₂, (b_w n) ^ 2) :=
      mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hsq_goal : ‖∑ m ∈ Ioc M (2 * M), (a m : ℂ) *
        ∑ n ∈ Icc L₁ L₂,
          if N₀ < m * n ∧ m * n ≤ N₁ ∧ n + shift ≤ m then
            (b_w n : ℂ) * e (X / ((m : ℝ) * (n : ℝ)))
          else 0‖ ^ 2 ≤
        (100 * (b : ℝ) ^ 2 * Real.sqrt (b : ℝ) * Real.sqrt ((2 : ℝ) ^ (b - e_min))) ^ 2 := by
      have hRHS_eq : (100 * (b : ℝ) ^ 2 * Real.sqrt (b : ℝ) *
          Real.sqrt ((2 : ℝ) ^ (b - e_min))) ^ 2 =
          10000 * (b : ℝ) ^ 5 * (2 : ℝ) ^ (b - e_min) := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        ring
      rw [hRHS_eq]
      by_cases hj_lo : j ≤ 3 * b / 8
      · set eH := j / 3
        set H := 2 ^ eH
        have hH1 : 1 ≤ H := Nat.one_le_pow _ _ (by norm_num)
        have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH1
        have hbil := bilinear_reciprocal_sum_bound hX_pos (N₀ := N₀) (N₁ := N₁)
          (M := M) (L₁ := L₁) (L₂ := L₂) (shift := shift) (H := H) hM2 hL₁_pos hH1 a b_w
        have hH_le_M : (H : ℝ) * Real.sqrt (H : ℝ) ≤ Real.sqrt (M : ℝ) := by
          have hpow : (H : ℝ) ^ 3 ≤ (M : ℝ) := by
            dsimp only [H, M, eH]
            have : (2 ^ (j / 3)) ^ 3 ≤ 2 ^ j := by
              rw [← pow_mul]
              exact Nat.pow_le_pow_right (by norm_num) (by omega)
            exact_mod_cast this
          apply le_of_sq_le_sq_nonneg (Real.sqrt_nonneg _)
          rw [mul_pow, Real.sq_sqrt hHpos.le, Real.sq_sqrt hMpos.le]
          linarith [show (H : ℝ) ^ 2 * (H : ℝ) = (H : ℝ) ^ 3 by ring]
        have hinside : (M : ℝ) + 2 * Km * (H : ℝ) * Real.sqrt (H : ℝ) ≤ 369 * (M : ℝ) := by
          have h1 : Km * ((H : ℝ) * Real.sqrt (H : ℝ)) ≤ (184 * Real.sqrt (M : ℝ)) * Real.sqrt (M : ℝ) :=
            mul_le_mul hKm_le hH_le_M (by positivity) (by positivity)
          rw [mul_assoc, Real.mul_self_sqrt hMpos.le] at h1
          linarith
        have hMH_le : (M : ℝ) * (H : ℝ) ≤ S2 := by
          have hpow : (M * H) ^ 2 ≤ 2 ^ b := by
            dsimp only [M, H, eH]
            rw [← pow_add, ← pow_mul]
            exact Nat.pow_le_pow_right (by norm_num) (by omega)
          have hpowR : ((M : ℝ) * (H : ℝ)) ^ 2 ≤ (2 : ℝ) ^ b := by exact_mod_cast hpow
          exact Real.le_sqrt_of_sq_le hpowR
        have hfac : ((((Icc L₁ L₂).card + H : ℕ) : ℝ) / (H : ℝ)) ≤ 3 * S2 / ((M : ℝ) * (H : ℝ)) := by
          push_cast
          have hH_le : (H : ℝ) ≤ S2 / (M : ℝ) := (le_div_iff₀ hMpos).mpr (by linarith)
          have h3eq : 2 * S2 / (M : ℝ) + S2 / (M : ℝ) = 3 * S2 / (M : ℝ) := by ring
          have hnum : ((Icc L₁ L₂).card : ℝ) + (H : ℝ) ≤ 3 * S2 / (M : ℝ) := by linarith
          calc (((Icc L₁ L₂).card : ℝ) + (H : ℝ)) / (H : ℝ)
              ≤ (3 * S2 / (M : ℝ)) / (H : ℝ) := div_le_div_of_nonneg_right hnum hHpos.le
            _ = 3 * S2 / ((M : ℝ) * (H : ℝ)) := by rw [div_div]
        have he_ge : e_min ≤ eH := by dsimp only [e_min, eH]; omega
        have hpow_div : (2 : ℝ) ^ b / (H : ℝ) ≤ (2 : ℝ) ^ (b - e_min) := by
          rw [div_le_iff₀ hHpos]
          have hnat : 2 ^ b ≤ 2 ^ (b - e_min) * H := by
            dsimp only [H]
            rw [← pow_add]
            exact Nat.pow_le_pow_right (by norm_num) (by omega)
          exact_mod_cast hnat
        calc ‖∑ m ∈ Ioc M (2 * M), _‖ ^ 2
            ≤ (∑ m ∈ Ioc M (2 * M), (a m) ^ 2) * (∑ n ∈ Icc L₁ L₂, (b_w n) ^ 2) *
                ((((Icc L₁ L₂).card + H : ℕ) : ℝ) / (H : ℝ)) *
                ((M : ℝ) + 2 * Km * (H : ℝ) * Real.sqrt (H : ℝ)) := hbil
          _ ≤ (4 * S2 * (b : ℝ) ^ 5) * (3 * S2 / ((M : ℝ) * (H : ℝ))) * (369 * (M : ℝ)) := by
              have hnn2 : 0 ≤ ((((Icc L₁ L₂).card + H : ℕ) : ℝ) / (H : ℝ)) := by positivity
              have hnn3 : 0 ≤ (M : ℝ) + 2 * Km * (H : ℝ) * Real.sqrt (H : ℝ) := by positivity
              exact mul_le_mul (mul_le_mul hAB hfac hnn2 (by positivity)) hinside hnn3 (by positivity)
          _ = 4428 * (b : ℝ) ^ 5 * (S2 ^ 2 / (H : ℝ)) := by field_simp [hMpos.ne', hHpos.ne']; ring
          _ = 4428 * (b : ℝ) ^ 5 * ((2 : ℝ) ^ b / (H : ℝ)) := by rw [hS2_sq]
          _ ≤ 4428 * (b : ℝ) ^ 5 * (2 : ℝ) ^ (b - e_min) :=
              mul_le_mul_of_nonneg_left hpow_div (by positivity)
          _ ≤ 10000 * (b : ℝ) ^ 5 * (2 : ℝ) ^ (b - e_min) := by
              have hnn : 0 ≤ (b : ℝ) ^ 5 * (2 : ℝ) ^ (b - e_min) := by positivity
              linarith
      · push Not at hj_lo
        have hL₂_1 : 1 ≤ L₂ := by omega
        have hL₂_pos : (0 : ℝ) < (L₂ : ℝ) := by exact_mod_cast hL₂_1
        have hbil := bilinear_reciprocal_sum_bound hX_pos (N₀ := N₀) (N₁ := N₁)
          (M := M) (L₁ := L₁) (L₂ := L₂) (shift := shift) (H := L₂) hM2 hL₁_pos hL₂_1 a b_w
        have hfac : ((((Icc L₁ L₂).card + L₂ : ℕ) : ℝ) / (L₂ : ℝ)) ≤ 2 := by
          push_cast
          rw [div_le_iff₀ hL₂_pos]
          linarith
        have hL2_pow : Real.sqrt (M : ℝ) * (L₂ : ℝ) * Real.sqrt (L₂ : ℝ) ≤ 3 * (M : ℝ) := by
          have h1 : Real.sqrt (M : ℝ) * (L₂ : ℝ) * Real.sqrt (L₂ : ℝ) ≤
              Real.sqrt (M : ℝ) * (2 * S2 / (M : ℝ)) * Real.sqrt (2 * S2 / (M : ℝ)) := by gcongr
          have h2 : (Real.sqrt (M : ℝ) * (2 * S2 / (M : ℝ)) * Real.sqrt (2 * S2 / (M : ℝ))) ^ 2 =
              8 * (2 : ℝ) ^ b * S2 / (M : ℝ) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt hMpos.le, Real.sq_sqrt (by positivity)]
            field_simp [hMpos.ne']
            nlinarith [hS2_sq]
          have h3 : 8 * (2 : ℝ) ^ b * S2 / (M : ℝ) ^ 2 ≤ (3 * (M : ℝ)) ^ 2 := by
            rw [div_le_iff₀ (by positivity)]
            apply le_of_sq_le_sq_nonneg (by positivity)
            have hpow : (2 : ℝ) ^ (3 * b) ≤ (M : ℝ) ^ 8 := by
              dsimp only [M]
              have : 2 ^ (3 * b) ≤ (2 ^ j) ^ 8 := by
                rw [← pow_mul]
                exact Nat.pow_le_pow_right (by norm_num) (by omega)
              exact_mod_cast this
            have hL : (8 * (2 : ℝ) ^ b * S2) ^ 2 = 64 * (2 : ℝ) ^ (3 * b) := by
              rw [mul_pow, mul_pow, hS2_sq, ← pow_mul, mul_assoc, ← pow_add,
                show b * 2 + b = 3 * b by omega]
              norm_num
            have hR : ((3 * (M : ℝ)) ^ 2 * (M : ℝ) ^ 2) ^ 2 = 81 * (M : ℝ) ^ 8 := by ring
            rw [hL, hR]
            have hnn : 0 ≤ (2 : ℝ) ^ (3 * b) := by positivity
            linarith
          have hsq : Real.sqrt (M : ℝ) * (2 * S2 / (M : ℝ)) * Real.sqrt (2 * S2 / (M : ℝ)) ≤
              3 * (M : ℝ) :=
            le_of_sq_le_sq_nonneg (by positivity) (by rw [h2]; exact h3)
          exact h1.trans hsq
        have hinside : (M : ℝ) + 2 * Km * (L₂ : ℝ) * Real.sqrt (L₂ : ℝ) ≤ 1105 * (M : ℝ) := by
          have h1 : Km * ((L₂ : ℝ) * Real.sqrt (L₂ : ℝ)) ≤
              (184 * Real.sqrt (M : ℝ)) * ((L₂ : ℝ) * Real.sqrt (L₂ : ℝ)) :=
            mul_le_mul_of_nonneg_right hKm_le (by positivity)
          linarith [show 184 * Real.sqrt (M : ℝ) * ((L₂ : ℝ) * Real.sqrt (L₂ : ℝ)) =
            184 * (Real.sqrt (M : ℝ) * (L₂ : ℝ) * Real.sqrt (L₂ : ℝ)) by ring]
        have hS2M : S2 * (M : ℝ) ≤ (2 : ℝ) ^ (b - e_min) := by
          apply le_of_sq_le_sq_nonneg (by positivity)
          rw [mul_pow, hS2_sq, ← pow_mul]
          dsimp only [M]
          have hnat : 2 ^ b * (2 ^ j) ^ 2 ≤ 2 ^ ((b - e_min) * 2) := by
            rw [← pow_mul, ← pow_add]
            exact Nat.pow_le_pow_right (by norm_num) (by dsimp only [e_min]; omega)
          exact_mod_cast hnat
        calc ‖∑ m ∈ Ioc M (2 * M), _‖ ^ 2
            ≤ (∑ m ∈ Ioc M (2 * M), (a m) ^ 2) * (∑ n ∈ Icc L₁ L₂, (b_w n) ^ 2) *
                ((((Icc L₁ L₂).card + L₂ : ℕ) : ℝ) / (L₂ : ℝ)) *
                ((M : ℝ) + 2 * Km * (L₂ : ℝ) * Real.sqrt (L₂ : ℝ)) := hbil
          _ ≤ (4 * S2 * (b : ℝ) ^ 5) * 2 * (1105 * (M : ℝ)) := by
              have hnn2 : 0 ≤ ((((Icc L₁ L₂).card + L₂ : ℕ) : ℝ) / (L₂ : ℝ)) := by positivity
              have hnn3 : 0 ≤ (M : ℝ) + 2 * Km * (L₂ : ℝ) * Real.sqrt (L₂ : ℝ) := by positivity
              exact mul_le_mul (mul_le_mul hAB hfac hnn2 (by positivity)) hinside hnn3 (by positivity)
          _ = 8840 * (b : ℝ) ^ 5 * (S2 * (M : ℝ)) := by ring
          _ ≤ 8840 * (b : ℝ) ^ 5 * (2 : ℝ) ^ (b - e_min) :=
              mul_le_mul_of_nonneg_left hS2M (by positivity)
          _ ≤ 10000 * (b : ℝ) ^ 5 * (2 : ℝ) ^ (b - e_min) := by
              have hnn : 0 ≤ (b : ℝ) ^ 5 * (2 : ℝ) ^ (b - e_min) := by positivity
              linarith
    exact le_of_sq_le_sq_nonneg (by positivity) hsq_goal
  · have hemp : Icc L₁ L₂ = ∅ := Finset.Icc_eq_empty hL
    simp only [hemp, Finset.sum_empty, mul_zero, Finset.sum_const_zero, norm_zero]
    positivity

private lemma typeII_half_bound
    {k h shift : ℕ} (hk : 2 ^ 1617 ≤ k) (hh1 : 1 ≤ h) (hh2 : h ≤ 2)
    (a b_w : ℕ → ℝ)
    (hb_zero : ∀ n ≤ 2 ^ (Nat.log 2 k / 10), b_w n = 0)
    (hAB : ∀ j ∈ Icc (Nat.log 2 k / 4 - 1) (Nat.log 2 k / 2 - Nat.log 2 k / 10 + 2),
      (∑ m ∈ Ioc (2 ^ j) (2 * 2 ^ j), (a m) ^ 2) *
        (∑ n ∈ Icc (k.sqrt / (2 * 2 ^ j) + 1) ((2 * k).sqrt / 2 ^ j), (b_w n) ^ 2) ≤
        4 * Real.sqrt ((2 : ℝ) ^ Nat.log 2 k) * (Nat.log 2 k : ℝ) ^ 5) :
    let b := Nat.log 2 k
    let q := b / 10
    let N₀ := k.sqrt
    let N₁ := (2 * k).sqrt
    let X : ℝ := (h : ℝ) * (k : ℝ)
    ‖∑ m ∈ Ioc (2 ^ q) N₁, (a m : ℂ) *
      ∑ n ∈ Ioc (2 ^ q) N₁,
        if N₀ < m * n ∧ m * n ≤ N₁ ∧ n + shift ≤ m then
          (b_w n : ℂ) * e (X / ((m : ℝ) * (n : ℝ)))
        else 0‖ ≤
      100 * (b : ℝ) ^ 3 * Real.sqrt (b : ℝ) *
        Real.sqrt ((2 : ℝ) ^ (b - ((b / 4 - 1) / 3))) := by
  intro b q N₀ N₁ X
  set j_min := b / 4 - 1
  set j_max := b / 2 - q + 2
  set e_min := (b / 4 - 1) / 3
  have hb : 1617 ≤ b := log_ge_1617 hk
  have hk0 : k ≠ 0 := (pos_of_ge_pow1617 hk).ne'
  have h2b : 2 ^ b ≤ k := Nat.pow_log_le_self 2 hk0
  have h2q_pos : 0 < 2 ^ q := Nat.pow_pos (by norm_num)
  have h2jmin_pos : 1 ≤ 2 ^ j_min := Nat.one_le_pow _ _ (by norm_num)
  have hN0_ge : 2 ^ (b / 2) ≤ N₀ := by
    apply Nat.le_sqrt'.mpr
    calc (2 ^ (b / 2)) ^ 2 = 2 ^ (2 * (b / 2)) := by rw [← pow_mul, mul_comm]
      _ ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ k := h2b
  have hN1_lt : N₁ < 2 ^ (b / 2 + 2) := by
    have hlt : 2 * k < (2 ^ (b / 2 + 2)) ^ 2 := by
      have hklt : k < 2 ^ (b + 1) := Nat.lt_pow_succ_log_self (by norm_num) k
      have hpow : 2 ^ (b + 2) ≤ (2 ^ (b / 2 + 2)) ^ 2 := by
        rw [← pow_mul]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2k : 2 * k < 2 ^ (b + 2) := by rw [pow_succ']; omega
      exact lt_of_lt_of_le h2k hpow
    exact Nat.sqrt_lt'.mpr hlt
  let g : ℕ → ℂ := fun m => (a m : ℂ) *
    ∑ n ∈ Ioc (2 ^ q) N₁,
      if N₀ < m * n ∧ m * n ≤ N₁ ∧ n + shift ≤ m then
        (b_w n : ℂ) * e (X / ((m : ℝ) * (n : ℝ)))
      else 0
  have hg_zero : ∀ m, ¬(2 ^ j_min < m ∧ m ≤ 2 ^ (j_max + 1)) → g m = 0 := by
    intro m hnot
    dsimp only [g]
    suffices h0 : (∑ n ∈ Ioc (2 ^ q) N₁,
        if N₀ < m * n ∧ m * n ≤ N₁ ∧ n + shift ≤ m then
          (b_w n : ℂ) * e (X / ((m : ℝ) * (n : ℝ)))
        else 0) = 0 by rw [h0, mul_zero]
    refine Finset.sum_eq_zero fun n hn => ?_
    rw [mem_Ioc] at hn
    rw [if_neg]
    intro ⟨hlo, hhi, hnm⟩
    apply hnot
    constructor
    · by_contra hm_le
      push Not at hm_le
      have hmn_le : m * n ≤ m * m := Nat.mul_le_mul_left m (by omega)
      have hmm_le : m * m ≤ 2 ^ (2 * j_min) := by
        calc m * m ≤ 2 ^ j_min * 2 ^ j_min := Nat.mul_le_mul hm_le hm_le
          _ = 2 ^ (2 * j_min) := by rw [← pow_add, two_mul]
      have h2j : 2 ^ (2 * j_min) ≤ 2 ^ (b / 2) :=
        Nat.pow_le_pow_right (by norm_num) (by dsimp only [j_min]; omega)
      omega
    · by_contra hm_gt
      push Not at hm_gt
      have hmn_ge : 2 ^ (j_max + 1) * 2 ^ q ≤ m * n :=
        Nat.mul_le_mul hm_gt.le hn.1.le
      have hpow : 2 ^ (b / 2 + 2) ≤ 2 ^ (j_max + 1) * 2 ^ q := by
        rw [← pow_add]
        exact Nat.pow_le_pow_right (by norm_num) (by dsimp only [j_max]; omega)
      omega
  have hrew_outer : ∑ m ∈ Ioc (2 ^ q) N₁, g m =
      ∑ m ∈ Ioc (2 ^ j_min) (2 ^ (j_max + 1)), g m := by
    have h1 : ∑ m ∈ Ioc (2 ^ q) N₁, g m =
        ∑ m ∈ (Ioc (2 ^ q) N₁) ∪ (Ioc (2 ^ j_min) (2 ^ (j_max + 1))), g m := by
      refine Finset.sum_subset Finset.subset_union_left fun m hm hnot => ?_
      rw [mem_union] at hm
      have hm2 : m ∈ Ioc (2 ^ j_min) (2 ^ (j_max + 1)) := hm.resolve_left hnot
      rw [mem_Ioc] at hm2
      have hq_le : 2 ^ q ≤ 2 ^ j_min :=
        Nat.pow_le_pow_right (by norm_num) (by dsimp only [q, j_min]; omega)
      have hm_gt_N1 : N₁ < m := by
        by_contra hle; push Not at hle
        exact hnot (mem_Ioc.mpr ⟨lt_of_le_of_lt hq_le hm2.1, hle⟩)
      dsimp only [g]
      suffices h0 : (∑ n ∈ Ioc (2 ^ q) N₁,
          if N₀ < m * n ∧ m * n ≤ N₁ ∧ n + shift ≤ m then
            (b_w n : ℂ) * e (X / ((m : ℝ) * (n : ℝ)))
          else 0) = 0 by rw [h0, mul_zero]
      refine Finset.sum_eq_zero fun n hn => ?_
      rw [mem_Ioc] at hn
      rw [if_neg]
      intro ⟨_, hhi, _⟩
      have hn_pos : 0 < n := lt_trans h2q_pos hn.1
      have h1 : m ≤ m * n := Nat.le_mul_of_pos_right m hn_pos
      omega
    have h2 : ∑ m ∈ Ioc (2 ^ j_min) (2 ^ (j_max + 1)), g m =
        ∑ m ∈ (Ioc (2 ^ q) N₁) ∪ (Ioc (2 ^ j_min) (2 ^ (j_max + 1))), g m := by
      refine Finset.sum_subset Finset.subset_union_right fun m _ hnot => ?_
      rw [mem_Ioc] at hnot
      exact hg_zero m hnot
    rw [h1, h2]
  have hdyadic : ∑ m ∈ Ioc (2 ^ j_min) (2 ^ (j_max + 1)), g m =
      ∑ j ∈ Icc j_min j_max, ∑ m ∈ Ioc (2 ^ j) (2 * 2 ^ j), g m := by
    have hunion : Ioc (2 ^ j_min) (2 ^ (j_max + 1)) =
        (Icc j_min j_max).biUnion (fun j => Ioc (2 ^ j) (2 * 2 ^ j)) := by
      ext m
      simp only [mem_Ioc, Finset.mem_biUnion, mem_Icc]
      constructor
      · intro ⟨hlo, hhi⟩
        have hm1_pos : m - 1 ≠ 0 := by omega
        refine ⟨Nat.log 2 (m - 1), ?_, ?_, ?_⟩
        · have hm1 : 2 ^ j_min ≤ m - 1 := by omega
          have h1 : j_min ≤ Nat.log 2 (m - 1) := Nat.le_log_of_pow_le (by norm_num) hm1
          have hm2 : m - 1 < 2 ^ (j_max + 1) := by omega
          have h2 : Nat.log 2 (m - 1) < j_max + 1 := Nat.log_lt_of_lt_pow hm1_pos hm2
          omega
        · have hle : 2 ^ Nat.log 2 (m - 1) ≤ m - 1 := Nat.pow_log_le_self 2 hm1_pos
          omega
        · have hlt : m - 1 < 2 ^ (Nat.log 2 (m - 1) + 1) :=
            Nat.lt_pow_succ_log_self (by norm_num) (m - 1)
          rw [pow_succ'] at hlt
          omega
      · rintro ⟨j, ⟨hj1, hj2⟩, h1, h2⟩
        have hlo : 2 ^ j_min ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj1
        have hhi : 2 * 2 ^ j ≤ 2 ^ (j_max + 1) := by
          rw [← pow_succ']
          exact Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
    rw [hunion, Finset.sum_biUnion]
    intro j₁ _ j₂ _ hne
    change Disjoint (Ioc (2 ^ j₁) (2 * 2 ^ j₁)) (Ioc (2 ^ j₂) (2 * 2 ^ j₂))
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    rw [mem_Ioc] at hm1 hm2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : 2 * 2 ^ j₁ ≤ 2 ^ j₂ := by
        rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    · have : 2 * 2 ^ j₂ ≤ 2 ^ j₁ := by
        rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
  have hinner_eq : ∀ j ∈ Icc j_min j_max, ∀ m ∈ Ioc (2 ^ j) (2 * 2 ^ j),
      g m = (a m : ℂ) *
        ∑ n ∈ Icc (N₀ / (2 * 2 ^ j) + 1) (N₁ / 2 ^ j),
          if N₀ < m * n ∧ m * n ≤ N₁ ∧ n + shift ≤ m then
            (b_w n : ℂ) * e (X / ((m : ℝ) * (n : ℝ)))
          else 0 := by
    intro j _ m hm
    rw [mem_Ioc] at hm
    dsimp only [g]
    congr 1
    let fn : ℕ → ℂ := fun n =>
      if N₀ < m * n ∧ m * n ≤ N₁ ∧ n + shift ≤ m then
        (b_w n : ℂ) * e (X / ((m : ℝ) * (n : ℝ)))
      else 0
    have h1 : ∑ n ∈ Ioc (2 ^ q) N₁, fn n =
        ∑ n ∈ (Ioc (2 ^ q) N₁) ∪ (Icc (N₀ / (2 * 2 ^ j) + 1) (N₁ / 2 ^ j)), fn n := by
      refine Finset.sum_subset Finset.subset_union_left fun n _ hnot => ?_
      dsimp only [fn]
      by_cases hc : N₀ < m * n ∧ m * n ≤ N₁ ∧ n + shift ≤ m
      · rw [if_pos hc]
        have hn_le_N1 : n ≤ N₁ := le_trans (Nat.le_mul_of_pos_left n (by omega)) hc.2.1
        have hn_le_V : n ≤ 2 ^ q := by
          by_contra hgt; push Not at hgt
          exact hnot (mem_Ioc.mpr ⟨hgt, hn_le_N1⟩)
        rw [hb_zero n hn_le_V]; simp
      · rw [if_neg hc]
    have h2 : ∑ n ∈ Icc (N₀ / (2 * 2 ^ j) + 1) (N₁ / 2 ^ j), fn n =
        ∑ n ∈ (Ioc (2 ^ q) N₁) ∪ (Icc (N₀ / (2 * 2 ^ j) + 1) (N₁ / 2 ^ j)), fn n := by
      refine Finset.sum_subset Finset.subset_union_right fun n _ hnot => ?_
      dsimp only [fn]
      rw [if_neg]
      intro ⟨hlo, hhi, _⟩
      apply hnot
      rw [mem_Icc]
      have h2j0 : 0 < 2 * 2 ^ j := by positivity
      have hj0 : 0 < 2 ^ j := by positivity
      have hlo' : N₀ / (2 * 2 ^ j) < n := by
        apply (Nat.div_lt_iff_lt_mul h2j0).mpr
        calc N₀ < m * n := hlo
          _ ≤ (2 * 2 ^ j) * n := Nat.mul_le_mul_right n hm.2
          _ = n * (2 * 2 ^ j) := mul_comm _ _
      have hhi' : n ≤ N₁ / 2 ^ j := by
        apply (Nat.le_div_iff_mul_le hj0).mpr
        calc n * 2 ^ j = 2 ^ j * n := mul_comm _ _
          _ ≤ m * n := Nat.mul_le_mul_right n hm.1.le
          _ ≤ N₁ := hhi
      omega
    rw [h1, h2]
  have hsum_eq : ∑ m ∈ Ioc (2 ^ q) N₁, g m =
      ∑ j ∈ Icc j_min j_max, ∑ m ∈ Ioc (2 ^ j) (2 * 2 ^ j), (a m : ℂ) *
        ∑ n ∈ Icc (N₀ / (2 * 2 ^ j) + 1) (N₁ / 2 ^ j),
          if N₀ < m * n ∧ m * n ≤ N₁ ∧ n + shift ≤ m then
            (b_w n : ℂ) * e (X / ((m : ℝ) * (n : ℝ)))
          else 0 := by
    rw [hrew_outer, hdyadic]
    refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun m hm => hinner_eq j hj m hm
  change ‖∑ m ∈ Ioc (2 ^ q) N₁, g m‖ ≤ _
  rw [hsum_eq]
  calc ‖∑ j ∈ Icc j_min j_max, _‖
      ≤ ∑ j ∈ Icc j_min j_max, ‖∑ m ∈ Ioc (2 ^ j) (2 * 2 ^ j), (a m : ℂ) *
          ∑ n ∈ Icc (N₀ / (2 * 2 ^ j) + 1) (N₁ / 2 ^ j),
            if N₀ < m * n ∧ m * n ≤ N₁ ∧ n + shift ≤ m then
              (b_w n : ℂ) * e (X / ((m : ℝ) * (n : ℝ)))
            else 0‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ Icc j_min j_max,
          (100 * (b : ℝ) ^ 2 * Real.sqrt (b : ℝ) * Real.sqrt ((2 : ℝ) ^ (b - e_min))) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hj' := mem_Icc.mp hj
        exact typeII_dyadic_block_bound hk hh1 hh2 hj'.1 hj'.2 a b_w (hAB j hj)
    _ = ((Icc j_min j_max).card : ℝ) *
          (100 * (b : ℝ) ^ 2 * Real.sqrt (b : ℝ) * Real.sqrt ((2 : ℝ) ^ (b - e_min))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (b : ℝ) * (100 * (b : ℝ) ^ 2 * Real.sqrt (b : ℝ) * Real.sqrt ((2 : ℝ) ^ (b - e_min))) := by
        have hc : ((Icc j_min j_max).card : ℝ) ≤ (b : ℝ) := by
          rw [Nat.card_Icc]
          exact_mod_cast (show j_max + 1 - j_min ≤ b by dsimp only [j_min, j_max, q]; omega)
        exact mul_le_mul_of_nonneg_right hc (by positivity)
    _ = 100 * (b : ℝ) ^ 3 * Real.sqrt (b : ℝ) * Real.sqrt ((2 : ℝ) ^ (b - e_min)) := by ring

private lemma typeII_total_bound {k h : ℕ} (hk : 2 ^ 1617 ≤ k) (hh1 : 1 ≤ h) (hh2 : h ≤ 2) :
    let b := Nat.log 2 k
    let q := b / 10
    let N₀ := k.sqrt
    let N₁ := (2 * k).sqrt
    let X : ℝ := (h : ℝ) * (k : ℝ)
    ‖∑ m ∈ Ioc (2 ^ q) N₁, (Λ m : ℂ) *
      ∑ n ∈ Ioc (2 ^ q) N₁,
        if N₀ < m * n ∧ m * n ≤ N₁ then
          (vaughanB (2 ^ q) n : ℂ) * e (X / ((m : ℝ) * (n : ℝ)))
        else 0‖ ≤
      200 * (b : ℝ) ^ 3 * Real.sqrt (b : ℝ) *
        Real.sqrt ((2 : ℝ) ^ (b - ((b / 4 - 1) / 3))) := by
  intro b q N₀ N₁ X
  set e_min := (b / 4 - 1) / 3
  have hb : 1617 ≤ b := log_ge_1617 hk
  have hlogN1 : Real.log (N₁ : ℝ) + 1 ≤ (b : ℝ) := scale_log_N1_le hk
  let S3a : ℂ := ∑ m ∈ Ioc (2 ^ q) N₁, (Λ m : ℂ) *
    ∑ n ∈ Ioc (2 ^ q) N₁,
      if N₀ < m * n ∧ m * n ≤ N₁ ∧ n + 0 ≤ m then
        (vaughanB (2 ^ q) n : ℂ) * e (X / ((m : ℝ) * (n : ℝ)))
      else 0
  let lamGt : ℕ → ℝ := fun m => if 2 ^ q < m then Λ m else 0
  let S3b : ℂ := ∑ n ∈ Ioc (2 ^ q) N₁, (vaughanB (2 ^ q) n : ℂ) *
    ∑ m ∈ Ioc (2 ^ q) N₁,
      if N₀ < n * m ∧ n * m ≤ N₁ ∧ m + 1 ≤ n then
        (lamGt m : ℂ) * e (X / ((n : ℝ) * (m : ℝ)))
      else 0
  have hsplit : (∑ m ∈ Ioc (2 ^ q) N₁, (Λ m : ℂ) *
      ∑ n ∈ Ioc (2 ^ q) N₁,
        if N₀ < m * n ∧ m * n ≤ N₁ then
          (vaughanB (2 ^ q) n : ℂ) * e (X / ((m : ℝ) * (n : ℝ)))
        else 0) = S3a + S3b := by
    have hS3b_swap : S3b = ∑ m ∈ Ioc (2 ^ q) N₁, (Λ m : ℂ) *
        ∑ n ∈ Ioc (2 ^ q) N₁,
          if N₀ < m * n ∧ m * n ≤ N₁ ∧ m < n then
            (vaughanB (2 ^ q) n : ℂ) * e (X / ((m : ℝ) * (n : ℝ)))
          else 0 := by
      dsimp only [S3b]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun n _ => ?_
      rw [mem_Ioc] at hm
      have hlg : lamGt m = Λ m := if_pos hm.1
      have hiff : (N₀ < n * m ∧ n * m ≤ N₁ ∧ m + 1 ≤ n) ↔ (N₀ < m * n ∧ m * n ≤ N₁ ∧ m < n) := by
        rw [mul_comm n m]; omega
      by_cases hc : N₀ < m * n ∧ m * n ≤ N₁ ∧ m < n
      · rw [if_pos (hiff.mpr hc), if_pos hc, hlg, mul_comm (n : ℝ) (m : ℝ)]; ring
      · rw [if_neg (fun h => hc (hiff.mp h)), if_neg hc]; ring
    rw [hS3b_swap]
    dsimp only [S3a]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases h1 : N₀ < m * n ∧ m * n ≤ N₁
    · by_cases h2 : n ≤ m
      · rw [if_pos h1, if_pos ⟨h1.1, h1.2, by omega⟩, if_neg (by omega), add_zero]
      · rw [if_pos h1, if_neg (by omega), if_pos ⟨h1.1, h1.2, by omega⟩, zero_add]
    · rw [if_neg h1, if_neg (fun h => h1 ⟨h.1, h.2.1⟩), if_neg (fun h => h1 ⟨h.1, h.2.1⟩), add_zero]
  have hlog2M : ∀ j ∈ Icc (b / 4 - 1) (b / 2 - q + 2),
      Real.log ((2 * 2 ^ j : ℕ) : ℝ) + 1 ≤ (b : ℝ) := by
    intro j hj
    rw [mem_Icc] at hj
    have hpow : ((2 * 2 ^ j : ℕ) : ℝ) = (2 : ℝ) ^ (j + 1) := by
      push_cast; rw [pow_succ']
    rw [hpow, Real.log_pow]
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    have hj_le : ((j + 1 : ℕ) : ℝ) + 1 ≤ (b : ℝ) := by
      exact_mod_cast (show j + 1 + 1 ≤ b by omega)
    nlinarith [Real.log_two_gt_d9]
  have hlam_sq : ∀ (s : Finset ℕ) (B : ℕ), 1 ≤ B → (∀ x ∈ s, x ≤ B) →
      ∑ x ∈ s, (Λ x) ^ 2 ≤ (s.card : ℝ) * (Real.log (B : ℝ)) ^ 2 := by
    intro s B hB hs
    calc ∑ x ∈ s, (Λ x) ^ 2
        ≤ ∑ _x ∈ s, (Real.log (B : ℝ)) ^ 2 := by
          refine Finset.sum_le_sum fun x hx => ?_
          have h1 : 0 ≤ Λ x := ArithmeticFunction.vonMangoldt_nonneg
          have h2 : Λ x ≤ Real.log (B : ℝ) := by
            rcases Nat.eq_zero_or_pos x with rfl | hxpos
            · simp; exact Real.log_nonneg (by exact_mod_cast hB)
            · exact ArithmeticFunction.vonMangoldt_le_log.trans
                (Real.log_le_log (by exact_mod_cast hxpos) (by exact_mod_cast hs x hx))
          exact pow_le_pow_left₀ h1 h2 2
      _ = (s.card : ℝ) * (Real.log (B : ℝ)) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
  have hB_sq : ∀ (s : Finset ℕ) (B : ℕ), 1 ≤ B → (∀ x ∈ s, 1 ≤ x ∧ x ≤ B) →
      ∑ x ∈ s, (vaughanB (2 ^ q) x) ^ 2 ≤ (B : ℝ) * (Real.log (B : ℝ) + 1) ^ 3 := by
    intro s B hB hs
    calc ∑ x ∈ s, (vaughanB (2 ^ q) x) ^ 2
        ≤ ∑ x ∈ s, ((x.divisors.card : ℝ) ^ 2) := by
          refine Finset.sum_le_sum fun x _ => ?_
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (vaughanB_abs_le (2 ^ q) x) 2
      _ ≤ ∑ x ∈ Icc 1 B, ((x.divisors.card : ℝ) ^ 2) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
          intro x hx; exact mem_Icc.mpr (hs x hx)
      _ ≤ (B : ℝ) * (Real.log (B : ℝ) + 1) ^ 3 := sum_divisors_sq_le B hB
  have hS3a_le : ‖S3a‖ ≤ 100 * (b : ℝ) ^ 3 * Real.sqrt (b : ℝ) * Real.sqrt ((2 : ℝ) ^ (b - e_min)) := by
    apply typeII_half_bound hk hh1 hh2 Λ (vaughanB (2 ^ q)) (fun n hn => vaughanB_eq_zero_of_le hn)
    intro j hj
    set M := 2 ^ j
    set L₁ := N₀ / (2 * M) + 1
    set L₂ := N₁ / M
    have hL₁_1 : 1 ≤ L₁ := Nat.succ_pos _
    have h2M_1 : 1 ≤ 2 * M := by
      have : 1 ≤ M := Nat.one_le_pow _ _ (by decide)
      omega
    by_cases hL₂0 : L₂ = 0
    · have hemp : Icc L₁ L₂ = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hemp, Finset.sum_empty, mul_zero]; positivity
    · have hL₂_pos : 1 ≤ L₂ := Nat.pos_of_ne_zero hL₂0
      have hA : ∑ m ∈ Ioc M (2 * M), (Λ m) ^ 2 ≤ (M : ℝ) * (b : ℝ) ^ 2 := by
        have h1 := hlam_sq (Ioc M (2 * M)) (2 * M) h2M_1 (fun m hm => (mem_Ioc.mp hm).2)
        have hc : ((Ioc M (2 * M)).card : ℝ) = (M : ℝ) := by
          rw [Nat.card_Ioc, show 2 * M - M = M by omega]
        rw [hc] at h1
        have hlog : Real.log ((2 * M : ℕ) : ℝ) ≤ (b : ℝ) := by linarith [hlog2M j hj]
        have hlog_nn : 0 ≤ Real.log ((2 * M : ℕ) : ℝ) :=
          Real.log_nonneg (by exact_mod_cast h2M_1)
        calc ∑ m ∈ Ioc M (2 * M), (Λ m) ^ 2
            ≤ (M : ℝ) * (Real.log ((2 * M : ℕ) : ℝ)) ^ 2 := h1
          _ ≤ (M : ℝ) * (b : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog_nn hlog 2) (by positivity)
      have hB : ∑ n ∈ Icc L₁ L₂, (vaughanB (2 ^ q) n) ^ 2 ≤ (L₂ : ℝ) * (b : ℝ) ^ 3 := by
        have h1 := hB_sq (Icc L₁ L₂) L₂ hL₂_pos (fun n hn => by
          rw [mem_Icc] at hn; exact ⟨le_trans hL₁_1 hn.1, hn.2⟩)
        have hlog : Real.log (L₂ : ℝ) + 1 ≤ (b : ℝ) := by
          have : Real.log (L₂ : ℝ) ≤ Real.log (N₁ : ℝ) :=
            Real.log_le_log (by exact_mod_cast hL₂_pos) (by exact_mod_cast Nat.div_le_self N₁ M)
          linarith
        have hlog_nn : 0 ≤ Real.log (L₂ : ℝ) + 1 := by
          have : 0 ≤ Real.log (L₂ : ℝ) := Real.log_nonneg (by exact_mod_cast hL₂_pos)
          linarith
        calc ∑ n ∈ Icc L₁ L₂, (vaughanB (2 ^ q) n) ^ 2
            ≤ (L₂ : ℝ) * (Real.log (L₂ : ℝ) + 1) ^ 3 := h1
          _ ≤ (L₂ : ℝ) * (b : ℝ) ^ 3 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog_nn hlog 3) (by positivity)
      have hML₂ : (M : ℝ) * (L₂ : ℝ) ≤ 2 * Real.sqrt ((2 : ℝ) ^ b) := by
        have h1 : (M : ℝ) * (L₂ : ℝ) ≤ (N₁ : ℝ) := by
          exact_mod_cast Nat.mul_div_le N₁ M
        exact h1.trans (scale_N1_hi (k := k))
      calc (∑ m ∈ Ioc M (2 * M), (Λ m) ^ 2) * (∑ n ∈ Icc L₁ L₂, (vaughanB (2 ^ q) n) ^ 2)
          ≤ ((M : ℝ) * (b : ℝ) ^ 2) * ((L₂ : ℝ) * (b : ℝ) ^ 3) :=
            mul_le_mul hA hB (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
        _ = ((M : ℝ) * (L₂ : ℝ)) * (b : ℝ) ^ 5 := by ring
        _ ≤ (2 * Real.sqrt ((2 : ℝ) ^ b)) * (b : ℝ) ^ 5 := by gcongr
        _ ≤ 4 * Real.sqrt ((2 : ℝ) ^ b) * (b : ℝ) ^ 5 := by
            have hnn : 0 ≤ Real.sqrt ((2 : ℝ) ^ b) * (b : ℝ) ^ 5 := by positivity
            linarith
  have hS3b_le : ‖S3b‖ ≤ 100 * (b : ℝ) ^ 3 * Real.sqrt (b : ℝ) * Real.sqrt ((2 : ℝ) ^ (b - e_min)) := by
    apply typeII_half_bound hk hh1 hh2 (vaughanB (2 ^ q)) lamGt
      (fun m hm => if_neg (not_lt.mpr hm))
    intro j hj
    set M := 2 ^ j
    set L₁ := N₀ / (2 * M) + 1
    set L₂ := N₁ / M
    have hL₁_1 : 1 ≤ L₁ := Nat.succ_pos _
    have h2M_1 : 1 ≤ 2 * M := by
      have : 1 ≤ M := Nat.one_le_pow _ _ (by decide)
      omega
    by_cases hL₂0 : L₂ = 0
    · have hemp : Icc L₁ L₂ = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hemp, Finset.sum_empty, mul_zero]; positivity
    · have hL₂_pos : 1 ≤ L₂ := Nat.pos_of_ne_zero hL₂0
      have hA : ∑ m ∈ Ioc M (2 * M), (vaughanB (2 ^ q) m) ^ 2 ≤ 2 * (M : ℝ) * (b : ℝ) ^ 3 := by
        have h1 := hB_sq (Ioc M (2 * M)) (2 * M) h2M_1
          (fun m hm => by
            rw [mem_Ioc] at hm
            have hM1 : 1 ≤ M := Nat.one_le_pow _ _ (by norm_num)
            exact ⟨le_trans hM1 hm.1.le, hm.2⟩)
        have hlog : Real.log ((2 * M : ℕ) : ℝ) + 1 ≤ (b : ℝ) := hlog2M j hj
        have hlog_nn : 0 ≤ Real.log ((2 * M : ℕ) : ℝ) + 1 := by
          have : 0 ≤ Real.log ((2 * M : ℕ) : ℝ) :=
            Real.log_nonneg (by exact_mod_cast h2M_1)
          linarith
        calc ∑ m ∈ Ioc M (2 * M), (vaughanB (2 ^ q) m) ^ 2
            ≤ ((2 * M : ℕ) : ℝ) * (Real.log ((2 * M : ℕ) : ℝ) + 1) ^ 3 := h1
          _ ≤ ((2 * M : ℕ) : ℝ) * (b : ℝ) ^ 3 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog_nn hlog 3) (by positivity)
          _ = 2 * (M : ℝ) * (b : ℝ) ^ 3 := by push_cast; ring
      have hB : ∑ n ∈ Icc L₁ L₂, (lamGt n) ^ 2 ≤ (L₂ : ℝ) * (b : ℝ) ^ 2 := by
        have h0 : ∑ n ∈ Icc L₁ L₂, (lamGt n) ^ 2 ≤ ∑ n ∈ Icc L₁ L₂, (Λ n) ^ 2 := by
          refine Finset.sum_le_sum fun n _ => ?_
          dsimp only [lamGt]
          split_ifs
          · exact le_rfl
          · simp
        have h1 := hlam_sq (Icc L₁ L₂) L₂ hL₂_pos (fun n hn => (mem_Icc.mp hn).2)
        have hc : ((Icc L₁ L₂).card : ℝ) ≤ (L₂ : ℝ) := by
          rw [Nat.card_Icc]; exact_mod_cast (show L₂ + 1 - L₁ ≤ L₂ by omega)
        have hlog : Real.log (L₂ : ℝ) ≤ (b : ℝ) := by
          have : Real.log (L₂ : ℝ) ≤ Real.log (N₁ : ℝ) :=
            Real.log_le_log (by exact_mod_cast hL₂_pos) (by exact_mod_cast Nat.div_le_self N₁ M)
          linarith
        have hlog_nn : 0 ≤ Real.log (L₂ : ℝ) := Real.log_nonneg (by exact_mod_cast hL₂_pos)
        calc ∑ n ∈ Icc L₁ L₂, (lamGt n) ^ 2
            ≤ ∑ n ∈ Icc L₁ L₂, (Λ n) ^ 2 := h0
          _ ≤ ((Icc L₁ L₂).card : ℝ) * (Real.log (L₂ : ℝ)) ^ 2 := h1
          _ ≤ (L₂ : ℝ) * (b : ℝ) ^ 2 :=
              mul_le_mul hc (pow_le_pow_left₀ hlog_nn hlog 2) (sq_nonneg _) (by positivity)
      have hML₂ : (M : ℝ) * (L₂ : ℝ) ≤ 2 * Real.sqrt ((2 : ℝ) ^ b) := by
        have h1 : (M : ℝ) * (L₂ : ℝ) ≤ (N₁ : ℝ) := by
          exact_mod_cast Nat.mul_div_le N₁ M
        exact h1.trans (scale_N1_hi (k := k))
      calc (∑ m ∈ Ioc M (2 * M), (vaughanB (2 ^ q) m) ^ 2) * (∑ n ∈ Icc L₁ L₂, (lamGt n) ^ 2)
          ≤ (2 * (M : ℝ) * (b : ℝ) ^ 3) * ((L₂ : ℝ) * (b : ℝ) ^ 2) :=
            mul_le_mul hA hB (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
        _ = 2 * ((M : ℝ) * (L₂ : ℝ)) * (b : ℝ) ^ 5 := by ring
        _ ≤ 2 * (2 * Real.sqrt ((2 : ℝ) ^ b)) * (b : ℝ) ^ 5 := by gcongr
        _ = 4 * Real.sqrt ((2 : ℝ) ^ b) * (b : ℝ) ^ 5 := by ring
  rw [hsplit]
  exact (norm_add_le S3a S3b).trans (by linarith)

theorem granville_ramare_exp_sum_bound {k h : ℕ} (hk : 2 ^ 1617 ≤ k) (hh1 : 1 ≤ h) (hh2 : h ≤ 2) :
    ‖∑ d ∈ Finset.Ioc k.sqrt (2 * k).sqrt, (Λ d : ℂ) *
      Complex.exp ((((h : ℝ) * (2 * Real.pi * (k : ℝ) / (d : ℝ)) : ℝ) : ℂ) * Complex.I)‖ ≤
      (16 / 5 : ℝ) * (k : ℝ) ^ (23 / 48 : ℝ) * (Real.log (256 * (k : ℝ))) ^ (11 / 4 : ℝ) := by
  set b := Nat.log 2 k
  set q := b / 10
  set e_min := (b / 4 - 1) / 3
  set N₀ := k.sqrt
  set N₁ := (2 * k).sqrt
  set X : ℝ := (h : ℝ) * (k : ℝ)
  have hb : 1617 ≤ b := log_ge_1617 hk
  have hbR : (1617 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hbpos : (0 : ℝ) < (b : ℝ) := by linarith
  have hk0 : k ≠ 0 := (pos_of_ge_pow1617 hk).ne'
  have h2b_le : (2 : ℝ) ^ b ≤ (k : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 hk0
  have hU_le_N0 : 2 ^ q ≤ N₀ := by
    apply Nat.le_sqrt'.mpr
    calc (2 ^ q) ^ 2 = 2 ^ (2 * q) := by rw [← pow_mul, mul_comm]
      _ ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) (by dsimp only [q]; omega)
      _ ≤ k := Nat.pow_log_le_self 2 hk0
  have hrew : ∑ d ∈ Ioc N₀ N₁, (Λ d : ℂ) *
        Complex.exp ((((h : ℝ) * (2 * Real.pi * (k : ℝ) / (d : ℝ)) : ℝ) : ℂ) * Complex.I) =
      ∑ d ∈ Ioc N₀ N₁, (Λ d : ℂ) * e (X / (d : ℝ)) := by
    refine Finset.sum_congr rfl fun d _ => by rw [e_eq_exp_mul]
  rw [hrew, vaughan_exp_sum_split (V := 2 ^ q) X hU_le_N0]
  have htypeI := typeI_total_bound hk hh1 hh2
  have htypeII := typeII_total_bound hk hh1 hh2
  have hI_absorb : 765 * (b : ℝ) * ((2 : ℝ) ^ (2 * q)) * Real.sqrt (Real.sqrt ((2 : ℝ) ^ b)) ≤
      (b : ℝ) ^ 3 * Real.sqrt (b : ℝ) * Real.sqrt ((2 : ℝ) ^ (b - e_min)) := by
    have hpow_le : ((2 : ℝ) ^ (2 * q)) * Real.sqrt (Real.sqrt ((2 : ℝ) ^ b)) ≤
        Real.sqrt ((2 : ℝ) ^ (b - e_min)) := by
      apply le_of_sq_le_sq_nonneg (Real.sqrt_nonneg _)
      rw [mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
      apply le_of_sq_le_sq_nonneg (by positivity)
      rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, ← pow_mul, ← pow_mul]
      have hnat : 2 ^ (2 * q * (2 * 2)) * 2 ^ b ≤ 2 ^ ((b - e_min) * 2) := by
        rw [← pow_add]
        exact Nat.pow_le_pow_right (by norm_num) (by dsimp only [q, e_min]; omega)
      exact_mod_cast hnat
    have hcoef : 765 * (b : ℝ) ≤ (b : ℝ) ^ 3 * Real.sqrt (b : ℝ) := by
      have hsb : (1 : ℝ) ≤ Real.sqrt (b : ℝ) := Real.one_le_sqrt.mpr (by linarith)
      have hb2 : (765 : ℝ) ≤ (b : ℝ) ^ 2 := by nlinarith
      have hb3 : 765 * (b : ℝ) ≤ (b : ℝ) ^ 3 := by nlinarith
      nlinarith
    rw [show 765 * (b : ℝ) * ((2 : ℝ) ^ (2 * q)) * Real.sqrt (Real.sqrt ((2 : ℝ) ^ b)) =
      (765 * (b : ℝ)) * (((2 : ℝ) ^ (2 * q)) * Real.sqrt (Real.sqrt ((2 : ℝ) ^ b))) by ring]
    exact mul_le_mul hcoef hpow_le (by positivity) (by positivity)
  have htotal : ‖(∑ m ∈ Icc 1 (2 ^ q), ((μ m : ℝ) : ℂ) *
        ∑ n ∈ Icc (N₀ / m + 1) (N₁ / m),
          ((Real.log (n : ℝ) : ℝ) : ℂ) * e (X / ((m : ℝ) * (n : ℝ)))) -
      (∑ m ∈ Icc 1 (2 ^ q * 2 ^ q), (vaughanC (2 ^ q) (2 ^ q) m : ℂ) *
        ∑ n ∈ Icc (N₀ / m + 1) (N₁ / m), e (X / ((m : ℝ) * (n : ℝ)))) +
      (∑ m ∈ Ioc (2 ^ q) N₁, (Λ m : ℂ) *
        ∑ n ∈ Ioc (2 ^ q) N₁,
          if N₀ < m * n ∧ m * n ≤ N₁ then
            (vaughanB (2 ^ q) n : ℂ) * e (X / ((m : ℝ) * (n : ℝ)))
          else 0)‖ ≤
      201 * (b : ℝ) ^ 3 * Real.sqrt (b : ℝ) * Real.sqrt ((2 : ℝ) ^ (b - e_min)) := by
    have htr1 := norm_add_le
      ((∑ m ∈ Icc 1 (2 ^ q), ((μ m : ℝ) : ℂ) *
          ∑ n ∈ Icc (N₀ / m + 1) (N₁ / m),
            ((Real.log (n : ℝ) : ℝ) : ℂ) * e (X / ((m : ℝ) * (n : ℝ)))) -
        (∑ m ∈ Icc 1 (2 ^ q * 2 ^ q), (vaughanC (2 ^ q) (2 ^ q) m : ℂ) *
          ∑ n ∈ Icc (N₀ / m + 1) (N₁ / m), e (X / ((m : ℝ) * (n : ℝ)))))
      (∑ m ∈ Ioc (2 ^ q) N₁, (Λ m : ℂ) *
        ∑ n ∈ Ioc (2 ^ q) N₁,
          if N₀ < m * n ∧ m * n ≤ N₁ then
            (vaughanB (2 ^ q) n : ℂ) * e (X / ((m : ℝ) * (n : ℝ)))
          else 0)
    have htr2 := norm_sub_le
      (∑ m ∈ Icc 1 (2 ^ q), ((μ m : ℝ) : ℂ) *
        ∑ n ∈ Icc (N₀ / m + 1) (N₁ / m),
          ((Real.log (n : ℝ) : ℝ) : ℂ) * e (X / ((m : ℝ) * (n : ℝ))))
      (∑ m ∈ Icc 1 (2 ^ q * 2 ^ q), (vaughanC (2 ^ q) (2 ^ q) m : ℂ) *
        ∑ n ∈ Icc (N₀ / m + 1) (N₁ / m), e (X / ((m : ℝ) * (n : ℝ))))
    linarith
  -- Final comparison with (16 / 5) * k ^ (23 / 48) * (log (256 * k)) ^ (11 / 4)
  have hlog_lo : (b : ℝ) / 2 ≤ Real.log (256 * (k : ℝ)) := by
    have h1 : (2 : ℝ) ^ b ≤ 256 * (k : ℝ) := by linarith
    have h2 : Real.log ((2 : ℝ) ^ b) ≤ Real.log (256 * (k : ℝ)) :=
      Real.log_le_log (by positivity) h1
    rw [Real.log_pow] at h2
    have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    nlinarith
  have hlog_rpow : (b : ℝ) ^ (11 / 4 : ℝ) / 8 ≤ (Real.log (256 * (k : ℝ))) ^ (11 / 4 : ℝ) := by
    have h1 : ((b : ℝ) / 2) ^ (11 / 4 : ℝ) ≤ (Real.log (256 * (k : ℝ))) ^ (11 / 4 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hlog_lo (by norm_num)
    rw [Real.div_rpow hbpos.le (by norm_num)] at h1
    have h2 : (2 : ℝ) ^ (11 / 4 : ℝ) ≤ 8 := by
      calc (2 : ℝ) ^ (11 / 4 : ℝ) ≤ (2 : ℝ) ^ (3 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 8 := by norm_num
    have h3 : (b : ℝ) ^ (11 / 4 : ℝ) / 8 ≤ (b : ℝ) ^ (11 / 4 : ℝ) / (2 : ℝ) ^ (11 / 4 : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) h2
    exact h3.trans h1
  have hk_rpow : (2 : ℝ) ^ ((23 : ℝ) * (b : ℝ) / 48) ≤ (k : ℝ) ^ (23 / 48 : ℝ) := by
    calc (2 : ℝ) ^ ((23 : ℝ) * (b : ℝ) / 48)
        = ((2 : ℝ) ^ (b : ℝ)) ^ (23 / 48 : ℝ) := by
          rw [← Real.rpow_mul (by norm_num)]; congr 1; ring
      _ = ((2 : ℝ) ^ b) ^ (23 / 48 : ℝ) := by rw [Real.rpow_natCast]
      _ ≤ (k : ℝ) ^ (23 / 48 : ℝ) := Real.rpow_le_rpow (by positivity) h2b_le (by norm_num)
  have hb_rpow : (b : ℝ) ^ 3 * Real.sqrt (b : ℝ) ≤ (b : ℝ) * (b : ℝ) ^ (11 / 4 : ℝ) := by
    have h1 : (b : ℝ) ^ 3 * Real.sqrt (b : ℝ) = (b : ℝ) ^ (7 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (b : ℝ) 3, ← Real.rpow_add hbpos]
      norm_num
    have h2 : (b : ℝ) * (b : ℝ) ^ (11 / 4 : ℝ) = (b : ℝ) ^ (15 / 4 : ℝ) := by
      calc (b : ℝ) * (b : ℝ) ^ (11 / 4 : ℝ)
          = (b : ℝ) ^ (1 : ℝ) * (b : ℝ) ^ (11 / 4 : ℝ) := by rw [Real.rpow_one]
        _ = (b : ℝ) ^ ((1 : ℝ) + 11 / 4) := (Real.rpow_add hbpos 1 (11 / 4)).symm
        _ = (b : ℝ) ^ (15 / 4 : ℝ) := by norm_num
    rw [h1, h2]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hmargin : 503 * (b : ℝ) * Real.sqrt ((2 : ℝ) ^ (b - e_min)) ≤
      (2 : ℝ) ^ ((23 : ℝ) * (b : ℝ) / 48) := by
    have hmN : (503 * (b : ℝ)) ≤ (2 : ℝ) ^ ((24 * e_min - b) / 48) := by
      exact_mod_cast exp_margin_1617 b hb
    have hsqrt_eq : Real.sqrt ((2 : ℝ) ^ (b - e_min)) = (2 : ℝ) ^ (((b - e_min : ℕ) : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (2 : ℝ) (b - e_min), ← Real.rpow_mul (by norm_num)]
      congr 1; ring
    rw [hsqrt_eq]
    calc 503 * (b : ℝ) * (2 : ℝ) ^ (((b - e_min : ℕ) : ℝ) / 2)
        ≤ (2 : ℝ) ^ ((24 * e_min - b) / 48) * (2 : ℝ) ^ (((b - e_min : ℕ) : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right hmN (by positivity)
      _ = (2 : ℝ) ^ ((((24 * e_min - b) / 48 : ℕ) : ℝ) + ((b - e_min : ℕ) : ℝ) / 2) := by
          rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num)]
      _ ≤ (2 : ℝ) ^ ((23 : ℝ) * (b : ℝ) / 48) := by
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          have hsub1 : ((b - e_min : ℕ) : ℝ) = (b : ℝ) - (e_min : ℝ) :=
            Nat.cast_sub (by dsimp only [e_min]; omega)
          have hsub2 : (((24 * e_min - b) / 48 : ℕ) : ℝ) ≤ (24 * (e_min : ℝ) - (b : ℝ)) / 48 := by
            have h1 : (((24 * e_min - b) / 48 : ℕ) : ℝ) ≤ ((24 * e_min - b : ℕ) : ℝ) / 48 :=
              Nat.cast_div_le
            have h2 : ((24 * e_min - b : ℕ) : ℝ) = 24 * (e_min : ℝ) - (b : ℝ) := by
              rw [Nat.cast_sub (by dsimp only [e_min]; omega)]; push_cast; ring
            linarith
          linarith
  calc ‖_‖
      ≤ 201 * (b : ℝ) ^ 3 * Real.sqrt (b : ℝ) * Real.sqrt ((2 : ℝ) ^ (b - e_min)) := htotal
    _ = 201 * ((b : ℝ) ^ 3 * Real.sqrt (b : ℝ)) * Real.sqrt ((2 : ℝ) ^ (b - e_min)) := by ring
    _ ≤ 201 * ((b : ℝ) * (b : ℝ) ^ (11 / 4 : ℝ)) * Real.sqrt ((2 : ℝ) ^ (b - e_min)) := by gcongr
    _ = (201 / 503 : ℝ) * (503 * (b : ℝ) * Real.sqrt ((2 : ℝ) ^ (b - e_min))) *
          (b : ℝ) ^ (11 / 4 : ℝ) := by ring
    _ ≤ (2 / 5 : ℝ) * (2 : ℝ) ^ ((23 : ℝ) * (b : ℝ) / 48) * (b : ℝ) ^ (11 / 4 : ℝ) := by
        have h1 : (201 / 503 : ℝ) * (503 * (b : ℝ) * Real.sqrt ((2 : ℝ) ^ (b - e_min))) ≤
            (2 / 5 : ℝ) * (2 : ℝ) ^ ((23 : ℝ) * (b : ℝ) / 48) := by
          have hc : (201 / 503 : ℝ) ≤ 2 / 5 := by norm_num
          exact mul_le_mul hc hmargin (by positivity) (by norm_num)
        exact mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = (16 / 5 : ℝ) * (2 : ℝ) ^ ((23 : ℝ) * (b : ℝ) / 48) * ((b : ℝ) ^ (11 / 4 : ℝ) / 8) := by ring
    _ ≤ (16 / 5 : ℝ) * (k : ℝ) ^ (23 / 48 : ℝ) * (Real.log (256 * (k : ℝ))) ^ (11 / 4 : ℝ) := by
        gcongr

end A304916ExpSum

namespace A304916Transfer
open Finset Real
open scoped ArithmeticFunction.vonMangoldt

/-- Summing the von Mangoldt divisor identity over the first n integers gives the logarithm of n!. -/
theorem log_factorial_weight_sum (M : ℕ) {n : ℕ} (hn : n ≤ M) :
    log (n.factorial : ℝ) = ∑ d ∈ Ioc 0 M, (n/d : ℕ) * Λ d := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hs : ((Ioc 0 M).filter fun d => d ∣ n+1) = (n+1).divisors := by
      ext d
      simp only [mem_filter,mem_Ioc,Nat.mem_divisors]
      exact ⟨fun h => ⟨h.2,by omega⟩, fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 (by omega),
        (Nat.le_of_dvd (by omega) h.1).trans hn⟩,h.1⟩⟩
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity),
      ih (by omega)]
    simp_rw [Nat.succ_div, Nat.cast_add, add_mul, Finset.sum_add_distrib]
    suffices log (n+1 : ℕ) = ∑ d ∈ Ioc 0 M, ((if d ∣ n+1 then 1 else 0 : ℕ):ℝ) * Λ d by
      push_cast at *
      linarith
    rw [← ArithmeticFunction.vonMangoldt_sum, ← hs, sum_filter]
    apply sum_congr rfl
    intro d _
    split_ifs <;> simp

/-- The floor weight at q equals q + q/30 − q/2 − q/3 − q/5. It takes only the values zero and one, and equals one for q from 1 through 5. -/
theorem cheb_weight_sandwich (t : ℕ) :
    (Real.log (Nat.factorial (30*t) : ℝ) + Real.log (Nat.factorial t : ℝ) - Real.log (Nat.factorial (15*t) : ℝ) - Real.log (Nat.factorial (10*t) : ℝ) - Real.log (Nat.factorial (6*t) : ℝ)) ≤ Chebyshev.psi (30*t : ℕ) ∧
      Chebyshev.psi (30*t : ℕ) ≤ (Real.log (Nat.factorial (30*t) : ℝ) + Real.log (Nat.factorial t : ℝ) - Real.log (Nat.factorial (15*t) : ℝ) - Real.log (Nat.factorial (10*t) : ℝ) - Real.log (Nat.factorial (6*t) : ℝ)) + Chebyshev.psi (5*t : ℕ) := by
  let I := Ioc 0 (30*t)
  let v (d : ℕ) := ((30*t/d : ℕ):ℝ) + (t/d : ℕ)
    - (15*t/d : ℕ) - (10*t/d : ℕ) - (6*t/d : ℕ)
  have hv (d : ℕ) : 0 ≤ v d ∧ v d ≤ 1 ∧ (5*t < d → d ≤ 30*t → v d = 1) := by
    let q := 30*t/d
    have floor_mul (a b : ℕ) (hab : a*b=30) (hb : 0 < b) : q/b = a*t/d := by
      dsimp only [q]
      rw [Nat.div_div_eq_div_mul, ← hab, show a*b*t=(a*t)*b by ring, Nat.mul_div_mul_right _ _ hb]
    have q1 := floor_mul 1 30 rfl (by decide)
    have q2 := floor_mul 15 2 rfl (by decide)
    have q3 := floor_mul 10 3 rfl (by decide)
    have q5 := floor_mul 6 5 rfl (by decide)
    rw [one_mul] at q1
    have hle : q/2+q/3+q/5 ≤ q+q/30 := by omega
    have hge : q+q/30 ≤ q/2+q/3+q/5+1 := by omega
    rw [q1,q2,q3,q5] at hle hge
    dsimp only [q] at hle hge
    have lo : (((15*t/d : ℕ):ℝ)+(10*t/d : ℕ)+(6*t/d : ℕ)) ≤ (30*t/d : ℕ)+(t/d : ℕ) := by exact_mod_cast hle
    have hi : (((30*t/d : ℕ):ℝ)+(t/d : ℕ)) ≤ (15*t/d : ℕ)+(10*t/d : ℕ)+(6*t/d : ℕ)+1 := by exact_mod_cast hge
    refine ⟨by dsimp only [v]; linarith, by dsimp only [v]; linarith, ?_⟩
    intro hd hl
    have hq0 : 0 < q := Nat.div_pos hl (by omega)
    have hq6 : q < 6 := (Nat.div_lt_iff_lt_mul (by omega : 0<d)).mpr (by omega)
    have hq : q+q/30=q/2+q/3+q/5+1 := by interval_cases q <;> decide
    rw [q1,q2,q3,q5] at hq
    dsimp only [q] at hq
    have : (((30*t/d : ℕ):ℝ)+(t/d : ℕ)) = (15*t/d : ℕ)+(10*t/d : ℕ)+(6*t/d : ℕ)+1 := by exact_mod_cast hq
    dsimp only [v]
    linarith
  have hw : (Real.log (Nat.factorial (30*t) : ℝ) + Real.log (Nat.factorial t : ℝ) - Real.log (Nat.factorial (15*t) : ℝ) - Real.log (Nat.factorial (10*t) : ℝ) - Real.log (Nat.factorial (6*t) : ℝ)) = ∑ d ∈ I, v d * Λ d := by
    simp only [log_factorial_weight_sum (30*t) (show 30*t ≤ 30*t by omega),
      log_factorial_weight_sum (30*t) (show t ≤ 30*t by omega),
      log_factorial_weight_sum (30*t) (show 15*t ≤ 30*t by omega),
      log_factorial_weight_sum (30*t) (show 10*t ≤ 30*t by omega),
      log_factorial_weight_sum (30*t) (show 6*t ≤ 30*t by omega),
      v,I,sub_mul,add_mul,sum_add_distrib,sum_sub_distrib]
  have h5 : (I.filter fun d => d ≤ 5*t) = Ioc 0 (5*t) := by ext d; simp [I]; omega
  rw [hw]
  simp only [Chebyshev.psi,Nat.floor_natCast]
  constructor
  · exact sum_le_sum fun d _ => by simpa using
      (mul_le_mul_of_nonneg_right (hv d).2.1 (ArithmeticFunction.vonMangoldt_nonneg (n:=d)))
  · rw [← h5, sum_filter, ← sum_add_distrib]
    apply sum_le_sum
    intro d hd
    by_cases h : d ≤ 5*t
    · simp only [if_pos h,le_add_iff_nonneg_left]
      exact mul_nonneg (hv d).1 ArithmeticFunction.vonMangoldt_nonneg
    · simp [h,(hv d).2.2 (by omega) (mem_Ioc.mp hd).2]

end A304916Transfer

namespace A304916Transfer
open Real

/-- Explicit bounds on the logarithmic remainder in Stirling’s formula. -/
theorem log_factorial_elementary {n : ℕ} (hn : 0 < n) :
    let main := (n:ℝ)*(log n - 1)
    main ≤ log (n.factorial : ℝ) ∧ log (n.factorial : ℝ) ≤ main + log n + 2 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have h1 := Stirling.log_stirlingSeq_bounded_by_constant k
  have h2 := Stirling.log_stirlingSeq'_antitone (show 0 ≤ k by omega)
  change log (Stirling.stirlingSeq (k+1)) ≤ log (Stirling.stirlingSeq 1) at h2
  rw [Stirling.stirlingSeq_one,Real.log_div (by positivity) (by positivity),
    Real.log_exp,Real.log_sqrt (by positivity)] at h2
  have h3 := Stirling.log_stirlingSeq_formula (k+1)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_div (by positivity) (by positivity),
    Real.log_exp] at h3
  have hp : 0 ≤ log ((k+1 : ℕ):ℝ) := Real.log_nonneg (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k))
  dsimp only
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

/-- The main coefficient of the five factorials is 14 log 2 + 9 log 3 + 5 log 5. -/
theorem cheb_weight_linear {m : ℕ} (hm : 2^100 ≤ m) :
    (138/5:ℝ)*m ≤ (Real.log (Nat.factorial (30*m) : ℝ) + Real.log (Nat.factorial m : ℝ) - Real.log (Nat.factorial (15*m) : ℝ) - Real.log (Nat.factorial (10*m) : ℝ) - Real.log (Nat.factorial (6*m) : ℝ)) ∧ (Real.log (Nat.factorial (30*m) : ℝ) + Real.log (Nat.factorial m : ℝ) - Real.log (Nat.factorial (15*m) : ℝ) - Real.log (Nat.factorial (10*m) : ℝ) - Real.log (Nat.factorial (6*m) : ℝ)) ≤ (277/10:ℝ)*m := by
  let f (a : ℕ) := (a:ℝ)*m*(log m - 1)+(a:ℝ)*m*log a
  have hmb : (2^100 : ℝ) ≤ m := by exact_mod_cast hm
  have hmR : (0:ℝ) < m := by linarith
  have hsm : 4096 ≤ sqrt (m : ℝ) := Real.le_sqrt_of_sq_le (by linarith)
  have hslog : log (m:ℝ) ≤ 2*sqrt (m:ℝ) := by
    simpa [Real.sqrt_eq_rpow, div_eq_mul_inv, mul_comm] using
      (Real.log_le_rpow_div hmR.le (show (0:ℝ)<1/2 by norm_num))
  have fact (a : ℕ) (ha : 1≤a) (ha' : a≤30) :
      f a ≤ log ((a*m).factorial : ℝ) ∧ log ((a*m).factorial : ℝ) ≤ f a + m/1000 := by
    have h := log_factorial_elementary (n:=a*m) (Nat.mul_pos ha (by omega))
    have haux : ((a*m : ℕ):ℝ)*(log (a*m : ℕ)-1) = f a := by
      rw [Nat.cast_mul, Real.log_mul (by positivity) hmR.ne']
      dsimp only [f]
      ring
    rw [haux] at h
    refine ⟨h.1,h.2.trans ?_⟩
    rw [Nat.cast_mul, Real.log_mul (by positivity) hmR.ne']
    have haR : (a:ℝ) ≤ 30 := by exact_mod_cast ha'
    have halog := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ)<a)
    nlinarith [Real.sq_sqrt hmR.le, mul_nonneg (sub_nonneg.mpr hsm) (Real.sqrt_nonneg (m : ℝ)),
      mul_nonneg (sub_nonneg.mpr hsm) (show (0:ℝ) ≤ 2 by norm_num)]
  have h30 := fact 30 (by decide) (by decide)
  have h15 := fact 15 (by decide) (by decide)
  have h10 := fact 10 (by decide) (by decide)
  have h6 := fact 6 (by decide) (by decide)
  have h1 := fact 1 (by decide) (by decide)
  rw [one_mul] at h1
  let c := 14 * log 2 + 9*log 3 + 5*log 5
  have cval : f 30 + f 1 - f 15 - f 10 - f 6 = c*m := by
    dsimp [f,c]
    norm_num only [Nat.cast_ofNat,Nat.cast_one,log_one]
    rw [show (30:ℝ)=2*(3*5) by norm_num, show (15:ℝ)=3*5 by norm_num,
      show (10:ℝ)=2*5 by norm_num,show (6:ℝ)=2*3 by norm_num]
    simp only [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by norm_num : (3*5 : ℝ) ≠ 0),
      Real.log_mul (by norm_num : (3:ℝ) ≠ 0) (by norm_num : (5:ℝ) ≠ 0),
      Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (by norm_num : (5:ℝ) ≠ 0),
      Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (by norm_num : (3:ℝ) ≠ 0)]
    ring
  have h5l := Real.log_le_log (by positivity : (0:ℝ)<2^58) (by norm_num : (2:ℝ)^58 ≤ 5^25)
  have h5u := Real.log_le_log (by positivity : (0:ℝ)<5^3) (by norm_num : (5:ℝ)^3 ≤ 2^7)
  rw [Real.log_pow, Real.log_pow] at h5l h5u
  norm_num1 at h5l h5u
  have cl : 27.62 ≤ c := by dsimp [c]; linarith [Real.log_two_gt_d9,Real.log_three_gt_d9]
  have cu : c ≤ 27.69 := by dsimp [c]; linarith [Real.log_two_lt_d9,Real.log_three_lt_d9]
  constructor <;> linarith only [cval,h30.1,h30.2,h15.1,h15.2,h10.1,h10.2,h6.1,h6.2,h1.1,h1.2,hmR,mul_le_mul_of_nonneg_right cl hmR.le,mul_le_mul_of_nonneg_right cu hmR.le]

end A304916Transfer

namespace A304916Transfer
open Finset Real
open scoped ArithmeticFunction.vonMangoldt

/-- At 32400t, four iterations of the factorial bound leave a tail of length 25t. -/
theorem cheb_two_scales (t : ℕ) (ht : 2^100 ≤ t) :
    (6000:ℝ)*t + Chebyshev.psi (32400*t : ℕ) ≤ Chebyshev.psi (45720*t : ℕ) := by
  have lower {m : ℕ} (hm : 2^100 ≤ m) :=
    (cheb_weight_linear hm).1.trans (cheb_weight_sandwich m).1
  have upper {m : ℕ} (hm : 2^100 ≤ m) :=
    (cheb_weight_sandwich m).2.trans (add_le_add_left (cheb_weight_linear hm).2 _)
  have hL := lower (m:=1524*t) (by omega)
  have hU1 := upper (m:=1080*t) (by omega)
  have hU2 := upper (m:=180*t) (by omega)
  have hU3 := upper (m:=30*t) (by omega)
  have hU4 := upper (m:=5*t) (by omega)
  have htail := Chebyshev.psi_le_const_mul_self (x:=((25*t : ℕ):ℝ)) (by positivity)
  have hl4 : log 4 ≤ 2 := by
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]
    norm_num1
    linarith [Real.log_two_lt_d9]
  have htail' : Chebyshev.psi (25*t : ℕ) ≤ 6 * (25*t : ℕ) := htail.trans
    (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  push_cast at hL hU1 hU2 hU3 hU4 htail' ⊢
  norm_num [← mul_assoc] at hL hU1 hU2 hU3 hU4 htail' ⊢
  linarith only [hL,hU1,hU2,hU3,hU4,htail',show 0 ≤ (t:ℝ) by positivity]

/-- The four-scale estimate gives the required von Mangoldt mass in the square-root interval. -/
theorem sqrt_interval_mangoldt_mass_strong {n : ℕ} (hn : 2^250 ≤ n) :
    (5/27:ℝ)*Real.sqrt n ≤ ∑ d ∈ Ioc n.sqrt (2*n).sqrt, Λ d := by
  let a := n.sqrt
  let b := (2*n).sqrt
  let t := a/32400+1
  have ha : 2^125 ≤ a := Nat.le_sqrt'.mpr (by rw [← pow_mul]; exact hn)
  clear hn
  have ht : 2^100 ≤ t := Nat.le_succ_of_le ((Nat.le_div_iff_mul_le (by decide : 0<32400)).mpr
    ((by decide : 2^100 * 32400 ≤ 2^125).trans ha))
  have haU : a+1 ≤ 32400*t := by dsimp only [t]; omega
  have hV : 900*(45720*t) ≤ 1271*a := by
    have hab : 42000000 ≤ a := le_trans (by decide : 42000000 ≤ 2^125) ha
    have div_le : 32400*(a/32400) ≤ a := Nat.mul_div_le _ _
    calc
      _ = 1270*(32400*(a/32400)) + 41148000 := by dsimp only [t]; ring
      _ ≤ 1270*a + 41148000 := Nat.add_le_add_right (Nat.mul_le_mul_left _ div_le) _
      _ ≤ 1270*a + a := Nat.add_le_add_left ((by decide : 41148000 ≤ 42000000).trans hab) _
      _ = _ := by ring
  have hVb : 45720*t ≤ b := by
    apply Nat.le_sqrt'.mpr
    have hsq := Nat.pow_le_pow_left hV 2
    have ha2 : a^2 ≤ n := Nat.sqrt_le' _
    have hh : 810000*(45720*t)^2 ≤ 1615441*n := calc
      _ = (900*(45720*t))^2 := by ring
      _ ≤ (1271*a)^2 := hsq
      _ = 1615441*a^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ ha2
    apply (Nat.mul_le_mul_left_iff (by decide : 0<810000)).mp
    calc
      _ ≤ 1615441*n := hh
      _ ≤ 1620000*n := Nat.mul_le_mul_right _ (by decide)
      _ = _ := by ring
  have hmonoU := Chebyshev.psi_mono (by exact_mod_cast (Nat.le_succ a).trans haU :
    (a:ℝ) ≤ (32400*t:ℕ))
  have hmonoL := Chebyshev.psi_mono (by exact_mod_cast hVb : ((45720*t : ℕ):ℝ) ≤ b)
  have hV2 : Real.sqrt n ≤ (32400*t:ℕ) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    exact_mod_cast (Nat.lt_succ_sqrt' n).le.trans (Nat.pow_le_pow_left haU 2)
  have hsum : Chebyshev.psi a + (∑ d ∈ Ioc a b, Λ d) = Chebyshev.psi b := by
    simp only [Chebyshev.psi,Nat.floor_natCast]
    exact sum_Ioc_consecutive _ (Nat.zero_le _) (Nat.sqrt_le_sqrt (by omega : n ≤ 2*n))
  have hLU := cheb_two_scales t ht
  push_cast at hmonoU hmonoL hV2 hLU
  change (5/27:ℝ)*Real.sqrt n ≤ ∑ d ∈ Ioc a b, Λ d
  linarith only [hLU,hmonoU,hmonoL,hV2,hsum,show 0 ≤ (t:ℝ) by positivity]

/-- A convenient decimal fraction implied by the stronger five-twenty-sevenths bound. -/
theorem sqrt_interval_mangoldt_mass_nine_fiftieths {n : ℕ} (hn : 2^250 ≤ n) :
    (9/50:ℝ)*Real.sqrt n ≤ ∑ d ∈ Ioc n.sqrt (2*n).sqrt, Λ d :=
  (mul_le_mul_of_nonneg_right (by norm_num : (9/50:ℝ) ≤ 5/27) (Real.sqrt_nonneg _)).trans
    (sqrt_interval_mangoldt_mass_strong hn)

end A304916Transfer

namespace A304916Transfer

/-- Both Kummer positions contribute in the upper square-root interval exactly
when the units-position remainder lies in the upper half. -/
theorem sqrt_interval_exact {n p : ℕ} (hp : p.Prime)
    (hl : n < p^2) (hu : p^2 ≤ 2*n) (hc : p ≤ n%p+n%p) :
    n.centralBinom.factorization p = 2 := by
  have hcub : 2*n < p^3 := by
    have hy := Nat.mul_le_mul_right (p^2) hp.two_le
    rw [pow_succ, mul_comm (p^2) p]
    omega
  change ((2*n).choose n).factorization p = 2
  rw [two_mul, Nat.factorization_choose' hp (b:=3)
    ((Nat.log_lt_iff_lt_pow hp.one_lt (by have := hp.pos; omega)).mpr (by omega))]
  rw [show Finset.Ico 1 3 = {1,2} by decide, Finset.filter_eq_self.mpr ?_]
  · decide
  · intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl|rfl
    · simpa using hc
    · simpa only [Nat.mod_eq_of_lt hl, ← two_mul] using hu

theorem reciprocal_sin_nonneg {n p : ℕ} (hp : 0<p) (hlo : 2*(n%p) ≤ p) :
    0 ≤ Real.sin (2*Real.pi*(n:ℝ)/p) := by
  have hpR : 0<(p:ℝ) := by exact_mod_cast hp
  have hid : ((n%p:ℕ):ℝ)+(p:ℝ)*((n/p:ℕ):ℝ)=n := by
    exact_mod_cast Nat.mod_add_div n p
  have harg : 2*Real.pi*(n:ℝ)/p =
      2*Real.pi*((n%p:ℕ):ℝ)/p + ((n/p:ℕ):ℝ)*(2*Real.pi) := by
    field_simp
    linarith
  rw [harg, Real.sin_add_nat_mul_two_pi]
  apply Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
  apply (div_le_iff₀ hpR).mpr
  have hloR : 2*((n%p:ℕ):ℝ) ≤ p := by exact_mod_cast hlo
  nlinarith [mul_le_mul_of_nonneg_left hloR Real.pi_pos.le]

/-- A two-frequency detector on the Granville–Ramaré square-root interval.
The finitely supported composite error accounts precisely for the higher
prime powers in the von Mangoldt weights. -/
theorem reciprocal_detector (n : ℕ) :
    let I := Finset.Ioc n.sqrt (2*n).sqrt
    let w := ArithmeticFunction.vonMangoldt
    let S := fun (h : ℝ) => ∑ d ∈ I, (w d : ℂ) *
      Complex.exp (((h*(2*Real.pi*n/d) : ℝ) : ℂ) * Complex.I)
    (∀ p ∈ I, Nat.Prime p → n.centralBinom.factorization p ≠ 2) →
    ∑ d ∈ I, w d ≤ 2*‖S 1‖ + ‖S 2‖ +
      4 * ∑ d ∈ I with ¬d.Prime, w d := by
  intro I w S hn
  let t (d : ℕ) := 2*Real.pi*n/d
  have hl (d : ℕ) (hd : d ∈ I) (hp : d.Prime) :
      0 ≤ Real.sin (t d) := by
    apply reciprocal_sin_nonneg hp.pos
    by_contra! h
    apply hn d hd hp
    obtain ⟨h1,h2⟩ := Finset.mem_Ioc.mp hd
    exact sqrt_interval_exact hp (Nat.sqrt_lt'.mp h1) (Nat.le_sqrt'.mp h2) (by omega)
  have pt (d : ℕ) (hd : d ∈ I) : w d ≤
      2*(w d*Real.sin (t d)) + w d*Real.cos (2*(t d)) +
      (if ¬d.Prime then 4*w d else 0) := by
    have hw : 0 ≤ w d := ArithmeticFunction.vonMangoldt_nonneg
    by_cases hp : d.Prime
    · simp only [hp,not_true_eq_false,if_false,add_zero,Real.cos_two_mul_eq_one_sub]
      have hs := hl d hd hp
      have hs' := Real.sin_le_one (t d)
      have hk := mul_nonneg hs (sub_nonneg.mpr hs')
      nlinarith [mul_nonneg hw hk]
    · simp only [hp, not_false_eq_true, if_true]
      have hs := Real.neg_one_le_sin (t d)
      have hc := Real.neg_one_le_cos (2*(t d))
      nlinarith [mul_le_mul_of_nonneg_left hs hw, mul_le_mul_of_nonneg_left hc hw]
  have him : (S 1).im = ∑ d ∈ I, w d*Real.sin (t d) := by
    simp only [S, Complex.im_sum, one_mul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.exp_ofReal_mul_I_im]
    rfl
  have hre : (S 2).re = ∑ d ∈ I, w d*Real.cos (2*(t d)) := by
    simp only [S, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re]
    rfl
  calc
    ∑ d ∈ I, w d ≤ _ := Finset.sum_le_sum pt
    _ = 2*(S 1).im + (S 2).re + 4*∑ d ∈ I with ¬ d.Prime, w d := by
      rw [him,hre,Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.mul_sum,Finset.mul_sum]
      congr 1
      rw [Finset.sum_filter]
    _ ≤ _ := by linarith [Complex.im_le_norm (S 1), Complex.re_le_norm (S 2)]

/-- A direct estimate for the contamination from prime powers with exponent
at least two. The estimate uses the elementary Chebyshev bound in Mathlib. -/
theorem sqrt_interval_composite_mass_large {n : ℕ} (hn : 2^160 ≤ n) :
    4 * (∑ d ∈ Finset.Ioc n.sqrt (2*n).sqrt with ¬d.Prime,
      ArithmeticFunction.vonMangoldt d) ≤ (1/1000000:ℝ)*Real.sqrt n := by
  let b : ℕ := (2*n).sqrt
  have hb : 2^80 ≤ b := Nat.le_sqrt'.mpr (by norm_num; omega)
  have hbR : (2:ℝ)^80 ≤ b := by exact_mod_cast hb
  have hbpos : 0<(b:ℝ) := by linarith
  have hI : (Finset.Ioc n.sqrt b).filter (fun d => ¬d.Prime) ⊆
      (Finset.Ioc 0 b).filter (fun d => ¬d.Prime) := by
    intro d hd
    simp only [Finset.mem_filter,Finset.mem_Ioc] at hd ⊢
    exact ⟨⟨(Nat.zero_le _).trans_lt hd.1.1, hd.1.2⟩, hd.2⟩
  have hmass :
      ∑ d ∈ Finset.Ioc n.sqrt b with ¬d.Prime, ArithmeticFunction.vonMangoldt d ≤
      2*(Real.sqrt b)*Real.log b := by
    calc
      _ ≤ ∑ d ∈ Finset.Ioc 0 b with ¬d.Prime, ArithmeticFunction.vonMangoldt d :=
        Finset.sum_le_sum_of_subset_of_nonneg hI (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
      _ = Chebyshev.psi b - Chebyshev.theta b := by
        rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast]
      _ ≤ _ := Chebyshev.psi_sub_theta_le (by linarith)
  have hs : (1099511627776:ℝ) ≤ Real.sqrt b := (Real.le_sqrt (by norm_num) hbpos.le).mpr (by norm_num at hbR ⊢; exact hbR)
  have hq : 0 < Real.sqrt b/1099511627776 := by positivity
  have hlog : Real.log b ≤ 80*(Real.sqrt b/1099511627776) := by
    have hlog2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    have hlogq := Real.log_le_sub_one_of_pos hq
    rw [Real.log_div (by positivity) (by norm_num), Real.log_sqrt hbpos.le,
      show (1099511627776:ℝ)=2^40 by norm_num, Real.log_pow] at hlogq
    linarith
  have hb' : (b:ℝ) ≤ 2*Real.sqrt n := by
    have hsq := Nat.sqrt_le' (2*n)
    change b^2 ≤ 2*n at hsq
    have hsqR : (b:ℝ)^2 ≤ 2*(n:ℝ) := by exact_mod_cast hsq
    nlinarith [Real.sq_sqrt (by positivity : (0:ℝ) ≤ n), Real.sqrt_nonneg (n:ℝ),
      sq_nonneg ((b:ℝ)-Real.sqrt n)]
  have hprod := mul_le_mul_of_nonneg_left hlog (Real.sqrt_nonneg (b:ℝ))
  change 4*(∑ d ∈ Finset.Ioc n.sqrt b with ¬d.Prime, ArithmeticFunction.vonMangoldt d) ≤ _
  nlinarith [Real.sq_sqrt hbpos.le]

/-- Only the square-root-interval Mangoldt mass and two reciprocal phases are
needed. All remaining bounds hold for every index at least `2^160`. -/
theorem exact_two_of_frequency_bounds {n : ℕ} (hn : 2^160 ≤ n) :
    let I := Finset.Ioc n.sqrt (2*n).sqrt
    let w := ArithmeticFunction.vonMangoldt
    let S := fun (h : ℝ) => ∑ d ∈ I, (w d : ℂ) *
      Complex.exp (((h*(2*Real.pi*n/d) : ℝ) : ℂ) * Complex.I)
    (5/27:ℝ)*Real.sqrt n ≤ ∑ d ∈ I, w d →
    ‖S 1‖ ≤ (3/50:ℝ)*Real.sqrt n → ‖S 2‖ ≤ (3/50:ℝ)*Real.sqrt n →
    ∃ p ∈ I, Nat.Prime p ∧ n.centralBinom.factorization p = 2 := by
  intro I w S hm h1 h2
  by_contra! h
  have hd := reciprocal_detector n h
  have he := sqrt_interval_composite_mass_large hn
  change (∑ d ∈ I, w d) ≤ 2*‖S 1‖ + ‖S 2‖ + 4*(∑ d ∈ I with ¬d.Prime, w d) at hd
  change 4*(∑ d ∈ I with ¬d.Prime, w d) ≤ _ at he
  have hn' : 0 < n := (by positivity : (0:ℕ)<2^160).trans_le hn
  linarith [Real.sqrt_pos.mpr (show (0:ℝ)<n by exact_mod_cast hn')]

end A304916Transfer

namespace A304916Transfer

/-- The original Granville–Ramaré estimate with exponent 23/48 gives the
two-frequency bound for every real argument from 2^1617 onwards. -/
theorem published_frequency_cutoff_1617 {x : ℝ} (hx : 2^1617 ≤ x) :
    (16/5:ℝ)*x^(23/48:ℝ)*(Real.log (256*x))^(11/4:ℝ) ≤ (3/50:ℝ)*Real.sqrt x := by
  have hx0 : 0<x := (by positivity : (0:ℝ)<2^1617).trans_le hx
  have hL := Real.log_le_log (by positivity) hx
  rw [Real.log_pow] at hL
  norm_num at hL
  have hl2 := Real.log_two_gt_d9
  have hu2 := Real.log_two_lt_d9
  let t := Real.log (256*x)
  have ht : t=8*Real.log 2 + Real.log x := by
    dsimp only [t]
    rw [Real.log_mul (by norm_num) hx0.ne', show (256:ℝ)=2^8 by norm_num, Real.log_pow]
    norm_num
  have ht0 : 0<t := by linarith
  have htup := Real.log_le_sub_one_of_pos (div_pos ht0 (by norm_num : (0:ℝ)<1024))
  rw [Real.log_div ht0.ne' (by norm_num),show (1024:ℝ)=2^10 by norm_num,Real.log_pow] at htup
  have hc := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<(160/3)/64)
  rw [Real.log_div (by norm_num) (by norm_num),show (64:ℝ)=2^6 by norm_num, Real.log_pow] at hc
  rw [show (3/50:ℝ)*Real.sqrt x = Real.sqrt x/(50/3) by ring, le_div_iff₀ (by norm_num : (0:ℝ)<50/3)]
  change (16/5:ℝ)*x^(23/48:ℝ)*t^(11/4:ℝ)*(50/3) ≤ Real.sqrt x
  rw [show (16/5:ℝ)*x^(23/48:ℝ)*t^(11/4:ℝ)*(50/3)=(160/3:ℝ)*x^(23/48:ℝ)*t^(11/4:ℝ) by ring]
  apply (Real.log_le_log_iff (by positivity) (Real.sqrt_pos.mpr hx0)).mp
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_rpow hx0, Real.log_rpow ht0, Real.log_sqrt hx0.le]
  norm_num at hc htup ⊢
  linarith

end A304916Transfer


theorem OMA.solution : OMA.R_oeis_a304916_R1.H1 := by
  intro n hn
  have h250 : 2 ^ 250 ≤ n := le_trans (Nat.pow_le_pow_right (by decide) (by decide)) hn
  have h160 : 2 ^ 160 ≤ n := le_trans (Nat.pow_le_pow_right (by decide) (by decide)) h250
  have hnR : (2 : ℝ) ^ 1617 ≤ (n : ℝ) := by exact_mod_cast hn
  have hcut := A304916Transfer.published_frequency_cutoff_1617 hnR
  have h1 : ‖∑ d ∈ Finset.Ioc n.sqrt (2 * n).sqrt,
      (ArithmeticFunction.vonMangoldt d : ℂ) *
        Complex.exp (((1 * (2 * Real.pi * (n : ℝ) / (d : ℝ)) : ℝ) : ℂ) * Complex.I)‖ ≤
      (16 / 5 : ℝ) * (n : ℝ) ^ (23 / 48 : ℝ) * (Real.log (256 * (n : ℝ))) ^ (11 / 4 : ℝ) := by
    simpa using A304916ExpSum.granville_ramare_exp_sum_bound hn (h := 1) (by decide) (by decide)
  have h2 : ‖∑ d ∈ Finset.Ioc n.sqrt (2 * n).sqrt,
      (ArithmeticFunction.vonMangoldt d : ℂ) *
        Complex.exp (((2 * (2 * Real.pi * (n : ℝ) / (d : ℝ)) : ℝ) : ℂ) * Complex.I)‖ ≤
      (16 / 5 : ℝ) * (n : ℝ) ^ (23 / 48 : ℝ) * (Real.log (256 * (n : ℝ))) ^ (11 / 4 : ℝ) := by
    simpa using A304916ExpSum.granville_ramare_exp_sum_bound hn (h := 2) (by decide) (by decide)
  obtain ⟨p, hpI, hp, he⟩ := A304916Transfer.exact_two_of_frequency_bounds h160
    (A304916Transfer.sqrt_interval_mangoldt_mass_strong h250) (h1.trans hcut) (h2.trans hcut)
  have hlt : n < p ^ 2 := Nat.sqrt_lt'.mp (Finset.mem_Ioc.mp hpI).1
  have hdvd : p ^ 2 ∣ n.centralBinom :=
    (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero n)).mpr (by omega)
  exact ⟨p, hp, hlt, hdvd⟩
