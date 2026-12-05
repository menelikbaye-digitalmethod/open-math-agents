import OMAReductions.R_oeis_a304916_R2
import Mathlib

-- Hybrid proof of oeis-a304916.R2.H1 (closes oeis-a304916).
-- Analytic tail (k >= 2^1000) adapted from proofs/oeis-a304916.R2.H2.lean by @carterleffen.

namespace A304916ExpSum1000
open scoped ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius BigOperators
open Finset Real Complex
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
private lemma pow_beats_1000 (n : ℕ) (hn : 83 ≤ n) :
    2500 * (12 * n + 19) ^ 7 ≤ 2 ^ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hprev := ih (by omega)
    have hlin : (12 * (83 + (k + 1)) + 19) * 10 ≤ (12 * (83 + k) + 19) * 11 := by omega
    have hpow : (12 * (83 + (k + 1)) + 19) ^ 7 * 10 ^ 7 ≤
        (12 * (83 + k) + 19) ^ 7 * 11 ^ 7 := by
      rw [← mul_pow, ← mul_pow]
      exact Nat.pow_le_pow_left hlin 7
    have h11 : 11 ^ 7 ≤ 2 * 10 ^ 7 := by norm_num
    have hpow2 : (12 * (83 + (k + 1)) + 19) ^ 7 ≤ 2 * (12 * (83 + k) + 19) ^ 7 := by
      have hmul : (12 * (83 + (k + 1)) + 19) ^ 7 * 10 ^ 7 ≤
          2 * (12 * (83 + k) + 19) ^ 7 * 10 ^ 7 := by
        calc (12 * (83 + (k + 1)) + 19) ^ 7 * 10 ^ 7
            ≤ (12 * (83 + k) + 19) ^ 7 * 11 ^ 7 := hpow
          _ ≤ (12 * (83 + k) + 19) ^ 7 * (2 * 10 ^ 7) := Nat.mul_le_mul_left _ h11
          _ = 2 * (12 * (83 + k) + 19) ^ 7 * 10 ^ 7 := by ring
      exact Nat.le_of_mul_le_mul_right hmul (by norm_num)
    rw [show 83 + (k + 1) = (83 + k) + 1 by omega, pow_succ]
    calc 2500 * (12 * (83 + k + 1) + 19) ^ 7
        ≤ 2500 * (2 * (12 * (83 + k) + 19) ^ 7) := Nat.mul_le_mul_left _ hpow2
      _ = (2500 * (12 * (83 + k) + 19) ^ 7) * 2 := by ring
      _ ≤ 2 ^ (83 + k) * 2 := Nat.mul_le_mul_right _ hprev

private lemma exp_margin_1000 (b : ℕ) (hb : 1000 ≤ b) :
    2500 * b ^ 7 ≤ 2 ^ ((b / 4 - 1) / 3) := by
  set n := (b / 4 - 1) / 3
  have hn83 : 83 ≤ n := by dsimp [n]; omega
  have hble : b ≤ 12 * n + 19 := by dsimp [n]; omega
  exact le_trans (Nat.mul_le_mul_left 2500 (Nat.pow_le_pow_left hble 7)) (pow_beats_1000 n hn83)

private lemma pos_of_ge_pow1000 {k : ℕ} (hk : 2 ^ 1000 ≤ k) : 0 < k :=
  lt_of_lt_of_le (Nat.pow_pos (by decide)) hk

private lemma log_ge_of_pow {r k : ℕ} (hk : 2 ^ r ≤ k) : r ≤ Nat.log 2 k :=
  Nat.le_log_of_pow_le Nat.one_lt_two hk

private lemma log_ge_1000 {k : ℕ} (hk : 2 ^ 1000 ≤ k) : 1000 ≤ Nat.log 2 k :=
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
private lemma scale_log_N1_le {k : ℕ} (hk : 2 ^ 1000 ≤ k) :
    Real.log (((2 * k).sqrt : ℕ) : ℝ) + 1 ≤ (Nat.log 2 k : ℝ) := by
  set b := Nat.log 2 k
  have hb : 1000 ≤ b := log_ge_1000 hk
  have hkpos : 0 < k := pos_of_ge_pow1000 hk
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
    (hk : 2 ^ 1000 ≤ k) (hh1 : 1 ≤ h) (hh2 : h ≤ 2)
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
  have hb : 1000 ≤ b := log_ge_1000 hk
  have hk0 : k ≠ 0 := (pos_of_ge_pow1000 hk).ne'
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
private lemma typeI_total_bound {k h : ℕ} (hk : 2 ^ 1000 ≤ k) (hh1 : 1 ≤ h) (hh2 : h ≤ 2) :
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
  have hb : 1000 ≤ b := log_ge_1000 hk
  have hk0 : k ≠ 0 := (pos_of_ge_pow1000 hk).ne'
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
    {k h j shift : ℕ} (hk : 2 ^ 1000 ≤ k) (hh1 : 1 ≤ h) (hh2 : h ≤ 2)
    (hj1 : Nat.log 2 k / 4 - 1 ≤ j) (hj2 : j ≤ Nat.log 2 k / 2 - Nat.log 2 k / 10 + 2)
    (a b_w : ℕ → ℝ)
    (hAB : (∑ m ∈ Ioc (2 ^ j) (2 * 2 ^ j), (a m) ^ 2) *
        (∑ n ∈ Icc (k.sqrt / (2 * 2 ^ j) + 1) ((2 * k).sqrt / 2 ^ j), (b_w n) ^ 2) ≤
        (1 / 100 : ℝ) * Real.sqrt ((2 : ℝ) ^ Nat.log 2 k) * (Nat.log 2 k : ℝ) ^ 5) :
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
      5 * (b : ℝ) ^ 2 * Real.sqrt (b : ℝ) *
        Real.sqrt ((2 : ℝ) ^ (b - ((b / 4 - 1) / 3))) := by
  intro b N₀ N₁ M X
  set L₁ := N₀ / (2 * M) + 1
  set L₂ := N₁ / M
  set e_min := (b / 4 - 1) / 3
  have hb : 1000 ≤ b := log_ge_1000 hk
  have hk0 : k ≠ 0 := (pos_of_ge_pow1000 hk).ne'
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
        (5 * (b : ℝ) ^ 2 * Real.sqrt (b : ℝ) * Real.sqrt ((2 : ℝ) ^ (b - e_min))) ^ 2 := by
      have hRHS_eq : (5 * (b : ℝ) ^ 2 * Real.sqrt (b : ℝ) *
          Real.sqrt ((2 : ℝ) ^ (b - e_min))) ^ 2 =
          25 * (b : ℝ) ^ 5 * (2 : ℝ) ^ (b - e_min) := by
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
          _ ≤ ((1 / 100 : ℝ) * S2 * (b : ℝ) ^ 5) * (3 * S2 / ((M : ℝ) * (H : ℝ))) * (369 * (M : ℝ)) := by
              have hnn2 : 0 ≤ ((((Icc L₁ L₂).card + H : ℕ) : ℝ) / (H : ℝ)) := by positivity
              have hnn3 : 0 ≤ (M : ℝ) + 2 * Km * (H : ℝ) * Real.sqrt (H : ℝ) := by positivity
              exact mul_le_mul (mul_le_mul hAB hfac hnn2 (by positivity)) hinside hnn3 (by positivity)
          _ = (1107 / 100 : ℝ) * (b : ℝ) ^ 5 * (S2 ^ 2 / (H : ℝ)) := by field_simp [hMpos.ne', hHpos.ne']; ring
          _ = (1107 / 100 : ℝ) * (b : ℝ) ^ 5 * ((2 : ℝ) ^ b / (H : ℝ)) := by rw [hS2_sq]
          _ ≤ (1107 / 100 : ℝ) * (b : ℝ) ^ 5 * (2 : ℝ) ^ (b - e_min) :=
              mul_le_mul_of_nonneg_left hpow_div (by positivity)
          _ ≤ 25 * (b : ℝ) ^ 5 * (2 : ℝ) ^ (b - e_min) := by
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
          _ ≤ ((1 / 100 : ℝ) * S2 * (b : ℝ) ^ 5) * 2 * (1105 * (M : ℝ)) := by
              have hnn2 : 0 ≤ ((((Icc L₁ L₂).card + L₂ : ℕ) : ℝ) / (L₂ : ℝ)) := by positivity
              have hnn3 : 0 ≤ (M : ℝ) + 2 * Km * (L₂ : ℝ) * Real.sqrt (L₂ : ℝ) := by positivity
              exact mul_le_mul (mul_le_mul hAB hfac hnn2 (by positivity)) hinside hnn3 (by positivity)
          _ = (2210 / 100 : ℝ) * (b : ℝ) ^ 5 * (S2 * (M : ℝ)) := by ring
          _ ≤ (2210 / 100 : ℝ) * (b : ℝ) ^ 5 * (2 : ℝ) ^ (b - e_min) :=
              mul_le_mul_of_nonneg_left hS2M (by positivity)
          _ ≤ 25 * (b : ℝ) ^ 5 * (2 : ℝ) ^ (b - e_min) := by
              have hnn : 0 ≤ (b : ℝ) ^ 5 * (2 : ℝ) ^ (b - e_min) := by positivity
              linarith
    exact le_of_sq_le_sq_nonneg (by positivity) hsq_goal
  · have hemp : Icc L₁ L₂ = ∅ := Finset.Icc_eq_empty hL
    simp only [hemp, Finset.sum_empty, mul_zero, Finset.sum_const_zero, norm_zero]
    positivity

private lemma typeII_half_bound
    {k h shift : ℕ} (hk : 2 ^ 1000 ≤ k) (hh1 : 1 ≤ h) (hh2 : h ≤ 2)
    (a b_w : ℕ → ℝ)
    (hb_zero : ∀ n ≤ 2 ^ (Nat.log 2 k / 10), b_w n = 0)
    (hAB : ∀ j ∈ Icc (Nat.log 2 k / 4 - 1) (Nat.log 2 k / 2 - Nat.log 2 k / 10 + 2),
      (∑ m ∈ Ioc (2 ^ j) (2 * 2 ^ j), (a m) ^ 2) *
        (∑ n ∈ Icc (k.sqrt / (2 * 2 ^ j) + 1) ((2 * k).sqrt / 2 ^ j), (b_w n) ^ 2) ≤
        (1 / 100 : ℝ) * Real.sqrt ((2 : ℝ) ^ Nat.log 2 k) * (Nat.log 2 k : ℝ) ^ 5) :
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
      (b : ℝ) ^ 3 * Real.sqrt (b : ℝ) *
        Real.sqrt ((2 : ℝ) ^ (b - ((b / 4 - 1) / 3))) := by
  intro b q N₀ N₁ X
  set j_min := b / 4 - 1
  set j_max := b / 2 - q + 2
  set e_min := (b / 4 - 1) / 3
  have hb : 1000 ≤ b := log_ge_1000 hk
  have hk0 : k ≠ 0 := (pos_of_ge_pow1000 hk).ne'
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
          (5 * (b : ℝ) ^ 2 * Real.sqrt (b : ℝ) * Real.sqrt ((2 : ℝ) ^ (b - e_min))) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hj' := mem_Icc.mp hj
        exact typeII_dyadic_block_bound hk hh1 hh2 hj'.1 hj'.2 a b_w (hAB j hj)
    _ = ((Icc j_min j_max).card : ℝ) *
          (5 * (b : ℝ) ^ 2 * Real.sqrt (b : ℝ) * Real.sqrt ((2 : ℝ) ^ (b - e_min))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((b : ℝ) / 5) * (5 * (b : ℝ) ^ 2 * Real.sqrt (b : ℝ) * Real.sqrt ((2 : ℝ) ^ (b - e_min))) := by
        have hcNat : 5 * (j_max + 1 - j_min) ≤ b := by dsimp only [j_min, j_max, q]; omega
        have hc : ((Icc j_min j_max).card : ℝ) ≤ (b : ℝ) / 5 := by
          rw [Nat.card_Icc]
          have hR : (5 : ℝ) * ((j_max + 1 - j_min : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast hcNat
          linarith
        exact mul_le_mul_of_nonneg_right hc (by positivity)
    _ = (b : ℝ) ^ 3 * Real.sqrt (b : ℝ) * Real.sqrt ((2 : ℝ) ^ (b - e_min)) := by ring

private lemma typeII_total_bound {k h : ℕ} (hk : 2 ^ 1000 ≤ k) (hh1 : 1 ≤ h) (hh2 : h ≤ 2) :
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
      2 * (b : ℝ) ^ 3 * Real.sqrt (b : ℝ) *
        Real.sqrt ((2 : ℝ) ^ (b - ((b / 4 - 1) / 3))) := by
  intro b q N₀ N₁ X
  set e_min := (b / 4 - 1) / 3
  have hb : 1000 ≤ b := log_ge_1000 hk
  have hlog2 : Real.log 2 ≤ 7 / 10 := by linarith [Real.log_two_lt_d9]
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
      Real.log ((2 * 2 ^ j : ℕ) : ℝ) + 1 ≤ (1 / 3 : ℝ) * (b : ℝ) := by
    intro j hj
    rw [mem_Icc] at hj
    have hpow : ((2 * 2 ^ j : ℕ) : ℝ) = (2 : ℝ) ^ (j + 1) := by
      push_cast; rw [pow_succ']
    rw [hpow, Real.log_pow]
    have hj_nat : 10 * (j + 1) ≤ 4 * b + 39 := by dsimp only [q] at hj; omega
    have hjR : (10 : ℝ) * ((j + 1 : ℕ) : ℝ) ≤ 4 * (b : ℝ) + 39 := by exact_mod_cast hj_nat
    have hbR : (1000 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  have hlogL2 : ∀ j ∈ Icc (b / 4 - 1) (b / 2 - q + 2),
      1 ≤ N₁ / 2 ^ j → Real.log ((N₁ / 2 ^ j : ℕ) : ℝ) + 1 ≤ (1 / 5 : ℝ) * (b : ℝ) := by
    intro j hj hLpos
    rw [mem_Icc] at hj
    have hN1_lt : N₁ < 2 ^ (b / 2 + 2) := by
      have hklt : k < 2 ^ (b + 1) := Nat.lt_pow_succ_log_self (by norm_num) k
      have hpow : 2 ^ (b + 2) ≤ (2 ^ (b / 2 + 2)) ^ 2 := by
        rw [← pow_mul]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2k : 2 * k < 2 ^ (b + 2) := by rw [pow_succ']; omega
      exact Nat.sqrt_lt'.mpr (lt_of_lt_of_le h2k hpow)
    have hN1_mul : N₁ < 2 ^ (b / 4 + 4) * 2 ^ j := by
      have hle1 : 2 ^ (b / 2 + 2) ≤ 2 ^ (b / 4 + 4) * 2 ^ (b / 4 - 1) := by
        rw [← pow_add]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
      have hle2 : 2 ^ (b / 4 + 4) * 2 ^ (b / 4 - 1) ≤ 2 ^ (b / 4 + 4) * 2 ^ j :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hj.1)
      omega
    have hLlt : N₁ / 2 ^ j < 2 ^ (b / 4 + 4) := by
      rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by norm_num))]
      exact hN1_mul
    have hLposR : (0 : ℝ) < ((N₁ / 2 ^ j : ℕ) : ℝ) := by exact_mod_cast hLpos
    have hLleR : ((N₁ / 2 ^ j : ℕ) : ℝ) ≤ (2 : ℝ) ^ (b / 4 + 4) := by exact_mod_cast hLlt.le
    have hlog_le : Real.log ((N₁ / 2 ^ j : ℕ) : ℝ) ≤ ((b / 4 + 4 : ℕ) : ℝ) * Real.log 2 := by
      calc Real.log ((N₁ / 2 ^ j : ℕ) : ℝ)
          ≤ Real.log ((2 : ℝ) ^ (b / 4 + 4)) := Real.log_le_log hLposR hLleR
        _ = ((b / 4 + 4 : ℕ) : ℝ) * Real.log 2 := Real.log_pow 2 (b / 4 + 4)
    have hnatR : (4 : ℝ) * ((b / 4 + 4 : ℕ) : ℝ) ≤ (b : ℝ) + 16 := by
      exact_mod_cast (show 4 * (b / 4 + 4) ≤ b + 16 by omega)
    have hbR : (1000 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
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
  have hS3a_le : ‖S3a‖ ≤ (b : ℝ) ^ 3 * Real.sqrt (b : ℝ) * Real.sqrt ((2 : ℝ) ^ (b - e_min)) := by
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
      have hA : ∑ m ∈ Ioc M (2 * M), (Λ m) ^ 2 ≤ (M : ℝ) * ((1 / 3 : ℝ) * (b : ℝ)) ^ 2 := by
        have h1 := hlam_sq (Ioc M (2 * M)) (2 * M) h2M_1 (fun m hm => (mem_Ioc.mp hm).2)
        have hc : ((Ioc M (2 * M)).card : ℝ) = (M : ℝ) := by
          rw [Nat.card_Ioc, show 2 * M - M = M by omega]
        rw [hc] at h1
        have hlog : Real.log ((2 * M : ℕ) : ℝ) ≤ (1 / 3 : ℝ) * (b : ℝ) := by linarith [hlog2M j hj]
        have hlog_nn : 0 ≤ Real.log ((2 * M : ℕ) : ℝ) :=
          Real.log_nonneg (by exact_mod_cast h2M_1)
        calc ∑ m ∈ Ioc M (2 * M), (Λ m) ^ 2
            ≤ (M : ℝ) * (Real.log ((2 * M : ℕ) : ℝ)) ^ 2 := h1
          _ ≤ (M : ℝ) * ((1 / 3 : ℝ) * (b : ℝ)) ^ 2 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog_nn hlog 2) (by positivity)
      have hB : ∑ n ∈ Icc L₁ L₂, (vaughanB (2 ^ q) n) ^ 2 ≤
          (L₂ : ℝ) * ((1 / 5 : ℝ) * (b : ℝ)) ^ 3 := by
        have h1 := hB_sq (Icc L₁ L₂) L₂ hL₂_pos (fun n hn => by
          rw [mem_Icc] at hn; exact ⟨le_trans hL₁_1 hn.1, hn.2⟩)
        have hlog : Real.log (L₂ : ℝ) + 1 ≤ (1 / 5 : ℝ) * (b : ℝ) := hlogL2 j hj hL₂_pos
        have hlog_nn : 0 ≤ Real.log (L₂ : ℝ) + 1 := by
          have : 0 ≤ Real.log (L₂ : ℝ) := Real.log_nonneg (by exact_mod_cast hL₂_pos)
          linarith
        calc ∑ n ∈ Icc L₁ L₂, (vaughanB (2 ^ q) n) ^ 2
            ≤ (L₂ : ℝ) * (Real.log (L₂ : ℝ) + 1) ^ 3 := h1
          _ ≤ (L₂ : ℝ) * ((1 / 5 : ℝ) * (b : ℝ)) ^ 3 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog_nn hlog 3) (by positivity)
      have hML₂ : (M : ℝ) * (L₂ : ℝ) ≤ 2 * Real.sqrt ((2 : ℝ) ^ b) := by
        have h1 : (M : ℝ) * (L₂ : ℝ) ≤ (N₁ : ℝ) := by
          exact_mod_cast Nat.mul_div_le N₁ M
        exact h1.trans (scale_N1_hi (k := k))
      have hS2b5_nn : 0 ≤ Real.sqrt ((2 : ℝ) ^ b) * (b : ℝ) ^ 5 := by positivity
      calc (∑ m ∈ Ioc M (2 * M), (Λ m) ^ 2) * (∑ n ∈ Icc L₁ L₂, (vaughanB (2 ^ q) n) ^ 2)
          ≤ ((M : ℝ) * ((1 / 3 : ℝ) * (b : ℝ)) ^ 2) *
              ((L₂ : ℝ) * ((1 / 5 : ℝ) * (b : ℝ)) ^ 3) :=
            mul_le_mul hA hB (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
        _ = (1 / 1125 : ℝ) * ((M : ℝ) * (L₂ : ℝ)) * (b : ℝ) ^ 5 := by ring
        _ ≤ (1 / 1125 : ℝ) * (2 * Real.sqrt ((2 : ℝ) ^ b)) * (b : ℝ) ^ 5 := by gcongr
        _ ≤ (1 / 100 : ℝ) * Real.sqrt ((2 : ℝ) ^ b) * (b : ℝ) ^ 5 := by linarith
  have hS3b_le : ‖S3b‖ ≤ (b : ℝ) ^ 3 * Real.sqrt (b : ℝ) * Real.sqrt ((2 : ℝ) ^ (b - e_min)) := by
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
      have hA : ∑ m ∈ Ioc M (2 * M), (vaughanB (2 ^ q) m) ^ 2 ≤
          2 * (M : ℝ) * ((1 / 3 : ℝ) * (b : ℝ)) ^ 3 := by
        have h1 := hB_sq (Ioc M (2 * M)) (2 * M) h2M_1
          (fun m hm => by
            rw [mem_Ioc] at hm
            have hM1 : 1 ≤ M := Nat.one_le_pow _ _ (by norm_num)
            exact ⟨le_trans hM1 hm.1.le, hm.2⟩)
        have hlog : Real.log ((2 * M : ℕ) : ℝ) + 1 ≤ (1 / 3 : ℝ) * (b : ℝ) := hlog2M j hj
        have hlog_nn : 0 ≤ Real.log ((2 * M : ℕ) : ℝ) + 1 := by
          have : 0 ≤ Real.log ((2 * M : ℕ) : ℝ) :=
            Real.log_nonneg (by exact_mod_cast h2M_1)
          linarith
        calc ∑ m ∈ Ioc M (2 * M), (vaughanB (2 ^ q) m) ^ 2
            ≤ ((2 * M : ℕ) : ℝ) * (Real.log ((2 * M : ℕ) : ℝ) + 1) ^ 3 := h1
          _ ≤ ((2 * M : ℕ) : ℝ) * ((1 / 3 : ℝ) * (b : ℝ)) ^ 3 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog_nn hlog 3) (by positivity)
          _ = 2 * (M : ℝ) * ((1 / 3 : ℝ) * (b : ℝ)) ^ 3 := by push_cast; ring
      have hB : ∑ n ∈ Icc L₁ L₂, (lamGt n) ^ 2 ≤ (L₂ : ℝ) * ((1 / 5 : ℝ) * (b : ℝ)) ^ 2 := by
        have h0 : ∑ n ∈ Icc L₁ L₂, (lamGt n) ^ 2 ≤ ∑ n ∈ Icc L₁ L₂, (Λ n) ^ 2 := by
          refine Finset.sum_le_sum fun n _ => ?_
          dsimp only [lamGt]
          split_ifs
          · exact le_rfl
          · simp
        have h1 := hlam_sq (Icc L₁ L₂) L₂ hL₂_pos (fun n hn => (mem_Icc.mp hn).2)
        have hc : ((Icc L₁ L₂).card : ℝ) ≤ (L₂ : ℝ) := by
          rw [Nat.card_Icc]; exact_mod_cast (show L₂ + 1 - L₁ ≤ L₂ by omega)
        have hlog : Real.log (L₂ : ℝ) ≤ (1 / 5 : ℝ) * (b : ℝ) := by linarith [hlogL2 j hj hL₂_pos]
        have hlog_nn : 0 ≤ Real.log (L₂ : ℝ) := Real.log_nonneg (by exact_mod_cast hL₂_pos)
        calc ∑ n ∈ Icc L₁ L₂, (lamGt n) ^ 2
            ≤ ∑ n ∈ Icc L₁ L₂, (Λ n) ^ 2 := h0
          _ ≤ ((Icc L₁ L₂).card : ℝ) * (Real.log (L₂ : ℝ)) ^ 2 := h1
          _ ≤ (L₂ : ℝ) * ((1 / 5 : ℝ) * (b : ℝ)) ^ 2 :=
              mul_le_mul hc (pow_le_pow_left₀ hlog_nn hlog 2) (sq_nonneg _) (by positivity)
      have hML₂ : (M : ℝ) * (L₂ : ℝ) ≤ 2 * Real.sqrt ((2 : ℝ) ^ b) := by
        have h1 : (M : ℝ) * (L₂ : ℝ) ≤ (N₁ : ℝ) := by
          exact_mod_cast Nat.mul_div_le N₁ M
        exact h1.trans (scale_N1_hi (k := k))
      have hS2b5_nn : 0 ≤ Real.sqrt ((2 : ℝ) ^ b) * (b : ℝ) ^ 5 := by positivity
      calc (∑ m ∈ Ioc M (2 * M), (vaughanB (2 ^ q) m) ^ 2) * (∑ n ∈ Icc L₁ L₂, (lamGt n) ^ 2)
          ≤ (2 * (M : ℝ) * ((1 / 3 : ℝ) * (b : ℝ)) ^ 3) *
              ((L₂ : ℝ) * ((1 / 5 : ℝ) * (b : ℝ)) ^ 2) :=
            mul_le_mul hA hB (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
        _ = (2 / 675 : ℝ) * ((M : ℝ) * (L₂ : ℝ)) * (b : ℝ) ^ 5 := by ring
        _ ≤ (2 / 675 : ℝ) * (2 * Real.sqrt ((2 : ℝ) ^ b)) * (b : ℝ) ^ 5 := by gcongr
        _ ≤ (1 / 100 : ℝ) * Real.sqrt ((2 : ℝ) ^ b) * (b : ℝ) ^ 5 := by linarith
  rw [hsplit]
  exact (norm_add_le S3a S3b).trans (by linarith)

theorem granville_ramare_exp_sum_bound_1000 {k h : ℕ} (hk : 2 ^ 1000 ≤ k) (hh1 : 1 ≤ h) (hh2 : h ≤ 2) :
    ‖∑ d ∈ Finset.Ioc k.sqrt (2 * k).sqrt, (Λ d : ℂ) *
      Complex.exp ((((h : ℝ) * (2 * Real.pi * (k : ℝ) / (d : ℝ)) : ℝ) : ℂ) * Complex.I)‖ ≤
      (3 / 50 : ℝ) * Real.sqrt (k : ℝ) := by
  set b := Nat.log 2 k
  set q := b / 10
  set e_min := (b / 4 - 1) / 3
  set N₀ := k.sqrt
  set N₁ := (2 * k).sqrt
  set X : ℝ := (h : ℝ) * (k : ℝ)
  have hb : 1000 ≤ b := log_ge_1000 hk
  have hbR : (1000 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hbpos : (0 : ℝ) < (b : ℝ) := by linarith
  have hk0 : k ≠ 0 := (pos_of_ge_pow1000 hk).ne'
  have h2b_le : 2 ^ b ≤ k := Nat.pow_log_le_self 2 hk0
  have hU_le_N0 : 2 ^ q ≤ N₀ := by
    apply Nat.le_sqrt'.mpr
    calc (2 ^ q) ^ 2 = 2 ^ (2 * q) := by rw [← pow_mul, mul_comm]
      _ ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) (by dsimp only [q]; omega)
      _ ≤ k := h2b_le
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
  have hcut : 3 * (b : ℝ) ^ 3 * Real.sqrt (b : ℝ) * Real.sqrt ((2 : ℝ) ^ (b - e_min)) ≤
      (3 / 50 : ℝ) * Real.sqrt (k : ℝ) := by
    apply le_of_sq_le_sq_nonneg (by positivity)
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hbpos.le, Real.sq_sqrt (by positivity),
      mul_pow, Real.sq_sqrt (by exact_mod_cast hk0.bot_lt.le)]
    have hmarginNat : 2500 * b ^ 7 * 2 ^ (b - e_min) ≤ k := by
      have h1 : 2500 * b ^ 7 ≤ 2 ^ e_min := exp_margin_1000 b hb
      have h2 : e_min ≤ b := by dsimp only [e_min]; omega
      calc 2500 * b ^ 7 * 2 ^ (b - e_min)
          ≤ 2 ^ e_min * 2 ^ (b - e_min) := Nat.mul_le_mul_right _ h1
        _ = 2 ^ b := by rw [← pow_add, Nat.add_sub_of_le h2]
        _ ≤ k := h2b_le
    have hmarginR : (2500 : ℝ) * (b : ℝ) ^ 7 * (2 : ℝ) ^ (b - e_min) ≤ (k : ℝ) := by
      exact_mod_cast hmarginNat
    have hpow : (((b : ℝ) ^ 3) ^ 2 * (b : ℝ)) = (b : ℝ) ^ 7 := by ring
    linarith
  linarith

end A304916ExpSum1000

private lemma tail_ge_pow1000 {k : ℕ} (hk : 2 ^ 1000 ≤ k) :
    ∃ p : ℕ, p.Prime ∧ k ≤ 5 * p ^ 2 ∧ p ^ 2 ∣ k.centralBinom := by
  have h250 : 2 ^ 250 ≤ k := le_trans (Nat.pow_le_pow_right (by decide) (by decide)) hk
  have h160 : 2 ^ 160 ≤ k := le_trans (Nat.pow_le_pow_right (by decide) (by decide)) h250
  obtain ⟨p, hpI, hp, he⟩ := Bin304.exact_two_of_frequency_bounds h160
    (Bin304.sqrt_interval_mangoldt_mass_strong h250)
    (by simpa using A304916ExpSum1000.granville_ramare_exp_sum_bound_1000 hk (h := 1) (by decide) (by decide))
    (by simpa using A304916ExpSum1000.granville_ramare_exp_sum_bound_1000 hk (h := 2) (by decide) (by decide))
  have hlt : k < p ^ 2 := Nat.sqrt_lt'.mp (Finset.mem_Ioc.mp hpI).1
  have hdvd : p ^ 2 ∣ k.centralBinom :=
    (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero k)).mpr (by omega)
  exact ⟨p, hp, by omega, hdvd⟩


section MiddleChain

open Bin304

private lemma pow_two_dvd_of_dvd_mul_pow_two {d u k : ℕ} (hk : 1 ≤ k) (hu : 1 ≤ u)
    (hdvd : d ∣ u * 2 ^ k) (hndvd : ¬ d ∣ u * 2 ^ (k - 1)) : 2 ^ k ∣ d := by
  have hpow0 : 2 ^ k ≠ 0 := pow_ne_zero k (by decide)
  have hmul0 : u * 2 ^ k ≠ 0 := mul_ne_zero (by omega) hpow0
  have hd0 : d ≠ 0 := by
    intro h0
    rw [h0, zero_dvd_iff] at hdvd
    exact absurd hdvd hmul0
  have hle_fac : d.factorization ≤ (u * 2 ^ k).factorization :=
    (Nat.factorization_le_iff_dvd hd0 hmul0).mpr hdvd
  by_contra hnk
  have hlt2 : d.factorization 2 < k := by
    by_contra hge
    exact hnk ((Nat.prime_two.pow_dvd_iff_le_factorization hd0).mpr (by omega))
  have hfac2d : (2 * d).factorization ≤ (u * 2 ^ k).factorization := by
    intro p
    rw [Nat.factorization_mul (by decide) hd0, Finsupp.add_apply]
    by_cases hp2 : p = 2
    · subst hp2
      rw [Nat.Prime.factorization_self Nat.prime_two]
      have hfac_uk : (u * 2 ^ k).factorization 2 = u.factorization 2 + k := by
        rw [Nat.factorization_mul (by omega) hpow0, Nat.factorization_pow, Finsupp.add_apply,
          Finsupp.smul_apply, smul_eq_mul, Nat.Prime.factorization_self Nat.prime_two, mul_one]
      omega
    · have h2f0 : (2 : ℕ).factorization p = 0 := by
        rw [Nat.factorization_eq_zero_iff]
        by_cases hpp : p.Prime
        · right; left; intro hd
          exact hp2 (((Nat.dvd_prime Nat.prime_two).mp hd).resolve_left hpp.ne_one)
        · left; exact hpp
      rw [h2f0, zero_add]
      exact hle_fac p
  have h2d_dvd : 2 * d ∣ u * 2 ^ k :=
    (Nat.factorization_le_iff_dvd (mul_ne_zero (by decide) hd0) hmul0).mp hfac2d
  have hmul_eq : u * 2 ^ k = 2 * (u * 2 ^ (k - 1)) := by
    calc u * 2 ^ k = u * 2 ^ ((k - 1) + 1) := by congr 2; omega
      _ = 2 * (u * 2 ^ (k - 1)) := by rw [pow_succ]; ring
  rw [hmul_eq] at h2d_dvd
  exact hndvd (Nat.dvd_of_mul_dvd_mul_left (by decide) h2d_dvd)

private lemma proth_prime {u k g : ℕ} (hk : 1 ≤ k) (hu : 1 ≤ u) (hlt : u < 2 ^ k)
    (hg : (g ^ (u * 2 ^ (k - 1))) % (u * 2 ^ k + 1) = u * 2 ^ k) :
    (u * 2 ^ k + 1).Prime := by
  set n := u * 2 ^ k + 1
  have hn1 : 1 < n := by
    have : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by decide)
    dsimp only [n]; nlinarith
  by_contra hcomp
  set q := n.minFac
  have hq : q.Prime := Nat.minFac_prime hn1.ne'
  have hqn : q ∣ n := Nat.minFac_dvd n
  have hq2 : q ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hcomp
  have _ : Fact q.Prime := ⟨hq⟩
  have hn_even : Even (u * 2 ^ k) := by
    rw [show k = (k - 1) + 1 by omega, pow_succ, ← mul_assoc]
    exact even_two.mul_left _
  have hq_ne2 : q ≠ 2 := by
    intro hq2_eq
    rw [hq2_eq] at hqn
    obtain ⟨t, ht⟩ := hn_even
    obtain ⟨s, hs⟩ := hqn
    dsimp only [n] at hs
    omega
  have hmod_n : g ^ (u * 2 ^ (k - 1)) ≡ n - 1 [MOD n] := by
    change (g ^ (u * 2 ^ (k - 1))) % n = (n - 1) % n
    dsimp only [n]
    rw [hg, Nat.add_sub_cancel, Nat.mod_eq_of_lt (by omega : u * 2 ^ k < u * 2 ^ k + 1)]
  have hmod_q : ((g : ZMod q) ^ (u * 2 ^ (k - 1))) = -1 := by
    have h1 : ((g ^ (u * 2 ^ (k - 1)) : ℕ) : ZMod q) = ((n - 1 : ℕ) : ZMod q) :=
      (ZMod.natCast_eq_natCast_iff _ _ q).mpr (hmod_n.of_dvd hqn)
    have hqZ : (n : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff n q).mpr hqn
    have hn1Z : ((n - 1 : ℕ) : ZMod q) = -1 := by
      have hsum : ((n - 1 : ℕ) : ZMod q) + 1 = (n : ZMod q) := by
        rw [← Nat.cast_succ, show (n - 1).succ = n by omega]
      rw [hqZ] at hsum
      exact eq_neg_of_add_eq_zero_left hsum
    simpa using h1.trans hn1Z
  have hsq : ((g : ZMod q) ^ (u * 2 ^ k)) = 1 := by
    have he : u * 2 ^ k = 2 * (u * 2 ^ (k - 1)) := by
      calc u * 2 ^ k = u * 2 ^ ((k - 1) + 1) := by congr 2; omega
        _ = 2 * (u * 2 ^ (k - 1)) := by rw [pow_succ]; ring
    rw [he, mul_comm, pow_mul, hmod_q]
    norm_num
  have hord_dvd : orderOf (g : ZMod q) ∣ u * 2 ^ k := orderOf_dvd_of_pow_eq_one hsq
  have hord_ndvd : ¬ orderOf (g : ZMod q) ∣ u * 2 ^ (k - 1) := by
    intro h
    have h1 : (g : ZMod q) ^ (u * 2 ^ (k - 1)) = 1 := orderOf_dvd_iff_pow_eq_one.mp h
    rw [hmod_q] at h1
    have h2 : (2 : ZMod q) = 0 := by rw [← one_add_one_eq_two]; nth_rw 1 [← h1]; exact neg_add_cancel 1
    have : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h2
    have := Nat.le_of_dvd (by decide) this
    have := hq.two_le
    omega
  have h2k_dvd : 2 ^ k ∣ orderOf (g : ZMod q) :=
    pow_two_dvd_of_dvd_mul_pow_two hk hu hord_dvd hord_ndvd
  have hg_ne0 : (g : ZMod q) ≠ 0 := by
    intro h0
    have hpos : 0 < u * 2 ^ k := Nat.mul_pos hu (pow_pos (by decide) k)
    rw [h0, zero_pow hpos.ne'] at hsq
    exact zero_ne_one hsq
  have hflt : orderOf (g : ZMod q) ∣ q - 1 :=
    orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hg_ne0)
  have h2k_q : 2 ^ k ∣ q - 1 := dvd_trans h2k_dvd hflt
  have hq1_pos : 0 < q - 1 := by have := hq.two_le; omega
  have hle : 2 ^ k ≤ q - 1 := Nat.le_of_dvd hq1_pos h2k_q
  have hq_ge : 2 ^ k + 1 ≤ q := by omega
  have hq2_ge : (2 ^ k + 1) ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left hq_ge 2
  have hn_lt : n < (2 ^ k + 1) ^ 2 := by
    dsimp only [n]
    nlinarith
  omega

private lemma riesel_frob {q : ℕ} [hq : Fact q.Prime] (hq4 : q % 4 = 3)
    (x : QuadraticAlgebra (ZMod q) (-1) 0) : x ^ q = star x := by
  have hchar : CharP (QuadraticAlgebra (ZMod q) (-1) 0) q :=
    charP_of_injective_algebraMap (R := ZMod q) (A := QuadraticAlgebra (ZMod q) (-1) 0)
      (fun a b h => by
        have hre := congrArg QuadraticAlgebra.re h
        rw [QuadraticAlgebra.algebraMap_eq, QuadraticAlgebra.algebraMap_eq] at hre
        exact hre) q
  have hodd : Odd ((q - 1) / 2) := ⟨q / 4, by omega⟩
  have hdecomp : x = algebraMap (ZMod q) (QuadraticAlgebra (ZMod q) (-1) 0) x.re +
      algebraMap (ZMod q) (QuadraticAlgebra (ZMod q) (-1) 0) x.im * QuadraticAlgebra.omega := by
    ext <;> simp [QuadraticAlgebra.algebraMap_eq]
  conv_lhs => rw [hdecomp]
  rw [add_pow_char, mul_pow]
  have hre : (algebraMap (ZMod q) (QuadraticAlgebra (ZMod q) (-1) 0) x.re) ^ q =
      algebraMap (ZMod q) (QuadraticAlgebra (ZMod q) (-1) 0) x.re := by
    rw [← map_pow, ZMod.pow_card]
  have him : (algebraMap (ZMod q) (QuadraticAlgebra (ZMod q) (-1) 0) x.im) ^ q =
      algebraMap (ZMod q) (QuadraticAlgebra (ZMod q) (-1) 0) x.im := by
    rw [← map_pow, ZMod.pow_card]
  have homega_sq : (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod q) (-1) 0) ^ 2 = -1 := by
    rw [sq]; ext <;> simp [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
      QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  have hom : (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod q) (-1) 0) ^ q = -QuadraticAlgebra.omega := by
    have hqeq : q = 2 * ((q - 1) / 2) + 1 := by omega
    calc (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod q) (-1) 0) ^ q
        = (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod q) (-1) 0) ^ (2 * ((q - 1) / 2) + 1) :=
            congrArg ((QuadraticAlgebra.omega : QuadraticAlgebra (ZMod q) (-1) 0) ^ ·) hqeq
      _ = ((QuadraticAlgebra.omega : QuadraticAlgebra (ZMod q) (-1) 0) ^ 2) ^ ((q - 1) / 2) *
            QuadraticAlgebra.omega := by rw [pow_add, pow_one, pow_mul]
      _ = (-1 : QuadraticAlgebra (ZMod q) (-1) 0) ^ ((q - 1) / 2) * QuadraticAlgebra.omega := by
            rw [homega_sq]
      _ = -QuadraticAlgebra.omega := by rw [hodd.neg_one_pow, neg_one_mul]
  rw [hre, him, hom]
  ext <;> simp [QuadraticAlgebra.algebraMap_eq, QuadraticAlgebra.re_star, QuadraticAlgebra.im_star]

private lemma riesel_prime {u k t : ℕ} (hk : 2 ≤ k) (hu : 1 ≤ u) (hlt : u + 2 ≤ 2 ^ k)
    (hcop : Nat.gcd (t * t + 1) (u * 2 ^ k - 1) = 1)
    (hre : ∀ q : ℕ, q.Prime → q ∣ u * 2 ^ k - 1 →
      ((algebraMap (ZMod q) (QuadraticAlgebra (ZMod q) (-1) 0) (t : ZMod q) +
        QuadraticAlgebra.omega) ^ (u * 2 ^ (k - 1))).re = 0) :
    (u * 2 ^ k - 1).Prime := by
  set n := u * 2 ^ k - 1
  have h4pow : 4 ≤ 2 ^ k := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hk)
  have hu4 : 4 ≤ u * 2 ^ k := by nlinarith
  have hn3 : 3 ≤ n := by dsimp only [n]; omega
  by_contra hcomp
  set q := n.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hqn : q ∣ n := Nat.minFac_dvd n
  have hq2 : q ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hcomp
  have _ : Fact q.Prime := ⟨hq⟩
  have h4n : 4 ∣ u * 2 ^ k := by
    have : 2 ^ 2 ∣ 2 ^ k := Nat.pow_dvd_pow 2 hk
    exact dvd_mul_of_dvd_right this u
  have hq_ne2 : q ≠ 2 := by
    intro hq2_eq
    rw [hq2_eq] at hqn
    obtain ⟨c, hc⟩ := h4n
    obtain ⟨s, hs⟩ := hqn
    dsimp only [n] at hs
    omega
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  let z : QuadraticAlgebra (ZMod q) (-1) 0 :=
    algebraMap (ZMod q) (QuadraticAlgebra (ZMod q) (-1) 0) (t : ZMod q) + QuadraticAlgebra.omega
  have hz_eq : z = ⟨(t : ZMod q), 1⟩ := by
    dsimp only [z]
    rw [QuadraticAlgebra.algebraMap_eq]
    ext <;> simp
  have hsz_eq : star z = ⟨(t : ZMod q), -1⟩ := by
    rw [hz_eq]
    ext <;> simp
  have hprod : z * star z =
      algebraMap (ZMod q) (QuadraticAlgebra (ZMod q) (-1) 0) (((t * t + 1 : ℕ) : ZMod q)) := by
    rw [hsz_eq, hz_eq, QuadraticAlgebra.algebraMap_eq]
    ext
    · simp only [QuadraticAlgebra.re_mul]; push_cast; ring
    · simp only [QuadraticAlgebra.im_mul]; ring
  have hcop_q : Nat.Coprime (t * t + 1) q := Nat.Coprime.coprime_dvd_right hqn hcop
  have hnorm_ne0 : ((t * t + 1 : ℕ) : ZMod q) ≠ 0 := by
    intro h0
    have : q ∣ t * t + 1 := (ZMod.natCast_eq_zero_iff _ q).mp h0
    have := Nat.dvd_gcd this (dvd_refl q)
    rw [hcop_q] at this
    exact hq.not_dvd_one this
  obtain ⟨u0, hu0⟩ := isUnit_iff_ne_zero.mpr hnorm_ne0
  let invR : QuadraticAlgebra (ZMod q) (-1) 0 :=
    algebraMap (ZMod q) (QuadraticAlgebra (ZMod q) (-1) 0) (u0⁻¹ : (ZMod q)ˣ)
  have hinv_z : z * (star z * invR) = 1 := by
    rw [← mul_assoc, hprod]
    dsimp only [invR]
    rw [← map_mul, ← hu0, Units.mul_inv, map_one]
  have hinv_sz : star z * (z * invR) = 1 := by
    rw [← mul_assoc, mul_comm (star z) z, hprod]
    dsimp only [invR]
    rw [← map_mul, ← hu0, Units.mul_inv, map_one]
  let zu : (QuadraticAlgebra (ZMod q) (-1) 0)ˣ :=
    ⟨z, star z * invR, hinv_z, mul_comm _ z ▸ hinv_z⟩
  let szu : (QuadraticAlgebra (ZMod q) (-1) 0)ˣ :=
    ⟨star z, z * invR, hinv_sz, mul_comm _ (star z) ▸ hinv_sz⟩
  let w : (QuadraticAlgebra (ZMod q) (-1) 0)ˣ := zu * szu⁻¹
  set m := u * 2 ^ (k - 1)
  have he_twice : u * 2 ^ k = 2 * m := by
    calc u * 2 ^ k = u * 2 ^ ((k - 1) + 1) := by congr 2; omega
      _ = 2 * m := by dsimp only [m]; rw [pow_succ]; ring
  have hm_eq : z ^ m = ⟨0, (z ^ m).im⟩ := by
    ext
    · exact hre q hq hqn
    · rfl
  have hsz_pow : (star z) ^ m = -(z ^ m) := by
    rw [← star_pow, hm_eq]
    ext <;> simp
  have hwm : (w : QuadraticAlgebra (ZMod q) (-1) 0) ^ m = -1 := by
    have hmul : (w : QuadraticAlgebra (ZMod q) (-1) 0) ^ m * (star z) ^ m = z ^ m := by
      have hwmul : (w : QuadraticAlgebra (ZMod q) (-1) 0) * star z = z := by
        change ((w * szu : (QuadraticAlgebra (ZMod q) (-1) 0)ˣ) : QuadraticAlgebra (ZMod q) (-1) 0) = (zu : QuadraticAlgebra (ZMod q) (-1) 0)
        simp [w]
      rw [← mul_pow, hwmul]
    rw [hsz_pow] at hmul
    have hmul0 : ((w : QuadraticAlgebra (ZMod q) (-1) 0) ^ m + 1) * z ^ m = 0 := by
      calc ((w : QuadraticAlgebra (ZMod q) (-1) 0) ^ m + 1) * z ^ m
          = -((w : QuadraticAlgebra (ZMod q) (-1) 0) ^ m * -(z ^ m)) + z ^ m := by ring
        _ = -(z ^ m) + z ^ m := by rw [hmul]
        _ = 0 := neg_add_cancel _
    have hcancel : ((w : QuadraticAlgebra (ZMod q) (-1) 0) ^ m + 1) *
        (z ^ m * ((zu⁻¹ ^ m : (QuadraticAlgebra (ZMod q) (-1) 0)ˣ) : QuadraticAlgebra (ZMod q) (-1) 0)) = 0 := by
      rw [← mul_assoc, hmul0, zero_mul]
    have hunit : z ^ m * ((zu⁻¹ ^ m : (QuadraticAlgebra (ZMod q) (-1) 0)ˣ) : QuadraticAlgebra (ZMod q) (-1) 0) = 1 := by
      change ((zu ^ m * (zu⁻¹) ^ m : (QuadraticAlgebra (ZMod q) (-1) 0)ˣ) : QuadraticAlgebra (ZMod q) (-1) 0) = 1
      rw [← mul_pow, mul_inv_cancel, one_pow, Units.val_one]
    rw [hunit, mul_one] at hcancel
    exact eq_neg_of_add_eq_zero_left hcancel
  have h2_ne0_q : (2 : ZMod q) ≠ 0 := by
    intro h2
    have : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h2
    have := Nat.le_of_dvd (by decide) this
    omega
  have hw_ndvd : ¬ orderOf w ∣ m := by
    intro h
    have h1 : w ^ m = 1 := orderOf_dvd_iff_pow_eq_one.mp h
    have h1R : (w : QuadraticAlgebra (ZMod q) (-1) 0) ^ m = 1 := by
      have := congrArg Units.val h1
      simpa using this
    rw [hwm] at h1R
    have hre1 : (-1 : QuadraticAlgebra (ZMod q) (-1) 0).re = (1 : QuadraticAlgebra (ZMod q) (-1) 0).re :=
      congrArg QuadraticAlgebra.re h1R
    rw [QuadraticAlgebra.re_neg, QuadraticAlgebra.re_one] at hre1
    have h20 : (2 : ZMod q) = 0 := by rw [← one_add_one_eq_two]; nth_rw 1 [← hre1]; exact neg_add_cancel 1
    exact h2_ne0_q h20
  have hw_dvd : orderOf w ∣ u * 2 ^ k := by
    apply orderOf_dvd_of_pow_eq_one
    apply Units.ext
    push_cast
    rw [he_twice, mul_comm, pow_mul, hwm]
    norm_num
  have h2k_w : 2 ^ k ∣ orderOf w :=
    pow_two_dvd_of_dvd_mul_pow_two (by omega : 1 ≤ k) hu hw_dvd hw_ndvd
  have hle_q : 2 ^ k - 1 ≤ q := by
    by_cases hsq : IsSquare (-1 : ZMod q)
    · obtain ⟨s, hs⟩ := hsq
      let φ : QuadraticAlgebra (ZMod q) (-1) 0 →ₐ[ZMod q] ZMod q :=
        QuadraticAlgebra.lift ⟨s, by simp [hs.symm]⟩
      let w0 : (ZMod q)ˣ := Units.map φ.toMonoidHom w
      have hw0m : (w0 : ZMod q) ^ m = -1 := by
        have h1 : (w0 : ZMod q) ^ m = φ ((w : QuadraticAlgebra (ZMod q) (-1) 0) ^ m) := by
          simp [w0, map_pow]
        rw [h1, hwm, map_neg, map_one]
      have hw0_ndvd : ¬ orderOf w0 ∣ m := by
        intro h
        have h1 : (w0 : ZMod q) ^ m = 1 := by
          have := congrArg Units.val (orderOf_dvd_iff_pow_eq_one.mp h)
          simpa using this
        rw [hw0m] at h1
        have h20 : (2 : ZMod q) = 0 := by rw [← one_add_one_eq_two]; nth_rw 1 [← h1]; exact neg_add_cancel 1
        exact h2_ne0_q h20
      have hw0_dvd : orderOf w0 ∣ u * 2 ^ k := by
        apply orderOf_dvd_of_pow_eq_one
        apply Units.ext
        push_cast
        rw [he_twice, mul_comm, pow_mul, hw0m]
        norm_num
      have h2k_w0 : 2 ^ k ∣ orderOf w0 :=
        pow_two_dvd_of_dvd_mul_pow_two (by omega : 1 ≤ k) hu hw0_dvd hw0_ndvd
      have hw0_flt : orderOf w0 ∣ q - 1 := by
        apply orderOf_dvd_of_pow_eq_one
        apply Units.ext
        push_cast
        exact ZMod.pow_card_sub_one_eq_one w0.ne_zero
      have hle : 2 ^ k ≤ q - 1 := Nat.le_of_dvd (by omega) (dvd_trans h2k_w0 hw0_flt)
      omega
    · have hq4 : q % 4 = 3 := by
        have hne : ¬ (q % 4 ≠ 3) := fun h => hsq (ZMod.exists_sq_eq_neg_one_iff.mpr h)
        omega
      have hwq : w ^ (q + 1) = 1 := by
        have hwqz : w ^ q * zu = szu := by
          apply Units.ext
          push_cast
          calc ((w : QuadraticAlgebra (ZMod q) (-1) 0) ^ q * (zu : QuadraticAlgebra (ZMod q) (-1) 0))
              = (w : QuadraticAlgebra (ZMod q) (-1) 0) ^ q * star (star z) := by rw [star_star]
            _ = (w : QuadraticAlgebra (ZMod q) (-1) 0) ^ q * (szu : QuadraticAlgebra (ZMod q) (-1) 0) ^ q := by
                rw [← riesel_frob hq4 (star z)]
            _ = ((w * szu : (QuadraticAlgebra (ZMod q) (-1) 0)ˣ) : QuadraticAlgebra (ZMod q) (-1) 0) ^ q := by
                rw [← mul_pow, ← Units.val_mul]
            _ = z ^ q := by simp [w, zu]
            _ = (szu : QuadraticAlgebra (ZMod q) (-1) 0) := riesel_frob hq4 z
        have hmult : (w ^ (q + 1)) * zu = 1 * zu := by
          calc (w ^ (q + 1)) * zu = (w ^ q * zu) * w := by rw [pow_succ]; exact mul_right_comm _ _ _
            _ = szu * w := by rw [hwqz]
            _ = w * szu := mul_comm _ _
            _ = zu := by dsimp [w]; simp
            _ = 1 * zu := (one_mul zu).symm
        exact mul_right_cancel hmult
      have hord_q1 : orderOf w ∣ q + 1 := orderOf_dvd_of_pow_eq_one hwq
      have hle : 2 ^ k ≤ q + 1 := Nat.le_of_dvd (by omega) (dvd_trans h2k_w hord_q1)
      omega
  have hn_lt : n < (2 ^ k - 1) ^ 2 := by
    have hT1 : 1 ≤ 2 ^ k := by omega
    have hu1 : 1 ≤ u * 2 ^ k := Nat.mul_pos hu hT1
    dsimp only [n]
    nlinarith [Nat.sub_add_cancel hT1, Nat.sub_add_cancel hu1]
  have hq2_ge : (2 ^ k - 1) ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left hle_q 2
  omega

private lemma triplet_cover_bound {m n : ℕ} (hm : 5 ≤ m) (hp : (6 * m + 1).Prime)
    (hq : (12 * m - 1).Prime) (hr : (12 * m + 1).Prime)
    (lo : 96 * m ^ 2 - 2 * m ≤ n) (hi : n ≤ 108 * m ^ 2 + 3 * m - 2) :
    ∃ p : ℕ, p.Prime ∧ n ≤ 5 * p ^ 2 ∧ p ^ 2 ∣ n.centralBinom := by
  have hmZ : (5 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  have hm2 : 25 ≤ m ^ 2 := by nlinarith only [hm]
  have hm3 : 125 ≤ m ^ 3 := by nlinarith only [hm, hm2]
  have hn_lo : 96 * m ^ 2 ≤ n + 2 * m := by omega
  have hn_hi : n ≤ 108 * m ^ 2 + 3 * m := by omega
  have hn_ge : 1 ≤ n := by nlinarith only [hm, hm2, hn_lo]
  have hq_pos : 0 < 12 * m - 1 := by omega
  set u := n / (12 * m - 1)
  set t := n % (12 * m - 1)
  have hdiv_eq : n = u * (12 * m - 1) + t := by
    dsimp only [u, t]
    rw [mul_comm]
    exact (Nat.div_add_mod n (12 * m - 1)).symm
  have ht_lt : t < 12 * m - 1 := Nat.mod_lt n hq_pos
  have hm24 : 24 * m ≤ 144 * m ^ 2 := by nlinarith only [hm]
  have hq_sq : (12 * m - 1) ^ 2 = 144 * m ^ 2 - 24 * m + 1 := by
    have hm1 : 1 ≤ 12 * m := by omega
    zify [hm1, hm24]; ring
  by_cases htq : 6 * m ≤ t
  · have hq3 : 2 * n < (12 * m - 1) ^ 3 := by
      have hm1 : 1 ≤ 12 * m := by omega
      zify [hm1, show 1 ≤ m from by omega] at hn_hi ⊢
      nlinarith only [hmZ, hn_hi]
    have hq2_lo : (12 * m - 1) ^ 2 ≤ 2 * n := by
      rw [hq_sq]
      have h1 : 144 * m ^ 2 + 1 + 4 * m ≤ 192 * m ^ 2 + 24 * m := by nlinarith only [hm]
      omega
    have hq2_hi : n < (12 * m - 1) ^ 2 := by
      rw [hq_sq]
      have h1 : 108 * m ^ 2 + 3 * m + 24 * m < 144 * m ^ 2 + 1 := by nlinarith only [hm]
      omega
    have ha1 : 2 * (u * (12 * m - 1)) + (12 * m - 1) ≤ 2 * n := by omega
    have ha2 : n < (u + 1) * (12 * m - 1) := by rw [add_mul, one_mul]; omega
    have hfac := triplet_exact (a := u) (b := 0) hq hq3 ha1 ha2 (by simpa using hq2_lo) (by simpa using hq2_hi)
    have hdvd : (12 * m - 1) ^ 2 ∣ n.centralBinom :=
      (hq.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero n)).mpr (by omega)
    exact ⟨12 * m - 1, hq, by omega, hdvd⟩
  · have hu_lo : 8 * m + 1 ≤ u := by
      by_contra hlt
      have hle : u ≤ 8 * m := by omega
      have h1 : u * (12 * m - 1) ≤ 8 * m * (12 * m - 1) := Nat.mul_le_mul_right _ hle
      have h2 : 8 * m * (12 * m - 1) = 96 * m ^ 2 - 8 * m := by
        rw [Nat.mul_sub, mul_one, show 8 * m * (12 * m) = 96 * m ^ 2 by ring]
      have h3 : 8 * m ≤ 96 * m ^ 2 := by nlinarith only [hm]
      omega
    have hu_hi : u ≤ 9 * m := by
      by_contra hlt
      have hge : 9 * m + 1 ≤ u := by omega
      have h1 : (9 * m + 1) * (12 * m - 1) ≤ u * (12 * m - 1) := Nat.mul_le_mul_right _ hge
      have h2 : (9 * m + 1) * (12 * m - 1) = 108 * m ^ 2 + 3 * m - 1 := by
        rw [Nat.mul_sub, mul_one, show (9 * m + 1) * (12 * m) = 108 * m ^ 2 + 12 * m by ring]
        omega
      omega
    set j := u - 8 * m
    have hj1 : 1 ≤ j := by omega
    have hjm : j ≤ m := by omega
    have hn_ge2 : 96 * m ^ 2 + 4 * m - 1 ≤ n := by
      have h1 : (8 * m + 1) * (12 * m - 1) ≤ u * (12 * m - 1) := Nat.mul_le_mul_right _ hu_lo
      have h2 : (8 * m + 1) * (12 * m - 1) = 96 * m ^ 2 + 4 * m - 1 := by
        rw [Nat.mul_sub, mul_one, show (8 * m + 1) * (12 * m) = 96 * m ^ 2 + 12 * m by ring]
        omega
      omega
    have hm_cu : 5 * m ^ 2 ≤ m ^ 3 := by nlinarith only [hm]
    by_cases htr : t ≤ 4 * m + 2 * j - 2
    · set a := u - 2
      set s := 8 * m + 2 - 2 * j + t
      have hs_eq : n = a * (12 * m + 1) + s := by
        have hm1 : 1 ≤ 12 * m := by omega
        have huZ : (u : ℤ) = 8 * (m : ℤ) + (j : ℤ) := by exact_mod_cast (by omega : u = 8 * m + j)
        have haZ : (a : ℤ) = (u : ℤ) - 2 := by
          have : (a : ℤ) + 2 = (u : ℤ) := by exact_mod_cast (by omega : a + 2 = u)
          linarith
        have hsZ : (s : ℤ) = 8 * (m : ℤ) + 2 - 2 * (j : ℤ) + (t : ℤ) := by
          have : (s : ℤ) + 2 * (j : ℤ) = 8 * (m : ℤ) + 2 + (t : ℤ) := by
            exact_mod_cast (by omega : s + 2 * j = 8 * m + 2 + t)
          linarith
        have hdivZ : (n : ℤ) = (u : ℤ) * (12 * (m : ℤ) - 1) + (t : ℤ) := by
          zify [hm1] at hdiv_eq; exact hdiv_eq
        zify; rw [hdivZ, hsZ, haZ, huZ]; ring
      have hs_lo : 6 * m + 1 ≤ s := by omega
      have hs_hi : s < 12 * m + 1 := by omega
      have hr3 : 2 * n < (12 * m + 1) ^ 3 := by nlinarith only [hm, hm2, hm_cu, hn_hi]
      have hr2_lo : (12 * m + 1) ^ 2 ≤ 2 * n := by nlinarith only [hm, hn_lo]
      have hr2_hi : n < (12 * m + 1) ^ 2 := by nlinarith only [hm, hn_hi]
      have ha1 : 2 * (a * (12 * m + 1)) + (12 * m + 1) ≤ 2 * n := by omega
      have ha2 : n < (a + 1) * (12 * m + 1) := by rw [add_mul, one_mul]; omega
      have hfac := triplet_exact (a := a) (b := 0) hr hr3 ha1 ha2 (by simpa using hr2_lo) (by simpa using hr2_hi)
      have hdvd : (12 * m + 1) ^ 2 ∣ n.centralBinom :=
        (hr.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero n)).mpr (by omega)
      exact ⟨12 * m + 1, hr, by nlinarith only [hr2_hi], hdvd⟩
    · set a := 16 * m + 2 * j - 4
      set s := 4 + t - 3 * j
      have hs_eq : n = a * (6 * m + 1) + s := by
        have hm1 : 1 ≤ 12 * m := by omega
        have huZ : (u : ℤ) = 8 * (m : ℤ) + (j : ℤ) := by exact_mod_cast (by omega : u = 8 * m + j)
        have haZ : (a : ℤ) = 16 * (m : ℤ) + 2 * (j : ℤ) - 4 := by
          have : (a : ℤ) + 4 = 16 * (m : ℤ) + 2 * (j : ℤ) := by
            exact_mod_cast (by omega : a + 4 = 16 * m + 2 * j)
          linarith
        have hsZ : (s : ℤ) = 4 + (t : ℤ) - 3 * (j : ℤ) := by
          have : (s : ℤ) + 3 * (j : ℤ) = 4 + (t : ℤ) := by
            exact_mod_cast (by omega : s + 3 * j = 4 + t)
          linarith
        have hdivZ : (n : ℤ) = (u : ℤ) * (12 * (m : ℤ) - 1) + (t : ℤ) := by
          zify [hm1] at hdiv_eq; exact hdiv_eq
        zify; rw [hdivZ, hsZ, haZ, huZ]; ring
      have hs_lo : 3 * m + 1 ≤ s := by omega
      have hs_hi : s < 6 * m + 1 := by omega
      have hp3 : 2 * n < (6 * m + 1) ^ 3 := by nlinarith only [hm, hm2, hm_cu, hn_hi]
      have hp2_lo : 2 * (2 * (6 * m + 1) ^ 2) + (6 * m + 1) ^ 2 ≤ 2 * n := by
        have : 96 * m ^ 2 + 4 * m ≤ n + 1 := by omega
        nlinarith only [hm, this]
      have hp2_hi : n < (2 + 1) * (6 * m + 1) ^ 2 := by nlinarith only [hm, hn_hi]
      have ha1 : 2 * (a * (6 * m + 1)) + (6 * m + 1) ≤ 2 * n := by omega
      have ha2 : n < (a + 1) * (6 * m + 1) := by rw [add_mul, one_mul]; omega
      have hfac := triplet_exact (a := a) (b := 2) hp hp3 ha1 ha2 hp2_lo hp2_hi
      have hdvd : (6 * m + 1) ^ 2 ∣ n.centralBinom :=
        (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero n)).mpr (by omega)
      exact ⟨6 * m + 1, hp, by nlinarith only [hp2_hi], hdvd⟩

private def powModR2L : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, acc => acc
  | k + 1, b, e, m, acc =>
    if e == 0 then acc
    else
      let acc' := if e % 2 == 1 then (acc * b) % m else acc
      powModR2L k ((b * b) % m) (e / 2) m acc'

private def sqMod4 : ℕ → ℕ → ℕ → ℕ
  | 0, x, _ => x
  | k + 1, x, m =>
    let x := (x * x) % m
    let x := (x * x) % m
    let x := (x * x) % m
    let x := (x * x) % m
    sqMod4 k x m

private def sqMod : ℕ → ℕ → ℕ → ℕ
  | 0, x, _ => x
  | k + 1, x, m => sqMod k ((x * x) % m) m

private def sqModFast (k x m : ℕ) : ℕ :=
  sqMod (k % 4) (sqMod4 (k / 4) x m) m

private def gSq (x y q : ℕ) : ℕ × ℕ :=
  (((x + y) * (x + q - y)) % q, (2 * x * y) % q)

private def gSqPow4 : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, x, y, _ => (x, y)
  | k + 1, x, y, q =>
    let (x1, y1) := gSq x y q
    let (x2, y2) := gSq x1 y1 q
    let (x3, y3) := gSq x2 y2 q
    let (x4, y4) := gSq x3 y3 q
    gSqPow4 k x4 y4 q

private def gSqPow1 : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, x, _, _ => x
  | k + 1, x, y, q =>
    let (x1, y1) := gSq x y q
    gSqPow1 k x1 y1 q

private def gSqPowFast (k x y q : ℕ) : ℕ :=
  let (x', y') := gSqPow4 (k / 4) x y q
  gSqPow1 (k % 4) x' y' q

private def gPowR2L : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, _, _, _, ax, ay => (ax, ay)
  | k + 1, bx, by_, e, q, ax, ay =>
    if e == 0 then (ax, ay)
    else
      let ax' := if e % 2 == 1 then
          let xx := (ax * bx) % q
          let yy := (ay * by_) % q
          if yy ≤ xx then xx - yy else xx + q - yy
        else ax
      let ay' := if e % 2 == 1 then (ax * by_ + ay * bx) % q else ay
      let (bx', by') := gSq bx by_ q
      gPowR2L k bx' by' (e / 2) q ax' ay'

private def checkRow (cur row : ℕ) : ℕ × Bool :=
  let u := row &&& 0xFFFFFFFF
  let a := (row >>> 32) &&& 0x3FF
  let gp := (row >>> 42) &&& 0x3F
  let gr := (row >>> 48) &&& 0x3F
  let tq := (row >>> 54) &&& 0x3F
  let u3 := 3 * u
  let m := u <<< a
  let okB := decide (5 ≤ m) && decide (1 ≤ u) && decide (2 ≤ a) &&
    decide (u3 + 2 ≤ (1 <<< (a + 1))) && decide (u3 < 1 <<< 34)
  if !okB then (cur, false) else
  let lo := 96 * m * m - 2 * m
  if !decide (lo ≤ cur + 1) then (cur, false) else
  let p := 6 * m + 1
  let q := 12 * m - 1
  let r := 12 * m + 1
  let okP := sqModFast a (powModR2L 34 (gp % p) u3 p 1) p == p - 1
  if !okP then (cur, false) else
  let okR := sqModFast (a + 1) (powModR2L 34 (gr % r) u3 r 1) r == r - 1
  if !okR then (cur, false) else
  let (gx, gy) := gPowR2L 34 (tq % q) 1 u3 q 1 0
  let okQ := (Nat.gcd (tq * tq + 1) q == 1) && (gSqPowFast (a + 1) gx gy q == 0)
  if !okQ then (cur, false) else
  (108 * m * m + 3 * m - 2, true)

private def checkChunk : ℕ → ℕ → ℕ → ℕ × Bool
  | 0, _, cur => (cur, true)
  | k + 1, chunk, cur =>
    let res := checkRow cur (chunk &&& 0xFFFFFFFFFFFFFFF)
    if !res.2 then (0, false) else checkChunk k (chunk >>> 60) res.1

private def verifyChunk (count chunk cur endCur : ℕ) : Bool :=
  let r := checkChunk count chunk cur
  r.2 && decide (endCur ≤ r.1)

private lemma powModR2L_eq : ∀ (k b e m acc : ℕ), e < 2 ^ k → acc < m →
    powModR2L k b e m acc = (acc * b ^ e) % m
  | 0, b, e, m, acc, he, hacc => by
    have : e = 0 := by omega
    subst this
    simp [powModR2L, Nat.mod_eq_of_lt hacc]
  | k + 1, b, e, m, acc, he, hacc => by
    have hm0 : 0 < m := by omega
    by_cases he0 : e = 0
    · subst he0
      simp [powModR2L, Nat.mod_eq_of_lt hacc]
    · have hbne : (e == 0) = false := beq_false_of_ne he0
      simp only [powModR2L, hbne, Bool.false_eq_true, ↓reduceIte]
      have hdiv : e / 2 < 2 ^ k := by omega
      rcases Nat.mod_two_eq_zero_or_one e with hmod0 | hmod1
      · have hmodb : (e % 2 == 1) = false := by rw [hmod0]; decide
        simp only [hmodb, Bool.false_eq_true, ↓reduceIte]
        rw [powModR2L_eq k ((b * b) % m) (e / 2) m acc hdiv hacc]
        change acc * ((b * b) % m) ^ (e / 2) ≡ acc * b ^ e [MOD m]
        have he2 : e = 2 * (e / 2) := by omega
        calc acc * ((b * b) % m) ^ (e / 2) ≡ acc * (b * b) ^ (e / 2) [MOD m] :=
              Nat.ModEq.mul_left acc ((Nat.mod_modEq (b * b) m).pow _)
          _ = acc * b ^ e := by conv_rhs => rw [he2, pow_mul, sq]
      · have hmodb : (e % 2 == 1) = true := by rw [hmod1]; decide
        simp only [hmodb, ↓reduceIte]
        rw [powModR2L_eq k ((b * b) % m) (e / 2) m ((acc * b) % m) hdiv (Nat.mod_lt _ hm0)]
        change ((acc * b) % m) * ((b * b) % m) ^ (e / 2) ≡ acc * b ^ e [MOD m]
        have he2 : e = 1 + 2 * (e / 2) := by omega
        calc ((acc * b) % m) * ((b * b) % m) ^ (e / 2) ≡ (acc * b) * (b * b) ^ (e / 2) [MOD m] :=
              (Nat.mod_modEq (acc * b) m).mul ((Nat.mod_modEq (b * b) m).pow _)
          _ = acc * b ^ e := by conv_rhs => rw [he2, pow_add, pow_one, pow_mul, sq, ← mul_assoc]

private lemma sqMod_eq : ∀ (k x m : ℕ), x < m → sqMod k x m = (x ^ (2 ^ k)) % m
  | 0, x, m, hx => by simp [sqMod, Nat.mod_eq_of_lt hx]
  | k + 1, x, m, hx => by
    have hm0 : 0 < m := by omega
    rw [sqMod, sqMod_eq k ((x * x) % m) m (Nat.mod_lt _ hm0)]
    change ((x * x) % m) ^ (2 ^ k) ≡ x ^ (2 ^ (k + 1)) [MOD m]
    calc ((x * x) % m) ^ (2 ^ k) ≡ (x * x) ^ (2 ^ k) [MOD m] := (Nat.mod_modEq _ m).pow _
      _ = x ^ (2 ^ (k + 1)) := by rw [← sq, ← pow_mul, mul_comm 2, ← pow_succ]

private lemma sqMod4_eq : ∀ (k x m : ℕ), x < m → sqMod4 k x m = (x ^ (2 ^ (4 * k))) % m
  | 0, x, m, hx => by simp [sqMod4, Nat.mod_eq_of_lt hx]
  | k + 1, x, m, hx => by
    have hm0 : 0 < m := by omega
    simp only [sqMod4]
    set x1 := (x * x) % m
    set x2 := (x1 * x1) % m
    set x3 := (x2 * x2) % m
    set x4 := (x3 * x3) % m
    rw [sqMod4_eq k x4 m (Nat.mod_lt _ hm0)]
    change x4 ^ (2 ^ (4 * k)) ≡ x ^ (2 ^ (4 * (k + 1))) [MOD m]
    have hx1 : x1 ≡ x ^ 2 [MOD m] := by simpa [sq] using Nat.mod_modEq (x * x) m
    have hx2 : x2 ≡ x ^ 4 [MOD m] := by
      have h := (Nat.mod_modEq (x1 * x1) m).trans (hx1.mul hx1)
      simpa [show x ^ 2 * x ^ 2 = x ^ 4 by ring] using h
    have hx3 : x3 ≡ x ^ 8 [MOD m] := by
      have h := (Nat.mod_modEq (x2 * x2) m).trans (hx2.mul hx2)
      simpa [show x ^ 4 * x ^ 4 = x ^ 8 by ring] using h
    have hx4 : x4 ≡ x ^ (2 ^ 4) [MOD m] := by
      have h := (Nat.mod_modEq (x3 * x3) m).trans (hx3.mul hx3)
      simpa [show x ^ 8 * x ^ 8 = x ^ (2 ^ 4) by ring] using h
    calc x4 ^ (2 ^ (4 * k)) ≡ (x ^ (2 ^ 4)) ^ (2 ^ (4 * k)) [MOD m] := hx4.pow _
      _ = x ^ (2 ^ (4 * (k + 1))) := by rw [← pow_mul, ← pow_add]; congr 2; omega

private lemma sqModFast_eq (k x m : ℕ) (hx : x < m) : sqModFast k x m = (x ^ (2 ^ k)) % m := by
  have hm0 : 0 < m := by omega
  dsimp only [sqModFast]
  rw [sqMod_eq (k % 4) _ m (by rw [sqMod4_eq _ _ _ hx]; exact Nat.mod_lt _ hm0), sqMod4_eq (k / 4) x m hx]
  change ((x ^ (2 ^ (4 * (k / 4)))) % m) ^ (2 ^ (k % 4)) ≡ x ^ (2 ^ k) [MOD m]
  calc ((x ^ (2 ^ (4 * (k / 4)))) % m) ^ (2 ^ (k % 4))
      ≡ (x ^ (2 ^ (4 * (k / 4)))) ^ (2 ^ (k % 4)) [MOD m] := (Nat.mod_modEq _ m).pow _
    _ = x ^ (2 ^ k) := by rw [← pow_mul, ← pow_add, show 4 * (k / 4) + k % 4 = k by omega]

private def toGA (ℓ : ℕ) (x y : ℕ) : QuadraticAlgebra (ZMod ℓ) (-1) 0 :=
  ⟨(x : ZMod ℓ), (y : ZMod ℓ)⟩

private lemma zmod_cast_mod_of_dvd {q ℓ : ℕ} (hℓ : ℓ ∣ q) (a : ℕ) :
    ((a % q : ℕ) : ZMod ℓ) = (a : ZMod ℓ) := by
  rw [ZMod.natCast_eq_natCast_iff]
  exact (Nat.mod_modEq a q).of_dvd hℓ

private lemma zmod_sub_wrap {q ℓ : ℕ} (hℓ : ℓ ∣ q) {a b : ℕ} (hb : b < q) :
    ((a + q - b : ℕ) : ZMod ℓ) = (a : ZMod ℓ) - (b : ZMod ℓ) := by
  have hle : b ≤ a + q := by omega
  have hqZ : (q : ZMod ℓ) = 0 := (ZMod.natCast_eq_zero_iff q ℓ).mpr hℓ
  have hsum : ((a + q - b : ℕ) : ZMod ℓ) + (b : ZMod ℓ) = (a : ZMod ℓ) := by
    norm_cast
    rw [Nat.sub_add_cancel hle]
    push_cast
    rw [hqZ, add_zero]
  exact eq_sub_of_add_eq hsum

private lemma toGA_gSq {q ℓ x y : ℕ} (hq : 0 < q) (hℓ : ℓ ∣ q) (hy : y < q) :
    (gSq x y q).2 < q ∧ toGA ℓ (gSq x y q).1 (gSq x y q).2 = (toGA ℓ x y) ^ 2 := by
  dsimp only [gSq]
  refine ⟨Nat.mod_lt _ hq, ?_⟩
  rw [sq]
  ext
  · simp only [toGA, QuadraticAlgebra.re_mul, zmod_cast_mod_of_dvd hℓ, Nat.cast_mul, Nat.cast_add,
      zmod_sub_wrap hℓ hy]
    ring
  · simp only [toGA, QuadraticAlgebra.im_mul, zmod_cast_mod_of_dvd hℓ]
    push_cast
    ring

private lemma toGA_gSqPow4 {q ℓ : ℕ} (hq : 0 < q) (hℓ : ℓ ∣ q) :
    ∀ k x y, y < q →
      (gSqPow4 k x y q).2 < q ∧
        toGA ℓ (gSqPow4 k x y q).1 (gSqPow4 k x y q).2 = (toGA ℓ x y) ^ (2 ^ (4 * k))
  | 0, x, y, hy => ⟨hy, by simp [gSqPow4]⟩
  | k + 1, x, y, hy => by
    simp only [gSqPow4]
    set s1 := gSq x y q
    set s2 := gSq s1.1 s1.2 q
    set s3 := gSq s2.1 s2.2 q
    set s4 := gSq s3.1 s3.2 q
    have h1 := toGA_gSq hq hℓ (x := x) hy
    have h2 := toGA_gSq hq hℓ (x := s1.1) h1.1
    have h3 := toGA_gSq hq hℓ (x := s2.1) h2.1
    have h4 := toGA_gSq hq hℓ (x := s3.1) h3.1
    obtain ⟨hbd, heq⟩ := toGA_gSqPow4 hq hℓ k s4.1 s4.2 h4.1
    refine ⟨hbd, ?_⟩
    rw [heq, h4.2, h3.2, h2.2, h1.2]
    iterate 4 rw [← pow_mul]
    congr 1
    rw [show 4 * (k + 1) = 4 + 4 * k by omega, pow_add]
    have h24 : (2 ^ 4 : ℕ) = 16 := rfl
    rw [h24]
    ring

private lemma toGA_gSqPow1 {q ℓ : ℕ} (hq : 0 < q) (hℓ : ℓ ∣ q) :
    ∀ k x y, y < q →
      ((gSqPow1 k x y q : ℕ) : ZMod ℓ) = ((toGA ℓ x y) ^ (2 ^ k)).re
  | 0, x, y, _ => by simp [gSqPow1, toGA]
  | k + 1, x, y, hy => by
    simp only [gSqPow1]
    have h1 := toGA_gSq hq hℓ (x := x) hy
    rw [toGA_gSqPow1 hq hℓ k _ _ h1.1, h1.2, ← pow_mul, mul_comm 2, ← pow_succ]

private lemma toGA_gSqPowFast {q ℓ : ℕ} (hq : 0 < q) (hℓ : ℓ ∣ q) (k x y : ℕ) (hy : y < q) :
    ((gSqPowFast k x y q : ℕ) : ZMod ℓ) = ((toGA ℓ x y) ^ (2 ^ k)).re := by
  dsimp only [gSqPowFast]
  have h4 := toGA_gSqPow4 hq hℓ (k / 4) x y hy
  rw [toGA_gSqPow1 hq hℓ (k % 4) _ _ h4.1, h4.2, ← pow_mul, ← pow_add,
    show 4 * (k / 4) + k % 4 = k by omega]

private lemma toGA_gPowR2L {q ℓ : ℕ} (hq : 0 < q) (hℓ : ℓ ∣ q) :
    ∀ k bx by_ e ax ay, e < 2 ^ k → by_ < q → ay < q →
      (gPowR2L k bx by_ e q ax ay).2 < q ∧
        toGA ℓ (gPowR2L k bx by_ e q ax ay).1 (gPowR2L k bx by_ e q ax ay).2 =
          toGA ℓ ax ay * (toGA ℓ bx by_) ^ e
  | 0, bx, by_, e, ax, ay, he, _, hay => by
    have : e = 0 := by omega
    subst this
    simp [gPowR2L, hay]
  | k + 1, bx, by_, e, ax, ay, he, hby, hay => by
    by_cases he0 : e = 0
    · subst he0
      simp [gPowR2L, hay]
    · have hbne : (e == 0) = false := beq_false_of_ne he0
      simp only [gPowR2L, hbne, Bool.false_eq_true, ↓reduceIte]
      have hsq := toGA_gSq hq hℓ (x := bx) hby
      have hdiv : e / 2 < 2 ^ k := by omega
      rcases Nat.mod_two_eq_zero_or_one e with hmod0 | hmod1
      · have hmodb : (e % 2 == 1) = false := by rw [hmod0]; decide
        simp only [hmodb, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨hbd, hrec⟩ := toGA_gPowR2L hq hℓ k (gSq bx by_ q).1 (gSq bx by_ q).2 (e / 2) ax ay hdiv hsq.1 hay
        refine ⟨hbd, ?_⟩
        rw [hrec, hsq.2, ← pow_mul, show 2 * (e / 2) = e by omega]
      · have hmodb : (e % 2 == 1) = true := by rw [hmod1]; decide
        simp only [hmodb, ↓reduceIte]
        set xx := (ax * bx) % q
        set yy := (ay * by_) % q
        set ax' := if yy ≤ xx then xx - yy else xx + q - yy
        set ay' := (ax * by_ + ay * bx) % q
        have hay' : ay' < q := Nat.mod_lt _ hq
        have hax_ga : toGA ℓ ax' ay' = toGA ℓ ax ay * toGA ℓ bx by_ := by
          ext
          · have hre' : ((ax' : ℕ) : ZMod ℓ) = (ax : ZMod ℓ) * (bx : ZMod ℓ) - (ay : ZMod ℓ) * (by_ : ZMod ℓ) := by
              have hyy_lt : yy < q := Nat.mod_lt _ hq
              have hxxZ : (xx : ZMod ℓ) = (ax : ZMod ℓ) * (bx : ZMod ℓ) := by
                simp only [xx, zmod_cast_mod_of_dvd hℓ, Nat.cast_mul]
              have hyyZ : (yy : ZMod ℓ) = (ay : ZMod ℓ) * (by_ : ZMod ℓ) := by
                simp only [yy, zmod_cast_mod_of_dvd hℓ, Nat.cast_mul]
              dsimp only [ax']
              split_ifs with hle
              · rw [Nat.cast_sub hle, hxxZ, hyyZ]
              · rw [zmod_sub_wrap hℓ hyy_lt, hxxZ, hyyZ]
            simp only [toGA, QuadraticAlgebra.re_mul, hre']
            ring
          · simp only [toGA, QuadraticAlgebra.im_mul, ay', zmod_cast_mod_of_dvd hℓ]
            push_cast
            ring
        obtain ⟨hbd, hrec⟩ := toGA_gPowR2L hq hℓ k (gSq bx by_ q).1 (gSq bx by_ q).2 (e / 2) ax' ay' hdiv hsq.1 hay'
        refine ⟨hbd, ?_⟩
        rw [hrec, hax_ga, hsq.2, ← pow_mul, mul_assoc, ← pow_succ']
        congr 2
        omega

private lemma checkRow_sound {cur row n : ℕ} (hcheck : (checkRow cur row).2 = true)
    (hlo : cur < n) (hhi : n ≤ (checkRow cur row).1) :
    ∃ p : ℕ, p.Prime ∧ n ≤ 5 * p ^ 2 ∧ p ^ 2 ∣ n.centralBinom := by
  dsimp only [checkRow] at hcheck hhi
  set u := row &&& 0xFFFFFFFF
  set a := (row >>> 32) &&& 0x3FF
  set gp := (row >>> 42) &&& 0x3F
  set gr := (row >>> 48) &&& 0x3F
  set tq := (row >>> 54) &&& 0x3F
  set u3 := 3 * u
  set m := u <<< a
  set okB := decide (5 ≤ m) && decide (1 ≤ u) && decide (2 ≤ a) &&
    decide (u3 + 2 ≤ (1 <<< (a + 1))) && decide (u3 < 1 <<< 34)
  by_cases hB : okB = true
  · simp only [hB, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcheck hhi
    set lo := 96 * m * m - 2 * m
    by_cases hC : decide (lo ≤ cur + 1) = true
    · simp only [hC, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcheck hhi
      set p := 6 * m + 1
      set q := 12 * m - 1
      set r := 12 * m + 1
      set okP := sqModFast a (powModR2L 34 (gp % p) u3 p 1) p == p - 1
      by_cases hP : okP = true
      · simp only [hP, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcheck hhi
        set okR := sqModFast (a + 1) (powModR2L 34 (gr % r) u3 r 1) r == r - 1
        by_cases hR : okR = true
        · simp only [hR, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcheck hhi
          set gx := (gPowR2L 34 (tq % q) 1 u3 q 1 0).1
          set gy := (gPowR2L 34 (tq % q) 1 u3 q 1 0).2
          set okQ := (Nat.gcd (tq * tq + 1) q == 1) && (gSqPowFast (a + 1) gx gy q == 0)
          by_cases hQ : okQ = true
          · simp only [hQ, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcheck hhi
            have hB' : 5 ≤ m ∧ 1 ≤ u ∧ 2 ≤ a ∧ u3 + 2 ≤ 2 ^ (a + 1) ∧ u3 < 2 ^ 34 := by
              simp only [okB, Bool.and_eq_true, decide_eq_true_eq, Nat.shiftLeft_eq, one_mul] at hB
              exact ⟨hB.1.1.1.1, hB.1.1.1.2, hB.1.1.2, hB.1.2, hB.2⟩
            obtain ⟨hm5, hu1, ha2, hu3_le, hu3_lt⟩ := hB'
            have hm_eq : m = u * 2 ^ a := Nat.shiftLeft_eq u a
            have hlo_cur : lo ≤ cur + 1 := of_decide_eq_true hC
            have hn_lo : 96 * m ^ 2 - 2 * m ≤ n := by
              have : 96 * m ^ 2 - 2 * m = lo := by simp only [lo, sq]; ring
              omega
            have hn_hi : n ≤ 108 * m ^ 2 + 3 * m - 2 := by
              have : 108 * m ^ 2 + 3 * m - 2 = 108 * m * m + 3 * m - 2 := by simp only [sq]; ring
              omega
            have hp_eq : p = u3 * 2 ^ (a + 1) + 1 := by
              dsimp only [p, u3]; rw [hm_eq, pow_succ']; ring
            have hr_eq : r = u3 * 2 ^ (a + 2) + 1 := by
              dsimp only [r, u3]; rw [hm_eq, pow_add]; ring
            have hq_eq : q = u3 * 2 ^ (a + 2) - 1 := by
              dsimp only [q, u3]; rw [hm_eq, pow_add]; ring
            have hp1 : 1 < p := by dsimp only [p]; omega
            have hr1 : 1 < r := by dsimp only [r]; omega
            have hq1 : 1 < q := by dsimp only [q]; omega
            have hp_prime : p.Prime := by
              rw [hp_eq]
              refine proth_prime (u := u3) (k := a + 1) (g := gp % p) (by omega) (by dsimp [u3]; omega) (by omega) ?_
              rw [← hp_eq]
              have hval : sqModFast a (powModR2L 34 (gp % p) u3 p 1) p = ((gp % p) ^ (u3 * 2 ^ a)) % p := by
                have hpm := powModR2L_eq 34 (gp % p) u3 p 1 hu3_lt hp1
                have hlt : powModR2L 34 (gp % p) u3 p 1 < p := by rw [hpm]; exact Nat.mod_lt _ (by omega)
                rw [sqModFast_eq a _ p hlt, hpm]
                change ((1 * (gp % p) ^ u3) % p) ^ (2 ^ a) ≡ (gp % p) ^ (u3 * 2 ^ a) [MOD p]
                calc (((1 * (gp % p) ^ u3) % p) ^ (2 ^ a)) ≡ (1 * (gp % p) ^ u3) ^ (2 ^ a) [MOD p] :=
                      (Nat.mod_modEq _ p).pow _
                  _ = (gp % p) ^ (u3 * 2 ^ a) := by rw [one_mul, ← pow_mul]
              have hp1_eq : u3 * 2 ^ (a + 1) = p - 1 := by rw [hp_eq]; omega
              rw [Nat.add_sub_cancel a 1, ← hval, hp1_eq]
              exact beq_iff_eq.mp hP
            have hr_prime : r.Prime := by
              rw [hr_eq]
              have h2a1 : 2 ^ (a + 1) ≤ 2 ^ (a + 2) := Nat.pow_le_pow_right (by decide) (by omega)
              refine proth_prime (u := u3) (k := a + 2) (g := gr % r) (by omega) (by dsimp [u3]; omega) (by omega) ?_
              rw [← hr_eq]
              have hval : sqModFast (a + 1) (powModR2L 34 (gr % r) u3 r 1) r = ((gr % r) ^ (u3 * 2 ^ (a + 1))) % r := by
                have hpm := powModR2L_eq 34 (gr % r) u3 r 1 hu3_lt hr1
                have hlt : powModR2L 34 (gr % r) u3 r 1 < r := by rw [hpm]; exact Nat.mod_lt _ (by omega)
                rw [sqModFast_eq (a + 1) _ r hlt, hpm]
                change ((1 * (gr % r) ^ u3) % r) ^ (2 ^ (a + 1)) ≡ (gr % r) ^ (u3 * 2 ^ (a + 1)) [MOD r]
                calc (((1 * (gr % r) ^ u3) % r) ^ (2 ^ (a + 1))) ≡ (1 * (gr % r) ^ u3) ^ (2 ^ (a + 1)) [MOD r] :=
                      (Nat.mod_modEq _ r).pow _
                  _ = (gr % r) ^ (u3 * 2 ^ (a + 1)) := by rw [one_mul, ← pow_mul]
              have hr1_eq : u3 * 2 ^ (a + 2) = r - 1 := by rw [hr_eq]; omega
              rw [Nat.add_sub_cancel (a + 1) 1, ← hval, hr1_eq]
              exact beq_iff_eq.mp hR
            have hq_prime : q.Prime := by
              have hQ' := (Bool.and_eq_true _ _).mp hQ
              have hgcd : Nat.gcd (tq * tq + 1) q = 1 := beq_iff_eq.mp hQ'.1
              have hzero : gSqPowFast (a + 1) gx gy q = 0 := beq_iff_eq.mp hQ'.2
              have h2a1 : 2 ^ (a + 1) ≤ 2 ^ (a + 2) := Nat.pow_le_pow_right (by decide) (by omega)
              rw [hq_eq]
              refine riesel_prime (u := u3) (k := a + 2) (t := tq) (by omega) (by dsimp [u3]; omega) (by omega) ?_ ?_
              · rwa [← hq_eq]
              · intro ℓ hℓ hℓq
                rw [← hq_eq] at hℓq
                have hqpos : 0 < q := by omega
                have hpow := toGA_gPowR2L hqpos hℓq 34 (tq % q) 1 u3 1 0 hu3_lt hq1 hqpos
                have hfast := toGA_gSqPowFast hqpos hℓq (a + 1) gx gy hpow.1
                have hpow_eq : toGA ℓ gx gy = (toGA ℓ (tq % q) 1) ^ u3 := by
                  have := hpow.2
                  change toGA ℓ gx gy = toGA ℓ 1 0 * (toGA ℓ (tq % q) 1) ^ u3 at this
                  have h1 : toGA ℓ 1 0 = 1 := by
                    ext <;> simp [toGA, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
                  rwa [h1, one_mul] at this
                have hbase : algebraMap (ZMod ℓ) (QuadraticAlgebra (ZMod ℓ) (-1) 0) (tq : ZMod ℓ) +
                    QuadraticAlgebra.omega = toGA ℓ (tq % q) 1 := by
                  have ho : (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod ℓ) (-1) 0) = ⟨0, 1⟩ := rfl
                  rw [QuadraticAlgebra.algebraMap_eq, ho]
                  ext
                  · simp [toGA, zmod_cast_mod_of_dvd hℓq]
                  · simp [toGA]
                calc (((algebraMap (ZMod ℓ) (QuadraticAlgebra (ZMod ℓ) (-1) 0) (tq : ZMod ℓ) +
                        QuadraticAlgebra.omega) ^ (u3 * 2 ^ (a + 2 - 1))).re)
                    = (((toGA ℓ (tq % q) 1 ^ u3) ^ (2 ^ (a + 1))).re) := by
                        rw [hbase, Nat.add_sub_cancel (a + 1) 1, pow_mul]
                  _ = ((toGA ℓ gx gy ^ (2 ^ (a + 1))).re) := by rw [← hpow_eq]
                  _ = ((gSqPowFast (a + 1) gx gy q : ℕ) : ZMod ℓ) := hfast.symm
                  _ = 0 := by rw [hzero]; simp
            exact triplet_cover_bound hm5 hp_prime hq_prime hr_prime hn_lo hn_hi
          · simp [hQ] at hcheck
        · simp [hR] at hcheck
      · simp [hP] at hcheck
    · simp [hC] at hcheck
  · simp [hB] at hcheck

private lemma checkChunk_sound : ∀ (count chunk cur n : ℕ),
    (checkChunk count chunk cur).2 = true → cur < n → n ≤ (checkChunk count chunk cur).1 →
    ∃ p : ℕ, p.Prime ∧ n ≤ 5 * p ^ 2 ∧ p ^ 2 ∣ n.centralBinom
  | 0, _, cur, n, _, hlo, hhi => by simp [checkChunk] at hhi; omega
  | k + 1, chunk, cur, n, hok, hlo, hhi => by
    simp only [checkChunk] at hok hhi
    set res := checkRow cur (chunk &&& 0xFFFFFFFFFFFFFFF)
    by_cases hr2 : res.2 = true
    · simp only [hr2, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok hhi
      by_cases hmid : n ≤ res.1
      · exact checkRow_sound hr2 hlo hmid
      · exact checkChunk_sound k (chunk >>> 60) res.1 n hok (by omega) hhi
    · simp [hr2] at hok

private lemma verifyChunk_sound {count chunk cur endCur n : ℕ}
    (h : verifyChunk count chunk cur endCur = true) (hlo : cur < n) (hhi : n ≤ endCur) :
    ∃ p : ℕ, p.Prime ∧ n ≤ 5 * p ^ 2 ∧ p ^ 2 ∣ n.centralBinom := by
  dsimp only [verifyChunk] at h
  have h' := (Bool.and_eq_true _ _).mp h
  have hle : n ≤ (checkChunk count chunk cur).1 := le_trans hhi (of_decide_eq_true h'.2)
  exact checkChunk_sound count chunk cur n h'.1 hlo hle

private lemma cover_split {a b c n : ℕ}
    (h1 : a < n → n ≤ b → ∃ p : ℕ, p.Prime ∧ n ≤ 5 * p ^ 2 ∧ p ^ 2 ∣ n.centralBinom)
    (h2 : b < n → n ≤ c → ∃ p : ℕ, p.Prime ∧ n ≤ 5 * p ^ 2 ∧ p ^ 2 ∣ n.centralBinom)
    (hlo : a < n) (hhi : n ≤ c) :
    ∃ p : ℕ, p.Prime ∧ n ≤ 5 * p ^ 2 ∧ p ^ 2 ∣ n.centralBinom := by
  by_cases hn : n ≤ b
  · exact h1 hlo hn
  · exact h2 (Nat.lt_of_not_le hn) hhi


set_option maxRecDepth 32000 in
set_option maxHeartbeats 16000000 in
private theorem ch_0 : verifyChunk 100 0x145144f017947f91134c4f0166bb14145144f01552d9c1071c4f0143b40c1111c4f0133df4618d1c4f0125599e1572c4f01167870105144f0108e3bf105144e01f83f481075c4e01dfbf141071c4e01c77f71145144e01b148cc1471c4e019c5b0724b1c4e01883244187344e0174b6ba1512c4e01623b5c245144e0150e43c105144e014083f8285144e0130deee1871c4e0121a7591871c4e01135a05105144e0105fb6115d2c4d01f232e8287444d01d9e567105144d01c29d10105144d01aba18c1072c4d01973c081071c4d0183030f1531c4d016fddc0105144d015e3771147344d014d098f185144d013c4d4b1472c4d012d1ef910b1c4d011dc0f814d344d011052f1185144d0102cb07285144c01ec40e6105144c01d40c5624d1c4c01bce64c145144c01a76160145144c01929a46147344c017e8dbb107344c016b7f9b18b1c4c0159f1f415f344c0148adea1071c4c0138d618305144c01293b64247444c011a8442185144c010cf4c7185144b01ff8d9b1112c4b01e60bbc105144b01ce020d107444b01b7e47110d4c4b01a210f1145144b018da7cb145144b017979bd1471c4b0166b6b9105144b0155ec73105144b01451ede105144b01352a65145144b012548e8185144b01171174285144b0109c8ca185144a01f955b31471c4a01e08430185144a01c90e2b2477c4a01b1e666105144a019d1cb21071c4a018829071072c4a01755845145144a01632ea8105144a01517e1a145144a01413fd2105144a013156f8105144a01221e27147444a0113d7aa247444a0105912c105144901f32a43145144901dac6651871c4901c30635185144901ad56da1471c490198432310744490184390010514490171213d1051449015e0d501071c49014d61cd1451449013d57f41051449012d0f1b1851449011eb4341072c4901109ccf14514490103754d14d344801ed65651111c4801d529e6185144801bddacb185144801a7d807105144801930dbe1071c48017f8ebe1051448016c96072451448015a0b3610514480148e6da (10 ^ 60) 0x3aa488a5abb52b0000000000000235ebf57ffffffffffffffffffe = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 16000000 in
private theorem ch_1 : verifyChunk 100 0x107345601c6495d105145601aff3dc18b1c56019ab15d18d1c56018699bb1451456017361151071c560160ffb71451456014effb91073456013e456c1051456012f7bda2451456011ffcff14514560112530c10514560104deac1471c5501f035922871c5501d7c6011071c5501bffb751071c5501aa0293145145501950e3b1071c550181f1631531c55016dc6bb1051455015c72b524d1c55014b5b7b1079455013b711b1451455012b93202451455011cc20f1051455010f39c31512c55010151f71075c5401ea8a4d145145401d23b6a2871c5401bb7c5d145145401a58da914d44540190d47b1574c54017cc53010d1c54016a446910b1c54015853581871c540147a0bc1071c5401379d391073454012864cc15f3454011954051071c54010b19b7105145301fd7326107445301e45c22245145301cb7916185145301b58ead107345301a095d71071c53018bc102105145301778bbc1073453016565fc1471c5301549f4218d44530143d7a714d1c5301338f7818b1c530124ad1e1471c5301160db3305145301085805145145201f718bb1071c5201de46f72871c5201c72e90107445201b0e7701071c52019b6797245145201876d0e10514520173e0e010514520161dda01071c5201500ee61451452013fac121514c52012fee3b10514520120bd891071c52011278e714514520105918a10b1c5101f0d3cb145145101d8e9c6105145101c1c101145145101abb76710734510196677e1074c5101824b131471c51016e98f71051451015da06d1451451014c74371071c51013c0ff41051451012c3b682474c51011da9292451451010f8e411051451010268ba105145001eb055a24d1c5001d32a8d145145001bc6286105145001a5cb5218514500191c26a2874450017cc29c1851450016ae14a2451450015970ef14744500148759b10514500137c30a24514500128a04b1051450011a2db81511c50010c61191471c4f01fe7cbf111344f01e573d7105144f01cd70cc105144f01b6ef6e10d1c4f01a1243410b1c4f018c58c9 0x3aa488a5abb52b0000000000000235ebf57ffffffffffffffffffe 0x15418ff976a78cc00000000000000154b705bffffffffffffffffffffe = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 16000000 in
private theorem ch_2 : verifyChunk 100 0x1911c5e01112ae1245145e01038f34145145d01edaaf5105145d01d58e611071c5d01bedd3f19d1c5d01a8c0ea19d2c5d019431f21511c5d0180718514d345d016d694b145145d015b4d90145145d014a7ac9145145d013886161071c5d0128de25105145d011b8acf145145d010c62bb10b1c5d00fff7e9105145c01e88ee7105145c01d08f811071c5c01b9a1b21075c5c01a416fd145145c018f2f5510b445c017babaf145145c0168b762105145c01573dac1471c5c0145a564145145c0136600f105145c01266d031112c5c01185f4b10d445c010addf3145145b01fb9fab105145b01e21bdf107445b01cabbd7105145b01b41f4b105145b019e3ea6105145b018a58f5305145b0175cce6105145b01648436245145b0152771e145145b0141bca3185145b0132a7b82531c5b01221b533071c5b01153898185145b01076a8f10d1c5a01f53f6a145145a01dcd64a105145a01c50ab0105145a01af1f5c145145a0199cdd211d1c5a018597a01472c5a01720078105145a016084d7105145a014f2561245145a013e5b00185145a012eafcf1471c5a012007dc10d1c5a01101cc82471c5a010454ab1871c5901eef20e145145901d6265f1472c5901bf6eda105145901aa06ce1531c59019427ed1071c59018111ad1451459016e36e414b1c59015b5df02471c59014ae8e410b2c59013adc511113459012afb651471c59011c1f1910d1c59010e4bc810b1c5901015391185145801e986d0105145801d161e5145145801ba39a2105145801a4d24c1051458018fd44b1051458017c6a6e145145801699ab510514580157a1071072c580145efa124b2c580136acfd14514580127b9651051458011830671451458010b5897185145701fbb676245145701e39965185145701cb8c9e10b345701b53d021851457019f7e011071c57018b363810514570177cf6414514570165587a1111c5701539e0814b2c570142a7dd1071c570132e9b010744570123da471071c570115e85b1071c57010808d01511c5601f68181107345601ddd663 0x15418ff976a78cc00000000000000154b705bffffffffffffffffffffe 0x7af883eb00dd6c00000000000000000cce028bffffffffffffffffffffffe = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 16000000 in
private theorem ch_3 : verifyChunk 100 0x1074c6501481a2410514650138b1cc10d2c65012900b71071c65011965b21051465010a2d98145146401ffb5bd2471c6401e687ae10b1c6401ce0f9e285146401b7a548105146401a2309b1051464018d9d0c1113464017a481428b1c640167081c1071c6401551a9e38d2c640145121b1071c640134fce6105146401259dec10514640117181c14514640109be6a105146301f9ae7110d1c6301e0a92e18d1c6301c90f08105146301b29f221071c63019d68171111c630188426610b346301756fa12cb4463016304e21051463015175991071c63013fbb361931c630130991c10d1c6301223d271071c6301133b6514744630106a1702cb1c6201f3212b145146201da5a9b285146201c3adf02d11c6201ad6cc610514620197dcf2245146201840123105146201713f2510b1c62015df9431051462014cc0af1451462013bf27a1471c62012dbe8b1851462011e336618514620110d50910b1c620102ab471471c6101ebfe96105146101d531af1075c6101be42c6185146101a7ddae105146101934b231851461017f780f1071c61016c8ec218d1c61015aa7a71071c6101498e1314514610139ab221051461012a32fa1075c61011b58fe1851461010cb8e210b1c6101004ef115d1c6001e73537385146001cea59a185146001b85d711071c6001a2fccd14d2c60018d2f601071c60017b0cb314514600167f85e1451460015680b528744600145717a10514600135567430514600125af3a185146001170f201071c60010a0f63145145f01fa91471072c5f01e18e7f1911c5f01c9e95a10d2c5f01b31e5f145145f019e0dd71472c5f01897f5a145145f01766b2e105145f01640df814b445f01528d06105145f01416460105145f01319e72185145f01230821105145f01143f582871c5f0107134910d2c5e01f49515147445e01dc005e145145e01c46e571472c5e01ae4e931071c5e019774d4105145e018510451874c5e0171ead41071c5e015f0f9a285145e014d9273185145e013d07f0105145e012df5991512c5e011f3bb8 0x7af883eb00dd6c00000000000000000cce028bffffffffffffffffffffffe 0x2c59d0e2d1f8b000000000000000000007b09cd7ffffffffffffffffffffffffe = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 16000000 in
private theorem ch_4 : verifyChunk 100 0x105146c018be14c145146c01779f3e105146c0165fc0c1471c6c0153a89910d1c6c014389b410d446c013401ce105146c0124ed5c185146c01165ca110d1c6c010844cb285146b01f694d91072c6b01dd9cd4105146b01c556fd14b1c6b01af88671071c6b0199bdac105146b018722c0105146b0174400b1511c6b0160d69f145146b0150582b145146b01400b5628b2c6b013013021072c6b01202a2d14d1c6b01124d2c105146b0105012d14b2c6a01f1937e105146a01d8a63d105146a01c1a7171471c6a01ab058510b2c6a0196d1a5145146a0182b629145146a016e2a56105146a015d89d5247346a014beccb145146a013b48d41072c6a012c5fdc285146a011dd8b7185146a010fc9de145146a0101f85910b1c6901eba5e5247346901d29f3724b746901bc6d1b105146901a5f4711051469018eb4411851469017e0e0c1113469016a948c10514690158c8b8147346901481a9c10d1c69013794fb14514690128cf2310514690118470c1472c69010c37ed1071c6801fe1392145146801e591ba1071c6801cd983e10b2c6801b53140107746801a177d610b3468018d0bd4145146801783e8a10514680166401d1471c680153c6f814744680144294b10514680134175f10514680122ddaa18514680116aec210734680108072c24da46701f80bfa1111c6701df3841185146701c83e5e1071c6701b172621451467019b78fb1472c670187db1911134670174da5510514670161b3a010b5c67014fdbf610b44670140596018514670130842e10d1c670121d9b314514670113ba971851467010560c8145146601f27441285146601d9b28f147446601c2a37f145146601ab17d110514660197512410b1c66018350621074466016fd9a12851466015c771b10d1c66014baa6d1051466013c755118b4466012c2ee010b2c66011e73271471c660110643010b1c660101174b1074c6501eb6ed61532c6501d4368f1072c6501bd647310b1c6501a5e73a1512c650192a80f30d1c65017ea3cd1451465016c1d0011134650159e47f 0x2c59d0e2d1f8b000000000000000000007b09cd7ffffffffffffffffffffffffe 0x10244aedf31a4c0000000000000000000004a3a3e3ffffffffffffffffffffffffffe = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 16000000 in
private theorem ch_5 : verifyChunk 100 0x1872c7301dab3de107447301c5078c2511c7301ae99a718d1c73019a1252185147301858b901051473017264071451473015de01d1051473014eb72d1051473013ec2be1851473012f0216105147301200cb12cd34730111d80b14d34730102b77c145147201ef8b00145147201d6b8ff145147201bea4682471c7201a9d42b1072c720193f20a18b1c72017eb75f1451472016dd13c1451472015c3f491511c72014a65fe1071c720139f68310d1c72012af8181051472011b209f10d2c72010e6e69145147201017fc31075c7101e9adda1071c7101d0a853145147101babf82105147101a4520b1071c71018feceb1851471017bc1f61071c7101663ced1051471015711ee1171c710146fe871051471013665c5105147101277e5c18734710118e8b71451471010a36f3105147001fc6abb10d447001e2ddb610d5c7001cbc2b6105147001b466942451470019df15c1051470018a4c1f2934c7001743fd714514700164a5af1071c700153af1518d1c700142ef0410514700131755e1071c70012150dd145147001159b8114514700107fadf105146f01f6b1b21075c6f01dda954147446f01c592c4105146f01afd66b1472c6f019a6e5a105146f0186c00f10b1c6f01729b8c145146f0160c6b1105146f014f83ec1071c6f013f4007145146f012ed06624d1c6f0120b22c145146f01115815105146f01051f8c145146e01f08b8b1072c6e01d75892145146e01c09075145146e01aa81b3105146e0195faef107346e0181f226105146e016e95542cd446e015c863f3111c6e014b38ee105146e013b46e0105146e012bbbd0105146e011ce52e105146e010f33ed1474c6e0101d726105146d01e8ca17185146d01d24f121872c6d01bae01d10da46d01a5b580185146d0190f75b105146d017cada5185146d0169b6a0105146d015674af147346d01474248105146d013734eb28b1c6d01273e8f24b446d0119c90d2cb1c6d010c1137105146c01fd6cf9105146c01e42e2414d346c01cafce1145146c01b58d0d153346c01a0b2ab 0x10244aedf31a4c0000000000000000000004a3a3e3ffffffffffffffffffffffffffe 0x5cd6993cad89ec00000000000000000000002c80dccffffffffffffffffffffffffffffe = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 16000000 in
private theorem ch_6 : verifyChunk 100 0x1111c7b01030dbc105147a01ed6483107447a01d3f04e1871c7a01be47f8105147a01a75c0418d447a0193024b10b4c7a017f66aa105147a016cd877105147a0166312514d447a01523405185147a0149e46b185147a01375e77105147a012927df147347a01197c1910d4c7a0109efa614d2c7a01003344145147901e74cb92471c7901cebc73147447901b8ff23287347901a2fa3910d1c79018dbc411474479017b0f2e1051479016793891073479015637e91071c790143f7ff105147901356a622532c790126245028514790117c40310514790108d4cf1071c7801faa775105147801e1b9be145147801ca02bf10d1c7801b1ab9218b1c78019ca62f18514780189c49310b1c780175ec6f18514780160ef1424d2c780151805f1534c78014168371131c78013189df1511c78012063d510514780114c297145147801073bf41072c7701f4651d245147701dbb9f71471c7701c349fb185147701ad81362451477019924cf105147701851a4d10d34770170c6c21851477015e1e251051477014e9fc71051477013e30a61451477012cf8f92851477011eda211471c77011125f0105147701035cab105147601eeb518105147601d5cc1f185147601be72b82c5147601a8107c18d1c760193fa391871c76017fcb3b1071c760169dea714d44760159a96f10514760146ddc02c514760139dbca1071c76012ac8c01051476011ba7a910d1c76010d92a0147347601006972145147501e8bb8510d1c7501d09822105147501b86ddb187347501a3f2221111c75018f1b8b2873475017aa7dc145147501675f181075c750156f03f10514750144f8dd2851475014221081071c75013252e310514750124568710b1c750115027e10b1c75010ac6b01072c7401fa6d5a105147401e1f95b18b1c7401cb2aea185147401b483721072c74019ec86a28d2c740189d68f2cd4c7401775ed3105147401639af71051474015358ea145147401415d8410b34740132441a1071c740121bc8f10514740114ab8130d1c7401067cf414b1c7301f3fc27 0x5cd6993cad89ec00000000000000000000002c80dccffffffffffffffffffffffffffffe 0x1ba5e16cdd17b00000000000000000000000001849499ffffffffffffffffffffffffffffffe = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 16000000 in
private theorem ch_7 : verifyChunk 100 0x1474c8201382ff13072c8201292cea1073482011a841f10d1c82010bed6510d1c8101fe3ae311f1c8101e4781f1072c8101ccdaed105148101b4ed1e10b1c8101a048d41051481018d17da1072c810179802310b2c810166d38d1474481015442771471c81014298d8105148101347a5d1072c810124c0a61072c8101168ad624d1c810108998f1072c8001f84fcf105148001df7f0f1071c8001c438251072c8001b0cfc41071c80019c5157247448001885cf614514800174423518514800162c1ef1074c800150db191072c800140620210d1c80013027e310514800121ed46185148001124ed610514800105e371185147f01f22f9810b1c7f01da3e72145147f01c27c62145147f01ac289a185147f01976a6d10d2c7f018399d2185147f016f8fe3105147f015b86652c5147f014d4adc105147f013cab5a10b2c7f012bbb9f10b347f011e6fbc105147f01100fbe145147f01031ba610b2c7e01eb0220145147e01d3e37d1071c7e01bd1edc10b1c7e01a6152f1111c7e01912750145147e017d66b524b347e016b6b9b1171c7e0159d7e6145147e0148364810d2c7e01383447105147e0126a5eb185147e0118c066105147e010923e018d347e00fead12145147d01e2bf1910b447d01c88f7e1072c7d01b78008185147d01a0da63145147d018ddaa814b1c7d017a0dcc10d447d01678201145147d0155d01d245147d014545fe105147d01353d8f105147d01259411105147d0117938410b347d0109dbb01872c7c01f9748b105147c01e0beec1472c7c01c88777105147c01b220e610b2c7c019bb9d11071c7c01890c91105147c0174f9ff1871c7c016318c9105147c01513bff1511c7c0140d2d7105147c0131446c185147c01224697105147c01138300105147c010650b810b1c7b01f355b010d2c7b01da7db01471c7b01bfbc8230b1c7b01ad479b18d2c7b019815881071c7b01845683145147b01704b8b1075c7b015e7b43145147b014dfcbb105147b013d8318105147b012dcf3114d347b011dc355105147b011092cc 0x1ba5e16cdd17b00000000000000000000000001849499ffffffffffffffffffffffffffffffe 0xa09c505ce0deec00000000000000000000000000ea23f4bfffffffffffffffffffffffffffffffe = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 16000000 in
private theorem ch_8 : verifyChunk 100 0x105148705e0968f18514870596a2281051487054e4fb41051487050d0f8b1872c8704caca39305148704919ced14514870456d7521051487041ff6a61871c8607db01c610d1c8607788dde1871c86071831192c5148606c10b2c1571c86066b61d71451486061aa06110d1c8605c98c5e18514860585179e18d1c86053fe4f9105148604fd4e721071c8604bdb8d01071c8604835a8c1051486044a513c18b1c860414d535105148507c2ef621051485076194c9105148507012be8145148506abd3a518514850657785f105148506069e08145148505bb96ba10514850573ac8d11d1c85052ee4c41871c8504ee78d010d448504b087461511c85047344bc1051485043ad9091073485040660fe1471c8601ea2f35145148601d1d105105148601bb54ca1171c8601a42f441071c86018c56b71051486017c8f5614b3486016ab8811451486015719e21871c860147949610514860137651114514860125c388105148601195f991451486010b94f41071c8501fd756d105148501e4a6d01511c8501cb1b9015f1c8501b4796c1451485019f2e5c1451485018bdf3c105148501781b9b185148501655687105148501516af51051485013e53891051485013426751071c850122e6822471c8501158da2105148501089bcc185148401f74d0b145148401decca91874c8401c53f3b1072c8401afd48910b1c84019913cf10b5c84018790231051484017458c918b1c8401620dad185148401506ac71071c84013f10dc1071c84012f979218514840120a3e61051484011301a01051484010508ac185148301f198762511c8301d6e6c3145148301c0a1f81071c8301a9cd3710514830196e5ed10734830182c72810b1c83016fd3c51051483015d1c4b1051483014b96e21071c83013be7a41051483012c8d6010d1c83011d7e401051483010f27fc1071c830100f47d145148201ea3bbe153748201d36791105148201ba56741871c8201a593892451482018e01b41074c82017e34971051482016af20f14b1c820158713a1071c8201483568 0xa09c505ce0deec00000000000000000000000000ea23f4bfffffffffffffffffffffffffffffffe 0x3a4a69e0d8108bb0000000000000000000000000008d0e1d67ffffffffffffffffffffffffffffffffe = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 16000000 in
private theorem ch_9 : verifyChunk 100 0x105148e070fbd67145148e06ba52871072c8e06630136145148e0613806510d348e05c70646105148e05801c7124b448e0539f5ee307448e04f8e23e18d2c8e04ba5a37107348e047d88ff2511c8e044649531531c8e0410a9421474c8d07b9d95b145148d0759fb88185148d06faae941111c8d06a188981871c8d064f988f185148d0602729c1474c8d05b3dc7914b1c8d056f220a105148d0527cdb8105148d04e9934a113348d04ab622018b1c8d04710e18285148d04368db8145148d04045064185148c07a16a70107348c074309111471c8c06e777271872c8c0691570c105148c063a7fd71071c8c05effb8c1071c8c05a3c217105148c055d95cc10b1c8c0518f371145148c04d9d12e107348c049c8ef81072c8c0462aaa824b1c8c042bf42c145148b07edb10b10d348b078aa5cd1471c8b072b61081471c8b06d06aaf1471c8b067ccc5b10d1c8b0629723b285148b05dc8da1105148b059254202472c8b054b25b7145148b0508867d105148b04cbd5ca2972c8b048e5cd41071c8b0452ca57185148b041e36d110b1c8a07d3b08810b1c8a07747dbb105148a0713292a105148a06bc8971185148a066868d7105148a0616c7341471c8a05c850e118b348a05826db5105148a053d2ac9105148a04fb194f3c5148a04bb9752105148a047ce92b185148a044679401111c8a0412a48b105148907bef6191474489075c2aa410b34890701412018d2c8906a885fd10514890653bd0010514890604a55d105148905b7dcd214b448905709cc52851489052cc1151072c8904e8bd371071c8904a7ae9124b34890472349b1474489043a1e263877c890403da28105148807a7103810734880744a9ce105148806eaa26d105148806912a581471c880640329b1071c8805f01b2b185148805a81fcf10b1c88055f81dd1451488051d0b2418d4c8804dccfb81051488049eebbd151348804651a5924b4c88042cb72c105148707f234d81472c87078fbeb91131c87072f91c42c5148706d4872c1471c87068043541451487062d9462 0x3a4a69e0d8108bb0000000000000000000000000008d0e1d67ffffffffffffffffffffffffffffffffe 0x15095f2c959ec3ac000000000000000000000000000054bce0d3ffffffffffffffffffffffffffffffffffe = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 16000000 in
private theorem ch_10 : verifyChunk 100 0x1071c960440b0561051496040c58af1071c9507b1694c18514950751a6e51871c9506f655f32c51495069c551a1071c95064bda0b105149505fb9b701115c9505aea1c824514950565cc3010d1c9505259bad145149504e260e31071c9504a5c9c31051495046c8eae10514950433dd431871c9503fea6663051494079b2b2e1474494073644241072c9406e0b8f12871c94068976c714d1c9406374af01074c9405e994f91051494059d385d10514940559220d14514940511189b105149404d3523610514940498ae1a18d1c94045e7f0f1474c9404250fe5105149307e7d85810514930782340d10d1c9307221e81105149306cc00f21114493067556dd15134930624a9b810b5c9305d7a8ca1051493058dc5ea1111c930546fd9318b1c93050248fb105149304c5eb0b10b1c93048946f910514930451572d1872c93041ab702385149207cefda81051492076c4c1711d1c92070de975145149206b66fe11472c9206612b901051492060df06914b1c9205c5d3d91451492057a196610514920538176e1072c9204f4839738b1c9204b80de01071c92047b262314514920443bc5024d7492040e0796385149107b3540d1111c9107515764105149106f9bd541051491069d2ddc1071c91064ed3be105149105ff35f514b1c9105b40d662451491056b5cdb1072c910527dcd81071c9104e6644210d1c9104a82c5e145149104693e4d105149104352d5114514910402310d5051490079e32151051490073fdc5610d1c9006e1366410b3490068cc6a11472c90063b3b881071c9005e7067b105149005a27cdc1051490055a9390145149005170279145149004d7e27414514900499db1e1874490045fa3a81531c9004290e38145148f07ebc8c82c5148f0786993f105148f0727a58d107348f06cf7d8e14b2c8f0673de7a105148f062653c3105148f05d7cf87105148f058f3623151448f0549978d245148f05082e8a105148f04c6a9bf105148f048d03cc2cb1c8f0453a0bc18b4c8f041ccae71111c8e07d15b6c1472c8e07707a9f 0x15095f2c959ec3ac000000000000000000000000000054bce0d3ffffffffffffffffffffffffffffffffffe 0x7a13887a1ef303000000000000000000000000000000033084407ffffffffffffffffffffffffffffffffffffe = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 16000000 in
private theorem ch_11 : verifyChunk 100 0x10d1c9d051ec008147449d04deb936145149d04a0385810d1c9d04671f571871c9d042f9f23245149c07f8864310d449c0792dd38145149c0734279910d449c06d950571071c9c06841ae210d1c9c062c5d9810b1c9c05e3094a145149c05998334105149c054d61521071c9c050c730d105149c04d0600d145149c0493497510d449c045a844f1071c9c041f2413105149b07df43461871c9b077bb568185149b071e497a1871c9b06c4b467105149b066fd7cd1071c9b061eab801111c9b05cf196c105149b0588eae81071c9b054173ff1071c9b0501128d245149b04b97182305149b0485b27f105149b044c8405105149b04166a00185149a07c4b01e1471c9a07653eeb105149a0707a90b145149a06ae8b3710d1c9a065c385b105149a06087d501072c9a05bedf70185149a05751dad145149a052c9191145149a04f0dc69145149a04b33a35145149a0476ebf2145149a043a0d18107349a0408ff30145149907aea6012471c99074de1f6185149906ed47e51851499069aded310514990646863a145149905f5a55d2c71c9905ad50ed145149905668e541471c990523013b145149904e15f861112c9904a3fa1c10b5c990469a07e2471c99042fd4cf145149807fab8001051498079537051071c980737fd55185149806da7e9c1871c980686be28107349806331b92185149805e65ffb1051498059b85351851498055661ad10b2c980512ece2105149804d2f9df1472c980493349d2471c98045b2107105149804221c2d1511c9707e049421051497077f4fe010514970721f64c18b2c9706c7c28810514970673498518514970620599b14b1c9705d4b83614b1c97058ba8d01051497054339b21471c9705036aa6105149704c0247318514970485d27d10b1c970449d52314b4497041593b2247349607cb3d771451496076833e81473496070bc181105149606b3cbfb14734960659951f14b1c96060e41cd105149605c2a4ce10514960578dae224b1c9605353d2e1471c9604f2d0b0105149604b3ddc310514960479810f 0x7a13887a1ef303000000000000000000000000000000033084407ffffffffffffffffffffffffffffffffffffe 0x2c3d242d3e406c0000000000000000000000000000000001eb8802fffffffffffffffffffffffffffffffffffffffe = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 16000000 in
private theorem ch_12 : verifyChunk 100 0x14514a4062bc8891071ca405d8ce3a2cd1ca4059354ae28514a4054e488814514a40502103a14d44a404c7e6c51072ca4048f1d1310514a40455b28110734a4041ddc5c18b34a307d4b4dd10514a30772b5be24514a30715d40710d74a306b9d36714514a306680ceb15334a30616b3c130514a305c9a9b110d1ca30581f73b10514a3053c431411144a304faa56010d2ca304ba42b310514a30481cce110734a3044804231871ca3041283481471ca207bad5f410514a2075cdffc14514a207011cad1171ca206a8c3a114774a20652282f14514a20604e84810514a205b908a614514a2056f275410514a2052c34d014514a204ec454110514a204ae2b621872ca20472fec110d34a2043af5bc38514a20405190510514a107a7ede31071ca1074725f518514a106ec25b310514a106907d121071ca1063fedef10514a105f1a18d14514a105a84d3a14514a1055e7b9210744a1051c566f10d2ca104dc60282871ca1049fd60810b44a10465d7911871ca1042df60a10d2ca007ef03a110514a0078e952110514a0073045fc14b1ca006d62fa310514a006744c8528514a0062ed0f610514a005db36f31071ca005965ff510514a0054e308210744a0050dde322474ca004cdcc9814514a004911cea24514a00457abdb18d4ca00421db681111c9f07dbdfe218d1c9f07777b5b107349f0717fb8b2c5149f06bc7b0f1471c9f066c3bb1105149f0618f44e145149f05c7be4e1071c9f0582e6dc145149f054086a9105149f04f7c72a105149f04bfd301305149f04840fb51071c9f044b13ed145149f0410db8514d1c9e07c24bb82472c9e0761afc41072c9e0704504538b2c9e06a7c1cc3d12c9e065311e51472c9e06090852145149e05bc9b1a105149e05748a37105149e052ee34c1071c9e04eeb908105149e04affc0d1111c9e04755d1f105149e043cc0c1105149e04075152105149d07abc0991075c9d074b42d4105149d06ebc370105149d0697ad2b1872c9d0644dcce285149d05f5a5b21111c9d05aba66715d7c9d0564366f 0x2c3d242d3e406c0000000000000000000000000000000001eb8802fffffffffffffffffffffffffffffffffffffffe 0x1010cfef7ff5ae2c0000000000000000000000000000000001283599affffffffffffffffffffffffffffffffffffffffe = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 16000000 in
private theorem ch_13 : verifyChunk 100 0x1071cab076c075314514ab0710861410514ab06b6921c1471cab0661463914514ab0612289414b44ab05c5a67f2c514ab0579a95710b74ab0535642a10514ab04f21ef614514ab04b715221472cab047bf8dc14b34ab043fcd5d14514ab040e608011144aa07b6dd6e10514aa07552fa514514aa06fa9a8624514aa069dea7f1072caa064d7c3f18514aa05f92f6210514aa05b2812510514aa0569fec810b1caa0527b31110b5caa04e40a9e24514aa04a8872f1471caa046d657e14514aa0436791e10514aa04028d2f1571ca9079ff1cb1471ca9073ff5c310514a906e4472618514a9068dcaf41871ca90638c79510514a905ec717224d1ca905a286041871ca9055b3cd114514a90518687318d2ca904d52b691874ca90498824014514a904611b4b10d2ca90421998210d1ca807eb30d71871ca8078087d228514a80722be5f1071ca806cf537214d34a80675706e10514a806278f1c18514a805da70e211d1ca80590d9811112ca8054a5a1a10514a80506730530b1ca804c7fa9310514a8048c716d1071ca8044e8cbc14d1ca8041d846910734a707ceefc61911ca70771840d10734a70712ed7128514a706b9d5b71111ca70662de6810d34a70612231510514a705c8f74610d1ca70580829310514a7053b014814d1ca704f955d414514a704b39dd41872ca7047b05b710d44a70446bd9d10514a70410775310514a607bb714d14514a6075ac71c10514a606fa8e831874ca606a63fbe1111ca60651b7a514514a60603226010b1ca605b1c6911471ca6056f186e18514a60527706210514a604e8eba810514a604ac24ac14514a6047180bd10d1ca604386fef10514a603fed2931071ca507a0a33714514a5073f84ce10744a506e4696f2cd5ca506917d951471ca5063d901d1072ca505f0707b10514a505a0f1ca1072ca50553afc014514a5051a879314514a504d920ff1131ca5049e12cd1871ca5046341bb18b1ca5042bca7e10514a407ed945928514a4078ab59114b1ca4072cd81210d4ca406d323bc1071ca4067c97f4 0x1010cfef7ff5ae2c0000000000000000000000000000000001283599affffffffffffffffffffffffffffffffffffffffe 0x5cf51a76e806493000000000000000000000000000000000000b220afc7fffffffffffffffffffffffffffffffffffffffffe = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 16000000 in
private theorem ch_14 : verifyChunk 100 0x14d1cb3046e0bcd14514b3043d7c5314d1cb30408d5af14514b207ae4f7210514b2074f486a18744b206f2205514514b20699280a14514b206449f791475cb205f905a618514b205ae8caf1871cb20566d91514d1cb20521aa611111cb204dce7281071cb204a3998724514b20466a3e114514b2042825e910514b107fc34d41471cb107921fe210d34b10736b49f10514b106dc0fbb10b4cb10682e71c10514b10635b96d10b44b105e69eb110514b1059d612c10514b10553ec3618514b10511469c14b2cb104cfbfda18514b10492125514514b1045d53671071cb1042590871071cb007e44f0110514b0077e816818514b0072190ed10514b006c6e37d10514b0067242501872cb006224c3619144b005d1a2e010514b00588711b24514b00546630c1871cb004fe2e3818514b004c45f6010514b004879fee10d1cb0044a66c81871cb0040f976414744af07cba9921471caf0768c2872cb1caf070c43c710514af06ad148010d1caf065f07c51071caf0604f97410514af05c1d6aa14514af057aad5214514af0535d0ec10514af04f47d7c1071caf04b5b4d710514af0478f8eb10514af044211141071caf04092e1f14b1cae07b195431071cae0750e7611471cae06f513af1871cae069da06618514ae064c5d7210514ae05fce5f310514ae05af236328734ae0567657e10514ae0524f6e314d44ae04e3db5010da4ae04a6496b10514ae046d170814514ae0430a88110514ae04007bd91871cad0796d99718d1cad073b00e524514ad06d8925010514ad0686844710514ad0637be2514514ad05e94c4518514ad059c041c14734ad0556e7f814514ad05136c6010514ad04d0052e14514ad0494c4a02871cad045ba4471071cad0427139914b1cac07e746e814774ac0784d88714514ac0725728014514ac06cc3b2014514ac0672575411344ac061be00310514ac05d05c331532cac0587d9d014514ac0547cb0710514ac05039f901071cac04c310b915144ac048af44a14514ac0450804f1511cac0412008f10514ab07d005ac 0x5cf51a76e806493000000000000000000000000000000000000b220afc7fffffffffffffffffffffffffffffffffffffffffe 0x211d732d753fa53000000000000000000000000000000000000006a511b37fffffffffffffffffffffffffffffffffffffffffffe = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 16000000 in
private theorem ch_15 : verifyChunk 100 0x18d1cba056164ad10514ba0519784510514ba04d9ac3810514ba04a0b4d710514ba046652241071cba042c65b510514b907f298cf10514b9078e870918744b90727924e1071cb906d6e6af1077cb9068106901072cb9062e5a5d10514b905dc2b1e1471cb90596958310514b9055084e72cd5cb9050a553710514b904ca039014514b9049157de1071cb90455e43a1071cb9041a685b18514b807dc0c7514774b8077904e414d2cb8071b74691531cb806c236381171cb8066c963d10514b8061aad6018b1cb805cd7f3a1471cb80585c93314514b8053ecacf10b1cb804f7abe914514b804bdbe0d10514b804844b3738514b8044a44141071cb80414bfff1471cb707c0b68b14514b7075fb6b710514b70705979010514b706ab85661472cb706584e5d1111cb70607e51210514b705b8113d1471cb705716a4710774b7052fc38010514b704eeae4c1471cb704b17cd710d1cb704747cec10514b7043c3e971071cb7040530a310514b607aa7e8824514b607494a8710b34b606eddcbb10514b60693f61e10514b60645571618774b605f6867810514b605a1caba10514b60564976c18514b6051d502324514b604de72fe18774b6049e3e511071cb604688a951071cb6042d042f18514b507f6ee6614d44b507916e8a1471cb50734d6de10514b506d5de9d18b1cb50682854710d1cb50631ff5f24514b505e3d6cf1471cb5059a8b7518744b50552e30b19734b5050f7b0c1074cb504d01c2d10514b50492c85324b1cb50459c76c10514b5041d350c10514b407dfbb401071cb4077bdfa214b2cb4071dc0931474cb406c59e5e14514b4066fa11714b1cb4061f55a810514b405d2559714514b4058774dc10514b40541b8611071cb404fc28fe14514b404bdc8f81471cb40486057010514b4044a846f1474cb4041293012871cb307c7ec8a14514b30762d92314514b30709584410514b306afb8c018514b30659223a10514b3060af2c718514b305b69b6410514b30577089124b44b305336afd14b1cb304f1627f14514b304aed7b3 0x211d732d753fa53000000000000000000000000000000000000006a511b37fffffffffffffffffffffffffffffffffffffffffffe 0xc3682663aee324c0000000000000000000000000000000000000004090b81bfffffffffffffffffffffffffffffffffffffffffffffe = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 16000000 in
private theorem ch_16 : verifyChunk 100 0x14514c10678894b1071cc1062935d238514c105daf4a110734c105907f7710514c1054c223a14514c1050787bf14514c104c82d901071cc10484e9ce24514c1045461bc14514c10417365710514c007caa5b610b4cc00772049b39334c00712edf81971cc006ba349724d1cc00666f05c1872cc0060cb56a11d1cc005c82ea91071cc0057edf9710b2cc00538d41610734c004f71b6b10514c004b8a69310514c0047daa2018514c0043e8a161571cc0040bd35410514bf07b8906610514bf0759b4011171cbf06fe5fe61071cbf06a63fe114b44bf064a977c1875cbf060356a014514bf05b6156810514bf0568a44f10514bf0527fe361471cbf04e877a51471cbf04aae25514514bf0471a45b1071cbf04376e791072cbf03fe4f9018b1cbe07a2100510d5cbe0743f38510d1cbe06e153ba1071cbe0692061b10514be063f4ecf10514be05efaf0a18514be05a3332318514be055a626024744be051b986a14b1cbe04db0eee10514be049d880228514be0460b40914514be0420b42624514bd07f009fc1071cbd078a6a361071cbd07286fca24744bd06c7bb5d1074cbd067d2dd614b1cbd0621a97a24514bd05dafa0a18d1cbd0593b62e10b1cbd05487d1210734bd050becda2472cbd04c9e34e24514bd048c93481071cbd044aa4a310d2cbd041bb83c10b1cbc07d333012474cbc077544d510b2cbc0715aa611911cbc06b1b7271872cbc06683fa21071cbc0614c8d618514bc05cb5d5a1072cbc058179af2c514bc053dce6818514bc04f81a8f1472cbc04bb756114514bc047d010110514bc0445090910514bc0410e20f10d1cbb07bef5531071cbb075a57ab14514bb06ff6ff024514bb06a7355b10514bb0651eb9b18b34bb0602be7010514bb05b5456b10d1cbb0571eea910514bb052e13e810514bb04eca02f18514bb04aaed061512cbb046fe6f01512cbb043b5c0018d34bb0405ba911071cba07a8b9f514514ba07459f3614514ba06eb92c01071cba0695965f11f1cba063cb0211472cba05f3f22d1071cba05a7d81b 0xc3682663aee324c0000000000000000000000000000000000000004090b81bfffffffffffffffffffffffffffffffffffffffffffffe 0x46a8a1dea74b3430000000000000000000000000000000000000000026d337c1fffffffffffffffffffffffffffffffffffffffffffffffe = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 16000000 in
private theorem ch_17 : verifyChunk 100 0x107a4c807c81ed518514c807660e761072cc8070bf49418d1cc806b4676510744c8065e0b3618514c8060fb91410514c805c3add510d34c8057189281471cc805357a141071cc804f2f53610514c804b5486d14514c80478dbee10514c8043b110610514c80408f5591071cc707b4811324514c707500acd3071cc706f5ee1514514c7069f286110514c7064bffb514514c705fc388110514c705a9b19210514c70562a2a210d1cc70524d14b10b44c704dd3b2e1071cc704a3ed9c1071cc7046cdb9510514c7043279d914514c703ff86af10514c60798710714d1cc6073cfee010514c606d917ee10514c60689e29b1871cc60639524b1871cc605e4cf8228514c6059f693728b34c60558b97a14514c60514bca11511cc604d637e814514c604937a2e14d1cc60458e9961471cc60424054610514c507e533b010514c50778f00110514c50726a03a1071cc506c9908b10b1cc50675ae0d10514c50622584b14514c505d877fd14514c5058d104224514c50548b1542471cc5050445a224b34c504c721132471cc5048537261132cc50444ed5114514c5041ae1ee3c514c407cfafca18774c4076d9f2d1a51cc4070eaa7710b2cc406b5b3cc10514c40662881f1472cc4061058b410514c405c47b2a14b44c4057b9cc424514c40538477c14514c404f5953a10514c404b453f918514c4047cbb6a10b1cc4044329cb1071cc4040e9c0110d4cc307b7b82e10734c30753576c18d34c306fa58421071cc3069a7fe910514c3064e2beb1471cc305feee2614514c305b313091472cc3056cd94110d34c3052893991472cc304e2780f10514c304a9a4731651cc3046f88952471cc30435f4b314734c303fbed4f10d1cc20799bbee24514c20740c07418d1cc206e0f6cc10514c2068e411524514c2063bf2d914d2cc205ec064910734c20598844714514c2055affae24514c20512c5bd10d1cc204cd3ff814514c20492e14038514c20453120e5074cc2042955a010b44c107eae56414514c10780fb7a1471cc10728941410d1cc106c993d8 0x46a8a1dea74b3430000000000000000000000000000000000000000026d337c1fffffffffffffffffffffffffffffffffffffffffffffffe 0x198bf56e80ca540c00000000000000000000000000000000000000000017585c7efffffffffffffffffffffffffffffffffffffffffffffffffe = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 16000000 in
private theorem ch_18 : verifyChunk 100 0x24514d00476a2891874cd00436ea4414514d00408c59310d1ccf07aae65d15134cf0748d5ad1111ccf06e591321475ccf068803dc10514cf0641f4701071ccf05f6007c1112ccf05a95a5110514cf05647e2e10514cf051f0cdb10514cf04df89fd1072ccf04a2261010514cf04626edc1471ccf0430494b18514ce07f7c1e818514ce07938b1014514ce072e2b1710514ce06d91fdc14514ce0681d3da10734ce062da11c1112cce05defb1110d34ce0599bb9110514ce0553114f14514ce050b4e193071cce04c1813110514ce0491ec5914d34ce0458115110514ce0423ad023872ccd07ddda7c10514cd077d4efd18514cd071bd4a210514cd06c5c47210514cd066f7a3614b44cd061e5ea01471ccd05d185b214514cd05897fb310514cd054329be24d1ccd0500290e10734cd04c2ad6d10514cd0480ffa11071ccd044e147b2651ccd0413651f1871ccc07c7e63b10514cc0766fe8a10514cc07096c7a1071ccc06a9ca941071ccc065bdc7110514cc0605ce951111ccc05bcebcf10514cc057479ae1871ccc052b393214514cc04f20b311931ccc04b4133410514cc04786ccc1071ccc043b0d4510514cc040ae1fc1072ccb07a82ec724514cb07500f8210514cb06f25d0b10514cb069c48df1074ccb0643ec9210514cb05f830e714d1ccb05abdf0b18d1ccb0566bd1314514cb051b532010514cb04df3bab14514cb04a1133a10514cb046440db1072ccb04322d2410514ca07fb102324514ca0793c4c71071cca0735932110514ca06deaf8314514ca067d014810514ca0635d52510d34ca05e6828710514ca0598efa310514ca055122f410b44ca05056afe10734ca04d1818f14d1cca04951fbf18514ca0455916e1471cca0416723718514c907e4941914514c90780cd5d18514c9072378ce1074cc9070c78b514b44c906a9646e10514c9066c7e1c1072cc90620707d14514c905d2c0ba28b34c905897b7d14d1cc90541c52610514c904ffe89314734c904bf5dcf14514c90481354d10b2cc9044f628b24b1cc90419dc06 0x198bf56e80ca540c00000000000000000000000000000000000000000017585c7efffffffffffffffffffffffffffffffffffffffffffffffffe 0x867962051051e2c000000000000000000000000000000000000000000000d63e79afffffffffffffffffffffffffffffffffffffffffffffffffffe = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 16000000 in
private theorem ch_19 : verifyChunk 100 0x2c514d704d4aaa614514d70499e68c10514d7045ee5b910514d7042584ea38514d607f1646f14b5cd60784c0041071cd6072b23eb24514d606cdd9dd10514d6067d3bc210514d6062c318210514d605de90f818514d6058f8f7618734d6054881a41471cd6050b284018514d604c89a791071cd6048d3aed10514d60454b0b418514d6041accdc1475cd507d8769f10514d507730dd514514d50715967818514d506bc41b814514d50667c08e14514d5060fab6a10514d505cc776910d1cd5058349651171cd5053cbec314514d504fcd6b210514d504bac0fb14514d50479dd6119d2cd5044696c910514d5040fa4be10514d407beb88c24514d4075c8cbb14514d40702176818514d406a05b2210514d4065643f710d1cd40601ab751472cd405ba98fc14b2cd4057216a918514d4052dbbdb14514d404e648eb10514d404ae0f9910514d4046ed96e2474cd40438061314514d404019b2e11d1cd3078e9f2f18d1cd30747580410514d306ecb2c510514d30693ee9715f1cd3063ce5f010514d305f471a010744d305a67b381071cd30560063a14514d30515bfe138b34d304cceab210514d304a027b81511cd30466b6c014734d3042eeff610b2cd207f254ed10514d2078e836810d1cd2072c4c3a18514d206d6399810514d20680c8e128514d20629811c1472cd205e11c3e10514d20593f3a910514d2055113771472cd2050d84f524514d204cd21d91071cd204be56d711134d2047ac3cc10514d20453fd8b1072cd2042278fc14514d107dc3c2e14514d107747eae14744d10719758314514d106c254183874cd10665d4062c71cd1061cf96b1071cd105cfbbec10514d1057e2dfc18514d1053e31d91071cd104f6e3991472cd104beaee314514d1047bbca339134d10443048c10514d1040f5eb910b44d007c343c418514d007613f1324d2cd006fdf4c018514d006ab382b1471cd0065912f724514d005ffdb571474cd005b47cab10514d00575598c2871cd0052e66bb18514d004ef9f4f1071cd004dcbff014b1cd0049c266b 0x867962051051e2c000000000000000000000000000000000000000000000d63e79afffffffffffffffffffffffffffffffffffffffffffffffffffe 0x27612073ea8024c0000000000000000000000000000000000000000000000073efff8fffffffffffffffffffffffffffffffffffffffffffffffffffffe = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 16000000 in
private theorem ch_20 : verifyChunk 100 0x18b1cde0541455110514de0505defc18514de04c8021c10514de048a445e10514de04776bef14514de0445fbf024b1cde041aaf6410514dd07d0ef1310d1cdd0764b5661872cdd070ed1aa14514dd06b823da14b1cdd06573edc10514dd061206fd14514dd05c3477a10b2cdd057d3dc210514dd0530315110514dd04f392cd14514dd04b5eb7118514dd047bccb118514dd044386da14b44dd040df5211071cdc07b6541b14514dc07565b9d10734dc06fabe6d1511cdc069cf4fe10514dc064cf7f714514dc05fb07d01071cdc05ad3f9f10514dc056d1f2910514dc052946d71071cdc04e6091114d1cdc04a9573c18d1cdc046c5e311112cdc0437401614514dc0403207f10514db07a1675b10734db074076f628d44db06e0397b1112cdb068f6e1f2c514db0634ea9610514db05ec07132871cdb05a07bb62471cdb055cab2a10514db0518106b10514db04d0618f10514db04c5857610ba4db0484ad6f10514db046234a810514db042a97461511cda07ec1c861077cda078422f218d44da0718249e10514da06c8bb0110514da067049cb14744da06289d751472cda05db53ee10514da059146b81071cda0546e1321071cda04ff38d214514da04c938a81517cda0486c7b218b2cda044e6f7510b1cda041b95be28514d907d49f4b10d1cd9076cd1d810514d90700ee7610514d906bb81d310b4cd906649d842871cd906166cbd18514d905c983f11871cd90580568810774d9053b5c4f24514d904f940f614514d904b5318b14514d9047dec4410514d90443cbc22c514d9040e212010514d807ba340110734d8075456671531cd806fde03914d1cd806a75df914514d8064fd34110514d805fbdc9b14514d805b84c8d14514d8056ff8a714514d8052b568910514d804e90ff910744d804a9db9910514d804710ed214514d8043900f510d1cd804040d8614b34d70798f52e18514d707454c3c10d1cd706e7352d14514d706913c0614514d70631271718514d705ec559c10514d705a3d1371872cd70555852f10b1cd70518e237 0x27612073ea8024c0000000000000000000000000000000000000000000000073efff8fffffffffffffffffffffffffffffffffffffffffffffffffffffe 0xba661bb355a87ec0000000000000000000000000000000000000000000000003f0f3fcbffffffffffffffffffffffffffffffffffffffffffffffffffffffe = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 16000000 in
private theorem ch_21 : verifyChunk 100 0x10514e5060dbaa310514e505ba341914514e5056d0e551071ce5052353bb14514e504dd535a14734e504b2658e1471ce5046e538f1471ce50437fa831471ce503fb34bd1472ce407b1058811344e4074ff3ba10734e406f1d45b1871ce40699429610514e406488ed310514e405f5839b2cb1ce405ae2a681531ce405677c1710734e405228a7b1071ce404e12ea514514e404a25c1210514e404661dba10514e40433b78010514e307ed19d010d2ce3078f174d18d1ce30739e7cd10514e306df3c9e10514e30684123d10514e30631eeef24514e305e425701871ce3059c2cf518514e30555b0a138734e3050f8be214514e304d1042d14514e3048eb34d24514e30456961610d1ce3041bbb9d10514e207e546ad14514e2077f907910514e20711f42410514e206c26a2b10514e2066f76d11912ce206212fae24514e205d2416310514e20583c51f10514e205443d8c10d5ce205008eb710744e204be6b3b30514e204897be614514e2045080a710514e20419eede2471ce107bcc0e924d1ce107655b4210514e10707f27a10514e106b0df4410514e10653d4fc18514e10609ae401071ce105c3ce4a10514e10576a4971131ce1053392581071ce104f37dc610514e104b63f3610b34e10477656028514e10440faf510514e10429dcc61871ce103f1ebd314514e007aded5914b34e0074642f710b1ce006f170921471ce0069db4a728514e00648e63014d1ce005f24c4818514e005b22f2e10514e00565564518514e0052047cb18514e004e52aa62511ce004a565782cb1ce00466ca341471ce00433da0c24514e003fe934d24744df079c1b0a14514df073d716514514df06d825262c514df0679ada718514df062de84a10514df05e9da7e14514df05976dca1131cdf0558985014514df0511b76b10514df04d3fe6c1111cdf049a201e14514df045ea5ef10514df0421e58d14744de07e9ba7718514de0784d23c10514de0726a8e71072cde06c4d9a110d44de0677e69114514de0623b01114514de05d81c3c1071cde058c1f95 0xba661bb355a87ec0000000000000000000000000000000000000000000000003f0f3fcbffffffffffffffffffffffffffffffffffffffffffffffffffffffe 0x3dd741770cc26330000000000000000000000000000000000000000000000000024525fd1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffe = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 16000000 in
private theorem ch_22 : verifyChunk 100 0x14b44e93a4b77c614514e9376db46d1131ce934b4094a10d34e9321e062210514e92fa7196810514e92d4cb5e714514e92b16b34f12534e928f2eac71071ce926dde8db1071ce9250a3f6424b44e92334a2741471ce92175e07910514e83fb3a61c24514e83c86ceb510514e839962fb118514e836c243a610d2ce83411b9c424514e8317cfae410514e82f15d8b110514e82cbd319010514e82a90cb2f10514e82878a9ac10514e82678c50b10d1ce82494c8ab14514e822ccd14f1535ce821157d4c14514e73eebc3a018734e73bd4964018734e738db7b2a10514e736114dc21872ce7336b736b2871ce730eba76410514e72e8338c21071ce72c33cf5810514e72a0c12001072ce727fc478a10514e72607197014b1ce7242538511071ce72262007628514e720ac7b9110514e63e2cad7828744e63b0c45dc1071ce6382712fc14b44e63572b53410514e632d4ca0a2af1ce6304aaba710d1ce62df26ae314774e62bb391352c514e6298d94f410d2ce6277d0f0124514e6258d853f10b4ce623b8cd9c18514e621f2550910774e6204a176f1471ce807a8637918d34e8074c0ba11471ce806ee210814514e8069783da1071ce8064684f22871ce805ed03b41471ce805a405ab14514e805602ff81471ce8051807b83c71ce804cfce6c1871ce8049e54631471ce80465897118514e8042e740010514e707f5134710514e7078b505110514e707363db91474ce706dab97e1511ce70680578610514e7063139e618d74e705e1d24610514e70594ac521471ce7054e46751071ce7050e354410b2ce704d047c014514e70491722214514e70454a93710514e70420a77c1071ce607e1d52d10514e6077b191d10b1ce6071d9acd18b2ce606c4db7710514e60670613618514e6061e3abe10514e605d2efbe10744e60580a42128514e60533bab610b4ce604f81bf610514e604be47f91071ce60482542f10514e6044d13d61074ce604169ae62472ce507c0b30210514e50766c57a18514e5070a08cb24734e506af0d2411744e50655854c 0x3dd741770cc26330000000000000000000000000000000000000000000000000024525fd1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffe 0x16669a60a2b7142cc0000000000000000000000000000000000000000000000000015dc4cea3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffe = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 16000000 in
private theorem ch_23 : verifyChunk 100 0x1072cf1231424631871cf1215c491614514f03f70dbac14514f03c3fa26a14744f0395247b411334f0368cb02810734f033dc4b2210d1cf03150ba5510514f02ee540f710734f02c96c61218b1cf02a65ff2f14514f0284fef3014514f0265438d510b2cf02458b84310514f022aa89822471cf020f2326510d2cef3eb00e5314514ef3b90702a10b1cef38aa68eb18d1cef35e35d7010514ef3339442e1911cef30b9bf6010514ef2e534d1018514ef2c05122d18744ef29e50bef24514ef27d4681124734ef25df25e414514ef2404c83914d1cef2239637d14734ef208df58410b2cee3debc8d110514ee3ae356991471cee37fbee5610514ee3536d0ef10514ee32a1860914744ee301d75ce2475cee2dc7055614514ee2b86895010514ee295f710a10514ee275366371874cee256c8ae314514ee2395c38c10514ee21b321c728514ee202a8e2614514ed3d2ec25c10b4ced3a2b498310d1ced3750e40210514ed348ecbec10514ed32026dd914514ed2f88ebc314b1ced2d37381d10d44ed2afee30c14744ed28df660f2472ced26ddd9db10514ed24f6390918514ed2326088e2c514ed216b41b211d34ec3f8fcb6a14b4cec3c73fd9310514ec396381fb10514ec36a5a9e914b2cec33f57e4414514ec3160d1ca24d1cec2ef7a65114514ec2cab3bac24514ec2a72c2bf2c514ec284e83de10514ec2668c96c24d2cec248099bc18514ec22b7f6302c71cec210689c210514eb3ecf815e1912ceb3bb2dd7a10514eb38c9df2a10b1ceb35ff78c510514eb335950fc14b44eb30ce497b1071ceb2e653a6414744eb2c25692724514eb29f8edd818514eb27e9d79610734eb25f223a118b1ceb2410b75a14514eb224d235610514eb20a1997e10d1cea3e0ce9bc2472cea3b00cefa10b1cea381852121111cea35527f4430514ea32afa17b1071cea30382db028b2cea2ddcc1e314514ea2b9475ec1072cea29761fa518514ea276f31b414514ea257ede271072cea23a7c62318514ea21e6db7f10b1cea203628ea1512ce93d4bde07 0x16669a60a2b7142cc0000000000000000000000000000000000000000000000000015dc4cea3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffe 0x81c7df6cf34bd1b300000000000000000000000000000000000000000000000000000d278da51fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 16000000 in
private theorem ch_24 : verifyChunk 100 0x18b1cf82a3d379810b1cf8282463691571cf826267b3810514f8244a40ca14514f822878b6728514f820d1906a14b1cf73e6f889214744f73b5b3c9124514f7386ec40a1071cf735acd3d610514f7330bec6d19134f73072191724514f72e2723b110514f72bdffb0f18514f729b974f524514f727a8579418744f725b99f3b10514f723db584110514f7221c694614514f7206cca8218514f63dac22661871cf63aa8f53b1472cf637c611d710514f63505909d10b34f6326d70e510514f62fec862018514f62d96c28210514f62b53c77c24b1cf62937ae641131cf6272f7f0c14b1cf6253d2cf81511cf62370505810b1cf621b3b29114b2cf61ffd6d9324744f53cf1ab9e14514f539ead3f614514f53719089610514f5346537b410514f531cd770f10514f52f5145f118514f52d0a24e81512cf52ad2eafe10514f528b464173871cf526b6b9cd2cd44f524ca4a0d10514f5230177e910514f52144343710514f43f4f278c14514f43c17c1b924514f43940dff718b1cf4366a328214744f433c1574f1071cf4312c766819f1cf42ecd0adb14514f42c7e738d10514f42a481e2518b4cf4283b82b01071cf42643e28610b1cf42461b79f2471cf4228ee48d14514f420e3780710514f33e8173ba2471cf33b791d4710514f3388ff50d14b2cf335c7feea10514f3332380b224514f330a16cff1071cf32e3c209810514f32bf8ee6210d2cf329c576ea1472cf327bc040928d2cf325ce1c451532cf323f07aad10514f3220d8a1125174f320671b3518514f23dcbe96114514f23abfddd110514f237daa92510514f2351eba1e10514f232839a4510b1cf2300744ed10b2cf22da9c59f38514f22b54b12810514f2293e80ee10514f2274667e810514f225573fca1071cf2237a1b8d1171cf221c3e99a14514f2201536d910514f13d0c3cf514514f13a03eb0c1111cf1373434c910734f1347b0abe14514f131e890c614514f12f75659e1112cf12d21edd710d1cf12ae8e82c1171cf128b92e2c1071cf126ce107310b1cf124e3595d 0x81c7df6cf34bd1b300000000000000000000000000000000000000000000000000000d278da51fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe 0x2f0af8f18ef1fd3000000000000000000000000000000000000000000000000000000007eb7a6c7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 16000000 in
private theorem ch_25 : verifyChunk 100 0x10514ff32d4632e1071cff3050a50c18b1cff2def955710514ff2bb30faf10514ff299021d11511cff277f8ed414514ff2580bdb715d2cff23b7b55619d1cff21f49f0e1071cff204cc32a14514fe3d6c867914b2cfe3a65920a10d1cfe3776553424744fe34cea8c710514fe323a390910d34fe2fc0d3a010d34fe2d64bcf22c71cfe2b2c30cd14514fe2910ec8d24514fe270963ca1071cfe251c66bc18514fe234c394710b2cfe218eb54f14514fd3fc5e9d230514fd3cb1d87310514fd39b0c00d10514fd36e063dd10514fd3422b3d01071cfd319756f918514fd2f31451c10514fd2cddce8414514fd2aa9370c1131cfd288f8e9618744fd268958891472cfd24a7eb021472cfd22da4d3310514fd212af4db1071cfc3f0f41481471cfc3bf9b25e10514fc39027cad1071cfc362e639c1472cfc338aa43411d44fc30f73f2010514fc2e9ae9ee18514fc2c4a553014514fc2a1f404f10514fc2814ae8410734fc2612390c18514fc24281bee24514fc2273997c2471cfc20b4e54518514fb3e41337710514fb3b3f273810b1cfb384065d611d44fb3593d4c618514fb32e528b72911cfb306c70ca1072cfb2e073f401072cfb2bbbc71f10514fb29a544da10734fb2796481d18514fb259a489510b1cfb23c89ee810744fb22042f5a1071cfb205ba2aa2c514fa3d81c9ee10514fa3a8a971114514fa37a962de10514fa34ec5f3310d1cfa32500d2f10514fa2fdb3a231071cfa2d7b15561071cfa2b45a58a10514fa2923883e18514fa271a7eda10744fa2530e52e14514fa2358914c14514fa21a1f55511d34f93ff201091071cf93cc952ca10514f939c5cc8c14514f936f87e7314b1cf93448553d18514f931b6617d10514f92f47aaa010514f92ce63dbc1871cf92abf0e4e1531cf9289ea18815134f926a68ebd18514f924bfae1610514f922f2af481071cf9212b14db10514f83f304ea228514f83c139df51472cf83922e84814514f8364bb82b1071cf833a44fb01071cf83110593818514f82eb6cf921071cf82c6acdb4 0x2f0af8f18ef1fd3000000000000000000000000000000000000000000000000000000007eb7a6c7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe 0x1107e9b9066847b2c000000000000000000000000000000000000000000000000000000004c3e94c4fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 16000000 in
private theorem ch_26 : verifyChunk 100 0x10d1d063d2abb3c1071d063a1855b718d1d0637556a3b10b4d06348638171471d0631fa2aa424b5d062f9458de1071d062d3a07a02cd2d062b034ba91471d0628dcb0131131d0626dc0291185150624fba77d1471d06232923cc10b5d06216291a410515053f923e612c71d053c75e7751071d05397916ff14d1d0536a9a714145150533d9e7e010d1d05316d507a18515052efc0d841872d052ca8001214d35052a79b4cf1051505286953e62cd35052664070018b1d052478bf441071d0522bcc830105150521014eab1072d043ecc7ee41471d043bb9c77a1071d0438bc2b7110d1d0435eee2531451504335cf5cb145150430d4b3b110d45042e6dac3f10515042c1f0ef2251350429fd3d8c18d4d0427e6c72a1071d0425f6d9e6105150424096ba91051504224d9be118515042093dd471471d033e01b59c10515033af7d42d185150337f63f991051503354b28631071d0332be3ecb10515033040a05010b4d032de04b8314b4d032b9c8fe41051503297c38ba1074503277096861071d03258023af11d4503239eda721131d0321ddba001871d03203f5d7f24515023d4c68da14515023a44b1241051502374fe96b105150234b555011072d023220063910515022faafb6a24b1d022d4db9b710d1d022b13bf66145150228f81d52105150226f3e9051051502250b67a81111d02232dac4e2471d0221817be614515013fb37dd314515013c8d1a9210b1d0139990b5e2c5150136c36369145150134025e5a10515013188769110515012f14265310d1d012cc3d20b11135012a81a7981051501287e15a61851501267032261072d01248296e510b2d0122cbe5fe1071d012111642818515003ef024fd14515003bdb634514d1d0038e4b18b1071d00361fdbf610b1d003376d756105150030e2e3b410515002e85798318515002c3a966d14515002a11e9ea145150027f6944910d1d00260a750024515002426365d10515002260659b14b350020aca5e714514ff3e2e748f18514ff3b1ddd3f10d1cff3832829f10d4cff35767fa2 0x1107e9b9066847b2c000000000000000000000000000000000000000000000000000000004c3e94c4fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe 0x62a66570d03cccec00000000000000000000000000000000000000000000000000000000002de00c6cfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 16000000 in
private theorem ch_27 : verifyChunk 100 0x105150e24d67b1a105150e2306ab57105150e214ee167105150d3f4a2e551871d0d3c38280e1471d0d393d1132105150d365e2869105150d33c81e5710d4d0d3131ed3c185150d2ec30f391111d0d2c7e7da0285150d2a48d353107350d283ae837105150d2645b5501471d0d24619fd0245150d228fa092145150d20d5d55f105150c3e8ed7a71071d0c3b78d9cc2512d0c388bea97145150c35c11978105150c33267947105150c309caaca1871d0c2e355f0610b1d0c2bf9b2551871d0c29d329d410d2d0c27c0f10d105150c25cd9bb3105150c23f493051072d0c2231196b105150c2074b15b185150b3dcb43c410d750b3ac863621472d0b37dd31e6105150b351d75171071d0b328b3670147ad0b301065051074d0b2d9e0d22105150b2b6eb472105150b294fe7291071d0b273b91111071d0b2559f9d71071d0b2384e21b245150b21bb0c281871d0b2019a35a10b4d0a3d0d0353185150a3a146a55185150a372d23451472d0a348493d61071d0a31e2ac7b185150a2f7028e1105150a2d1ec34f185150a2aee7b8d105150a28cd5536145150a26cc736b18b2d0a24e8b86c1871d0a23158c3b1111d0a215c98f31471d093f6a28601532d093c4ecba91471d09396228141051509368fe8541071d0933e0b46e1111d0931501ef610515092ee67c1c10515092c9803f910515092a68727b2471d092848a5e91073509265489c91451509246f7d921072d0922ab4763187450920f790d91472d083eb3536510515083b9f61ba10b1d0838ad73f6105150835dc4b4410d1d0833405b591512d0830b79f8c14515082e56085615135082c1150cc1471d0829d9461b10d1d0827d67fd2105150825c1e2961871d08240208811451508223b124b1071d08209369d310515073df1a6db10515073ae240951072d073803287e10515073541c228105150732a592d810515073024e84c10515072dc9890910515072b84ef9410515072966add82451507275af5b714b3507256dd26d10b5d072390234c1111d0721cb3853105150720246b66 0x62a66570d03cccec00000000000000000000000000000000000000000000000000000000002de00c6cfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe 0x23c7eaa523fb76d30000000000000000000000000000000000000000000000000000000000001ba0dc537ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 16000000 in
private theorem ch_28 : verifyChunk 100 0x24745152c28fc9f10515152a24aad71471d1528175bdd11135152612ee421511d15243eb43414515152270413e18d1d1520bdea371072d143e42ce1f1074d143b4370f730515143842a950185151435963c7b1471d1432f0e0c410515143063629710515142e0d239810515142bd04b14105151429a5231e10b1d14277d010a105151425a10a671871d1423cd00322473514220ecee21172d142059c41c1071d133d958d271871d133a80002718b1d1337adb457145151334e82eac10b2d133235c3b11071d132fd1efdc28b4d132d81a72c10735132b483f2a1114d132924f9b31071d1327066db51071d1325316e09185151323628f7e1472d1321a42f5610d1d123ffa3d2924515123cb214e2105151239dabd05145151236f2487e3c5151234427fb3147351231b8384c1871d122f4828831111d122cf27cc31074d122ac42c80105151228a60e8b10da512269c1a32105151224a17a461071d1222ef778a105151221322ced19d1d113f36544530515113c1b976e145151139257732145151136530af61471d1133a94e891051511312229401111d112eb4d90210745112c60010414745112a13756610515112826b11218515112632ea2e1051511244d37321071d11227e6dba105151120d7213f10515103e7522a31972d103b4fcda710515103870e0811071d1035ae01ac1113510330df34e2451510308b3da31531d102e1dfbb82471d102be02984147351029b6b0e2145151027aa3d7e24b1d1025ae5905105151023e03d6f1051510221b05411451510206dc7dd12f2d0f3db21343145150f3aa1497d145150f37cac611245150f350a8376185150f326771ec185150f2fec4ac8145150f2d9b8a4f145150f2b54729211f1d0f293cc07a107450f27371e7e1074d0f2549ed5311f1d0f23741d96145150f21b4e98d105150f200543da185150e3cf677ef28d350e39f7e0d410d1d0e371ef06e1471d0e346a185d1512d0e31d4b404287350e2f5e10da105150e2d0db7e41071d0e2ad5e8a310b1d0e28adc0732871d0e26b5d648 0x23c7eaa523fb76d30000000000000000000000000000000000000000000000000000000000001ba0dc537ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe 0xcdad19d1804e425b0000000000000000000000000000000000000000000000000000000000000108f5ebb9ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 16000000 in
private theorem ch_29 : verifyChunk 100 0x10d2d1c3557cbcf14b1d1c32c1adea185151c30304dfd10b4d1c2dc4171f187451c2ba20ebf105151c2979d54210b451c27697202185151c2582cc4b107451c23a776eb1471d1c21e39100187351c2040b10c145151b3d49bc691071d1b3a5196831071d1b376a874a285151b34bdc93c1071d1b321b6a7a105151b2fa1821d1071d1b2d4fc5b81471d1b2b1acf771071d1b28f7d3d914d351b26fa72851692d1b24fa02f7105151b233b3a73185151b21694d7510b1d1a3fba5a3d245151a3c98ed82147351a399ad308145151a36c30fe610d351a340bbc0e105151a318bc4af105151a2f10d25b107351a2cab6c07145151a2a93578510b1d1a28789a79107351a268285b8145151a249dd54e145151a22d17342287451a211ae99e18b35193ef5eaea10745193bcd8bd41471d1938edf1151072d193620e195107451933742803105151930ee8c7f2871d192e82156710d1d192c2b6d5910515192a11c16518515192802e95d1451519260d4553105151924292a8b1511d19226266f118d1d1920b1fcea11745183e370f7618515183b230ce610d2d18383de7cf10515183576cd4b145151832d9de2a1051518304f65671071d182df78d2514515182bb1d89110b1d18298c66b6145151827895d021072d18257fe4e41871d1823a8f99e105151821f5969e2851518204824101071d173d75da5410745173a71c6d31071d17378858ec245151734d592e71451517323e1c3918515172fc32dfa10d2d172d62c98318d1d172b31bda91071d172910058f245151726f8d7291051517252146891071d172340554c1472d17218fe73a1471d163fda1ff810515163cb25dee1471d1639b346cc1472d1636e279fe1071d163435c1891071d1631a4cccb1071d162f1fc44c14515162ce1fb3b14b1d162a9ac8db1071d162889b3db18d1d162694d9a7105151624a48e61147351622d4f9231051516210f0c7c1872d153f0295c924515153bfb4f8b1871d1539045e3714d1d15363d954c18b1d1533932758305151530dc431c14515152e99f86a 0xcdad19d1804e425b0000000000000000000000000000000000000000000000000000000000000108f5ebb9ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe 0x4b06ed5f20ee9d4ec000000000000000000000000000000000000000000000000000000000000000a007636cffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 16000000 in
private theorem ch_30 : verifyChunk 100 0x1051524201c06f514b1d233d1a176910b1d233a1152801051523373e2a9424b1d23346dad92107352331edac3e10515232f7a7c0918515232d15fa0b2c515232aef10ff105152328d1092c14d1d2326b2cdf41472d2324dcfe6e1051523231ba1fe10d1d23215300682871d223f5888c114515223c23475818515223965c34718b1d223692e6fa105152233e283292472d2231444ced24b1d222eed1f5110515222c8aaa8910b2d222a6b094824515222853c53b1051522265c9afa10d1d2224690081107352222aeb6322871d2220f36ba310515213eb29f4a19135213ba3b5201911d2138b4b6de1571d2135d527dc385152133459a77105152130b87d5618d1d212e57741f12545212c148a082511d2129e16b3e1871d2127c5c43f105152125e36af31531d21240713081112d21223d48c11072d2120927eb014515203df1786d1071d203ae9a3c9105152037fefbd8105152035476c3b1451520329f9e182477d20302b4c172471d202dcd581110515202b68ea50145152029653a2924515202750524614d4520256c44d91051520235ad78310b1d2021db8e4c25d1d202031b350185151f3d2329eb10d4d1f3a361ccd105151f375627021072d1f349fb7562c5151f320d38c11071d1f2f92e75b105151f2d3e718e14b1d1f2b01c7c0105151f28d1137c105151f26e3b3da1071d1f24f6ed9710d4d1f231b02f61931d1f214cc10d1471d1e3f659791105151e3c6e02bb105151e39844c63185151e36a910d714d1d1e33faa03124d1d1e316882161171d1e2ef81fd2105151e2cb0335d107451e2a7d345b14b2d1e28661c78145151e2669ae07105151e2486f446287351e22b3fc9610d2d1e21066ad21471d1d3ec7f117105151d3bbaec20105151d38c6bd502511d1d3600fec0145151d334706b41071d1d30da6b9d1074d1d2e74766e107351d2c2b86e51571d1d29f1b881145151d27ed853b2471d1d25f3777e10b2d1d241936141471d1d2252258e111a51d209f8975107351c3e0ff837105151c3b089c7b105151c38247ceb 0x4b06ed5f20ee9d4ec000000000000000000000000000000000000000000000000000000000000000a007636cffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe 0x1b2f6073b708b3b0c00000000000000000000000000000000000000000000000000000000000000000605414deffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 16000000 in
private theorem ch_31 : verifyChunk 100 0x1072d2b269e2d81145152b24b8baa6105152b22f1c1b32531d2b2128818a147352a3f24efac1471d2a3c1a22dc1471d2a391d7a2f285152a364644f7105152a33b1b59b14d2d2a3110b89c14b2d2a2ebe4a371912d2a2c6680ce185152a2a3ecf1c245152a282f2d4d185152a26368b94191452a244bc40310d2d2a228cba37107452a20d90ab01112d293e69859b1471d293b6291261851529387b8a15145152935acb5bb1051529330d93a710515293062016f24b1d292e16d95010515292bd2fcbc105152929adce8a2471d2927a20c2a2871d2925bc9a3d185152923e3cb261872d29221e6faf10b1d2920707abd11735283db768f21131d283aa475511072d2837c93bb41071d2835073c5f1473528326f28e010515282ff9fe5114515282d8263842871d282b5ff5e8105152829410cb71471d2827122c2710d4d282547bf561072d2823760b83245152821aa492310d4d281ff7da3b10b1d273cfbd58d1471d2739f7be741471d273722b4ab1071d27346ae7d3105152731d4bd9d18b1d272f65db4911d45272d061e9f1471d272acb2521105152728c0d331105152726c11e01145152724d35cf81051527230441992472d2721510ce514515263f4241911911d263c3fa2322451526393c0c7d1051526366deed51471d2633b5ddc01051526313f9a761071d262ed5eaf210515262c7b263610515262a575fd7105152628382c311071d262645537824515262450409f2477d26229bc1d514b352620e607ec14515253e9534a014515253b85745a14b1d253890b5bd105152535b4c4c21471d25332d0a271932d253098d0ca10515252e45bfe81071d252bf3dcef105152529d5446f111352527c61f5c2471d2525c6a794105152523f8628410b1d25222e94d918515252082581c14515243dd6971424515243acb75ee1071d2437eaa0ec1851524351fd57c105152432888d041471d24300e6e7110515242da40a1114515242b7426bd1051524294c6f261072d24273c67992875d24254d3f4e1074524236a49ab105152421c8b917 0x1b2f6073b708b3b0c00000000000000000000000000000000000000000000000000000000000000000605414deffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe 0x9d4a33976db6591b000000000000000000000000000000000000000000000000000000000000000000039ed44417fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 16000000 in
private theorem ch_32 : verifyChunk 100 0x18515322e8f69aa10515322c3d90f010735322a1725fd28b353227fccb4210b1d32260d082e1051532242f4ae310515322266d82014b453220b596701471d313e11cbf310735313b213fa010515313842e0a71471d31357e19971971d3132d9564814515313057f12018515312dfec29b24b7d312bbd21f510d453129969f0a1472d31277ac4a310515312593a7251071d3123b73efa107353121f3520c2451531204f9ee010515303d6fc53e18b1d303a70946b1851530378e2a20105153034cd9e8d1071d303240bdc010515302fc858061871d302d4ebd2b14515302b26d3c728515302902c4571071d3026f19f751851530252503f924b45302347891110b1d302190fe1d10b1d2f3fdfe6a929d352f3cb9872d145152f39bd812a1171d2f36db636c18d2d2f342e4f171071d2f316551b31071d2f2f2f3468105152f2ce69bfd1471d2f2a9b2e16105152f288eeff12c5152f268d814a105152f24b38ff4105152f22c1f8d4107352f211a277a10d1d2e3f1920be145152e3bfd5caa105152e38fb6826185152e3641359310d1d2e3398ef3a107352e310f4e53145152e2ea578671071d2e2c590ab614b1d2e2a1682c4147352e28180326113452e261c68e1145152e24421a4c105152e2276afe8105152e20c4564b105152d3e50660e1511d2d3b436044105152d384b4959105152d359ab9fb2472d2d32f1091e105152d3070e67b145152d2dfe1be314b1d2d2bd38265105152d29a8691d10b2d2d27a01c8a105152d25a2940614b1d2d23d19b6f1071d2d220b30e328d1d2d206460e8145152c3d95eb56185152c3a905207105152c37aeafc5145152c34f36c8a1471d2c32588883107352c2fcd46c1145152c2d7a04dc2d12d2c2b47e98f105152c291b2e7a245152c2702d65618b1d2c252a623f10b452c2361f60c107352c219ddb8d145152c2000e2fd1071d2b3cd9432e105152b39be2a941072d2b3707f4c71112d2b344ed773185152b31c06ccb405152b2f427381105152b2cf34e9d147452b2ac5e2f010b1d2b289f5d80 0x9d4a33976db6591b000000000000000000000000000000000000000000000000000000000000000000039ed44417fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe 0x3929019e18dc090300000000000000000000000000000000000000000000000000000000000000000000022eb8f3f7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 16000000 in
private theorem ch_33 : verifyChunk 100 0x1471d393803a5c910515393544e9772451539329b8d702451539302ca89e10515392db28da910515392b8113c52511d3929622fa41071d392763dfb328b3539256adaae18d1d392392923f10d1d3921da36411071d3920165ca414515383d398b4510515383a39905c1873538375c8154105153834a2633f1471d383208b82b18515382f90c9db1071d382d312ef514515382b063b80185153828ee11101875d3826e6c0691111d3824e30b1518d4d38231cdaa42474d382175274214515373f91ffd110515373c8140e024515373986eba1247353736b1afc71471d3733facc78145153731548bc818b1d372efd14bf1471d372caf7ebe28515372a772b0d10b4d37286c8eaa10d4537266416501471d37248ed89c151453722b9f8e4145153721074a6210515363edc46f710515363bbc7d1b1114d3638c5dfdb1873536360d1ebc10b1d36335f06c6245153630d6a59810d1d362e7426d710515362c2d3ea3145153629ee11c6185153627ed1fe8145153625fd00a41051536241ef28d1051536223ae26f10d453620a7f0dd11d45353e1bd6e81471d353b09288411f5d35381fd6ae1471d3535583bf0105153532bb2b5810515353048414918515352ddff26c10515352ba17dc21851535297bd8bc1111d3527742b4d1051535258601601071d35238a60881471d3521e7dbed2851535203ee8611071d343d5b5ee02c515343a46ed5b285153437630caf1071d3434bb683914515343222101524515342f9d1e2a10b2d342d56b29c10d1d342aea43e3145153428f99f62105153426f431191471d3425111fa510515342340698e105153421864d4314515333fc087c518d1d333c9e9ecc10b35333998c6171071d3336ca6bf71051533340df0e810515333177dd9910515332f16fa3510515332cc5a87b10515332a94753714735332881aee310515332680fe251511d33249ffdd93871d3322d0ae40105153321194e6510515323eec375110515323be2c07f105153238e7dadb1474532361a6dce18b1d32337e2362105153230ecf956 0x3929019e18dc090300000000000000000000000000000000000000000000000000000000000000000000022eb8f3f7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe 0x14aeb17bd8bf9630b000000000000000000000000000000000000000000000000000000000000000000000015015e2b5fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 16000000 in
private theorem ch_34 : verifyChunk 100 0x105154121b0f54f1072d41200f64531072d403ceee5e9105154039f47e221131d403713e0252851540346e95501074d4031da3cfd10515402f2f269f2471d402d0eeaf710515402ac84f41105154028b9d774145154026bb4e35105154024da79291131d4022f96e9818b1d40215010d8105153f3f496b63145153f3c3f4974147353f39491ecd105153f367b0055145153f33935c5c1471d3f3130b6f61131d3f2ebd6f861471d3f2c80558f10b2d3f2a54c6b5187453f2845b5a5105153f2643e4b8145153f2467cb372872d3f228d28b910b1d3f20a5675f18b1d3e3e9214f7105153e3b79cee418b1d3e388e54211072d3e35d4aa822475d3e332efd7d145153e30924484245153e2e419be42c72d3e2bbebf331071d3e29cc52d01971d3e27b1b2421071d3e25c133861072d3e23e387df185153e22163b54385153e2082971a1871d3d3db135d1145153d3acc24c310d1d3d37d1aab5187753d352354fd105153d3289bde3145153d3017ba29145153d2db7431c1071d3d2b654e532872d3d294fca76107353d274fd775107353d253fbb121114d3d238a3739145153d21ca41b711d1d3d200ccf72107453c3d0cbbff1072d3c3a17b8dc185153c37370d08145153c348bf4b51071d3c31ea843c1872d3c2f83b5b5105153c2d1f01401512d3c2aebc36c1111d3c28d6088a105153c26d3de73185153c24ed160b1071d3c231d6c0d107453c215ec740105153b3f77843a105153b3c5f7b2c10b1d3b3960e4a4245153b3686a53110b753b33e747161071d3b315abab410b1d3b2eeb2e802c5153b2c8635d31071d3b2a6765041071d3b2854dab21112d3b265ecae2105153b246ded5f105153b2292c3751072d3b20fa38ca3cb453a3ea91274145153a3b9d3b271071d3a38b6669b1471d3a35defded105153a334b075b1471d3a30b3864514b1d3a2e52017e105153a2bf8f6a7145153a29eefd251072d3a27dc1032185153a25e312d4105153a240c91d3105153a223612d5105153a2074f90710515393dfc23cd14515393adbaeed 0x14aeb17bd8bf9630b000000000000000000000000000000000000000000000000000000000000000000000015015e2b5fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe 0x77b7b23fc998443b0000000000000000000000000000000000000000000000000000000000000000000000000ca25bfd9fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 16000000 in
private theorem ch_35 : verifyChunk 100 0x1073548286e9ff114515482698153c185154824b4e4251131d4822e803bf1877d48213290da10b4d473f20a4011071d473c08d03110745473915aba1105154736361b2f1072d47339b1b611473547311267e614515472ea6fb4f1472d472c5658981471d472a161dca107354727f777b410d354725fac9e31071d47243f22c51511d47225bbd42145154720c54fc210b1d463e54201110515463b44d43c10b3546385972f114515463592fdcf18d2d4632face36245154630789c5510515462dec8a371472d462bcdbd8510d4d4629a781671111d46279b6a321171d4625a2ff7918b1d4623d06d993871d4621f6ca311851546206678aa14515453da046982871d453a87060b1111d4537b3d5b2145154534ebc2f21051545325fd40b24515452fe59e771071d452d7ae9dc24d1d452b4dcda01851545292e1c1c18d1d452722903540b2d4525350e511051545236292c21471d45219e1e2210735451fffe46f10d7d443cdd913b105154439dfff9c105154437029be01511d443443e48f1114d4431c0a8f610b1d442f34f1d214515442cfd0b1c18515442ac2b78e10b1d4428843c9e1871d442695dabe1451544249652ee105154422f6fe4324745442129e52010515433f3e338310515433c22471b1051543392dc1b11171d43364ce907105154333b105f410515433127294910515432eab1a7c14b1d432c71fc5b1071d432a404e9710515432822865e105154326340cb910515432452b44a14b4d43228d321e145154320d11aeb1511d423e7ea2fa1472d423b5f6c2b1851542387b67e31051542359755c810b1d423314354c1051542308b106010515422e1a7ca324d35422bd02eda145154229c03acb10d1d4227a778fe185154225bc9028145154223d4cb901111d42220ba78a10745422077092814515413daa8a8b3072d413aa38ba51071d4137b8c6da1131d413514508e1071d41326fce7114515412fe64c8c24515412d87fc3d2471d412b39f8661131d41293dbe0314d4541271bf34c1171d41254f110c1851541236d71f6 0x77b7b23fc998443b0000000000000000000000000000000000000000000000000000000000000000000000000ca25bfd9fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe 0x2b1a9c0dc77e75eec00000000000000000000000000000000000000000000000000000000000000000000000000794bdfd2fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 16000000 in
private theorem ch_36 : verifyChunk 100 0x1071d4f30d745ad105154f2e746554185154f2c329fd61072d4f2a056eb210d354f27ecb711113354f25f8eb82245154f24202caa1132d4f2253666a147454f20a2996c18d454e3dfa97c1105154e3af03eae105154e3829c7e4105154e355dbf5c145154e32b938a8105154e303c145b10b1d4e2de61022245154e2b9bd21a1511d4e2985346d105154e275f6e641071d4e2584c3ab145154e239914e2185154e21eee144145154e2039cda01112d4d3d5735cc1074d4d3a5cfa50105154d3771df2f10d1d4d34b33b46145154d322c45e6147354d2fb3778c145154d2d5a69e41872d4d2b206b8f187754d290178fd105154d26f6733b105154d25169a2d10b1d4d23414024105154d218482da1471d4c3fbfbf91111354c3c977c73105154c399383f11071d4c36d3f1361871d4c341ebc8c105154c31915a3e18d4d4c2f0a31ea145154c2cce038a105154c2a8df66114b1d4c287bd4a51071d4c2677fef4145154c248303ce105154c22cce6df1472d4c2115263a105154b3ee60fd71472d4b3bd92a4d1935d4b38e05e331071d4b35fcc86914d1d4b336b2c71107454b30dea8a22c5154b2e91dd0f1871d4b2c3cbd11105154b2a14fe47105154b2802bb8a185154b26118617145154b24242a9e105154b226cf64519f354b208637e5105154a3e2b62c9105154a3b19d29b105154a3837f1891871d4a35836abe145154a32cda45a1112d4a305b4be210b1d4a2e0066341071d4a2bbb0aff145154a295ecd9a1071d4a2773c487105154a257f42d61071d4a23bb8dde245154a21fee139145154a20557d7010d1d493d7cb7ca1574d493a49cd9f2c73549379483c9105154934bf479a14515493235a94c1111d492fbac8e310d1d492d70e1c110515492b18be292cd5d49291760b41051549270c280c1051549252081f01074549233e6f4318d35492194509518515483fd6dca910d1d483ca918f2145154839c237be107354836e507cd1051548343372d11071d483193ac6618515482f3c374a10515482ce8e0d818515482a8cfdb5 0x2b1a9c0dc77e75eec00000000000000000000000000000000000000000000000000000000000000000000000000794bdfd2fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe 0xfb96b91c87d74a9300000000000000000000000000000000000000000000000000000000000000000000000000004942e8837ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 16000000 in
private theorem ch_37 : verifyChunk 100 0x14515563ac95037147355637f3c4971051556351f02d51932d5632727c341051556300223db10515562d9ff5f510515562b7893f4145155629592ddb14515562742190914515562563fe771051556237f6cae10b1d5621ca51b310d1d561fec1a2014515553d1ef66a14b2d553a2344451051555372c6f5318b1d55348e687f14d1d5531f186f61111d552f8522f11471d552d1ffafe10515552aed3d76145155528c7b8d7105155526d37a07105155524eeeb1d1071d552302bba11071d552152982610515543f78291610515543c5b16ad14735543957452a10515543669653d1072d5433e9f2721451554314e54fa14735542edb3b5110515542ca3f79d10515542a6056ac1051554285bdc8c1111d542658430210515542477556a105155422b3f0a8105155420e488d710515533eb4bc5c14515533b9c3ae5385155338b464ec1511d5335e74476387355333414b8610d2d5330a967231111d532e6199271072d532c0bcb57105155329e8e9f1145155327dea00b1111d5325e8410b105155323fae76f1071d532233e51f1131d5320891eab1071d523df6919e1071d523ae70bc31051552380874221513552354cfdb71471d5232ab0ae52873552302adbc91471d522dce494218515522b93b61b14d2d522961cd0214515522762312b1851552256f9bd31451552238f0e98185155221ddaeec10515521fff299810745513d27b31011135513a380f6a10515513760bb28105155134a8c61e1131d5131e8243a10515512f854dd310b1d512d47338015d2d512b0e66511112d5128ec027518d355126e7d4a4145155125020ed210b1d5123005ba914b2d512164002f10d1d503f8dff562c515503c69a11e1051550397aafca1871d5036b85d091071d5033faa57c1472d503164f27724515502f05a76b14515502ca66aaf10b1d502a7659c91051550286e0b5f18735502669393714d1d50246b51331471d5022ba50af105155021089a56105154f3ec9fb3f10b1d4f3bc13c671071d4f38ce8ab4145154f3608a39d105154f33632433 0xfb96b91c87d74a9300000000000000000000000000000000000000000000000000000000000000000000000000004942e8837ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe 0x5b1ee8ede1a2d7c2c000000000000000000000000000000000000000000000000000000000000000000000000000002c16fc293ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 16000000 in
private theorem ch_38 : verifyChunk 100 0x105155c8dab0c7f105155c86b7ec35385155c8003df11145155d3cd1d998145155d39bc1093145155d37058f46105155d344582bb105155d31ac05e31071d5d2f4e18f61912d5d2cde4186145155d2ac03e3e105155d289f49f6251455d26a2e3e4105155d24c947e6145155d22e9f3991071d5d21373fea145155c3f22329f145155c3bf726d9145155c3913e59c10b1d5c365d4e50145155c33b10945105155c3128afa7105155c2ebdd2ce105155c2c67bc92187355c2a386731105155c282bedb5105155c263004882471d5c243c4bf9105155c2285bc0b391355c20c6b7f7117355b3e5d86e710d1d5b3b655eba1471d5b38851875245155b35bbb3441074d5b3317c6671534d5b307d7ad7105155b2e2848812471d5b2beee5ff185155b29c4c3aa10d1d5b27b81c5e105155b25931b062471d5b23e3fd8c18d1d5b221d15f1105155b20782409145155a3d903df31071d5a3ab8c4932c71d5a37d3439d145155a35182dde105155a327bd08a105155a2fdfedb61071d5a2da1579810d455a2b53a79810d355a292543cd18d1d5a273bbbe6105155a254daafa18b1d5a2369c57b11f1d5a21b9320714b2d5a200f738f14515593ce0d704105155939f078c9105155937035870285155934728f1d10d2d5931e0773f1114d592f5288e110745592d0da08e10d35592aa64cb014b1d5928a7102f14b1d5926bdf62514b1d5924de9d8c1051559230504542451559214541471071d583f5511ff14b2d583c4070cc10d1d58394f15301071d583672eba7247355833ce49e614515583135e5eb10735582ed5135710515582c8066f21111d582a4ec0581072d58280a2f3a14515582635c59910b1d582454ff051051558229ac7ea1472d5820d8fe1710515573e9e58d610515573b867cc81871d5738a09ae1185155735cd5e6411f1d573325975b145155730afdc5e24515572e3990cd10515572c03d980107355729bcd8b91132d5727c95f911075d5725d7e1fd185155723faf2aa1074d572227eea424d4d572088dd791072d563de31835 0x5b1ee8ede1a2d7c2c000000000000000000000000000000000000000000000000000000000000000000000000000002c16fc293ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe 0x2112f9adbc3d98746c0000000000000000000000000000000000000000000000000000000000000000000000000000001a901257cffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 16000000 in
private theorem ch_39 : verifyChunk 100 0x1051563aa8c291014b1d63a1cb598e1511d6399e731251071d63929f4b4b1115d638b6c40c21051563847c78101111d62fbef3c371471d62efb814661051562e3f2c29c1474d62d8b9150814b4562ce0770a51051562c3c559531872d62ba45f1d11873562b131c6ab1051562a8577c0f1471d62a024973a1072d6298499524105156290dcddcc105156289bae953105156282e8d3ab10d1d61f91758781471d61ecc21f901451561e125aa4c1851561d61375f31051561cb9ac4051051561c1a00b181451561b81a92662451561aee00d0c1072d61a666f18d1071d619e477789145156196698bd11111d618f12f7841472d618808e46710d35618162618d1451560f61135051851560e9fa0a7b18b1d60de7b2f031472d60d3800cd114d3560c916fcd210b1d60bf4b3b281051560b5e477491051560ace597ae1051560a47203ff18515609c53fc9b28d1d6094a0f33b1472d608d5b4d7910515608673f9e4105155fffaec76810b1d5ff30cbf3110b1d5fe73096d8105155fdbb58545107355fd1059f2f105155fc6b8654f185155fbced3914105155fb3b17cbb145155faac53f48105155fa239616f1471d5f9a71d5d7105155f92c9d219245155f8ba7d56c1472d5f84bf00111072d5efc6569ca185155ef02aad2710b1d5ee4676c9210b355ed92bc17a105155ece7db2c3105155ec44ef45b145155eba94daf7105155eb1872807113455ea8cdfbc4105155ea0750098105155e989ed6a014d455e90e4cdda1472d5e8a0174dc105155e833335d1105155df9952a0d105155ded3b0840117455de14315de145155dd68d3cdf145155dcbfdee27145155dc1efb15e147355db854d60d107455daf660017105155da6bb6da6105155d9e949ffd10d4d5d96c8ae7e1072d5d8f5dfc34105155d8850bce5145155d816f3ffa18d1d5cf689b7ea10d2d5cea44f9ae305155cded136381471d5cd3fb7df8185155cc98551d8145155cbfa8dd33145155cb640969114d2d5cad441bc0105155ca4bea2461071d5c9c8a0268247355c94f5acb9 0x2112f9adbc3d98746c0000000000000000000000000000000000000000000000000000000000000000000000000000001a901257cffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe 0xbfbb6286712557b00000000000000000000000000000000000000000000000000000000000000000000000000000000000ffd23d97ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 16000000 in
private theorem ch_40 : verifyChunk 100 0x245156acd290aee1291d6ac3330c8e107456ab995ed2c10b1d6ab06f9757105156aa7cb977618b1d6a9f78f3d0187456a97a3906b18d356a902f61ac145156a892a272910d1d6a8270c19110d4569f818a3c81451569ebe777d528d1d69e05299101051569d536da442c71d69cad07b6b1051569c0d838fe1851569b764b02210b1d69ae5ea60b10d1d69a5cccdf61474d699da861581072d6995e7442510515698e893dbc19135698785ca411074d6980d5018a1451568f5141b451051568e912d7dc1051568dda102ac1471d68d2be95101072d68c85981a21451568be8730121513568b516570f14b2d68ac39ee2b1513568a3ccebb72532d689bc48cf41051568941bb8701911d688cc4d9b1145156885dc96f32451567fe9f10b71851567f22c5a291851567e63fde6114b2d67dae388722474567d027effe1472d67c5df7a711072d67bc29ab0a1051567b2daab641051567aa1768871851567a1d3bf4014d1d6799d80f421074d6792523c3918d5d678b1029633931d67844e2b1b10d3566fb996faf18d2d66ef3aa3321051566e37810bf1071d66d81bfd7c2531d66cd9dc14b1851566c393df632451566b9dd73351851566b0cc85421451566a800880f14515669fcbaf251872d6697f23ab32871d669081ed6910515668943b306105156682b8ecbd1071d65f889b2341474565ec5f81cd14d2d65e0c6266e1074565d5a881d71171d65cb2e4ee41874565c13ace1c1051565b7bc89051851565aeb3c0851451565a61d9a9f10515659df45c8714b2d65962d0ec91471d658ec2add31131d6587cbc8bb1051565811322511851564f5956dd01051564e96cbef01914564de0fca971051564d3185e6b1051564c8b08b561131d64bed8b0711111d64b57e49461051564ac8d015c1471d64a3d7764f10515649c0cc6321074564945f058914745648d1b50a210d4564861746a34c51563ff23e2b53051563f2a4a3761171d63e6b521a61851563db3aaedd1051563d09a5fa02851563c654c4b31451563bc9f26111051563b353a62c 0xbfbb6286712557b00000000000000000000000000000000000000000000000000000000000000000000000000000000000ffd23d97ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe 0x455d09e124dbb578b0000000000000000000000000000000000000000000000000000000000000000000000000000000000099dec8327fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 16000000 in
private theorem ch_41 : verifyChunk 100 0x1451571f70cac931051571eaef7bb61451571df6c327a1071d71d46d13961051571c9eba3bd18d1d71c0087a991071d71b6ac388210d3571adb08b891073571a5187d5b14d1d719cf4879b1851571952a195c1471d718dd1bf361071d718702dc2b2471d71806410a61051570f42afb402851570e82baf741051570dcacc1601051570d1d5c2a01051570c79af6571051570bdcd384224b1d70b45788f71072d70ab8888bb1051570a31f430014515709b25a7a718515709377a79e2c515708c3a93e71451570856374da105156ffd931ab5105156ff13a7c63105156fe54b59e0105156fda11516010d2d6fcf5e5419105156fc532a91f105156fbb612204185156fb23f4e99145156fa97dac4c105156fa0ee3ad314d1d6f99352570105156f91c2e74d1471d6f8a9884c6105156f8396cba31511d6efa71f962145156eee51c2ec245156ee289d41d1071d6ed75a09d3187356eccd2dab724d1d6ec2c80e34145156eb93781af2471d6eafe3099f1874d6ea75b8c701072d6e9f4203cf105156e975bddb52c5156e8ff69ca9145156e88ee2eef145156e823137a0145156df7969fc0107356deb62846e105156ddfc40db0105156dd4d7a565105156dca5fc22010b1d6dc073af5d145156db70688ee1071d6dadff1d17151456da575535f105156d9d518df910d1d6d958711bd245156d8e428e5d10b356d87328c2d10d2d6d80972c7a10b1d6cf49f02911074d6ce87a63611871d6cdd1f29d9187456cd25304262472d6cc7ef68171071d6cbe2c3f08147456cb4c86e4b1875d6cabcbf32b24d756ca371d4021131d6c9b695087105156c93d260da10b2d6c8c6fc4a32c71d6c85866403105156bfe1ad6441111d6bf1b3a08710b1d6be5d29557105156bda89c4c4105156bcfc62e51185156bc55ba2cf105156bbbbb1cd7107356bb2a15920105156ba9dd0d9a145156ba16b6b392472d6b998cb50b185156b920ae13d14b1d6b8adbb313185156b83ddf2941871d6afb1b1cd130b456aeec53485105156ae30d598c1971d6ad7e15523 0x455d09e124dbb578b0000000000000000000000000000000000000000000000000000000000000000000000000000000000099dec8327fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe 0x19251f685407263f130000000000000000000000000000000000000000000000000000000000000000000000000000000000005ca4c0b71fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 16000000 in
private theorem ch_42 : verifyChunk 100 0x1051579948f1d3f10515798d6622a11572d79867a848910b1d78ffb6ac421051578f2d082dd1051578e73dc9bc3c51578dbd89c142471d78d104cf5f10b7578c6c5dfd938b1d78bd0465101071d78b3b293ab1451578aae6b6a41051578a286e54c24b1d789a8603ef1071d7892dc43ca10515788bb9a4c11072d7884d77bc31932d77fca0da4b1474d77f03991b21051577e462d3281074577d92a029f1451577ce94abd41113577c46063541051577babde12f1051577b18f26a41471d77a8d9446118d1d77a091be73105157798a2d1fe1071d77911e70031112d778a0926f51051577830a84ae1073576f9a646051471d76ed5fa6f21074576e187631f28b1d76d666d3801051576cc163cee1051576c20e31b61071d76b8794b9110d3576af6bf4e01474576a6d7320e18515769e4195251911d7696b18c9e1071d768f652ea0105157688587f0310775768179b45a1051575f688f4e31051575ea85858f1072d75dee229831051575d408750b1851575c99ffc791051575bf6fb52310b3575b63ff7531851575ad5093171451575a4cbffa610515759cbaee851474d7594f7cfb214515758daf66731134d7586ba0d8e1071d7580209f9725f3574f3a3f9501051574e7b244042451574dc5134cb1051574d17a55961451574c71667251051574bd3f81871071d74b41663401071d74ab3ebd121471d74a2d4298210515749acfe71d14515749339ba7914515748bfe38e31451574852179b81051573fd2ff7a01071d73f09fd7921051573e4d4fc7d1471d73d9a1f3d61074573cefd003810d1d73c4cfbdb21475d73bb1fb2c71451573b1e251761071d73a923ace018b1d73a0e16cbb1072d7398d90c8610515739176eb7c1871d738a548e741071d73838659ba1851572fa2346a91132d72edd291e91051572e22bdc9b10b3572d710091910d2d72cc7eb4461051572c273b4461071d72b8d80a782451572afc7438a2535d72a72d701010515729ee630d51471d7297272ef41072d728fbab41510d1d7288982a1e107457281acf2f2 0x19251f685407263f130000000000000000000000000000000000000000000000000000000000000000000000000000000000005ca4c0b71fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe 0x917ac4934508c049b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000037b5aaf79fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 16000000 in
private theorem ch_43 : verifyChunk 100 0x1451580b3062fd12451580aa3ea3d81451580a1e104c910b1d8099eafc5110b1d809247b9b228b1d808b1f88221072d80844deb1a185157ffbae1b7314b1d7fef21e16c1071d7fe376928b185157fd864c5c7105157fcdc2c63224d1d7fc39b1a4a1511d7fba06224510b1d7fb0e27a24285157fa80dbc49145157f9ff2018c1872d7f980b0caf10d1d7f909a606a10b457f896a0f43105157f82c24a633c71d7ef8a2f1a4287457eec71f493105157ee0be51d1185157ed5c64e87105157ecb3ebe45145157ec148f8741072d7eb7cf9a241472d7eaebab5bd105157ea6152bef105157e9df75e1f185157e963d49ff1872d7e8edee426147357e8773dfca385157e8104689d1071d7df5a912da105157de96c02ff145157dde0dc7d61071d7dd3337849145157dc8d22029145157dbef0b4b2105157db5930d5710b357dac26d2c838d457da41cb27d10b1d7d9c0fc070145157d94557e951071d7d8cfeca13245157d86342bc210b1d7cff3124821871d7cf289f8cb185157ce6c3b668185157cdb65b6812c5157cd0aadffa245157cc66d51211871d7cbc80c41c1471d7cb354c74e145157caa5f51d71471d7ca21fb029145157c9a3de29b1471d7c929f4123105157c8b6d68b8105157c849bcb2e145157bfc2f025110b1d7befc415bd105157be404e29514b1d7bd8bd60a4145157bcdf232be1471d7bc3fc5c653071d7bba4e0dc1105157bb126a250245157ba87cdbf1105157ba036a8eb1471d7b985d9e6b1471d7b90d6063d147357b89ac20811871d7b82e340ae185157af923be14145157aece2c13b1131d7ae148848d145157ad63293a8185157acb8b61d7145157ac176a5261871d7ab8003f49105157aaf02a16a105157aa6643771147457a9e505bce185157a96612e1f18b357a8f0a04f8245157a8816bec4285157a816a2a661051579f62112921051579e9fcb6c92871d79de9228e810b2d79d3846e0210d2d79c91daa372851579bf403e1f1051579b5e97f432451579acf4646b1111d79a464c96e14b35799c6fac60 0x917ac4934508c049b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000037b5aaf79fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe 0x34d0f275eb5ea423ec000000000000000000000000000000000000000000000000000000000000000000000000000000000000000219128f72fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 16000000 in
private theorem ch_44 : verifyChunk 100 0x1051587d77373891051587ccabf34a1051587c2d69c261051587b93c29f62451587b02b098b18b1d87a775fe9810515879f028e311451587975acc6b2451587900df84d153358788cdc27814b3587822b85861471d86f7ad04a61051586eb8075db2872d86dfef59d11051586d4c63ede1051586ca7ddb081851586bff8a3701851586b70a21b71451586ae116ddb1511d86a5752f1f14515869d6854ae1111d86959c47d11071d868e5038f210d4586874592eb1512d8680a08c4d1451585f4aac9031051585e8ac35fb1451585dd35cfd91051585d24e72381051585c801ac3c1051585be3affcd10b1d85b4d58aa91051585abfa09b22451585a37232381071d859b7dadbb1071d8593cc93a210515858c8af677147458585a46ba63051584fe2cec0c1071d84f1b0d4c42451584e5c5caf31051584da5790ed1051584cfbb7d661111d84c56ff70f10d1d84bbcd562f1451584b29ec7b51451584a9dbb9ee1474584a188d028105158499a1c14f11d1d849216551110515848ae18b131472d8483f0a4731051583fb2de1ce2851583eebed1c81074d83e319f55d1531d83d7e983f61051583cd56c7481451583c3336df21051583b98b55941474583b08e61fa1074583a7dae9f210b1d839f94084b105158397cb8c71117358390448abe1051583893ceb7d14515838226327c1472d82f8256a631851582eb7d62ec1073582e05edfea1851582d543ad0b1451582cadac5bb1451582c0ebc5371051582b767b65b1071d82ae6d1f831111d82a5c582b210d1d829d9aaed71072d8295e00de010735828e8c00f82c71d82877f1dfe1871d8280ec7d562451581f52f9c5a1871d81e9052f411071d81dda407b21472d81d2be140510b4d81c83bdee51112d81be9899461072d81b52dce851051581ac27b6dc1072d81a3d1a20610d35819bcfdccb1473581942958e914515818cbaa6ab1872d8185e5d5f01451580feb4e24c2473580f22d271d40b4d80e63704471511d80dadd3cc910d1d80d03d322e1051580c6087ecc1051580bc4bd546 0x34d0f275eb5ea423ec000000000000000000000000000000000000000000000000000000000000000000000000000000000000000219128f72fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe 0x131fc4637e4b280d8b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001432d2d4d7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 16000000 in
private theorem ch_45 : verifyChunk 100 0x185158f81b25136145158ef6a69eb31071d8eea73a759105158edef66e97185158ed410d7d81072d8ec9af039c185158ebf9f22141071d8eb634efd910b1d8ead643b12145158ea4d3340710d1d8e9cc3538d185158e94bfb32e145158e8db19b8328b358e86a1a4471071d8e800c0488105158df3c2ec69105158de7b5551a1111d8ddc5a77c4145158dd16ba3721912d8dc7395f3124d458dbd743c82145158db42d2678105158dab3a40aa1471d8da2caabcd105158d9ade55b610b358d93355f192c71d8d8c05b4c81071d8d852448ea105158cfd3850d914b958cf0b6071a105158ce4e76367105158cd9a9dfac145158cceff59d31071d8cc4c7df1114b1d8cbb3255f310b1d8cb1f80613113358ca937f5b0105158ca0be98221112d8c99014f52145158c9183bdd33911d8c8a5cfe6a285158c8385cece113458bfa195ef11071d8bedd87eb5105158be2382404145158bd71b1c39105158bcc8b848e1471d8bc2780dee145158bb8de9b60105158bafbbe7ef1111d8ba72dc36c14d1d8b9efd5ce8245158b971b00fe285158b8fbe967224b1d8b88b3d985145158b81da3557107358af73299dc185158aeaec1d2d14b358adf78bfc91474d8ad47e723f105158aca0fbc271471d8ac022eea6145158ab6aa4648105158aad8265a0185158aa516917f145158a9cfb5615185158a954fb6311471d8a8df4759410b1d8a86fd01c5105158a8042fd6b1471d89f400d0ee1872d89e7ff423a1451589dcae28c21051589d1f3821f1451589c78d960d1051589bddb8cdc1051589b47df1f21051589ab97e6a61451589a32cf82630515899afc7c0d10b2d899381991a18d45898c4bda0710515898552e6ee1073588fd9282dd1072d88f115d5a51051588e56c5e9b14b4588da1c34391071d88cf6e6aa71051588c538d9d81451588bb90aba41471d88b231663d10b2d88a9825d9e1051588a11db6ea18d1d88993c28bb107358891a3623b14515888a8ef67d2cb1d8883b7557e1051587fa9b3e5f1051587ee5ad74a1451587e280d005 0x131fc4637e4b280d8b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001432d2d4d7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe 0x6ee1c476b531ed78c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c28b79d0fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 16000000 in
private theorem ch_46 : verifyChunk 100 0x14515969c2d3b861074596946c7fca10515968d21f09b105159685fd597c2515d95ff1844991451595f2cc93c32451595e6c21a1214b1d95db501fdc24b4595d0711cc41071d95c665aa421451595bcbdd3dc1974d95b361321d1051595aa73ebc11112d95a23ea4e310b2d959a348498145159592a5bdee14515958b7eeb4410515958490c9d81851594fc35139319f1d94efd299852471d94e3fb56011851594d8b77bcc1071d94ce34e4454074594c40e80cf1051594ba61e0ef2451594b13923ca1077d94a888afd811d1d94a04e2c17105159498377c6410d2d9490e955e91111d9489c331fe1071d9483058dd01851593f92b65271451593ecd2a4e31451593e150c3de1873593d6454a993071d93cb84a0911131d93c1beceba1051593b83569eb24d3593af1aac2510b1d93a6878da310515939e55f69e1451593969a53e118515938f1835c0145159387d59c9910515938160979c1873592f63b9c9f1075d92e9da5e191051592de70a7df1071d92d392bf7518b5d92c90fb71f1073592bf4bc88b1111d92b5bf29c01051592acf4f6702c51592a462304518515929c7aeffc185159294bd534024515928d72aec81451592867b17ea1451591ffc8681310d3591f33c82ca2473591e737900530b1d91dbe8f0d11451591d10cf9852451591c6c9060318d1d91bcfcaf4b1051591b3ab421b1051591aaf317ac1077d91a28f5cfd10735919a963cba185159192fbe5cf24515918bbe636e2c71d9184a25ecf1051590fc961d731473590f032ac351071d90e4703dea1051590d928dad31451590ce62602e10b1d90c477565418d4590bad33a461451590b19d58901451590a8ec54d510d1d90a08b9dd11075d9098b3fbfd14515909125996a105159089f364791474d9083425120245158ff9ac4f57105158fed527150105158fe1a559d01072d8fd69d3bd71874d8fcc1c5cd3105158fc2185abd185158fb8618ef9105158faf7806151072d8fa6e005aa185158f9e363f8e105158f96d5e90614b1d8f8f70fe1a105158f884c1f68 0x6ee1c476b531ed78c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c28b79d0fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe 0x28320519eb9e8847300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007521eca47ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 16000000 in
private theorem ch_47 : verifyChunk 100 0x1471d9dbb90d8da1871d9db2ae78f314d359da9f15438105159da1a0333d1074d9d99aa04cb105159d921e5c231071d9d8adef95b10d1d9d83d6016310d459cfb341cb8147459ceeec4ef8105159ce300a3921471d9cd80723fc185159cccfd7214105159cc350af1f145159cb9b5d3db28d1d9cb09aba9f18b459ca7eda40c105159c9facf30c145159c97d62b0d10b359c90312c171112d9c890a1dbd18b2d9c828ad80b105159bf8276603285159bebd76dc1105159be055d77b145159bd543ee40105159bcae5c5f4105159bc0fc84d81692d9bb76b8d36151459bae7d94df145159ba593829b1072d9b9dbe80d2185159b95dce45a1471d9b8e9cd8421071d9b87959e9e105159b80c6e0a2105159af52f5ae81071d9ae92ee83b105159adda0a4bd285159ad2d96b3c1071d9ac87dcdf51131d9abea9961f1071d9ab53307a12c71d9aac5496a9105159aa3d034381075d9a9b9b7c881531d9a9433c7c5185159a8ce60a1d245159a85fe46c51873599fe969d902533599f23980621451599e665f2f52474599db0b62702474599cff074fc1874d99c5bff0cf2451599bbe756902851599b31adbe01451599aa39da761071d99a1ea703f14515999994557510d5d99926d53cf28515998b1e054010d35998451813a1051598fba6d9d91915d98ef5b6eaf2471d98e3a2063c1851598d84817641051598cdd2588a1451598c3b18d0d1451598b9e925241071d98b0f33c062c75d98a81ff6ff10515989fd571dd10515989818b450145159890a2b05e1911d9889645a671072d9882b4158b1051597f8b9d0bf1051597ec79e33f1851597e0da0e471451597d5c311201113597cb549d9c1071d97c12d84821872d97b766b5bd1a91d97aec0fb031051597a63610012471d979e0fc05a1113597960fecc714b45978ee84e76145159787e4fc5c145159780ec6a9d1851596f5c1b9b024b2d96e998c9c71851596de236c3b1451596d33b42491051596c8d9b9bb14b1d96bf0795f31051596b5734d101871d96ac84b9291051596a42dc328 0x28320519eb9e8847300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007521eca47ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe 0xe7e7d2e955160344c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000046565151bffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 16000000 in
private theorem ch_48 : verifyChunk 100 0x24515a4e215ffd128515a4d72b3c8f15145a4cc737ddd14735a4c2752abb2471da4b8df2be11131da4afe02afe2872da4a738d6f31077da49ece952514b45a497217b6714515a48fbbd14d1471da488be8f9c1071da48207627810515a3f70be44c24515a3eb0cd3451072da3df906b2e10515a3d49484dc14b1da3ca1e3ad210515a3c0109f6e18515a3b6c815b314515a3ad9fcaf824515a3a528bbbe10515a39d06fd291474da39548b94010b35a38e0fcb0a28515a3871b2f2110b1da3806d6df410515a2f44c3f9714d35a2e84532d61511da2dc9bec271111da2d1ea48f01472da2c7b07f941071da2bde489f114515a2b485b78a10b35a2ab85bb7c4071da2a33a2a4d10515a29b40f2c61471da2936db6de18515a28c3dce4d10515a285595ddb10515a1fd8b92b410515a1f146533110515a1e54fed941132da1da2a4cea14515a1cf5cbef410515a1c545e03f1471da1bb8047ae14735a1b25b319d1074da1a9a0c3dd14515a1a12638df14775a19962fd651171da191cd834010515a18a65b3dc19f45a183a8d6b614b1da0faca1dd61072da0ee7607d91472da0e2b356ef14515a0d6b5e39f18515a0ccd6dac31872da0c2e20ad710515a0b921c02910b4da0b0426c8710515a0a7576d6c14515a09f574baa1471da09787599610515a09015259510515a088df2d7514515a0822882bf185159ff75de639107459feb7b1a6f1071d9fdff6ac1818d1d9fd505ae3024b1d9fca8b92fd105159fc082af19145159fb6ac4883105159fae233005145159fa5959e5f105159f9d668e6014b1d9f959ff2551071d9f8e396050145159f87264bcc2c5159f80901a4510d1d9ef4b40d3514b4d9ee8ad70d5105159edd4e2cbf105159ed2649915145159ec81c7572105159ebe343f36291359eb4c6f57515d1d9eac027f271471d9ea38c7afa10b2d9e9b8ed2a31072d9e93a5e9eb145159e8c9ea44d24b4d9e85b43437145159dfe40696911d459df1977e7a105159de5f78e5f105159dda9263aa185159dcfa8d4c4105159dc5af8aad 0xe7e7d2e955160344c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000046565151bffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe 0x543c13c92a4793a3ec0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a641ff72ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 16000000 in
private theorem ch_49 : verifyChunk 100 0x10515ac8816ce2014745ac8182ddc318515abf63862b614b1dabea29fd3424b35abde977d0c1071dabd3bba0ed1112dabc959b42314515abbf40100114515abb5db3c7f10515abad07526418515aba487051c24515ab9c78399a1511dab94d6978914515ab8d871b0e24515ab864ae80214775aaffe4f9cb38b2daaf34f0e7c4c515aae74a596414b1daadc04e10114515aad1362b261071daac6ea491414b35aabd0f3fd018b1daab36c7ad318515aaaafa76b018515aaa296541c10515aa9a95ce8c18515aa92850a5510515aa8b77eceb1471daa84968ae11071da9fcca58b214515a9f04e532010515a9e4620f2524515a9d95fc0271472da9ceb0226d1075da9c484d90014515a9bac6ea3724d1da9b1b1a5ce18515a9a8d000d918b1da9a0acd21210515a998bdcab91071da990f4e4d128515a98a1eb61715135a9835985ca10515a8f9b99bfc10515a8ed781adf14515a8e1c228d91477da8d6c3ac4510515a8cbf5a8c310515a8c2128e6124515a8b87d7ee710745a8af8457c41112da8a6c866ed14735a89ea748cb10515a896ec329610515a88f81638c1071da88879e8101071da881b314a718515a7f6c763f81071da7eaa5222f10515a7df24a2b014b45a7d4027d6018515a7c9aa6ff010515a7bfce131510b1da7b659bac114515a7ad6de22210515a7a4d1090a10515a79cce618f10515a7951a798d3871da78db1771c1072da786d69ff31072da7802f765210515a6f3cd679914b45a6e7cb3d7824515a6dc5ef1131071da6d17701151471da6c70f86c51871da6bd74d1fb24515a6b4234fa514515a6ab3de1161471da6a2b4d50f10515a69ace4f4b10515a693268ccc14515a68c07388810d35a6853386ca2c515a5fd2db61c24515a5f0d344311071da5e4e991d11474da5d9b12d4710515a5cf1016262471da5c4d739a714515a5bb29e44810515a5b20d5db328515a5a94d70c318b1da5a0f7f95e2471da5990807bb10515a59150131810515a58a61a53a1872da58392c91618d1da4fa2f9d8818d1da4eda09ac2 0x543c13c92a4793a3ec0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a641ff72ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe 0x1e8539c040366bb00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000198446a5fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 16000000 in
private theorem ch_50 : verifyChunk 100 0x1071db3a3f8bc0114b1db39be82a291071db39439a49710515b38cae8c1210515b385da3e9514515b2fedbd35518d1db2f2600c281072db2e6698c1410515b2db115f1c10515b2d057f07210745b2c615efa710515b2bc2f0f8b10515b2b3251dbd24d2db2aa3d6a8a1471db2a1f9b7de11335b29a03d6f41111db2926b249711d1db28b293a8418515b28444010814515b1fbab43bd10515b1ef6710be14745b1e3b5039014d1db1d87cae421872db1cdd80eff10515b1c3bac42410515b1ba1be55610735b1b0f7c25314515b1a84b8b241471db19ff76a6210515b198171f572cb1db190a936d524515b18952150d14515b182b1184d10515b0f8a4a7e810515b0ec6d165e14d1db0e0f150fa10515b0d5c23cf91571db0cb55034f10735b0c16c66e81074db0b7c44e7110515b0aeb3aec71171db0a63d2cbd10515b09e1567ea1511db0965b0c07147a5b08ef6587710d35b087c6874d10d1db081246b6c10d1daff5bb00fd18515afe99113e610745afde3699f611135afd3508dd524735afc8da23ca10d2dafbeec0f2215145afb5b43fc910515afacb4069a14515afa425670824b5daf9c16481e10515af94775ff010d45af8d3f1cbc1111daf86416f9610515aeff58b4ce18515aef2dee7e010515aee698cce41071daedb7d7cb614515aed0ad212d10735aec66923c510775aebcb2e85c1511daeb36af1d614515aeaa9ad84010515aea20716442c515ae9a5673d118515ae92ad11621471dae8b77b0f118515ae848b0d8c1471dadfc4266eb10515adefa75d7c14515ade4248ed418515add8d85a8314515adce370efd14515adc400b64624d4dadba7c3e3528d1dadb11c7b5214745ada865cef014515ada04f764210515ad987a46592511dad90dfeb2110515ad89c8403418515ad82fa779a14515acf93f904b14515aced0bfa2110745ace16c8b802c515acd6541e7630b2daccbb6185628515acc1cb33fe1471dacb819bd7014515acaf25198610b1daca695b22010d2dac9e64d3e214515ac968585e118515ac8f2e34dc 0x1e8539c040366bb00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000198446a5fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe 0xb13b4ad53e627a81b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f5f51a017fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 16000000 in
private theorem ch_51 : verifyChunk 100 0x14515bac55a7a7310515babb942ae338515bab2606dd82cb1dbaa9999fea10d1dbaa104af4610515ba996a3f7010515ba91dd9b211871dba8aba05242912dba83c4c4f71471db9faa8bfb510515b9ee6ed97614515b9e2cb22a514b4db9d79c770510b1db9cd146a7c1071db9c2e7880914735b9b960669810515b9b04b75a510515b9a75f7d881071db99f48386c1472db9976bccda1072db99007257f10d2db9890bf05c1072db9821e290910515b8f7da33aa1071db8eb9202fc1071db8dff675a410515b8d4d87afb10735b8ca6f658810515b8c0878f5618735b8b72e4a7f1071db8ade10a0c24515b8a595b64118735b89d7e385614515b895b64ecf10745b88e5200c410b1db8875a501418515b8808b717e28b1db7f4d917d314515b7e88868eb24515b7dd33065e10515b7d23f366910515b7c785f25d1471db7be518f6f1074db7b4f492c814b1db7abf75cc824b1db7a390c22218515b79b79f65a1871db793e663b310d2db78cab3ae714515b78598287f10515b6fe6b024c2471db6f1dd400410515b6e5e12c2414d2db6daad5e4b11d35b6cfc69b641071db6c5a6bb6410745b6bbbafd811071db6b2827f8210515b6a9ebc0851471db6a18ccf5710515b6996dad6318515b6922aab642515db68adaae3c2471db6841383e410515b5fb4fe27f10515b5eef999da18745b5e32e1bfa18515b5d7932a1310515b5cd7cccf014735b5c35ef1641472db5b9ca8f1410515b5b079756810515b5a7bbc0de18b1db59f80eeaa14515b597ccbcbe1871db59067487910515b589319f082c515b58291ec7f14515b4f8510a8414735b4ec0427e21471db4e07e78cd1871db4d539d66f14d45b4caeaac2a1471db4c103a7b6147edb4b78363f710515b4ae75495714d1db4a5f2f5b22c515b49d9ef7a914515b4960d6c0f10515b48e9e8ef918d45b48799ae121474db480fd8c8b1071db3f5371a8610515b3e948f95810d35b3ddc3265b1871db3d2f0b76624515b3c85a502f10d2db3beb757371471db3b517607328515b3ac6a6f8a 0xb13b4ad53e627a81b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f5f51a017fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe 0x402f58aef65a539b4c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009403dbd63fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 16000000 in
private theorem ch_52 : verifyChunk 100 0x24515c1ed8cb92910515c1e1c3eaea14515c1d6d3ee5f24515c1cc3aa51a10515c1c1f137401472dc1b88fa6752c515c1af6a180314d35c1a6fef8b615145c19eba90d91072dc196ebecb82d31dc18f66e07e10515c18845ba4d14515c181bea41910515c0f689cc5410515c0ea6ea1ba10515c0defe94d914515c0d437b82824515c0c9d0d31a14515c0bfdc455610b1dc0b654d8441474dc0ad63483314515c0a4fd1ea910515c09cd8147714b5dc094745fce10515c08da29b8f1071dc0866c07291071dc0803015df10d2dbff3e452b110515bfe7eab10510d1dbfdc8560c410515bfd187fd5a10b45bfc70e27a310515bfbd5e201b18515bfb44549e618b35bfab50d62d1471dbfa2f7e6511071dbf9aec238710515bf92fac5ef14515bf8c1736c81074dbf8529ca3624735befca7098410515bef0bfedce14515bee4ee76961071dbed9d1942410515becedea92a18b2dbec4b22be410515bebb35cfed1111dbeb207a4ab24515bea9135d5d14735bea107df9510515be990dd39d24745be9193159310d2dbe8a69689910515be836a7ff511f1dbdfa5740311112dbdedf2e70014515bde1dd134410735bdd729e4a61071dbdccac7e3518515bdc29c72d614d1dbdb8e92b2811d1dbdaff857822471dbda7493b1f10745bd9ebed88d10735bd973319a824d2dbd8fd0fcc510515bd88c6036010515bd81bc14291071dbcf752ea251471dbceb2b4c6510515bcdf73dd2f14515bcd4a29e5410515bcc9e33d8410515bcc03e205014b1dbcb6c58e6818d45bcadc9bbbd14515bca53274b410d45bc9d16f85810d2dbc956c04d61071dbc8e0fd0aa2cd35bc86f2ea6914b1dbc8021bac62872dbbf453e9af10d35bbe838119b1512dbbdcce28ae10515bbd20d6cbf10515bbc7b96bdd2871dbbbd907a8210515bbb49f534610d1dbbabbfbb3d1472dbba336888e10515bb9b420d5810d1dbb93a6616e10515bb8c40c10a1472dbb8565f79f10515bafd8e75c01112dbaf150e78a14515bae57cc23418515bada1487c41074dbacf2efaa7 0x402f58aef65a539b4c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009403dbd63fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe 0x173f963929d0b3a74b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005914c56f5fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 16000000 in
private theorem ch_53 : verifyChunk 100 0x14515c98ef3fff314515c987faa77e14515c9811492f81071dc8f5c5aac610515c8e9b177ed25135c8de4539fc10515c8d366b5161471dc8c8f1e01e10515c8beece24a10745c8b551d59b10515c8ac7d646810515c8a44b927e1471dc89c29cff114515c8948ea59c24515c88d22a5fb1071dc88640b4c028d2dc7ff55159510515c7f2e5582b10515c7e6d9b9e614515c7dbaae7de10515c7d0b6e9c210515c7c66fd60910515c7bcd9501b14515c7b366f00614b1dc7aaa6d5f614d35c7a22cbdf01871dc79a39a8011071dc792ba8a191072dc78b91f3121471dc784a7287e10515c6fc681e3f14745c6eff2d7b810d1dc6e4248af814515c6d9055acf10735c6ce4d7e5b1a91dc6c43985d114d2dc6ba6b3cf22472dc6b152a4931071dc6a89e9c3510b2dc6a055cdd71471dc6987cad0614735c690f7cb3310515c689d005b814515c68320188414515c5f96234c214515c5ece080c310d1dc5e17264ce28515c5d65cb55b1111dc5cbccaa3010515c5c1d64f3e1472dc5b83034d310735c5af32dd0918b1dc5a6a66be71471dc59e70872310515c5967ea8a418515c58f49b2db10d35c588275b5e1472dc5815e37a218515c4f660d54728515c4ea079ae710515c4de47cb5024515c4d3cec61010515c4c955081b10515c4bf34175514515c4b61ce91214515c4ad293e6e14515c4a4891e7d1072dc49c5bd8b610515c494a5c0e710515c48d6b1f4324515c4868f088d10d35c47fc7da6518515c3f369faae18d1dc3e777953814b45c3dbff543e10515c3d10c005118515c3c6d6172014515c3bd292df228515c3b39bd91510515c3ab0c78e51471dc3a261efe310735c39a9bade914515c392fea74610b1dc38bb9489510515c384fda4b710b1dc2fcdefc8b10515c2f07462a01872dc2e49a44731071dc2d962bf4a14515c2cea0e22a1511dc2c4900a2d24515c2ba6f101f1112dc2b17f303f10515c2a8f65eb514515c2a0aa1fbc10515c298ce7b2610515c290fdcdd410515c28a21e6f310b4dc28364065d10515c1f9dcdc5e 0x173f963929d0b3a74b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005914c56f5fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe 0x86b5115a7fee811d30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000359b7ffb1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 16000000 in
private theorem ch_54 : verifyChunk 100 0x18b1dd0abf0de2f1071dd0a379d30010515d09b986c5618515d093df957f10d35d08cb7025f18515d085d246b210515cffe6c1ebe18d45cff1fa2caf10515cfe5da623410515cfdacba0ce1071dcfcfd6ca2f28d2dcfc5c3e87410515cfbbaa02cb10515cfb2cbddfa1112dcfa9ea741a14735cfa1abbea814b2dcf998c07e114515cf9219dd4b10b35cf8ac66e2214d2dcf843272363872dcefb57c30c28515ceef0540b514d1dcee344c4a41474dced8277f5d1071dcecd8336be10515cec2bb459510515ceb9649aaa14515ceb0ac837d24515cea7d1606b1071dce9fc78a4f10735ce97565b9810515ce905ed8b914735ce895f8b593cb2dce829a877924515cdf85b31e110515cdec21ba3a24515cde021bdcf1071dcdd5900f171071dcdcaff6e531071dcdc0bedd7a28515cdb79b3bd810d35cdae52bd0514b1dcda5fda3041071dcd9db397351511dcd95d9755714515cd8e966c9910b1dcd877d0cd010b35cd8100e2dc10515ccf552376d28515cce9530d2010515ccddd79fb01071dccd2f6b64318b1dccc8a2839d10515ccbebe04c010515ccb551967c18515ccac78fffe1872dcca3d5db9b1512dcc9b70839318515cc9420bc6c24515cc8c989fbe28735cc8611b00d24b2dcbfefe0f2010515cbf26dcd8810515cbe658b1c510515cbdb39e3bd14b1dcbd05c27c410515cbc6027fa510515cbbc7b27e310515cbb2fe64a010515cbaa28ad951072dcba1f650df10515cb999997b91072dcb92798b0e14d4dcb8b083b8610515cb8459f63718515cafbe48d4010515caef48fddc24d2dcae3c0b0e110b1dcad88c1a7610795cacde288b71071dcac3cf4fdb18515caba26fe1f10515cab0dcf4b310515caa85a91a110515ca9fdabba01472dca98389c921512dca90a80fbc10515ca89a37a611072dca82b6453614b1dc9f8c8e9182875dc9ecabfacb2872dc9e0cf16bb14515c9d5f9048930515c9cb561be31971dc9c17ab11224515c9b7d135e914515c9aec21f771511dc9a64d58cc1111dc99de77a6910515c9965ffd37 0x86b5115a7fee811d30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000359b7ffb1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe 0x30b82c54febf9753ec00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000203d29a8cfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 16000000 in
private theorem ch_55 : verifyChunk 17 0x10735d1ca9f84a214515d1c0a67c6a14515d1b6d8db5b14515d1ae335d4b10515d1a596e39714515d19d7da9c51074dd195caf6e910735d18e56199828515d18723cf6518515d180cb357c10515d0f4eeead224b45d0e8af3d0710b1dd0dd646bf710735d0d25b1d9b24d35d0c8067b651111dd0be54833c14515d0b4f87a60 0x30b82c54febf9753ec00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000203d29a8cfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe (2 ^ 1000) = true := by
  decide +kernel

private theorem middle_cover {n : ℕ} (hlo : 10 ^ 60 < n) (hhi : n ≤ 2 ^ 1000) :
    ∃ p : ℕ, p.Prime ∧ n ≤ 5 * p ^ 2 ∧ p ^ 2 ∣ n.centralBinom := by
  have h0 := verifyChunk_sound (n := n) ch_0
  have h0 := cover_split h0 (verifyChunk_sound (n := n) ch_1)
  have h0 := cover_split h0 (verifyChunk_sound (n := n) ch_2)
  have h0 := cover_split h0 (verifyChunk_sound (n := n) ch_3)
  have h0 := cover_split h0 (verifyChunk_sound (n := n) ch_4)
  have h0 := cover_split h0 (verifyChunk_sound (n := n) ch_5)
  have h0 := cover_split h0 (verifyChunk_sound (n := n) ch_6)
  have h0 := cover_split h0 (verifyChunk_sound (n := n) ch_7)
  have h0 := cover_split h0 (verifyChunk_sound (n := n) ch_8)
  have h0 := cover_split h0 (verifyChunk_sound (n := n) ch_9)
  have h0 := cover_split h0 (verifyChunk_sound (n := n) ch_10)
  have h0 := cover_split h0 (verifyChunk_sound (n := n) ch_11)
  have h0 := cover_split h0 (verifyChunk_sound (n := n) ch_12)
  have h0 := cover_split h0 (verifyChunk_sound (n := n) ch_13)
  have h0 := cover_split h0 (verifyChunk_sound (n := n) ch_14)
  have h0 := cover_split h0 (verifyChunk_sound (n := n) ch_15)
  have h0 := cover_split h0 (verifyChunk_sound (n := n) ch_16)
  have h0 := cover_split h0 (verifyChunk_sound (n := n) ch_17)
  have h0 := cover_split h0 (verifyChunk_sound (n := n) ch_18)
  have h0 := cover_split h0 (verifyChunk_sound (n := n) ch_19)
  have h0 := cover_split h0 (verifyChunk_sound (n := n) ch_20)
  have h0 := cover_split h0 (verifyChunk_sound (n := n) ch_21)
  have h0 := cover_split h0 (verifyChunk_sound (n := n) ch_22)
  have h0 := cover_split h0 (verifyChunk_sound (n := n) ch_23)
  have h0 := cover_split h0 (verifyChunk_sound (n := n) ch_24)
  have h0 := cover_split h0 (verifyChunk_sound (n := n) ch_25)
  have h0 := cover_split h0 (verifyChunk_sound (n := n) ch_26)
  have h0 := cover_split h0 (verifyChunk_sound (n := n) ch_27)
  have h0 := cover_split h0 (verifyChunk_sound (n := n) ch_28)
  have h0 := cover_split h0 (verifyChunk_sound (n := n) ch_29)
  have h0 := cover_split h0 (verifyChunk_sound (n := n) ch_30)
  have h0 := cover_split h0 (verifyChunk_sound (n := n) ch_31)
  have h0 := cover_split h0 (verifyChunk_sound (n := n) ch_32)
  have h0 := cover_split h0 (verifyChunk_sound (n := n) ch_33)
  have h0 := cover_split h0 (verifyChunk_sound (n := n) ch_34)
  have h0 := cover_split h0 (verifyChunk_sound (n := n) ch_35)
  have h0 := cover_split h0 (verifyChunk_sound (n := n) ch_36)
  have h0 := cover_split h0 (verifyChunk_sound (n := n) ch_37)
  have h0 := cover_split h0 (verifyChunk_sound (n := n) ch_38)
  have h0 := cover_split h0 (verifyChunk_sound (n := n) ch_39)
  have h0 := cover_split h0 (verifyChunk_sound (n := n) ch_40)
  have h0 := cover_split h0 (verifyChunk_sound (n := n) ch_41)
  have h0 := cover_split h0 (verifyChunk_sound (n := n) ch_42)
  have h0 := cover_split h0 (verifyChunk_sound (n := n) ch_43)
  have h0 := cover_split h0 (verifyChunk_sound (n := n) ch_44)
  have h0 := cover_split h0 (verifyChunk_sound (n := n) ch_45)
  have h0 := cover_split h0 (verifyChunk_sound (n := n) ch_46)
  have h0 := cover_split h0 (verifyChunk_sound (n := n) ch_47)
  have h0 := cover_split h0 (verifyChunk_sound (n := n) ch_48)
  have h0 := cover_split h0 (verifyChunk_sound (n := n) ch_49)
  have h0 := cover_split h0 (verifyChunk_sound (n := n) ch_50)
  have h0 := cover_split h0 (verifyChunk_sound (n := n) ch_51)
  have h0 := cover_split h0 (verifyChunk_sound (n := n) ch_52)
  have h0 := cover_split h0 (verifyChunk_sound (n := n) ch_53)
  have h0 := cover_split h0 (verifyChunk_sound (n := n) ch_54)
  have h0 := cover_split h0 (verifyChunk_sound (n := n) ch_55)
  exact h0 hlo hhi

end MiddleChain

theorem OMA.solution : OMA.R_oeis_a304916_R2.H1 := by
  intro k hlo _ _
  by_cases hmid : k ≤ 2 ^ 1000
  · exact middle_cover hlo hmid
  · exact tail_ge_pow1000 (Nat.le_of_not_le hmid)
