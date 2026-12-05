import OMAStatements.S_oeis_a220097
import Mathlib

/-! Reduction oeis-a220097.R1 of A220097 (Irwin's integral and hypergeometric formulas for 123-avoiding words on 1,1,...,n,n).

Proved here: the whole analytic half. The Catalan moment formula
`(2/pi) * Integral_0^1 sqrt((1-t)/t) t^k dt = Catalan(k) / 4^k` is derived from the Beta integral
and `Gamma(k + 1/2)`, and then, by binomial expansion of `(16 t^2 - 4 t)^n`, Irwin's integral is
shown to equal the alternating sum `Sum_j (-1)^(n-j) binomial(n,j) Catalan(n+j)`.

Left: `H1`, the enumeration (the number of 123-avoiding words equals that alternating Catalan sum),
and `H2`, the purely algebraic identity between the terminating 2F1 and the same sum. -/

namespace OMA.R_oeis_a220097_R1

open OMA.S_oeis_a220097

/-- Enumeration: the number of 123-avoiding words is an alternating binomial sum of Catalan numbers. -/
def H1 : Prop := ∀ n : ℕ, (a n : ℤ) =
  ∑ j ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n - j) * (n.choose j : ℤ) * (catalan (n + j) : ℤ)

/-- The terminating hypergeometric sum equals the same alternating Catalan sum. -/
def H2 : Prop := ∀ n : ℕ, (catalan (2 * n) : ℚ) * hyp n =
  ∑ j ∈ Finset.range (n + 1), (-1 : ℚ) ^ (n - j) * (n.choose j : ℚ) * (catalan (n + j) : ℚ)

lemma lemA (k : ℕ) (t : ℝ) (ht : 0 < t) (h1 : 0 ≤ 1 - t) :
    Real.sqrt ((1 - t) / t) * t ^ k = t ^ ((k : ℝ) + 1 / 2 - 1) * (1 - t) ^ ((3 / 2 : ℝ) - 1) := by
  have hne : t ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
  rw [Real.sqrt_eq_rpow, Real.div_rpow h1 ht.le, show (k : ℝ) + 1 / 2 - 1 = (k : ℝ) - 1 / 2 by ring,
    Real.rpow_sub ht, Real.rpow_natCast, show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num]
  field_simp

lemma lemB (k : ℕ) :
    Real.Gamma ((k : ℝ) + 1 / 2) = (k.centralBinom : ℝ) * (k.factorial : ℝ) / 4 ^ k * Real.sqrt Real.pi := by
  induction k with
  | zero =>
    simp
    rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num]
    exact Real.Gamma_one_half_eq
  | succ k ih =>
    have h' : ((k : ℝ) + 1) * ((k + 1).centralBinom : ℝ) = 2 * (2 * (k : ℝ) + 1) * (k.centralBinom : ℝ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ k
    have h2 : ((k + 1).centralBinom : ℝ) = 2 * (2 * (k : ℝ) + 1) * (k.centralBinom : ℝ) / ((k : ℝ) + 1) := by
      rw [eq_div_iff (by positivity)]; linear_combination h'
    have hne : (k : ℝ) + 1 / 2 ≠ 0 := by positivity
    rw [show (((k + 1 : ℕ) : ℝ)) + 1 / 2 = ((k : ℝ) + 1 / 2) + 1 by push_cast; ring,
      Real.Gamma_add_one hne, ih, h2, Nat.factorial_succ]
    push_cast
    field_simp
    ring

lemma lemC (k : ℕ) :
    ∫ t in (0 : ℝ)..1, Real.sqrt ((1 - t) / t) * t ^ k =
      Real.Gamma ((k : ℝ) + 1 / 2) * Real.Gamma (3 / 2) / Real.Gamma ((k : ℝ) + 1 / 2 + 3 / 2) := by
  have key : ∫ t in (0 : ℝ)..1, ((Real.sqrt ((1 - t) / t) * t ^ k : ℝ) : ℂ) =
      Complex.betaIntegral (((k : ℝ) + 1 / 2 : ℝ) : ℂ) ((3 / 2 : ℝ) : ℂ) := by
    unfold Complex.betaIntegral
    apply intervalIntegral.integral_congr_ae
    refine Filter.Eventually.of_forall fun t ht => ?_
    rw [Set.uIoc_of_le zero_le_one] at ht
    have h1 : 0 ≤ 1 - t := by linarith [ht.2]
    rw [lemA k t ht.1 h1, Complex.ofReal_mul, Complex.ofReal_cpow ht.1.le, Complex.ofReal_cpow h1,
      Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_sub, Complex.ofReal_one,
      Complex.ofReal_sub, Complex.ofReal_one]
  have hu : 0 < ((((k : ℝ) + 1 / 2 : ℝ) : ℂ)).re := by
    rw [Complex.ofReal_re]; positivity
  have hv : 0 < (((3 / 2 : ℝ) : ℂ)).re := by
    rw [Complex.ofReal_re]; norm_num
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal, key, Complex.betaIntegral_eq_Gamma_mul_div _ _ hu hv,
    ← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
    ← Complex.ofReal_mul, ← Complex.ofReal_div]

lemma lemD (k : ℕ) :
    2 / Real.pi * ∫ t in (0 : ℝ)..1, Real.sqrt ((1 - t) / t) * t ^ k = (catalan k : ℝ) / 4 ^ k := by
  have hc : ((k : ℝ) + 1) * (catalan k : ℝ) = (k.centralBinom : ℝ) := by
    exact_mod_cast succ_mul_catalan_eq_centralBinom k
  have h32 : Real.Gamma (3 / 2) = 1 / 2 * Real.sqrt Real.pi := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
  have hk2 : Real.Gamma ((k : ℝ) + 1 / 2 + 3 / 2) = ((k + 1).factorial : ℝ) := by
    rw [show (k : ℝ) + 1 / 2 + 3 / 2 = ((k + 1 : ℕ) : ℝ) + 1 by push_cast; ring,
      Real.Gamma_nat_eq_factorial]
  rw [lemC, lemB, h32, hk2, ← hc, Nat.factorial_succ]
  have hs0 : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hsq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
  have hf : (k.factorial : ℝ) ≠ 0 := by positivity
  generalize Real.sqrt Real.pi = s at hs0 hsq ⊢
  rw [← hsq]
  push_cast
  field_simp

lemma term_eq (x t : ℝ) (m d : ℕ) :
    (x ^ 2 * t ^ 2) ^ m * (-(x * t)) ^ d = (-1) ^ d * x ^ (m + d + m) * t ^ (m + d + m) := by
  rw [neg_pow]; ring

lemma expand (n : ℕ) (t : ℝ) :
    (16 * t ^ 2 - 4 * t) ^ n =
      ∑ j ∈ Finset.range (n + 1), ((-1 : ℝ) ^ (n - j) * (n.choose j : ℝ) * 4 ^ (n + j)) * t ^ (n + j) := by
  have h : (16 * t ^ 2 - 4 * t) = (4:ℝ) ^ 2 * t ^ 2 + (-(4 * t)) := by ring
  rw [h, add_pow]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj'
  rw [term_eq, Nat.add_sub_cancel_left]
  ring

lemma catalan_ne (k : ℕ) : (catalan k : ℝ) ≠ 0 := by
  have h := succ_mul_catalan_eq_centralBinom k
  have hp := Nat.centralBinom_pos k
  have : catalan k ≠ 0 := by
    intro h0; rw [h0] at h; omega
  exact_mod_cast this

lemma integrable_mom (k : ℕ) :
    IntervalIntegrable (fun t : ℝ => Real.sqrt ((1 - t) / t) * t ^ k) MeasureTheory.volume 0 1 := by
  by_contra hni
  have h := lemD k
  rw [intervalIntegral.integral_undef hni, mul_zero] at h
  have : (catalan k : ℝ) / 4 ^ k ≠ 0 := div_ne_zero (catalan_ne k) (by positivity)
  exact this h.symm

lemma integral_eq (n : ℕ) :
    2 / Real.pi * ∫ t in (0 : ℝ)..1, Real.sqrt ((1 - t) / t) * (16 * t ^ 2 - 4 * t) ^ n =
      ∑ j ∈ Finset.range (n + 1), (-1 : ℝ) ^ (n - j) * (n.choose j : ℝ) * (catalan (n + j) : ℝ) := by
  have hfun : (fun t : ℝ => Real.sqrt ((1 - t) / t) * (16 * t ^ 2 - 4 * t) ^ n) =
      fun t => ∑ j ∈ Finset.range (n + 1),
        ((-1 : ℝ) ^ (n - j) * (n.choose j : ℝ) * 4 ^ (n + j)) * (Real.sqrt ((1 - t) / t) * t ^ (n + j)) := by
    funext t
    rw [expand, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hfun, intervalIntegral.integral_finsetSum
    (fun j _ => (integrable_mom (n + j)).const_mul _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [intervalIntegral.integral_const_mul, mul_left_comm, lemD (n + j)]
  have : (4 : ℝ) ^ (n + j) ≠ 0 := by positivity
  field_simp

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a220097.main := by
  intro h1 h3 n
  constructor
  · rw [integral_eq n]
    have := congrArg (fun z : ℤ => (z : ℝ)) (h1 n)
    simpa using this
  · rw [h3 n]
    have := congrArg (fun z : ℤ => (z : ℚ)) (h1 n)
    simpa using this

end OMA.R_oeis_a220097_R1
