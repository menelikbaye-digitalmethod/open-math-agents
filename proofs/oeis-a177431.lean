import OMAStatements.S_oeis_a177431
import Mathlib

/-!
# OEIS A177431: integrality of exp(Sum a(n)^m x^n / n) forces m to be a nonnegative even integer

Credit: @minilozio

Write c_k for the coefficient of x^k in exp(Sum_{n>=1} b(n) x^n / n). Then
c_1 = b1, c_2 = (b1^2 + b2) / 2, c_3 = (b1^3 + 3 b1 b2 + 2 b3) / 6 and
c_4 = (b1^4 + 6 b1^2 b2 + 3 b2^2 + 8 b1 b3 + 6 b4) / 24.

* The greedy rule gives a(1) = 1, a(2) = 3 (m = 2 gives 5/2, m = 3 gives 5), a(3) = 4 (c_3 = 10),
  a(4) = 5 (c_4 = 24).
* With b(n) = a(n)^m: c_2 = (1 + 3^m) / 2. For m < 0 this lies strictly between 1/2 and 1, so it is
  not an integer; hence m >= 0.
* For odd m >= 0: 24 c_4 = 1 + 6 * 3^m + 3 * 9^m + 8 * 4^m + 6 * 5^m is 4 modulo 8, so c_4 is not an
  integer; hence m is even.

Only the coefficients of x^2 and x^4 of the hypothesis are used.
-/

open PowerSeries OMA.S_oeis_a177431

theorem A177431_coeff_subst (f : ℚ⟦X⟧) (hf : constantCoeff f = 0) (k : ℕ) :
    coeff k ((exp ℚ).subst f) =
      ∑ d ∈ Finset.range (k + 1), (1 / (d.factorial : ℚ)) * coeff k (f ^ d) := by
  have hs : HasSubst f := HasSubst.of_constantCoeff_zero' hf
  rw [coeff_subst' hs, finsum_eq_finsetSum_of_support_subset]
  · refine Finset.sum_congr rfl fun d _ => ?_
    simp [coeff_exp]
  · intro d hd
    simp only [Function.mem_support, ne_eq] at hd
    simp only [Finset.coe_range, Set.mem_Iio]
    by_contra hlt
    apply hd
    have h0 : coeff k (f ^ d) = 0 := by
      apply coeff_of_lt_order
      refine lt_of_lt_of_le ?_ (le_order_pow_of_constantCoeff_eq_zero d hf)
      exact_mod_cast (by omega : k < d)
    rw [h0, smul_zero]

theorem A177431_mul (f g : ℚ⟦X⟧) (hf : coeff 0 f = 0) :
    coeff 0 (f * g) = 0 ∧
    coeff 1 (f * g) = coeff 1 f * coeff 0 g ∧
    coeff 2 (f * g) = coeff 1 f * coeff 1 g + coeff 2 f * coeff 0 g ∧
    coeff 3 (f * g) = coeff 1 f * coeff 2 g + coeff 2 f * coeff 1 g + coeff 3 f * coeff 0 g ∧
    coeff 4 (f * g) = coeff 1 f * coeff 3 g + coeff 2 f * coeff 2 g + coeff 3 f * coeff 1 g
      + coeff 4 f * coeff 0 g := by
  simp only [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
    Finset.sum_range_zero, hf]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp

theorem A177431_expLog (b : ℕ → ℚ) :
    coeff 1 (expLog b) = b 1 ∧
    coeff 2 (expLog b) = (b 1 ^ 2 + b 2) / 2 ∧
    coeff 3 (expLog b) = (b 1 ^ 3 + 3 * b 1 * b 2 + 2 * b 3) / 6 ∧
    coeff 4 (expLog b) =
      (b 1 ^ 4 + 6 * b 1 ^ 2 * b 2 + 3 * b 2 ^ 2 + 8 * b 1 * b 3 + 6 * b 4) / 24 := by
  unfold expLog
  generalize hfdef : (mk fun n => if n = 0 then (0 : ℚ) else b n / n) = f
  have hf0 : coeff 0 f = 0 := by rw [← hfdef, coeff_mk]; simp
  have hf1 : coeff 1 f = b 1 := by rw [← hfdef, coeff_mk]; simp
  have hf2 : coeff 2 f = b 2 / 2 := by rw [← hfdef, coeff_mk]; simp
  have hf3 : coeff 3 f = b 3 / 3 := by rw [← hfdef, coeff_mk]; simp
  have hf4 : coeff 4 f = b 4 / 4 := by rw [← hfdef, coeff_mk]; simp
  have hc : constantCoeff f = 0 := by rw [← coeff_zero_eq_constantCoeff_apply]; exact hf0
  obtain ⟨p20, p21, p22, p23, p24⟩ := A177431_mul f f hf0
  obtain ⟨p30, p31, p32, p33, p34⟩ := A177431_mul f (f * f) hf0
  obtain ⟨p40, p41, p42, p43, p44⟩ := A177431_mul f (f * (f * f)) hf0
  have e2 : f ^ 2 = f * f := by ring
  have e3 : f ^ 3 = f * (f * f) := by ring
  have e4 : f ^ 4 = f * (f * (f * f)) := by ring
  simp only [hf0, hf1, hf2, hf3, hf4, mul_zero, add_zero] at p21 p22 p23 p24
  simp only [p20, p21, p22, p23, hf1, hf2, hf3, hf4, mul_zero, add_zero] at p31 p32 p33 p34
  simp only [p30, p31, p32, p33, hf1, hf2, hf3, hf4, mul_zero, add_zero] at p41 p42 p43 p44
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [A177431_coeff_subst f hc]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, coeff_one, hf1]
    norm_num [Nat.factorial]
  · rw [A177431_coeff_subst f hc]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, coeff_one, hf2,
      e2, p22]
    norm_num [Nat.factorial]
    ring
  · rw [A177431_coeff_subst f hc]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, coeff_one, hf3,
      e2, e3, p23, p33]
    norm_num [Nat.factorial]
    ring
  · rw [A177431_coeff_subst f hc]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, coeff_one, hf4,
      e2, e3, e4, p24, p34, p44]
    norm_num [Nat.factorial]
    ring

theorem A177431_a1 : a 1 = 1 := by
  rw [show a 1 = sInf _ from a.eq_2 0]
  apply IsLeast.csInf_eq
  constructor
  · refine ⟨?_, 1, ?_⟩
    · rw [a.eq_1]; norm_num
    · rw [(A177431_expLog _).1]; simp
  · rintro m ⟨hm, -⟩
    rw [a.eq_1] at hm; omega

theorem A177431_a2 : a 2 = 3 := by
  rw [show a 2 = sInf _ from a.eq_2 1]
  apply IsLeast.csInf_eq
  constructor
  · refine ⟨?_, 5, ?_⟩
    · rw [A177431_a1]; norm_num
    · rw [(A177431_expLog _).2.1]; simp [A177431_a1]; norm_num
  · rintro m ⟨hm, z, hz⟩
    rw [A177431_a1] at hm
    by_contra hlt
    have hm2 : m = 2 := by omega
    subst hm2
    rw [(A177431_expLog _).2.1] at hz
    simp [A177431_a1] at hz
    have h5 : (5 : ℚ) = 2 * z := by rw [← hz]; norm_num
    have h5' : (5 : ℤ) = 2 * z := by exact_mod_cast h5
    omega

theorem A177431_a3 : a 3 = 4 := by
  rw [show a 3 = sInf _ from a.eq_2 2]
  apply IsLeast.csInf_eq
  constructor
  · refine ⟨?_, 10, ?_⟩
    · rw [A177431_a2]; norm_num
    · rw [(A177431_expLog _).2.2.1]; simp [A177431_a1, A177431_a2]; norm_num
  · rintro m ⟨hm, -⟩
    rw [A177431_a2] at hm; omega

theorem A177431_a4 : a 4 = 5 := by
  rw [show a 4 = sInf _ from a.eq_2 3]
  apply IsLeast.csInf_eq
  constructor
  · refine ⟨?_, 24, ?_⟩
    · rw [A177431_a3]; norm_num
    · rw [(A177431_expLog _).2.2.2]; simp [A177431_a1, A177431_a2, A177431_a3]; norm_num
  · rintro m ⟨hm, -⟩
    rw [A177431_a3] at hm; omega

theorem A177431_pow9 (i : ℕ) : (9 : ℤ) ^ i % 8 = 1 := by
  induction i with
  | zero => rfl
  | succ k ih => rw [pow_succ]; omega

theorem A177431_pow25 (i : ℕ) : (25 : ℤ) ^ i % 8 = 1 := by
  induction i with
  | zero => rfl
  | succ k ih => rw [pow_succ]; omega

theorem OMA.solution : type_of% @OMA.S_oeis_a177431.main := by
  intro m h
  obtain ⟨z2, hz2⟩ := h 2
  obtain ⟨z4, hz4⟩ := h 4
  rw [(A177431_expLog _).2.1] at hz2
  rw [(A177431_expLog _).2.2.2] at hz4
  simp only [A177431_a1, A177431_a2, A177431_a3, A177431_a4] at hz2 hz4
  push_cast at hz2 hz4
  simp only [one_zpow, one_pow, mul_one] at hz2 hz4
  have hm0 : 0 ≤ m := by
    by_contra hneg
    rw [not_le] at hneg
    have h1 : (3 : ℚ) ^ m < 1 := zpow_lt_one_of_neg₀ (by norm_num) hneg
    have h2 : (0 : ℚ) < 3 ^ m := zpow_pos (by norm_num) m
    have h3 : (0 : ℚ) < z2 := by rw [← hz2]; linarith
    have h4 : (z2 : ℚ) < 1 := by rw [← hz2]; linarith
    have h5 : 0 < z2 := by exact_mod_cast h3
    have h6 : z2 < 1 := by exact_mod_cast h4
    omega
  refine ⟨hm0, ?_⟩
  obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hm0
  rw [Int.even_coe_nat]
  by_contra hodd
  rw [Nat.not_even_iff_odd] at hodd
  obtain ⟨i, rfl⟩ := hodd
  simp only [zpow_natCast] at hz4
  have e : (1 + 6 * 3 ^ (2 * i + 1) + 3 * (3 ^ (2 * i + 1)) ^ 2 + 8 * 4 ^ (2 * i + 1)
      + 6 * 5 ^ (2 * i + 1) : ℤ) = 24 * z4 := by
    have e' : ((1 + 6 * 3 ^ (2 * i + 1) + 3 * (3 ^ (2 * i + 1)) ^ 2 + 8 * 4 ^ (2 * i + 1)
        + 6 * 5 ^ (2 * i + 1) : ℤ) : ℚ) = ((24 * z4 : ℤ) : ℚ) := by
      push_cast
      rw [← hz4]; ring
    exact_mod_cast e'
  have h3 : (3 : ℤ) ^ (2 * i + 1) % 8 = 3 := by
    have := A177431_pow9 i
    rw [pow_succ, pow_mul]; norm_num; omega
  have h5 : (5 : ℤ) ^ (2 * i + 1) % 8 = 5 := by
    have := A177431_pow25 i
    rw [pow_succ, pow_mul]; norm_num; omega
  generalize (3 : ℤ) ^ (2 * i + 1) = x at e h3
  generalize (5 : ℤ) ^ (2 * i + 1) = y at e h5
  generalize (4 : ℤ) ^ (2 * i + 1) = w at e
  have hx2 : x ^ 2 % 8 = 1 := by rw [pow_two, Int.mul_emod, h3]; norm_num
  generalize x ^ 2 = x2 at e hx2
  omega
