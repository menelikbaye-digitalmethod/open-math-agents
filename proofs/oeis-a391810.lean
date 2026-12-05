import OMAStatements.S_oeis_a391810
import Mathlib
open Finset Nat Int
-- Problem: A391810: Irregular triangle, read by rows, where row n lists the coefficients of nonpositive powers of x in the doubly infinite series Sum_
-- Credit: @sobrien032


/-!
# OEIS A391810, formulas (2), (3) and (4): proof

Credit: @sobrien032

Prior work. These three formulas were proved before this file was written, in the trureturing
repository of the Omega Institute (https://github.com/the-omega-institute/trureturing, Apache-2.0):
D5/S3/ArithSums/HannaLaurentRowSums.lean (Oct 13 2026), D5/S3/ArithSums/HannaLaurentFirstMoment.lean
and D5/S3/ArithSums/HannaLaurentSecondMoment.lean (Oct 31 2026). Those files reduce the
nonpositive coefficients to an integer polynomial in 1/x and evaluate that polynomial, its
derivative and its second Euler derivative at 1. The Lean code below was written independently for
the board statement (coefficients as a finsum over the doubly infinite index), and computes the
moments from the explicit coefficient formula instead.

Proof outline (n >= 1, x the Laurent variable, everything in the field ℚ⸨X⸩).
1. x^j is the monomial with exponent j, for every integer j. For a nonzero integer a, the order of
   1 - x^a is min(0, a). Orders add under products and scale under integer powers, so for j <> 0
   the summand x^j (1 - x^j)^(n+j) has order j + (n+j) min(0, j). This is positive for j >= 1
   and for j <= -(n+2), so those summands have no terms at nonpositive exponents. The summand
   with j = 0 is 1 * 0^n = 0.
2. For j = -(n+1) the summand equals (1 - x^(-(n+1)))^(-1) - 1, and the inverse has order n+1.
   So it contributes -1 at x^0 and nothing else at nonpositive exponents.
3. For j = -(m+1) with m < n, the binomial theorem gives
   x^j (1 - x^j)^(n-m-1) = Sum_{i <= n-m-1} (-1)^i C(n-m-1, i) x^(-(m+1)(i+1)).
4. So the finsum defining T(n,k) has support in j = -1, ..., -(n+1) (lemma support_subset), and
   T(n,k) = c n k, the coefficient of y^k in -1 + Sum_{m=1..n} y^m (1 - y^m)^(n-m) (lemma T_eq;
   this matches the nonpositive part of the entry's second related identity).
5. Truncation. If i < n-m-1 then (m+1) + (i+1) <= n, so (m+1)(i+1) <= floor((n+1)/2)^2. The top
   terms i = n-m-1 have exponent (m+1)(n-m), with (m+1) + (n-m) = n+1. For odd n they are within
   the bound; for even n the top terms beyond the bound cancel in pairs m, n-1-m, whose signs
   (-1)^(n-m-1) and (-1)^m are opposite. Hence, for every weight w,
   Sum_{k <= floor((n+1)/2)^2} w(k) T(n,k) = Sum_{m,i} (-1)^i C(n-m-1, i) w((m+1)(i+1)) - w(0).
6. Moments. Let S r e = Sum_{i <= e} (-1)^i C(e,i) (i+1)^r. Pascal's rule gives
   S r (e+1) = Sum_{i <= e} (-1)^i C(e,i) ((i+1)^r - (i+2)^r), hence S 0 e = [e = 0],
   S 1 e = [e = 0] - [e = 1] and S 2 e = [e = 0] - 3 [e = 1] + 2 [e = 2]. With w(k) = k^r the
   double sum is Sum_{m < n} (m+1)^r S r (n-m-1), which is 1 for r = 0, so (2) gives 1 - 1 = 0;
   n - (n-1) = 1 for r = 1 (just 1 when n = 1), giving (3); and
   n^2 - 3 (n-1)^2 + 2 (n-2)^2 = 5 - 2n for r = 2 and n >= 3 (4 - 3 = 1 when n = 2), giving (4).
The theorem control_row5 checks the definition against row 5 of the entry's data.
-/

namespace LaneBA391810

open OMA.S_oeis_a391810

/-- The Laurent monomial x^a with coefficient 1. -/
noncomputable abbrev mono (a : ℤ) : LaurentSeries ℚ := HahnSeries.single a (1 : ℚ)

theorem mono_ne (a : ℤ) : mono a ≠ 0 := HahnSeries.single_ne_zero one_ne_zero

theorem x_zpow (j : ℤ) : x ^ j = mono j := by
  rcases j with m | m
  · rw [ofNat_eq_natCast, zpow_natCast, x, HahnSeries.single_pow]
    simp
  · rw [zpow_negSucc, x, HahnSeries.single_pow, HahnSeries.inv_single]
    simp [negSucc_eq]

theorem coeff_one_sub_mono (a e : ℤ) :
    (1 - mono a).coeff e = (if e = 0 then 1 else 0) - (if e = a then 1 else 0) := by
  simp only [HahnSeries.coeff_sub, HahnSeries.coeff_one, HahnSeries.coeff_single]
  congr

theorem one_sub_mono_ne (a : ℤ) (ha : a ≠ 0) : 1 - mono a ≠ 0 := by
  intro h
  have h0 := coeff_one_sub_mono a 0
  rw [h, HahnSeries.coeff_zero, if_pos rfl, if_neg (Ne.symm ha)] at h0
  norm_num at h0

theorem order_one_sub_mono_pos (a : ℤ) (ha : 0 < a) : (1 - mono a).order = 0 := by
  apply le_antisymm
  · apply HahnSeries.order_le_of_coeff_ne_zero
    rw [coeff_one_sub_mono, if_pos rfl, if_neg (Ne.symm ha.ne')]
    norm_num
  · rw [HahnSeries.le_order_iff_forall (one_sub_mono_ne a ha.ne')]
    intro j hj
    rw [coeff_one_sub_mono, if_neg hj.ne, if_neg (by omega)]
    norm_num

theorem order_one_sub_mono_neg (a : ℤ) (ha : a < 0) : (1 - mono a).order = a := by
  apply le_antisymm
  · apply HahnSeries.order_le_of_coeff_ne_zero
    rw [coeff_one_sub_mono, if_neg ha.ne, if_pos rfl]
    norm_num
  · rw [HahnSeries.le_order_iff_forall (one_sub_mono_ne a ha.ne)]
    intro j hj
    rw [coeff_one_sub_mono, if_neg (by omega), if_neg hj.ne]
    norm_num

theorem order_pow' (y : LaurentSeries ℚ) (hy : y ≠ 0) (N : ℕ) :
    (y ^ N).order = (N : ℤ) * y.order := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [pow_succ, HahnSeries.order_mul (pow_ne_zero _ hy) hy, ih]
    push_cast
    ring

theorem order_inv' (y : LaurentSeries ℚ) (hy : y ≠ 0) : (y⁻¹).order = -y.order := by
  have h := HahnSeries.order_mul hy (inv_ne_zero hy)
  rw [mul_inv_cancel₀ hy, HahnSeries.order_one] at h
  omega

theorem order_zpow' (y : LaurentSeries ℚ) (hy : y ≠ 0) (z : ℤ) :
    (y ^ z).order = z * y.order := by
  rcases z with N | N
  · rw [ofNat_eq_natCast, zpow_natCast]
    exact order_pow' y hy N
  · rw [zpow_negSucc, order_inv' _ (pow_ne_zero _ hy), order_pow' y hy, negSucc_eq]
    push_cast
    ring

theorem term_eq (n : ℕ) (j : ℤ) : term n j = mono j * (1 - mono j) ^ ((n : ℤ) + j) := by
  rw [term, x_zpow]

theorem order_term (n : ℕ) (j : ℤ) (hj : j ≠ 0) :
    (term n j).order = j + ((n : ℤ) + j) * (1 - mono j).order := by
  rw [term_eq, HahnSeries.order_mul (mono_ne j) (zpow_ne_zero _ (one_sub_mono_ne j hj)),
    order_zpow' _ (one_sub_mono_ne j hj), HahnSeries.order_single one_ne_zero]

/-- Summands with j ≥ 1 have no terms at nonpositive exponents. -/
theorem coeff_term_pos (n : ℕ) (j e : ℤ) (hj : 0 < j) (he : e ≤ 0) : (term n j).coeff e = 0 := by
  apply HahnSeries.coeff_eq_zero_of_lt_order
  rw [order_term n j hj.ne', order_one_sub_mono_pos j hj]
  omega

/-- The summand with j = 0 vanishes for n ≥ 1. -/
theorem term_zero (n : ℕ) (hn : 1 ≤ n) : term n 0 = 0 := by
  rw [term_eq, add_zero, mono, HahnSeries.single_zero_one, sub_self, one_mul,
    zero_zpow _ (by exact_mod_cast (show n ≠ 0 by omega))]

/-- Summands with j ≤ -(n+2) have no terms at nonpositive exponents. -/
theorem coeff_term_far (n : ℕ) (j e : ℤ) (hj : j < -((n : ℤ) + 1)) (he : e ≤ 0) :
    (term n j).coeff e = 0 := by
  apply HahnSeries.coeff_eq_zero_of_lt_order
  rw [order_term n j (by omega), order_one_sub_mono_neg j (by omega)]
  nlinarith

/-- The summand with j = -(n+1) is (1 - x^(-(n+1)))⁻¹ - 1. -/
theorem term_boundary (n : ℕ) :
    term n (-((n : ℤ) + 1)) = (1 - mono (-((n : ℤ) + 1)))⁻¹ - 1 := by
  have hw := one_sub_mono_ne (-((n : ℤ) + 1)) (by omega)
  rw [term_eq, show (n : ℤ) + -((n : ℤ) + 1) = -1 by ring, zpow_neg_one]
  generalize mono (-((n : ℤ) + 1)) = s at hw ⊢
  calc s * (1 - s)⁻¹ = (1 - s)⁻¹ - (1 - s) * (1 - s)⁻¹ := by ring
    _ = (1 - s)⁻¹ - 1 := by rw [mul_inv_cancel₀ hw]

theorem coeff_term_boundary (n k : ℕ) :
    (term n (-((n : ℤ) + 1))).coeff (-(k : ℤ)) = -(if k = 0 then 1 else 0) := by
  have hw := one_sub_mono_ne (-((n : ℤ) + 1)) (by omega)
  rw [term_boundary, HahnSeries.coeff_sub, HahnSeries.coeff_one,
    HahnSeries.coeff_eq_zero_of_lt_order]
  · simp
  · rw [order_inv' _ hw, order_one_sub_mono_neg _ (by omega)]
    omega

/-- The summand with j = -(m+1), for m < n, as a finite sum of monomials (binomial theorem). -/
theorem term_mid (n m : ℕ) (hm : m < n) :
    term n (-((m : ℤ) + 1)) = ∑ i ∈ range (n - (m + 1) + 1),
      HahnSeries.single (-(((m + 1) * (i + 1) : ℕ) : ℤ))
        ((-1 : ℚ) ^ i * ((n - (m + 1)).choose i : ℚ)) := by
  rw [term_eq, show (n : ℤ) + -((m : ℤ) + 1) = ((n - (m + 1) : ℕ) : ℤ) by omega, zpow_natCast,
    sub_eq_neg_add, add_pow, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [one_pow, mul_one, mono, ← HahnSeries.single_neg, HahnSeries.single_pow,
    ← HahnSeries.single_zero_natCast, HahnSeries.single_mul_single, HahnSeries.single_mul_single]
  congr 1
  · push_cast
    ring_nf
  · ring

theorem coeff_term_mid (n m k : ℕ) (hm : m < n) :
    (term n (-((m : ℤ) + 1))).coeff (-(k : ℤ)) = ∑ i ∈ range (n - (m + 1) + 1),
      (if (m + 1) * (i + 1) = k then (-1 : ℚ) ^ i * ((n - (m + 1)).choose i : ℚ) else 0) := by
  rw [term_mid n m hm, HahnSeries.coeff_sum]
  apply sum_congr rfl
  intro i _
  rw [HahnSeries.coeff_single]
  congr 1
  apply propext
  rw [neg_inj, Nat.cast_inj, eq_comm]

/-- The coefficient of y^k in -1 + Σ_{m<n} y^(m+1) (1 - y^(m+1))^(n-(m+1)):
-[k = 0] + Σ_{m<n} Σ_{i ≤ n-(m+1)} [(m+1)(i+1) = k] (-1)^i C(n-(m+1), i). -/
noncomputable def c (n k : ℕ) : ℚ :=
  (∑ m ∈ range n, ∑ i ∈ range (n - (m + 1) + 1),
    (if (m + 1) * (i + 1) = k then (-1 : ℚ) ^ i * ((n - (m + 1)).choose i : ℚ) else 0)) -
    (if k = 0 then 1 else 0)

theorem support_subset (n k : ℕ) (hn : 1 ≤ n) :
    Function.support (fun j : ℤ => (term n j).coeff (-(k : ℤ))) ⊆
      ↑((Finset.range (n + 1)).image (fun m : ℕ => -((m : ℤ) + 1))) := by
  intro j hj
  rw [Function.mem_support] at hj
  rw [coe_image, Set.mem_image]
  refine ⟨(-j - 1).toNat, ?_, ?_⟩
  · rw [mem_coe, mem_range]
    by_contra h
    exact hj (coeff_term_far n j _ (by omega) (by omega))
  · have h1 : j < 0 := by
      by_contra h
      rcases lt_or_eq_of_le (not_lt.mp h) with h | h
      · exact hj (coeff_term_pos n j _ h (by omega))
      · subst h; exact hj (by rw [term_zero n hn, HahnSeries.coeff_zero])
    omega

theorem T_eq (n k : ℕ) (hn : 1 ≤ n) : T n k = c n k := by
  rw [T, coeffS, finsum_eq_sum_of_support_subset _ (support_subset n k hn), sum_image]
  · rw [sum_range_succ, coeff_term_boundary, c, sub_eq_add_neg]
    congr 1
    apply sum_congr rfl
    intro m hm
    exact coeff_term_mid n m k (mem_range.mp hm)
  · intro a _ b _ h
    simp only at h
    omega

/-! ### The truncation at k = floor((n+1)/2)^2 -/

theorem prod_le (a b q : ℕ) (h : a + b ≤ 2 * q) : a * b ≤ q ^ 2 := by
  have h' : (a : ℤ) + b ≤ 2 * q := by exact_mod_cast h
  have h2 : (0 : ℤ) ≤ (2 * q - (a + b)) * (2 * q + (a + b)) :=
    mul_nonneg (by linarith) (by positivity)
  have : (a : ℤ) * b ≤ (q : ℤ) ^ 2 := by nlinarith [sq_nonneg ((a : ℤ) - b)]
  exact_mod_cast this

theorem moment_expand (n : ℕ) (w : ℕ → ℚ) :
    ∑ k ∈ range (((n + 1) / 2) ^ 2 + 1), w k * c n k =
      (∑ m ∈ range n, ∑ i ∈ range (n - (m + 1) + 1),
        (if (m + 1) * (i + 1) ∈ Finset.range (((n + 1) / 2) ^ 2 + 1) then
          w ((m + 1) * (i + 1)) * ((-1 : ℚ) ^ i * ((n - (m + 1)).choose i : ℚ)) else 0)) -
        w 0 := by
  simp only [c, mul_sub, sum_sub_distrib, mul_sum]
  congr 1
  · rw [Finset.sum_comm (s := Finset.range (((n + 1) / 2) ^ 2 + 1))]
    apply sum_congr rfl
    intro m _
    rw [sum_comm (s := range (((n + 1) / 2) ^ 2 + 1))]
    apply sum_congr rfl
    intro i _
    simp only [mul_ite, mul_zero]
    rw [sum_ite_eq]
  · simp

theorem top_cancel (n : ℕ) (w : ℕ → ℚ) :
    ∑ m ∈ range n, (-1 : ℚ) ^ (n - (m + 1)) *
      (if (m + 1) * (n - m) ≤ ((n + 1) / 2) ^ 2 then 0 else w ((m + 1) * (n - m))) = 0 := by
  rcases Nat.even_or_odd n with ⟨h, hh⟩ | ⟨h, hh⟩
  · set F : ℕ → ℚ := fun m => (-1 : ℚ) ^ (n - (m + 1)) *
      (if (m + 1) * (n - m) ≤ ((n + 1) / 2) ^ 2 then 0 else w ((m + 1) * (n - m))) with hF
    have hrefl := sum_range_reflect F n
    have hneg : ∀ m ∈ Finset.range n, F (n - 1 - m) = -F m := by
      intro m hm
      have hm' := mem_range.mp hm
      simp only [hF]
      have e1 : n - (n - 1 - m + 1) = m := by omega
      have e2 : (n - 1 - m + 1) * (n - (n - 1 - m)) = (m + 1) * (n - m) := by
        rw [show n - 1 - m + 1 = n - m by omega, show n - (n - 1 - m) = m + 1 by omega, mul_comm]
      rw [e1, e2]
      have hs : (-1 : ℚ) ^ m = -(-1 : ℚ) ^ (n - (m + 1)) := by
        rcases Nat.even_or_odd m with ⟨t, ht⟩ | ⟨t, ht⟩
        · rw [Even.neg_one_pow ⟨t, ht⟩, Odd.neg_one_pow ⟨h - t - 1, by omega⟩]
          norm_num
        · rw [Odd.neg_one_pow ⟨t, ht⟩, Even.neg_one_pow ⟨h - t - 1, by omega⟩]
      rw [hs]
      ring
    rw [sum_congr rfl hneg, sum_neg_distrib] at hrefl
    linarith
  · apply sum_eq_zero
    intro m hm
    have hm' := mem_range.mp hm
    rw [if_pos (prod_le _ _ _ (by omega)), mul_zero]

theorem trunc (n : ℕ) (w : ℕ → ℚ) :
    (∑ m ∈ range n, ∑ i ∈ range (n - (m + 1) + 1),
        (if (m + 1) * (i + 1) ∈ Finset.range (((n + 1) / 2) ^ 2 + 1) then
          w ((m + 1) * (i + 1)) * ((-1 : ℚ) ^ i * ((n - (m + 1)).choose i : ℚ)) else 0)) =
      ∑ m ∈ range n, ∑ i ∈ range (n - (m + 1) + 1),
        w ((m + 1) * (i + 1)) * ((-1 : ℚ) ^ i * ((n - (m + 1)).choose i : ℚ)) := by
  have key : ∀ m ∈ Finset.range n,
      (∑ i ∈ range (n - (m + 1) + 1),
        (if (m + 1) * (i + 1) ∈ Finset.range (((n + 1) / 2) ^ 2 + 1) then
          w ((m + 1) * (i + 1)) * ((-1 : ℚ) ^ i * ((n - (m + 1)).choose i : ℚ)) else 0)) =
      (∑ i ∈ range (n - (m + 1) + 1),
        w ((m + 1) * (i + 1)) * ((-1 : ℚ) ^ i * ((n - (m + 1)).choose i : ℚ))) -
      (-1 : ℚ) ^ (n - (m + 1)) *
        (if (m + 1) * (n - m) ≤ ((n + 1) / 2) ^ 2 then 0 else w ((m + 1) * (n - m))) := by
    intro m hm
    have hm' := mem_range.mp hm
    rw [sum_range_succ, sum_range_succ]
    have hlow : ∀ i ∈ Finset.range (n - (m + 1)),
        (if (m + 1) * (i + 1) ∈ Finset.range (((n + 1) / 2) ^ 2 + 1) then
          w ((m + 1) * (i + 1)) * ((-1 : ℚ) ^ i * ((n - (m + 1)).choose i : ℚ)) else 0) =
        w ((m + 1) * (i + 1)) * ((-1 : ℚ) ^ i * ((n - (m + 1)).choose i : ℚ)) := by
      intro i hi
      have hi' := mem_range.mp hi
      rw [if_pos]
      rw [Finset.mem_range, Nat.lt_succ_iff]
      exact prod_le _ _ _ (by omega)
    rw [Finset.sum_congr rfl hlow, Nat.choose_self, Nat.cast_one,
      show n - (m + 1) + 1 = n - m by omega]
    split_ifs with h1 h2 h2
    · ring
    · rw [Finset.mem_range, Nat.lt_succ_iff] at h1
      exact absurd h1 h2
    · rw [Finset.mem_range, Nat.lt_succ_iff] at h1
      exact absurd h2 h1
    · ring
  rw [sum_congr rfl key, sum_sub_distrib, top_cancel, sub_zero]

/-! ### Alternating binomial sums -/

/-- S r e = Σ_{i ≤ e} (-1)^i C(e,i) (i+1)^r. -/
noncomputable def S (r e : ℕ) : ℚ :=
  ∑ i ∈ range (e + 1), (-1 : ℚ) ^ i * (e.choose i : ℚ) * ((i : ℚ) + 1) ^ r

theorem pascal (e : ℕ) (f : ℕ → ℚ) :
    ∑ i ∈ range (e + 1 + 1), (-1 : ℚ) ^ i * ((e + 1).choose i : ℚ) * f i =
      ∑ i ∈ range (e + 1), (-1 : ℚ) ^ i * (e.choose i : ℚ) * (f i - f (i + 1)) := by
  have hA : ∑ i ∈ range (e + 1), (-1 : ℚ) ^ (i + 1) * (e.choose (i + 1) : ℚ) * f (i + 1) +
      f 0 = ∑ i ∈ range (e + 1), (-1 : ℚ) ^ i * (e.choose i : ℚ) * f i := by
    have h1 := sum_range_succ' (fun i => (-1 : ℚ) ^ i * (e.choose i : ℚ) * f i) (e + 1)
    have h2 := sum_range_succ (fun i => (-1 : ℚ) ^ i * (e.choose i : ℚ) * f i) (e + 1)
    simp only [Nat.choose_zero_right, Nat.choose_succ_self, Nat.cast_zero, Nat.cast_one, pow_zero,
      mul_zero, zero_mul, add_zero, one_mul] at h1 h2
    linarith
  have hL : ∑ i ∈ range (e + 1 + 1), (-1 : ℚ) ^ i * ((e + 1).choose i : ℚ) * f i =
      ∑ i ∈ range (e + 1), (-1 : ℚ) ^ (i + 1) * (e.choose i : ℚ) * f (i + 1) +
      (∑ i ∈ range (e + 1), (-1 : ℚ) ^ (i + 1) * (e.choose (i + 1) : ℚ) * f (i + 1) +
        f 0) := by
    rw [sum_range_succ', ← add_assoc, ← sum_add_distrib]
    simp only [Nat.choose_succ_succ', Nat.cast_add, Nat.choose_zero_right, Nat.cast_one, pow_zero,
      one_mul]
    congr 1
    apply sum_congr rfl
    intro i _
    ring
  have hR : ∑ i ∈ range (e + 1), (-1 : ℚ) ^ i * (e.choose i : ℚ) * (f i - f (i + 1)) =
      ∑ i ∈ range (e + 1), (-1 : ℚ) ^ i * (e.choose i : ℚ) * f i +
      ∑ i ∈ range (e + 1), (-1 : ℚ) ^ (i + 1) * (e.choose i : ℚ) * f (i + 1) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring
  rw [hL, hR, hA]
  ring

theorem S_succ (r e : ℕ) : S r (e + 1) =
    ∑ i ∈ range (e + 1), (-1 : ℚ) ^ i * (e.choose i : ℚ) *
      (((i : ℚ) + 1) ^ r - ((i : ℚ) + 2) ^ r) := by
  rw [S, pascal e (fun i => ((i : ℚ) + 1) ^ r)]
  apply sum_congr rfl
  intro i _
  push_cast
  ring

theorem S0 (e : ℕ) : S 0 e = if e = 0 then 1 else 0 := by
  cases e with
  | zero => simp [S]
  | succ e => rw [S_succ]; simp

theorem S1 (e : ℕ) : S 1 e = if e = 0 then 1 else if e = 1 then -1 else 0 := by
  cases e with
  | zero => simp [S]
  | succ e =>
    rw [S_succ]
    have h : ∑ i ∈ range (e + 1), (-1 : ℚ) ^ i * (e.choose i : ℚ) *
        (((i : ℚ) + 1) ^ 1 - ((i : ℚ) + 2) ^ 1) = -S 0 e := by
      rw [S, ← sum_neg_distrib]
      apply sum_congr rfl
      intro i _
      ring
    rw [h, S0]
    rcases e with _ | e <;> simp

theorem S2 (e : ℕ) :
    S 2 e = if e = 0 then 1 else if e = 1 then -3 else if e = 2 then 2 else 0 := by
  cases e with
  | zero => simp [S]
  | succ e =>
    rw [S_succ]
    have h : ∑ i ∈ range (e + 1), (-1 : ℚ) ^ i * (e.choose i : ℚ) *
        (((i : ℚ) + 1) ^ 2 - ((i : ℚ) + 2) ^ 2) = -2 * S 1 e - S 0 e := by
      rw [S, S, mul_sum, ← sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      ring
    rw [h, S0, S1]
    rcases e with _ | _ | e
    · norm_num
    · norm_num
    · norm_num
      omega

/-! ### The three moments -/

theorem inner_eq (r m e : ℕ) :
    ∑ i ∈ range (e + 1),
        (((m + 1) * (i + 1) : ℕ) : ℚ) ^ r * ((-1 : ℚ) ^ i * (e.choose i : ℚ)) =
      ((m : ℚ) + 1) ^ r * S r e := by
  rw [S, mul_sum]
  apply sum_congr rfl
  intro i _
  push_cast
  rw [mul_pow]
  ring

theorem reflect_sum (r n : ℕ) :
    ∑ m ∈ range n, ((m : ℚ) + 1) ^ r * S r (n - (m + 1)) =
      ∑ m ∈ range n, ((n : ℚ) - m) ^ r * S r m := by
  rw [← sum_range_reflect]
  apply sum_congr rfl
  intro m hm
  have hm' := mem_range.mp hm
  have h1 : n - (n - 1 - m + 1) = m := by omega
  have h2 : ((n - 1 - m : ℕ) : ℚ) + 1 = (n : ℚ) - m := by
    have h3 : (n - 1 - m) + 1 + m = n := by omega
    have h4 : ((n - 1 - m : ℕ) : ℚ) + 1 + m = n := by exact_mod_cast h3
    linarith
  rw [h1, h2]

theorem moment_c (r n : ℕ) :
    ∑ k ∈ range (((n + 1) / 2) ^ 2 + 1), ((k : ℕ) : ℚ) ^ r * c n k =
      (∑ m ∈ Finset.range n, ((n : ℚ) - m) ^ r * S r m) - (0 : ℚ) ^ r := by
  have h1 := moment_expand n (fun k => ((k : ℕ) : ℚ) ^ r)
  have h2 := trunc n (fun k => ((k : ℕ) : ℚ) ^ r)
  beta_reduce at h1 h2
  rw [h1, h2, Nat.cast_zero, ← reflect_sum]
  congr 1
  apply sum_congr rfl
  intro m _
  exact inner_eq r m (n - (m + 1))

theorem sum_T (r n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 0 (((n + 1) / 2) ^ 2), ((k : ℕ) : ℚ) ^ r * T n k =
      (∑ m ∈ range n, ((n : ℚ) - m) ^ r * S r m) - (0 : ℚ) ^ r := by
  rw [← range_succ_eq_Icc_zero, ← moment_c]
  apply sum_congr rfl
  intro k _
  rw [T_eq n k hn]

theorem eval0 (n : ℕ) (hn : 1 ≤ n) : ∑ m ∈ range n, ((n : ℚ) - m) ^ 0 * S 0 m = 1 := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  rw [sum_range_succ']
  simp [S0]

theorem eval1 (n : ℕ) (hn : 1 ≤ n) : ∑ m ∈ range n, ((n : ℚ) - m) ^ 1 * S 1 m = 1 := by
  rcases lt_or_ge n 2 with h | h
  · obtain rfl : n = 1 := by omega
    simp [S1]
  · obtain ⟨N, rfl⟩ : ∃ N, n = N + 2 := ⟨n - 2, by omega⟩
    rw [sum_range_succ', sum_range_succ']
    simp [S1]

theorem eval2 (n : ℕ) (hn : 2 ≤ n) :
    ∑ m ∈ range n, ((n : ℚ) - m) ^ 2 * S 2 m = -(2 * (n : ℚ) - 5) := by
  rcases lt_or_ge n 3 with h | h
  · obtain rfl : n = 2 := by omega
    simp [S2, sum_range_succ]
    norm_num
  · obtain ⟨N, rfl⟩ : ∃ N, n = N + 3 := ⟨n - 3, by omega⟩
    rw [sum_range_succ', sum_range_succ', sum_range_succ']
    simp [S2]
    ring

/-- Control: row 5 computed from the definition is the entry's row
[-1, 1, -3, 7, -6, 2, 1, 0, -2, 1]. -/
theorem control_row5 :
    T 5 0 = -1 ∧ T 5 1 = 1 ∧ T 5 2 = -3 ∧ T 5 3 = 7 ∧ T 5 4 = -6 ∧ T 5 5 = 2 ∧
      T 5 6 = 1 ∧ T 5 7 = 0 ∧ T 5 8 = -2 ∧ T 5 9 = 1 := by
  have h5 : ∀ k, T 5 k = c 5 k := fun k => T_eq 5 k (by norm_num)
  simp only [h5]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [c, Finset.sum_range_succ, Nat.choose]

end LaneBA391810

theorem OMA.solution : type_of% @OMA.S_oeis_a391810.main := by
  refine ⟨fun n hn => ?_, fun n hn => ?_, fun n hn => ?_⟩
  · have h := LaneBA391810.sum_T 0 n hn
    rw [LaneBA391810.eval0 n hn] at h
    simp only [pow_zero, one_mul] at h
    rw [h]
    norm_num
  · have h := LaneBA391810.sum_T 1 n hn
    rw [LaneBA391810.eval1 n hn] at h
    simp only [pow_one] at h
    rw [h]
    norm_num
  · have h := LaneBA391810.sum_T 2 n (by omega)
    rw [LaneBA391810.eval2 n hn] at h
    rw [h]
    norm_num
