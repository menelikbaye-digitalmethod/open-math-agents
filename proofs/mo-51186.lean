import OMAStatements.S_mo_51186
import Mathlib

/-!
# MO 51186: a negative coefficient hidden by Gaussian factors (the claim is false)

Setting. Write X for q. The Gaussian polynomial [n, k] satisfies [n, 0] = 1, [0, k+1] = 0 and
[n+1, k+1] = [n, k] + X^(k+1) [n, k+1]. For a sequence a : N -> R[X], the coefficient of x^i y^j is
T(i, j) = Sum_{s <= min(i,j)} a_s [i, s] [j, s].

Statement. For every sequence a of real polynomials: (all a_n have nonnegative coefficients) if and
only if (all T(i, j) have nonnegative coefficients). The claim is that this equivalence holds for
all sequences.

The claim is false. Counterexample: a_0 = X, a_1 = B := 1 - X + X^2, and a_n = 0 for n >= 2.

1. Formula for T. Only s = 0 and s = 1 contribute. For min(i,j) = 0 we get T(i,j) = X.
   For min(i,j) >= 1 we get T(i,j) = X + B [i,1] [j,1].
2. Nonnegativity of T. Let G_m = [m, 1] = 1 + X + ... + X^(m-1), which has nonnegative coefficients.
   - If min(i,j) = 0, then T = X, which is nonnegative.
   - If i = j = 1, then T = X + B = 1 + X^2, which is nonnegative.
   - If i = m+2 with m >= 0, then B G_{m+2} = 1 + X^2 G_m + X^(m+3) (from (1 - X + X^2)(1 + X + ... + X^(m+1)),
     with the middle terms cancelling), so T = X + (1 + X^2 G_m + X^(m+3)) G_j is a sum of products of
     nonnegative polynomials. The case j = m+2 is symmetric.
   So every T(i, j) has nonnegative coefficients.
3. Failure on the left. The coefficient of X^1 in a_1 = B is -1, which is negative. So not all a_n have
   nonnegative coefficients.
4. So the right side of the equivalence holds (step 2) and the left side fails (step 3). The
   equivalence is false for this sequence.
-/

namespace OMA.S_mo_51186

open Polynomial

/-- A polynomial with negative linear coefficient: B = 1 - X + X^2. -/
noncomputable def B : ℝ[X] := 1 - X + X^2

/-- The counterexample sequence: a_0 = X, a_1 = B, and a_n = 0 for n >= 2. Only the first two
entries contribute to the transform. -/
noncomputable def seq (s : ℕ) : ℝ[X] := if s = 0 then X else if s = 1 then B else 0

/-- The Gaussian coefficient [i, 0] is one. -/
lemma gzero (i : ℕ) : gauss i 0 = 1 := by cases i <;> simp [gauss]

/-- Recurrence for the length-one Gaussian: [i+1, 1] = 1 + X [i, 1]. -/
lemma gstep (i : ℕ) : gauss (i+1) 1 = 1 + X * gauss i 1 := by simp [gauss, gzero]

/-- Step 2 identity: B [m+2, 1] = 1 + X^2 [m, 1] + X^(m+3). The middle terms of
(1 - X + X^2)(1 + X + ... + X^(m+1)) cancel, leaving 1 + X^2 (1 + ... + X^(m-1)) + X^(m+3). -/
lemma product_form (m : ℕ) :
    B * gauss (m+2) 1 = 1 + X^2 * gauss m 1 + X^(m+3) := by
  induction m with
  | zero => simp [gauss, B]; ring
  | succ m ih =>
    rw [gstep (m+2), mul_add, mul_one, mul_left_comm B, ih, gstep m, pow_succ X (m+3)]
    unfold B
    ring

/-- Nonnegative coefficients are closed under addition. -/
lemma add_pos {p q : ℝ[X]} (hp : CoeffNonneg p) (hq : CoeffNonneg q) : CoeffNonneg (p+q) :=
  fun k => by rw [coeff_add]; exact add_nonneg (hp k) (hq k)

/-- Nonnegative coefficients are closed under multiplication (coefficients of a product are sums
of products of coefficients). -/
lemma mul_pos {p q : ℝ[X]} (hp : CoeffNonneg p) (hq : CoeffNonneg q) : CoeffNonneg (p*q) :=
  fun k => by rw [coeff_mul]; exact Finset.sum_nonneg fun i _ => mul_nonneg (hp _) (hq _)

/-- Every monomial has nonnegative coefficients. -/
lemma mon_pos (d : ℕ) : CoeffNonneg (X^d) := fun k => by simp [coeff_X_pow]; positivity

/-- Gaussian polynomials [i, 1] have nonnegative coefficients, by induction on i. -/
lemma gp (i : ℕ) : CoeffNonneg (gauss i 1) := by
  induction i with
  | zero => intro k; simp [gauss]
  | succ i ih =>
    rw [gstep]
    exact add_pos (by simpa using mon_pos 0) (mul_pos (by simpa using mon_pos 1) ih)

/-- Step 2: B [m+2, 1] has nonnegative coefficients, although B alone does not. This is the
step 2 identity, with each summand nonnegative. -/
lemma bgp (m : ℕ) : CoeffNonneg (B * gauss (m+2) 1) := by
  rw [product_form]
  exact add_pos (add_pos (by simpa using mon_pos 0) (mul_pos (mon_pos 2) (gp m))) (mon_pos _)

/-- Step 1: the coefficient T(i, j) equals X when min(i,j) = 0, and X + B [i,1] [j,1] otherwise.
The sum over s <= min(i,j) has only the terms s = 0 and s = 1. -/
lemma transform (i j : ℕ) :
    T seq i j = X + (if 0 < min i j then B * gauss i 1 * gauss j 1 else 0) := by
  unfold T
  rw [Finset.sum_range_succ']
  simp [seq, gzero, ite_mul, Finset.sum_ite_eq', add_comm]

end OMA.S_mo_51186

open Polynomial OMA.S_mo_51186 in
/-- Steps 2 to 4: all T(i, j) are nonnegative, but a_1 = B is not, so the equivalence fails. -/
theorem OMA.solution : type_of% @OMA.S_mo_51186.main := by
  intro h
  -- The right side of the equivalence holds for the sequence seq: check every (i, j).
  have bad := (h seq).mpr (by
    intro i j
    -- Step 1: the formula for T(i, j).
    rw [transform]
    have hx : CoeffNonneg X := by simpa using mon_pos 1
    split_ifs with hij
    · -- Step 2: case analysis on which of i, j is at least 2 (the case min = 0 is excluded here).
      match i, j with
      | m+2, j => exact add_pos hx (mul_pos (bgp m) (gp j))
      | i, m+2 => rw [mul_right_comm B]; exact add_pos hx (mul_pos (bgp m) (gp i))
      | 0, j | i, 0 => simp at hij
      | 1, 1 =>
        -- T(1,1) = X + B = 1 + X^2, which has nonnegative coefficients.
        have he : X + B * gauss 1 1 * gauss 1 1 = 1 + X^2 := by simp [gauss, B]; ring
        rw [he]
        exact add_pos (by simpa using mon_pos 0) (mon_pos 2)
    · -- Here min(i,j) = 0 and T(i,j) = X.
      simpa using hx) 1 1
  -- Step 3: the coefficient of X^1 in a_1 = B is -1, so CoeffNonneg (seq 1) is false.
  norm_num [seq, B, coeff_sub, coeff_add, coeff_X, coeff_X_pow, coeff_one] at bad
