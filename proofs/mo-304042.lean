import OMAStatements.S_mo_304042
import Mathlib

/-
mo-304042: the maximum of a normalised hypergeometric polynomial on the unit circle.

Let `F(z) = sum c_k z^k` be the polynomial, so `c_0 = 1` and `(k+1)(k+1-a) c_(k+1) = (n-k)(n+a-k) c_k`; all `c_k`
are positive for `k <= n`.

1. Put `u(w) = exp(-i(n+a)w) F(exp(2iw))`. The recurrence of the coefficients gives, by telescoping,
   `sin(w) (u'' + (a^2 - n^2) u) = 2 n cos(w) u'`.
2. Put `Y = u / (1 + cos w)^n`. Then `sin(w) Y'' = 2 n Y' + sin(w) (n / (1 + cos w) - a^2) Y`. The last coefficient is
   positive on `(0, pi/2)`, because `n >= 1` and `a < 1/2`.
3. Let `W = |Y|^2`. Then `W'' = 2 |Y'|^2 + (2n / sin w) W' + 2 (n / (1 + cos w) - a^2) W`, so `W'' > 0` at the critical
   points of `W` in `(0, pi/2)` where `W > 0`. Hence `W` has no maximum over `[0, pi/2]` inside, and
   `W <= max (W(0), W(pi/2))`. As `W` is even and the quotient of the question at `z = exp(2iw)` is
   `2^(-n) |Y(w)|`, its maximum on the circle is its value at `z = 1` or at `z = -1`.
4. Let `A_n = F(1)` and `B_n = F(-1)`. By telescoping, `(n - a) A_n = 2 (2n - 1) A_(n-1)` and
   `(n - a) B_n = -4 (n + a - 1) B_(n-2)`. For the quotient `T_n = 2^n |B_n| / A_n` of the values at `-1` and at `1` this
   gives `T_n = T_(n-2) ((n-1)^2 - a^2) / ((n-1)^2 - 1/4)` with `T_0 = 1` and `T_1 = 2a`.
5. As `a < 1/2`, the factors are larger than 1, so `T_n >= 1` for even `n`.
6. For odd `n = 2m+1`, induction gives `T_n <= 2a (1 + 2x (1 - 1/(m+1)))` with `x = 1/4 - a^2`, and the right side is at
   most `2a (1 + 2x) = 3a - 4a^3 = 1 - (1 + a)(1 - 2a)^2 <= 1`.

Credit: the Lean proof is by yohann-bearzi (Claude Opus 5.5 in Claude Code).
-/

namespace M4.HypCircle
open Finset

/-! ### The coefficients and the values at 1 and -1 -/

noncomputable def c (a : ℝ) (n : ℕ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => c a n k * (((n : ℝ) - k) * (n + a - k)) / (((k : ℝ) + 1) * (k + 1 - a))

theorem den_pos {a : ℝ} (ha : a < 1 / 2) (k : ℕ) : 0 < ((k : ℝ) + 1) * (k + 1 - a) := by
  have h : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  exact mul_pos (by linarith) (by linarith)

theorem c_succ {a : ℝ} (ha : a < 1 / 2) (n k : ℕ) :
    ((k : ℝ) + 1) * (k + 1 - a) * c a n (k + 1) = (n - k) * (n + a - k) * c a n k := by
  have h := (den_pos ha k).ne'
  rw [c, mul_div_assoc', mul_div_assoc, mul_comm]
  rw [div_mul_eq_mul_div, div_eq_iff h] <;> ring

theorem c_pos {a : ℝ} (h0 : 0 < a) (ha : a < 1 / 2) (n : ℕ) : ∀ k, k ≤ n → 0 < c a n k := by
  intro k
  induction k with
  | zero => intro _; rw [c]; exact one_pos
  | succ k ih =>
    intro hk
    have h1 : ((k : ℝ)) + 1 ≤ n := by exact_mod_cast hk
    rw [c]
    refine div_pos (mul_pos (ih (by omega)) (mul_pos (by linarith) (by linarith))) (den_pos ha k)

theorem c_end (a : ℝ) (n : ℕ) : c a n (n + 1) = 0 := by
  rw [c]; simp

theorem c_end' (a : ℝ) (n : ℕ) : c a n (n + 2) = 0 := by
  rw [c, c_end]; simp

theorem c_step {a : ℝ} (ha : a < 1 / 2) (n k : ℕ) : ((n : ℝ) + 1) * (n + 1 + a) * c a n k =
    c a (n + 1) k * ((n + 1 - k) * (n + 1 + a - k)) := by
  induction k with
  | zero => simp [c]
  | succ k ih =>
    have hp := (den_pos ha k).ne'
    have h1 := c_succ ha n k
    have h2 := c_succ ha (n + 1) k
    push_cast at h2 ⊢
    apply mul_left_cancel₀ hp
    linear_combination (((n : ℝ) + 1) * (n + 1 + a)) * h1 + (((n : ℝ) - k) * (n + a - k)) * ih -
      (((n : ℝ) - k) * (n + a - k)) * h2

noncomputable def A (a : ℝ) (n : ℕ) : ℝ := ∑ k ∈ range (n + 1), c a n k

noncomputable def B (a : ℝ) (n : ℕ) : ℝ := ∑ k ∈ range (n + 1), (-1 : ℝ) ^ k * c a n k

theorem A_pos {a : ℝ} (h0 : 0 < a) (ha : a < 1 / 2) (n : ℕ) : 0 < A a n :=
  sum_pos (fun k hk => c_pos h0 ha n k (by have := mem_range.mp hk; omega)) ⟨0, mem_range.mpr (by omega)⟩

theorem A_rec {a : ℝ} (h0 : 0 < a) (ha : a < 1 / 2) (n : ℕ) :
    ((n : ℝ) + 1 - a) * A a (n + 1) = 2 * (2 * n + 1) * A a n := by
  let P : ℕ → ℝ := fun k => c a (n + 1) k * (k * (k - a) * (2 * k - 3 * (n + 1) - a))
  have hterm : ∀ k ∈ range (n + 2), ((n : ℝ) + 1) * (n + 1 + a) *
      (((n : ℝ) + 1 - a) * c a (n + 1) k - 2 * (2 * n + 1) * c a n k) = P (k + 1) - P k := by
    intro k _
    have h1 := c_step ha n k
    have h2 := c_succ ha (n + 1) k
    simp only [P]
    push_cast at h2 ⊢
    linear_combination (-2 * (2 * (n : ℝ) + 1)) * h1 - (2 * ((k : ℝ) + 1) - 3 * (n + 1) - a) * h2
  have hsum := sum_congr rfl hterm
  rw [sum_range_sub, ← mul_sum, sum_sub_distrib, ← mul_sum, ← mul_sum] at hsum
  have hP0 : P 0 = 0 := by simp [P]
  have hP1 : P (n + 2) = 0 := by
    simp only [P]
    rw [c_end a (n + 1), zero_mul]
  have hA : ∑ k ∈ range (n + 2), c a n k = A a n := by
    rw [sum_range_succ, c_end, add_zero, A]
  have hA' : ∑ k ∈ range (n + 2), c a (n + 1) k = A a (n + 1) := rfl
  rw [hP0, hP1, hA, hA', sub_zero] at hsum
  have hne : ((n : ℝ) + 1) * (n + 1 + a) ≠ 0 := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    exact (mul_pos (by linarith) (by linarith)).ne'
  have := (mul_eq_zero.mp hsum).resolve_left hne
  linarith

theorem B_rec {a : ℝ} (h0 : 0 < a) (ha : a < 1 / 2) (n : ℕ) :
    ((n : ℝ) + 2 - a) * B a (n + 2) = -(4 * ((n : ℝ) + 1 + a)) * B a n := by
  let P : ℕ → ℝ := fun k => (-1 : ℝ) ^ k * c a (n + 2) k * (k * (k - a) *
    (-2 * (k : ℝ) ^ 2 + (6 * (n + 2) + 2 * a - 2) * k - 5 * (n + 2) ^ 2 + (3 - 3 * a) * (n + 2) + a))
  have hterm : ∀ k ∈ range (n + 3), ((n : ℝ) + 2) * (n + 1) * (n + 2 + a) *
      (((n : ℝ) + 2 - a) * ((-1 : ℝ) ^ k * c a (n + 2) k) + 4 * ((n : ℝ) + 1 + a) * ((-1 : ℝ) ^ k * c a n k)) =
      P (k + 1) - P k := by
    intro k _
    have h1 := c_step ha n k
    have h1' := c_step ha (n + 1) k
    have h2 := c_succ ha (n + 2) k
    simp only [P]
    push_cast at h1' h2 ⊢
    rw [pow_succ]
    linear_combination ((-1 : ℝ) ^ k * 4 * ((n : ℝ) + 2) * (n + 2 + a)) * h1 +
      ((-1 : ℝ) ^ k * 4 * (((n : ℝ) + 1 - k) * (n + 1 + a - k))) * h1' +
      ((-1 : ℝ) ^ k * (-2 * ((k : ℝ) + 1) ^ 2 + (6 * (n + 2) + 2 * a - 2) * (k + 1) - 5 * (n + 2) ^ 2 +
        (3 - 3 * a) * (n + 2) + a)) * h2
  have hsum := sum_congr rfl hterm
  rw [sum_range_sub, ← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum] at hsum
  have hP0 : P 0 = 0 := by simp [P]
  have hP1 : P (n + 3) = 0 := by
    simp only [P]
    rw [c_end a (n + 2)]
    ring
  have hB : ∑ k ∈ range (n + 3), (-1 : ℝ) ^ k * c a n k = B a n := by
    rw [sum_range_succ, sum_range_succ, c_end, c_end', mul_zero, mul_zero, add_zero, add_zero, B]
  have hB' : ∑ k ∈ range (n + 3), (-1 : ℝ) ^ k * c a (n + 2) k = B a (n + 2) := rfl
  rw [hP0, hP1, hB, hB', sub_zero] at hsum
  have hne : ((n : ℝ) + 2) * (n + 1) * (n + 2 + a) ≠ 0 := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    exact (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)).ne'
  have := (mul_eq_zero.mp hsum).resolve_left hne
  linarith

theorem A_rec2 {a : ℝ} (h0 : 0 < a) (ha : a < 1 / 2) (n : ℕ) :
    ((n : ℝ) + 2 - a) * (n + 1 - a) * A a (n + 2) = 4 * ((2 * n + 3) * (2 * n + 1)) * A a n := by
  have h1 := A_rec h0 ha n
  have h2 := A_rec h0 ha (n + 1)
  push_cast at h2
  linear_combination ((n : ℝ) + 1 - a) * h2 + (2 * (2 * ((n : ℝ) + 1) + 1)) * h1

theorem B_rec_abs {a : ℝ} (h0 : 0 < a) (ha : a < 1 / 2) (n : ℕ) :
    ((n : ℝ) + 2 - a) * |B a (n + 2)| = 4 * ((n : ℝ) + 1 + a) * |B a n| := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h := congrArg abs (B_rec h0 ha n)
  rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by linarith : (0 : ℝ) < (n : ℝ) + 2 - a),
    abs_of_pos (by linarith : (0 : ℝ) < 4 * ((n : ℝ) + 1 + a))] at h
  exact h

theorem even_case {a : ℝ} (h0 : 0 < a) (ha : a < 1 / 2) (m : ℕ) :
    A a (2 * m) ≤ 2 ^ (2 * m) * |B a (2 * m)| := by
  induction m with
  | zero => simp [A, B, c]
  | succ m ih =>
    have e : 2 * (m + 1) = 2 * m + 2 := by ring
    rw [e]
    set n := 2 * m
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h1 := A_rec2 h0 ha n
    have h2 := B_rec_abs h0 ha n
    have hpos : 0 < ((n : ℝ) + 2 - a) * (n + 1 - a) := mul_pos (by linarith) (by linarith)
    refine le_of_mul_le_mul_left ?_ hpos
    rw [h1, pow_add]
    have h3 : ((n : ℝ) + 2 - a) * (n + 1 - a) * (2 ^ n * 2 ^ 2 * |B a (n + 2)|) =
        16 * (((n : ℝ) + 1 + a) * (n + 1 - a)) * (2 ^ n * |B a n|) := by
      linear_combination (4 * 2 ^ n * ((n : ℝ) + 1 - a)) * h2
    rw [h3]
    have h4 : 4 * ((2 * (n : ℝ) + 3) * (2 * n + 1)) ≤ 16 * (((n : ℝ) + 1 + a) * (n + 1 - a)) := by nlinarith
    have hA := (A_pos h0 ha n).le
    calc 4 * ((2 * (n : ℝ) + 3) * (2 * n + 1)) * A a n ≤ 16 * (((n : ℝ) + 1 + a) * (n + 1 - a)) * A a n :=
          mul_le_mul_of_nonneg_right h4 hA
      _ ≤ 16 * (((n : ℝ) + 1 + a) * (n + 1 - a)) * (2 ^ n * |B a n|) := by
          refine mul_le_mul_of_nonneg_left ih (mul_nonneg (by norm_num) (mul_nonneg (by linarith) (by linarith)))

set_option maxHeartbeats 1000000 in
theorem odd_aux {a : ℝ} (h0 : 0 < a) (ha : a < 1 / 2) (m : ℕ) :
    2 ^ (2 * m + 1) * |B a (2 * m + 1)| ≤
      2 * a * (1 + 2 * (1 / 4 - a ^ 2) * (1 - 1 / ((m : ℝ) + 1))) * A a (2 * m + 1) := by
  induction m with
  | zero =>
    have h1a : (1 : ℝ) - a ≠ 0 := (by linarith : (0 : ℝ) < 1 - a).ne'
    have hA : A a 1 = 2 / (1 - a) := by
      simp [A, c, sum_range_succ]
      field_simp
      ring
    have hB : B a 1 = -(2 * a / (1 - a)) := by
      simp [B, c, sum_range_succ]
      field_simp
      ring
    have hb : |B a 1| = 2 * a / (1 - a) := by
      rw [hB, abs_neg, abs_of_nonneg (div_nonneg (by linarith) (by linarith))]
    simp only [mul_zero, zero_add, pow_one, Nat.cast_zero]
    rw [hb, hA]
    apply le_of_eq
    ring
  | succ m ih =>
    have e : 2 * (m + 1) + 1 = 2 * m + 1 + 2 := by ring
    rw [e]
    set n := 2 * m + 1 with hndef
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hnm : (n : ℝ) = 2 * m + 1 := by rw [hndef]; push_cast; ring
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have h1 := A_rec2 h0 ha n
    have h2 := B_rec_abs h0 ha n
    have hpos : 0 < ((n : ℝ) + 2 - a) * (n + 1 - a) := mul_pos (by linarith) (by linarith)
    have hA := A_pos h0 ha n
    refine le_of_mul_le_mul_left ?_ hpos
    have h3 : ((n : ℝ) + 2 - a) * (n + 1 - a) * (2 ^ (n + 2) * |B a (n + 2)|) =
        16 * (((n : ℝ) + 1 + a) * (n + 1 - a)) * (2 ^ n * |B a n|) := by
      rw [pow_add]
      linear_combination (4 * 2 ^ n * ((n : ℝ) + 1 - a)) * h2
    rw [h3]
    push_cast
    set M : ℝ := (m : ℝ) + 1 with hM
    have hM1 : 1 ≤ M := by linarith
    set x : ℝ := 1 / 4 - a ^ 2 with hx
    have hx0 : 0 ≤ x := by rw [hx]; nlinarith
    have hx1 : x ≤ 1 / 4 := by rw [hx]; nlinarith
    have hq : 16 * (((n : ℝ) + 1 + a) * (n + 1 - a)) * (1 + 2 * x * (1 - 1 / M)) ≤
        (1 + 2 * x * (1 - 1 / (M + 1))) * (4 * ((2 * (n : ℝ) + 3) * (2 * n + 1))) := by
      have e1 : ((n : ℝ) + 1 + a) * (n + 1 - a) = 4 * M ^ 2 - 1 / 4 + x := by
        rw [hnm, hx, hM]; ring
      have e2 : (2 * (n : ℝ) + 3) * (2 * n + 1) = 16 * M ^ 2 - 1 := by
        rw [hnm, hM]; ring
      rw [e1, e2]
      have hM0 : M ≠ 0 := (by linarith : (0 : ℝ) < M).ne'
      have hM2 : M + 1 ≠ 0 := (by linarith : (0 : ℝ) < M + 1).ne'
      have e3 : (1 + 2 * x * (1 - 1 / (M + 1))) * (4 * (16 * M ^ 2 - 1)) -
          16 * (4 * M ^ 2 - 1 / 4 + x) * (1 + 2 * x * (1 - 1 / M)) =
          (8 * x / (M * (M + 1))) * ((16 * M ^ 2 - 1) - 2 * (1 + 2 * x * (1 - 1 / M)) * (M * (M + 1))) := by
        field_simp
        ring
      have e4 : 1 + 2 * x * (1 - 1 / M) ≤ 3 / 2 := by
        have : 0 ≤ 1 / M := by positivity
        nlinarith
      have e5 : 0 ≤ (16 * M ^ 2 - 1) - 2 * (1 + 2 * x * (1 - 1 / M)) * (M * (M + 1)) := by
        have : 0 ≤ M * (M + 1) := by positivity
        nlinarith
      have e6 : 0 ≤ 8 * x / (M * (M + 1)) := by positivity
      have := mul_nonneg e6 e5
      linarith
    have hc : 0 ≤ 16 * (((n : ℝ) + 1 + a) * (n + 1 - a)) :=
      mul_nonneg (by norm_num) (mul_nonneg (by linarith) (by linarith))
    calc 16 * (((n : ℝ) + 1 + a) * (n + 1 - a)) * (2 ^ n * |B a n|)
        ≤ 16 * (((n : ℝ) + 1 + a) * (n + 1 - a)) * (2 * a * (1 + 2 * x * (1 - 1 / M)) * A a n) :=
          mul_le_mul_of_nonneg_left ih hc
      _ = (2 * a * A a n) * (16 * (((n : ℝ) + 1 + a) * (n + 1 - a)) * (1 + 2 * x * (1 - 1 / M))) := by ring
      _ ≤ (2 * a * A a n) * ((1 + 2 * x * (1 - 1 / (M + 1))) * (4 * ((2 * (n : ℝ) + 3) * (2 * n + 1)))) :=
          mul_le_mul_of_nonneg_left hq (mul_nonneg (by linarith) hA.le)
      _ = ((n : ℝ) + 2 - a) * (n + 1 - a) * (2 * a * (1 + 2 * x * (1 - 1 / (M + 1))) * A a (n + 2)) := by
          linear_combination (-(2 * a * (1 + 2 * x * (1 - 1 / (M + 1))))) * h1

theorem odd_case {a : ℝ} (h0 : 0 < a) (ha : a < 1 / 2) (m : ℕ) :
    2 ^ (2 * m + 1) * |B a (2 * m + 1)| ≤ A a (2 * m + 1) := by
  refine (odd_aux h0 ha m).trans ?_
  have hA := (A_pos h0 ha (2 * m + 1)).le
  have hm : (0 : ℝ) ≤ 1 / ((m : ℝ) + 1) := by positivity
  have hx0 : 0 ≤ 1 / 4 - a ^ 2 := by nlinarith
  have h : 2 * a * (1 + 2 * (1 / 4 - a ^ 2) * (1 - 1 / ((m : ℝ) + 1))) ≤ 1 := by
    have h1 : 2 * a * (1 + 2 * (1 / 4 - a ^ 2) * (1 - 1 / ((m : ℝ) + 1))) ≤ 2 * a * (1 + 2 * (1 / 4 - a ^ 2)) := by
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      nlinarith [mul_nonneg hx0 hm]
    have h2 : 2 * a * (1 + 2 * (1 / 4 - a ^ 2)) = 1 - (1 + a) * (1 - 2 * a) ^ 2 := by ring
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + a) (sq_nonneg (1 - 2 * a))]
  calc _ ≤ 1 * A a (2 * m + 1) := mul_le_mul_of_nonneg_right h hA
    _ = _ := one_mul _

/-! ### The differential equation -/

open Complex in
noncomputable def E (a : ℝ) (n k : ℕ) (w : ℝ) : ℂ := cexp ((I * ((2 * k - n - a : ℝ) : ℂ)) * (w : ℂ))

open Complex in
noncomputable def u0 (a : ℝ) (n : ℕ) (w : ℝ) : ℂ := ∑ k ∈ range (n + 1), (c a n k : ℂ) * E a n k w

open Complex in
noncomputable def u1 (a : ℝ) (n : ℕ) (w : ℝ) : ℂ :=
  ∑ k ∈ range (n + 1), (c a n k : ℂ) * ((I * ((2 * k - n - a : ℝ) : ℂ)) * E a n k w)

open Complex in
noncomputable def u2 (a : ℝ) (n : ℕ) (w : ℝ) : ℂ :=
  ∑ k ∈ range (n + 1), (c a n k : ℂ) * ((I * ((2 * k - n - a : ℝ) : ℂ)) *
    ((I * ((2 * k - n - a : ℝ) : ℂ)) * E a n k w))

open Complex in
theorem E_deriv (a : ℝ) (n k : ℕ) (w : ℝ) :
    HasDerivAt (E a n k) ((I * ((2 * k - n - a : ℝ) : ℂ)) * E a n k w) w := by
  have h : HasDerivAt (fun w : ℝ => (I * ((2 * k - n - a : ℝ) : ℂ)) * (w : ℂ))
      (I * ((2 * k - n - a : ℝ) : ℂ)) w := by
    have h1 := (Complex.ofRealCLM.hasDerivAt (x := w)).const_mul (I * ((2 * k - n - a : ℝ) : ℂ))
    simpa using h1
  exact HasDerivAt.congr_deriv h.cexp (mul_comm _ _)

theorem u0_deriv (a : ℝ) (n : ℕ) (w : ℝ) : HasDerivAt (u0 a n) (u1 a n w) w :=
  HasDerivAt.fun_sum fun k _ => (E_deriv a n k w).const_mul _

theorem u1_deriv (a : ℝ) (n : ℕ) (w : ℝ) : HasDerivAt (u1 a n) (u2 a n w) w :=
  HasDerivAt.fun_sum fun k _ => ((E_deriv a n k w).const_mul _).const_mul _

open Complex in
theorem E_eq (a : ℝ) (n k : ℕ) (w : ℝ) :
    E a n k w = cexp (((-((n + a) * w) : ℝ) : ℂ) * I) * (cexp ((w : ℂ) * I) ^ 2) ^ k := by
  rw [E, ← pow_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  push_cast
  ring

open Complex in
/-- Step 1. -/
theorem key {a : ℝ} (ha : a < 1 / 2) (n : ℕ) (z : ℂ) :
    (1 - z) * ((∑ k ∈ range (n + 1), (c a n k : ℂ) * ((2 * k - n - a : ℝ) : ℂ) ^ 2 * z ^ k) +
      ((n : ℂ) ^ 2 - (a : ℂ) ^ 2) * ∑ k ∈ range (n + 1), (c a n k : ℂ) * z ^ k) +
      2 * n * (1 + z) * ∑ k ∈ range (n + 1), (c a n k : ℂ) * ((2 * k - n - a : ℝ) : ℂ) * z ^ k = 0 := by
  let G : ℕ → ℂ := fun k => 4 * k * (k - a) * (c a n k : ℂ) * z ^ k
  have hterm : ∀ k ∈ range (n + 1), (1 - z) * ((c a n k : ℂ) * ((2 * k - n - a : ℝ) : ℂ) ^ 2 * z ^ k +
      ((n : ℂ) ^ 2 - (a : ℂ) ^ 2) * ((c a n k : ℂ) * z ^ k)) +
      2 * n * (1 + z) * ((c a n k : ℂ) * ((2 * k - n - a : ℝ) : ℂ) * z ^ k) = G k - G (k + 1) := by
    intro k _
    have h := congrArg (fun x : ℝ => (x : ℂ)) (c_succ ha n k)
    simp only [G]
    push_cast at h ⊢
    rw [pow_succ]
    linear_combination (4 * z ^ k * z) * h
  have hsum := sum_congr rfl hterm
  rw [sum_range_sub', sum_add_distrib, ← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum] at hsum
  rw [hsum]
  simp only [G]
  rw [c_end]
  simp

open Complex in
theorem ode {a : ℝ} (ha : a < 1 / 2) (n : ℕ) (w : ℝ) :
    ((Real.sin w : ℝ) : ℂ) * u2 a n w = 2 * n * ((Real.cos w : ℝ) : ℂ) * u1 a n w -
      ((a : ℂ) ^ 2 - (n : ℂ) ^ 2) * ((Real.sin w : ℝ) : ℂ) * u0 a n w := by
  set x : ℂ := cexp ((w : ℂ) * I) with hx
  set y : ℂ := cexp (((-((n + a) * w) : ℝ) : ℂ) * I) with hy
  set S0 : ℂ := ∑ k ∈ range (n + 1), (c a n k : ℂ) * (x ^ 2) ^ k with hS0
  set S1 : ℂ := ∑ k ∈ range (n + 1), (c a n k : ℂ) * ((2 * k - n - a : ℝ) : ℂ) * (x ^ 2) ^ k with hS1
  set S2 : ℂ := ∑ k ∈ range (n + 1), (c a n k : ℂ) * ((2 * k - n - a : ℝ) : ℂ) ^ 2 * (x ^ 2) ^ k with hS2
  have hkey := key ha n (x ^ 2)
  rw [← hS0, ← hS1, ← hS2] at hkey
  have e0 : u0 a n w = y * S0 := by
    rw [u0, hS0, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [E_eq]; ring
  have e1 : u1 a n w = I * y * S1 := by
    rw [u1, hS1, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [E_eq]; ring
  have e2 : u2 a n w = -(y * S2) := by
    rw [u2, hS2, mul_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [E_eq]
    linear_combination ((c a n k : ℂ) * ((2 * k - n - a : ℝ) : ℂ) ^ 2 * (y * (x ^ 2) ^ k)) * Complex.I_sq
  have hxr : x⁻¹ * x = 1 := inv_mul_cancel₀ (Complex.exp_ne_zero _)
  have hs : ((Real.sin w : ℝ) : ℂ) = (x⁻¹ - x) * I / 2 := by
    rw [Complex.ofReal_sin, Complex.sin, hx, ← Complex.exp_neg, neg_mul]
  have hc : ((Real.cos w : ℝ) : ℂ) = (x + x⁻¹) / 2 := by
    rw [Complex.ofReal_cos, Complex.cos, hx, ← Complex.exp_neg, neg_mul]
  rw [e0, e1, e2, hs, hc]
  linear_combination (-(I * y / 2) * x⁻¹) * hkey +
    (-(I * y / 2) * x * ((S2 + ((n : ℂ) ^ 2 - (a : ℂ) ^ 2) * S0) - 2 * n * S1)) * hxr

/-! ### The maximum principle -/

open Set in
/-- Step 3, abstractly. -/
theorem max_principle (n : ℝ) (R R1 R2 J J1 J2 φ : ℝ → ℝ)
    (hR : ∀ w ∈ Ioo (-Real.pi) Real.pi, HasDerivAt R (R1 w) w)
    (hR1 : ∀ w ∈ Ioo (-Real.pi) Real.pi, HasDerivAt R1 (R2 w) w)
    (hJ : ∀ w ∈ Ioo (-Real.pi) Real.pi, HasDerivAt J (J1 w) w)
    (hJ1 : ∀ w ∈ Ioo (-Real.pi) Real.pi, HasDerivAt J1 (J2 w) w)
    (hφ : ∀ w ∈ Ioo 0 (Real.pi / 2), 0 < φ w)
    (oR : ∀ w ∈ Ioo 0 (Real.pi / 2), Real.sin w * R2 w = 2 * n * R1 w + Real.sin w * (φ w * R w))
    (oJ : ∀ w ∈ Ioo 0 (Real.pi / 2), Real.sin w * J2 w = 2 * n * J1 w + Real.sin w * (φ w * J w))
    (h0 : 0 < R 0 * R 0 + J 0 * J 0) :
    ∀ w ∈ Icc 0 (Real.pi / 2), R w * R w + J w * J w ≤
      max (R 0 * R 0 + J 0 * J 0) (R (Real.pi / 2) * R (Real.pi / 2) + J (Real.pi / 2) * J (Real.pi / 2)) := by
  have hpi := Real.pi_pos
  set W : ℝ → ℝ := fun w => R w * R w + J w * J w with hW
  have hsub : ∀ w ∈ Icc 0 (Real.pi / 2), w ∈ Ioo (-Real.pi) Real.pi := fun w hw =>
    ⟨by linarith [hw.1], by linarith [hw.2]⟩
  have dW : ∀ w ∈ Ioo (-Real.pi) Real.pi, HasDerivAt W (2 * (R w * R1 w + J w * J1 w)) w := by
    intro w hw
    have h := ((hR w hw).mul (hR w hw)).add ((hJ w hw).mul (hJ w hw))
    refine HasDerivAt.congr_deriv h ?_
    ring
  have hcont : ContinuousOn W (Icc 0 (Real.pi / 2)) := fun w hw =>
    (dW w (hsub w hw)).continuousAt.continuousWithinAt
  obtain ⟨x0, hx0, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by linarith)) hcont
  have hle : ∀ w ∈ Icc 0 (Real.pi / 2), W w ≤ W x0 := fun w hw => hmax hw
  by_cases hin : x0 ∈ Ioo 0 (Real.pi / 2)
  · exfalso
    have hnhds : Icc 0 (Real.pi / 2) ∈ nhds x0 := Icc_mem_nhds hin.1 hin.2
    have hlmax : ∀ᶠ w in nhds x0, W w ≤ W x0 := by
      filter_upwards [hnhds] with w hw
      exact hle w hw
    have hx0' := hsub x0 hx0
    have hd0 : deriv W x0 = 0 := IsLocalMax.deriv_eq_zero hlmax
    have hcrit : R x0 * R1 x0 + J x0 * J1 x0 = 0 := by
      rw [(dW x0 hx0').deriv] at hd0
      linarith
    have hWpos : 0 < W x0 := lt_of_lt_of_le h0 (hle 0 ⟨le_rfl, by linarith⟩)
    have hev : deriv W =ᶠ[nhds x0] fun w => 2 * (R w * R1 w + J w * J1 w) := by
      filter_upwards [Ioo_mem_nhds hx0'.1 hx0'.2] with w hw
      exact (dW w hw).deriv
    have hd2 : HasDerivAt (fun w => 2 * (R w * R1 w + J w * J1 w))
        (2 * ((R1 x0 * R1 x0 + R x0 * R2 x0) + (J1 x0 * J1 x0 + J x0 * J2 x0))) x0 :=
      (((hR x0 hx0').mul (hR1 x0 hx0')).add ((hJ x0 hx0').mul (hJ1 x0 hx0'))).const_mul 2
    have hdd : deriv (deriv W) x0 =
        2 * ((R1 x0 * R1 x0 + R x0 * R2 x0) + (J1 x0 * J1 x0 + J x0 * J2 x0)) := by
      rw [hev.deriv_eq]
      exact hd2.deriv
    have hsin : 0 < Real.sin x0 := Real.sin_pos_of_pos_of_lt_pi hin.1 (by linarith [hin.2])
    have hRJ : 0 < R x0 * R2 x0 + J x0 * J2 x0 := by
      have e : Real.sin x0 * (R x0 * R2 x0 + J x0 * J2 x0) = Real.sin x0 * (φ x0 * W x0) := by
        simp only [hW]
        linear_combination (R x0) * oR x0 hin + (J x0) * oJ x0 hin + (2 * n) * hcrit
      have e' := mul_left_cancel₀ hsin.ne' e
      rw [e']
      exact mul_pos (hφ x0 hin) hWpos
    have hpos : deriv (deriv W) x0 > 0 := by
      rw [hdd]
      nlinarith [mul_self_nonneg (R1 x0), mul_self_nonneg (J1 x0)]
    have hlmin := isLocalMin_of_deriv_deriv_pos hpos hd0 (dW x0 hx0').continuousAt
    have hconst : W =ᶠ[nhds x0] fun _ => W x0 := by
      filter_upwards [hlmax, hlmin] with w h1 h2
      exact le_antisymm h1 h2
    have hz : deriv W =ᶠ[nhds x0] fun _ => 0 := by
      have := hconst.deriv
      refine this.trans ?_
      exact Filter.Eventually.of_forall fun w => by simp
    have : deriv (deriv W) x0 = 0 := by
      rw [hz.deriv_eq]
      simp
    linarith
  · have hend : x0 = 0 ∨ x0 = Real.pi / 2 := by
      by_contra hcon
      push Not at hcon
      exact hin ⟨lt_of_le_of_ne hx0.1 (Ne.symm hcon.1), lt_of_le_of_ne hx0.2 hcon.2⟩
    intro w hw
    rcases hend with h | h
    · exact (hle w hw).trans (by rw [h]; exact le_max_left _ _)
    · exact (hle w hw).trans (by rw [h]; exact le_max_right _ _)

noncomputable def g (n : ℕ) (w : ℝ) : ℝ := Real.exp (-(n : ℝ) * Real.log (1 + Real.cos w))

noncomputable def q (n : ℕ) (w : ℝ) : ℝ := n * Real.sin w / (1 + Real.cos w)

theorem D_pos {w : ℝ} (hw : w ∈ Set.Ioo (-Real.pi) Real.pi) : 0 < 1 + Real.cos w := by
  have h : -1 < Real.cos w := by
    rcases le_or_gt 0 w with h | h
    · have := Real.cos_lt_cos_of_nonneg_of_le_pi h le_rfl hw.2
      rwa [Real.cos_pi] at this
    · have := Real.cos_lt_cos_of_nonneg_of_le_pi (x := -w) (by linarith) le_rfl (by linarith [hw.1])
      rwa [Real.cos_pi, Real.cos_neg] at this
  linarith

theorem g_deriv (n : ℕ) {w : ℝ} (hw : 0 < 1 + Real.cos w) : HasDerivAt (g n) (q n w * g n w) w := by
  have h1 : HasDerivAt (fun w => 1 + Real.cos w) (-Real.sin w) w := (Real.hasDerivAt_cos w).const_add 1
  have h2 := ((h1.log hw.ne').const_mul (-(n : ℝ))).exp
  refine HasDerivAt.congr_deriv h2 ?_
  rw [q, g]
  field_simp

theorem q_deriv (n : ℕ) {w : ℝ} (hw : 0 < 1 + Real.cos w) :
    HasDerivAt (q n) (n / (1 + Real.cos w)) w := by
  have h1 : HasDerivAt (fun w => 1 + Real.cos w) (-Real.sin w) w := (Real.hasDerivAt_cos w).const_add 1
  have h2 := ((Real.hasDerivAt_sin w).const_mul (n : ℝ)).div h1 hw.ne'
  refine HasDerivAt.congr_deriv h2 ?_
  have hs := Real.sin_sq_add_cos_sq w
  rw [div_eq_div_iff (pow_ne_zero 2 hw.ne') hw.ne']
  linear_combination ((n : ℝ) * (1 + Real.cos w)) * hs

/-- Step 2, for the real and the imaginary part. -/
theorem part (a : ℝ) (n : ℕ) (p0 p1 p2 : ℝ → ℝ) (h01 : ∀ w, HasDerivAt p0 (p1 w) w)
    (h12 : ∀ w, HasDerivAt p1 (p2 w) w)
    (ho : ∀ w, Real.sin w * p2 w = 2 * n * Real.cos w * p1 w - (a ^ 2 - (n : ℝ) ^ 2) * Real.sin w * p0 w) :
    (∀ w ∈ Set.Ioo (-Real.pi) Real.pi, HasDerivAt (fun w => g n w * p0 w)
      (g n w * (p1 w + q n w * p0 w)) w) ∧
    (∀ w ∈ Set.Ioo (-Real.pi) Real.pi, HasDerivAt (fun w => g n w * (p1 w + q n w * p0 w))
      (g n w * (p2 w + 2 * q n w * p1 w + ((n : ℝ) / (1 + Real.cos w) + q n w ^ 2) * p0 w)) w) ∧
    (∀ w ∈ Set.Ioo 0 (Real.pi / 2),
      Real.sin w * (g n w * (p2 w + 2 * q n w * p1 w + ((n : ℝ) / (1 + Real.cos w) + q n w ^ 2) * p0 w)) =
        2 * n * (g n w * (p1 w + q n w * p0 w)) +
          Real.sin w * (((n : ℝ) / (1 + Real.cos w) - a ^ 2) * (g n w * p0 w))) := by
  refine ⟨fun w hw => ?_, fun w hw => ?_, fun w hw => ?_⟩
  · refine HasDerivAt.congr_deriv ((g_deriv n (D_pos hw)).mul (h01 w)) ?_
    ring
  · have h := (g_deriv n (D_pos hw)).mul ((h12 w).add ((q_deriv n (D_pos hw)).mul (h01 w)))
    refine HasDerivAt.congr_deriv h ?_
    simp only [Pi.add_apply, Pi.mul_apply]
    ring
  · have hD : 0 < 1 + Real.cos w := D_pos ⟨by linarith [hw.1, Real.pi_pos], by linarith [hw.2, Real.pi_pos]⟩
    have hq : q n w * (1 + Real.cos w) = n * Real.sin w := by
      rw [q]; field_simp
    have hs : Real.sin w * q n w = n * (1 - Real.cos w) := by
      apply mul_right_cancel₀ hD.ne'
      have := Real.sin_sq_add_cos_sq w
      linear_combination (Real.sin w) * hq + (n : ℝ) * this
    linear_combination (g n w) * ho w + (2 * g n w * p1 w + g n w * q n w * p0 w) * hs -
      (n * g n w * p0 w) * hq

/-! ### The quotient on the circle -/

/-- The quotient of the question, up to the factor `2^(-n)`. -/
noncomputable def N (a : ℝ) (n : ℕ) (w : ℝ) : ℝ := g n w * ‖u0 a n w‖

theorem g_pos (n : ℕ) (w : ℝ) : 0 < g n w := Real.exp_pos _

theorem N_nonneg (a : ℝ) (n : ℕ) (w : ℝ) : 0 ≤ N a n w := mul_nonneg (g_pos n w).le (norm_nonneg _)

theorem g_eq (n : ℕ) {w : ℝ} (hw : 0 < 1 + Real.cos w) : g n w = ((1 + Real.cos w) ^ n)⁻¹ := by
  rw [g, neg_mul, Real.exp_neg, ← Real.log_pow, Real.exp_log (pow_pos hw n)]

open Complex in
theorem u0_neg (a : ℝ) (n : ℕ) (w : ℝ) : u0 a n (-w) = (starRingEnd ℂ) (u0 a n w) := by
  rw [u0, u0, map_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [map_mul, Complex.conj_ofReal, E, E, ← Complex.exp_conj]
  congr 2
  rw [map_mul, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofReal]
  push_cast
  ring

theorem N_neg (a : ℝ) (n : ℕ) (w : ℝ) : N a n (-w) = N a n w := by
  rw [N, N, u0_neg, Complex.norm_conj, g, g, Real.cos_neg]

theorem N_sq (a : ℝ) (n : ℕ) (w : ℝ) : N a n w ^ 2 =
    g n w * (u0 a n w).re * (g n w * (u0 a n w).re) + g n w * (u0 a n w).im * (g n w * (u0 a n w).im) := by
  rw [N, mul_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

open Complex in
theorem u0_zero (a : ℝ) (n : ℕ) : u0 a n 0 = (A a n : ℂ) := by
  rw [u0, A]
  push_cast
  refine sum_congr rfl fun k _ => ?_
  rw [E]
  simp

open Complex in
theorem u0_half (a : ℝ) (n : ℕ) : ‖u0 a n (Real.pi / 2)‖ = |B a n| := by
  have e : u0 a n (Real.pi / 2) =
      cexp (((-((n + a) * (Real.pi / 2)) : ℝ) : ℂ) * I) * ((B a n : ℝ) : ℂ) := by
    rw [u0, B]
    push_cast
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [E_eq]
    have h : cexp (((Real.pi / 2 : ℝ) : ℂ) * I) ^ 2 = -1 := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_pi_mul_I]
      congr 1
      push_cast
      ring
    rw [h]
    push_cast
    ring
  rw [e, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs]

theorem N_le {a : ℝ} (h0 : 0 < a) (ha : a < 1 / 2) {n : ℕ} (hn : 1 ≤ n) {w : ℝ}
    (hw : w ∈ Set.Icc 0 (Real.pi / 2)) : N a n w ≤ max (N a n 0) (N a n (Real.pi / 2)) := by
  have hre : ∀ w, HasDerivAt (fun w => (u0 a n w).re) (u1 a n w).re w := fun w =>
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt w (u0_deriv a n w)
  have hre' : ∀ w, HasDerivAt (fun w => (u1 a n w).re) (u2 a n w).re w := fun w =>
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt w (u1_deriv a n w)
  have him : ∀ w, HasDerivAt (fun w => (u0 a n w).im) (u1 a n w).im w := fun w =>
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt w (u0_deriv a n w)
  have him' : ∀ w, HasDerivAt (fun w => (u1 a n w).im) (u2 a n w).im w := fun w =>
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt w (u1_deriv a n w)
  have hode : ∀ w : ℝ, ((Real.sin w : ℝ) : ℂ) * u2 a n w =
      ((2 * n * Real.cos w : ℝ) : ℂ) * u1 a n w -
        (((a ^ 2 - (n : ℝ) ^ 2) * Real.sin w : ℝ) : ℂ) * u0 a n w := by
    intro w
    have h := ode ha n w
    push_cast at h ⊢
    exact h
  have ore : ∀ w, Real.sin w * (u2 a n w).re = 2 * n * Real.cos w * (u1 a n w).re -
      (a ^ 2 - (n : ℝ) ^ 2) * Real.sin w * (u0 a n w).re := by
    intro w
    have h := congrArg Complex.re (hode w)
    rwa [Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul] at h
  have oim : ∀ w, Real.sin w * (u2 a n w).im = 2 * n * Real.cos w * (u1 a n w).im -
      (a ^ 2 - (n : ℝ) ^ 2) * Real.sin w * (u0 a n w).im := by
    intro w
    have h := congrArg Complex.im (hode w)
    rwa [Complex.sub_im, Complex.im_ofReal_mul, Complex.im_ofReal_mul, Complex.im_ofReal_mul] at h
  obtain ⟨r1, r2, r3⟩ := part a n _ _ _ hre hre' ore
  obtain ⟨j1, j2, j3⟩ := part a n _ _ _ him him' oim
  have hφ : ∀ w ∈ Set.Ioo 0 (Real.pi / 2), 0 < (n : ℝ) / (1 + Real.cos w) - a ^ 2 := by
    intro w hw
    have hD : 0 < 1 + Real.cos w := D_pos ⟨by linarith [hw.1, Real.pi_pos], by linarith [hw.2, Real.pi_pos]⟩
    have h1 : 1 + Real.cos w ≤ 2 := by linarith [Real.cos_le_one w]
    have h2 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h3 : (1 : ℝ) / 2 ≤ (n : ℝ) / (1 + Real.cos w) := by
      rw [div_le_div_iff₀ (by norm_num) hD]
      linarith
    nlinarith
  have hpos : 0 < N a n 0 ^ 2 := by
    rw [N, u0_zero, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (A_pos h0 ha n)]
    exact pow_pos (mul_pos (g_pos n 0) (A_pos h0 ha n)) 2
  rw [N_sq] at hpos
  have h := max_principle n _ _ _ _ _ _ _ r1 r2 j1 j2 hφ r3 j3 hpos w hw
  rw [← N_sq, ← N_sq, ← N_sq] at h
  rcases le_max_iff.mp h with h1 | h1
  · exact (pow_le_pow_iff_left₀ (N_nonneg a n w) (N_nonneg a n 0) two_ne_zero).mp h1 |>.trans (le_max_left _ _)
  · exact (pow_le_pow_iff_left₀ (N_nonneg a n w) (N_nonneg a n _) two_ne_zero).mp h1 |>.trans (le_max_right _ _)

theorem N_zero {a : ℝ} (h0 : 0 < a) (ha : a < 1 / 2) (n : ℕ) : N a n 0 = A a n / 2 ^ n := by
  rw [N, u0_zero, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (A_pos h0 ha n), g_eq n (by simp), Real.cos_zero]
  norm_num
  ring

theorem N_half (a : ℝ) (n : ℕ) : N a n (Real.pi / 2) = |B a n| := by
  rw [N, u0_half, g_eq n (by simp), Real.cos_pi_div_two]
  simp

theorem N_max {a : ℝ} (h0 : 0 < a) (ha : a < 1 / 2) {n : ℕ} (hn : 1 ≤ n) {w : ℝ}
    (hw : w ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2)) :
    N a n w ≤ if n % 2 = 1 then N a n 0 else N a n (Real.pi / 2) := by
  have h1 : N a n w ≤ max (N a n 0) (N a n (Real.pi / 2)) := by
    rcases le_or_gt 0 w with h | h
    · exact N_le h0 ha hn ⟨h, hw.2⟩
    · rw [← N_neg]
      exact N_le h0 ha hn ⟨by linarith, by linarith [hw.1]⟩
  refine h1.trans ?_
  rw [N_zero h0 ha, N_half]
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  split_ifs with hodd
  · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 1 := ⟨n / 2, by omega⟩
    refine max_le le_rfl ?_
    rw [le_div_iff₀ h2]
    exact (mul_comm _ _).trans_le (odd_case h0 ha m)
  · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
    refine max_le ?_ le_rfl
    rw [div_le_iff₀ h2]
    exact (even_case h0 ha m).trans_eq (mul_comm _ _)

open Complex in
theorem coeff_eq (a : ℝ) (n k : ℕ) : OMA.S_mo_304042.poch (-(n : ℂ)) k * OMA.S_mo_304042.poch (-(n : ℂ) - a) k /
    (OMA.S_mo_304042.poch (1 - a) k * (Nat.factorial k : ℂ)) = (c a n k : ℂ) := by
  induction k with
  | zero => simp [OMA.S_mo_304042.poch, c]
  | succ k ih =>
    have hp : ∀ x : ℂ, OMA.S_mo_304042.poch x (k + 1) = OMA.S_mo_304042.poch x k * (x + k) := fun x => by
      rw [OMA.S_mo_304042.poch, OMA.S_mo_304042.poch, prod_range_succ]
    have e : ∀ P Q R f x y w t : ℂ, (P * x) * (Q * y) / ((R * w) * (t * f)) =
        P * Q / (R * f) * ((x * y) / (w * t)) := by
      intro P Q R f x y w t
      rw [← mul_div_mul_comm]
      congr 1 <;> ring
    rw [hp, hp, hp, Nat.factorial_succ, c]
    push_cast
    rw [← ih, e]
    have e2 : ((-(n : ℂ) + k) * (-(n : ℂ) - a + k)) / ((1 - a + k) * ((k : ℂ) + 1)) =
        (((n : ℂ) - k) * (n + a - k)) / (((k : ℂ) + 1) * (k + 1 - a)) := by
      congr 1 <;> ring
    rw [e2]
    exact (mul_div_assoc _ _ _).symm

open Complex in
theorem F_eq (a : ℝ) (n : ℕ) (w : ℝ) :
    ‖OMA.S_mo_304042.F n a (cexp ((w : ℂ) * I) ^ 2)‖ = ‖u0 a n w‖ := by
  have e : u0 a n w = cexp (((-((n + a) * w) : ℝ) : ℂ) * I) *
      OMA.S_mo_304042.F n a (cexp ((w : ℂ) * I) ^ 2) := by
    rw [u0, OMA.S_mo_304042.F, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [coeff_eq, E_eq]
    ring
  rw [e, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

open Complex in
theorem ratio_eq (a : ℝ) (n : ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
    OMA.S_mo_304042.ratio n a z = (2 ^ n)⁻¹ * N a n (z.arg / 2) ∧
      z.arg / 2 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
  have harg := Complex.arg_mem_Ioc z
  have hz0 : z ≠ 0 := by
    intro h
    rw [h, norm_zero] at hz
    exact zero_ne_one hz
  set w : ℝ := z.arg / 2 with hw
  have hlog : Complex.log z = (z.arg : ℂ) * I := by
    rw [Complex.log, hz, Real.log_one]
    simp
  have hsqrt : z ^ (1 / 2 : ℂ) = cexp ((w : ℂ) * I) := by
    rw [Complex.cpow_def_of_ne_zero hz0, hlog, hw]
    congr 1
    push_cast
    ring
  have hzz : z = cexp ((w : ℂ) * I) ^ 2 := by
    rw [← hsqrt, ← Complex.cpow_nat_mul]
    simp
  have hD : 0 ≤ Real.cos w := Real.cos_nonneg_of_mem_Icc ⟨by rw [hw]; linarith [harg.1], by rw [hw]; linarith [harg.2]⟩
  have hsq : ‖1 + cexp ((w : ℂ) * I)‖ ^ 2 = 2 * (1 + Real.cos w) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.one_re,
      Complex.one_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    have := Real.sin_sq_add_cos_sq w
    linear_combination this
  refine ⟨?_, by rw [hw]; linarith [harg.1], by rw [hw]; linarith [harg.2]⟩
  rw [OMA.S_mo_304042.ratio, hsqrt, pow_mul, hsq, mul_pow, N, g_eq n (by linarith)]
  conv_lhs => rw [hzz, F_eq]
  rw [div_eq_mul_inv, mul_inv]
  ring

end M4.HypCircle

theorem OMA.solution : type_of% @OMA.S_mo_304042.main := by
  intro n a hn h0 ha z hz
  obtain ⟨e1, hw⟩ := M4.HypCircle.ratio_eq a n hz
  have h := M4.HypCircle.N_max h0 ha hn hw
  have hone : OMA.S_mo_304042.ratio n a 1 = (2 ^ n)⁻¹ * M4.HypCircle.N a n 0 := by
    have := (M4.HypCircle.ratio_eq a n (z := 1) (by simp)).1
    simpa using this
  have hneg : OMA.S_mo_304042.ratio n a (-1) = (2 ^ n)⁻¹ * M4.HypCircle.N a n (Real.pi / 2) := by
    have := (M4.HypCircle.ratio_eq a n (z := -1) (by simp)).1
    rwa [Complex.arg_neg_one] at this
  rw [e1]
  have hp : (0 : ℝ) ≤ (2 ^ n)⁻¹ := by positivity
  split_ifs at h ⊢ with hodd
  · rw [hone]
    exact mul_le_mul_of_nonneg_left h hp
  · rw [hneg]
    exact mul_le_mul_of_nonneg_left h hp
