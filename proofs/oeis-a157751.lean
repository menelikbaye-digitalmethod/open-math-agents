import OMAStatements.S_oeis_a157751
import Mathlib

/-!
Proof of Conjectures 1 and 2 of A157751. With x (1 - u^2) = 2 u, |u| < 1 (every real x has such a
u), induction on n gives (1 + u^2) (1 - u^2)^n F(n,x) = 2^n ((1 + u) - (-u^2)^n u (1 - u)).
Even n: the bracket is positive. Odd n: zeros correspond to zeros v = -u in (0,1) of the strictly
decreasing h(v) = 1 - v - v^(2n+1) (1 + v); existence by the intermediate value theorem. The bound
-r < n: if n (1 - v^2) ≤ 2 v then h(v) < 0 (n = 5 numerically, n ≥ 7 via 1 + t ≤ exp t).
-/

namespace OMA.P_oeis_a157751

open Polynomial OMA.S_oeis_a157751

/-- value of F(n,x) at a real x -/
noncomputable def a (n : ℕ) (x : ℝ) : ℝ := aeval x (F n)

theorem a_zero (x : ℝ) : a 0 x = 1 := by
  simp [a, F]

theorem a_succ (n : ℕ) (x : ℝ) : a (n + 1) x = (x + 1) * a n x + a n (-x) := by
  simp [a, F, aeval_comp]

/-- closed form in the parameter u, where x (1 - u^2) = 2 u -/
theorem key (n : ℕ) : ∀ u x : ℝ, x * (1 - u ^ 2) = 2 * u →
    (1 + u ^ 2) * (1 - u ^ 2) ^ n * a n x
      = 2 ^ n * ((1 + u) - (-u ^ 2) ^ n * u * (1 - u)) := by
  induction n with
  | zero => intro u x _; rw [a_zero]; ring
  | succ n ih =>
    intro u x h
    have h1 := ih u x h
    have h2 := ih (-u) (-x) (by linear_combination -h)
    rw [a_succ]
    linear_combination (1 - u ^ 2) * (x + 1) * h1 + (1 - u ^ 2) * h2
      + 2 ^ n * ((1 + u) - (-u ^ 2) ^ n * u * (1 - u)) * h

/-- every real x is 2u/(1-u^2) with |u| < 1 -/
theorem param (x : ℝ) : ∃ u : ℝ, -1 < u ∧ u < 1 ∧ x * (1 - u ^ 2) = 2 * u := by
  set w := Real.sqrt (1 + x ^ 2) with hw
  have hw2 : w ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (by positivity)
  have hw0 : 0 ≤ w := Real.sqrt_nonneg _
  have hw1 : 1 ≤ w := by nlinarith [sq_nonneg x]
  have hxw : |x| < w := by
    apply abs_lt_of_sq_lt_sq' _ hw0 |>.2 |> fun h => abs_lt.mpr ⟨by nlinarith [abs_lt_of_sq_lt_sq' (show x ^ 2 < w ^ 2 by nlinarith) hw0], h⟩
    nlinarith
  have hx := abs_lt.mp hxw
  have hp : 0 < 1 + w := by linarith
  refine ⟨x / (1 + w), ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ hp]; linarith
  · rw [div_lt_iff₀ hp]; linarith
  · field_simp
    nlinarith

theorem pos_factor (n : ℕ) (u : ℝ) (h1 : -1 < u) (h2 : u < 1) :
    0 < (1 + u ^ 2) * (1 - u ^ 2) ^ n := by
  have : 0 < 1 - u ^ 2 := by nlinarith
  positivity

/-- Conjecture 1 (also true for n = 0) -/
theorem even_case (n : ℕ) (hn : Even n) (x : ℝ) : a n x ≠ 0 := by
  obtain ⟨u, h1, h2, hx⟩ := param x
  have hk := key n u x hx
  intro h0
  rw [h0, mul_zero, hn.neg_pow] at hk
  have hq0 : 0 ≤ (u ^ 2) ^ n := by positivity
  have hq1 : (u ^ 2) ^ n ≤ 1 := pow_le_one₀ (by positivity) (by nlinarith)
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have : (1 + u) - (u ^ 2) ^ n * u * (1 - u) = 0 := by
    rcases mul_eq_zero.mp hk.symm with h | h
    · exact absurd h h2n.ne'
    · exact h
  rcases le_or_gt u 0 with hu | hu
  · nlinarith [mul_nonneg hq0 (mul_nonneg (neg_nonneg.mpr hu) (by linarith : (0:ℝ) ≤ 1 - u))]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hq1) (mul_nonneg hu.le (by linarith : (0:ℝ) ≤ 1 - u)),
      mul_pos hu (by linarith : (0:ℝ) < 1 - u)]

/-- the function whose zero in (0,1) gives the root for odd n -/
noncomputable def h (n : ℕ) (v : ℝ) : ℝ := 1 - v - (v ^ 2) ^ n * v * (1 + v)

theorem h_anti (n : ℕ) {v w : ℝ} (hv : 0 ≤ v) (hvw : v < w) : h n w < h n v := by
  have hp : (v ^ 2) ^ n ≤ (w ^ 2) ^ n :=
    pow_le_pow_left₀ (by positivity) (by nlinarith) n
  have hq : 0 ≤ (v ^ 2) ^ n := by positivity
  have : (v ^ 2) ^ n * v * (1 + v) ≤ (w ^ 2) ^ n * w * (1 + w) := by
    have e1 : (v ^ 2) ^ n * v ≤ (w ^ 2) ^ n * w :=
      mul_le_mul hp hvw.le hv (by positivity)
    exact mul_le_mul e1 (by linarith) (by linarith) (mul_nonneg (by positivity) (by linarith))
  unfold h; linarith

/-- for odd n: a root x corresponds to v in (0,1) with h n v = 0 and x (1 - v^2) = -2 v -/
theorem odd_root (n : ℕ) (hn : Odd n) (x : ℝ) (h0 : a n x = 0) :
    ∃ v : ℝ, 0 < v ∧ v < 1 ∧ h n v = 0 ∧ x * (1 - v ^ 2) = -2 * v := by
  obtain ⟨u, h1, h2, hx⟩ := param x
  have hk := key n u x hx
  rw [h0, mul_zero, hn.neg_pow] at hk
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have hz : (1 + u) - (-(u ^ 2) ^ n) * u * (1 - u) = 0 := by
    rcases mul_eq_zero.mp hk.symm with h | h
    · exact absurd h h2n.ne'
    · exact h
  have hq0 : 0 ≤ (u ^ 2) ^ n := by positivity
  have hu : u < 0 := by
    by_contra hc
    rw [not_lt] at hc
    nlinarith [mul_nonneg hq0 (mul_nonneg hc (by linarith : (0:ℝ) ≤ 1 - u))]
  refine ⟨-u, by linarith, by linarith, ?_, ?_⟩
  · unfold h; rw [neg_sq]; linarith
  · rw [neg_sq]; linarith

theorem root_of_v (n : ℕ) (hn : Odd n) (v x : ℝ) (hv0 : 0 < v) (hv1 : v < 1) (hv : h n v = 0)
    (hx : x * (1 - v ^ 2) = -2 * v) : a n x = 0 := by
  have hk := key n (-v) x (by rw [neg_sq]; linarith)
  rw [hn.neg_pow, neg_sq] at hk
  have hr : (2 : ℝ) ^ n * ((1 + -v) - (-(v ^ 2) ^ n) * (-v) * (1 - -v)) = 0 := by
    have : (1 + -v) - (-(v ^ 2) ^ n) * (-v) * (1 - -v) = h n v := by unfold h; ring
    rw [this, hv, mul_zero]
  rw [hr] at hk
  have hp := pos_factor n v (by linarith) hv1
  rcases mul_eq_zero.mp hk with h | h
  · exact absurd h hp.ne'
  · exact h

theorem exists_v (n : ℕ) : ∃ v : ℝ, 0 < v ∧ v < 1 ∧ h n v = 0 := by
  have hc : ContinuousOn (h n) (Set.Icc 0 1) := by
    unfold h; fun_prop
  have hmem : (0 : ℝ) ∈ Set.Icc (h n 1) (h n 0) := by
    constructor <;> simp [h]
  obtain ⟨v, ⟨hv0, hv1⟩, hv⟩ := intermediate_value_Icc' (by norm_num : (0:ℝ) ≤ 1) hc hmem
  refine ⟨v, ?_, ?_, hv⟩
  · rcases hv0.eq_or_lt with e | e
    · rw [← e] at hv; simp [h] at hv
    · exact e
  · rcases hv1.eq_or_lt with e | e
    · rw [e] at hv; simp [h] at hv
    · exact e

theorem exp52 : Real.exp (5 / 2) < 13 := by
  have h1 := Real.exp_one_lt_d9
  have h5 : Real.exp (5 / 2) ^ 2 = Real.exp 1 ^ 5 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
  have h6 : Real.exp 1 ^ 5 < 2.7182818286 ^ 5 :=
    pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num)
  have h7 : (2.7182818286 : ℝ) ^ 5 < 13 ^ 2 := by norm_num
  have hp := Real.exp_pos (5 / 2 : ℝ)
  nlinarith

/-- the bound: no zero v of h with n (1 - v^2) ≤ 2 v, for n ≥ 7 -/
theorem bound7 (n : ℕ) (hn : 7 ≤ n) (v : ℝ) (hv0 : 0 < v) (hv1 : v < 1)
    (hb : (n : ℝ) * (1 - v ^ 2) ≤ 2 * v) : h n v < 0 := by
  have hn' : (7 : ℝ) ≤ n := by exact_mod_cast hn
  -- n (1 - v) < 1
  have hd : (n : ℝ) * (1 - v) < 1 := by
    by_contra hc
    rw [not_lt] at hc
    nlinarith [mul_le_mul_of_nonneg_right hc (by linarith : (0:ℝ) ≤ 1 + v)]
  set t : ℝ := 1 / ((n : ℝ) - 1) with ht
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have ht0 : 0 < t := by positivity
  have ht6 : t ≤ 1 / 6 := by
    rw [ht]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  -- 1 / v < 1 + t
  have hv' : 1 ≤ v * (1 + t) := by
    have : v * (1 + t) = v * (n : ℝ) / ((n : ℝ) - 1) := by rw [ht]; field_simp; ring
    rw [this, le_div_iff₀ hn1]; nlinarith
  have he : 1 + t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
  have hpow : (1 + t) ^ (2 * n + 1) ≤ Real.exp (5 / 2) := by
    calc (1 + t) ^ (2 * n + 1) ≤ Real.exp t ^ (2 * n + 1) :=
          pow_le_pow_left₀ (by linarith) he _
      _ = Real.exp (((2 * n + 1 : ℕ) : ℝ) * t) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp (5 / 2) := by
          apply Real.exp_le_exp.mpr
          have : ((2 * n + 1 : ℕ) : ℝ) * t = 2 + 3 * t := by
            push_cast; rw [ht]; field_simp; ring
          rw [this]; linarith
  have hvp : 1 ≤ v ^ (2 * n + 1) * (1 + t) ^ (2 * n + 1) := by
    rw [← mul_pow]; exact one_le_pow₀ hv'
  have hvpos : 0 < v ^ (2 * n + 1) := by positivity
  have h13 : 1 < v ^ (2 * n + 1) * 13 := by
    have := exp52
    nlinarith [mul_le_mul_of_nonneg_left hpow hvpos.le]
  have hform : h n v = 1 - v - v ^ (2 * n + 1) * (1 + v) := by
    unfold h; ring
  rw [hform]
  -- 1 - v < 1/n, v^(2n+1) > 1/13, 1 + v > 2 - 1/n ; need 1/n ≤ (2 - 1/n)/13 iff 13 ≤ 2n - 1
  have hnpos : (0 : ℝ) < n := by linarith
  have e1 : (n : ℝ) * (1 - v) < (n : ℝ) * (v ^ (2 * n + 1) * (1 + v)) := by
    have e2 : (13 : ℝ) ≤ (n : ℝ) * (1 + v) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left e2 hvpos.le]
  have := lt_of_mul_lt_mul_left e1 hnpos.le
  linarith

theorem bound5 (v : ℝ) (hv0 : 0 < v) (hv1 : v < 1)
    (hb : (5 : ℝ) * (1 - v ^ 2) ≤ 2 * v) : h 5 v < 0 := by
  have hv : (0.819 : ℝ) ≤ v := by
    by_contra hc
    rw [not_le] at hc
    nlinarith
  have hp : (0.819 : ℝ) ^ 11 ≤ v ^ 11 := pow_le_pow_left₀ (by norm_num) hv 11
  have hc : (0.1 : ℝ) < (0.819 : ℝ) ^ 11 := by norm_num
  have hform : h 5 v = 1 - v - v ^ 11 * (1 + v) := by unfold h; ring
  rw [hform]
  nlinarith

theorem bound (n : ℕ) (hn : Odd n) (h4 : 4 < n) (v : ℝ) (hv0 : 0 < v) (hv1 : v < 1)
    (hb : (n : ℝ) * (1 - v ^ 2) ≤ 2 * v) : h n v < 0 := by
  rcases Nat.lt_or_ge n 7 with h7 | h7
  · have : n = 5 := by
      obtain ⟨k, rfl⟩ := hn
      omega
    subst this
    exact bound5 v hv0 hv1 (by exact_mod_cast hb)
  · exact bound7 n h7 v hv0 hv1 hb

end OMA.P_oeis_a157751

theorem OMA.solution : type_of% @OMA.S_oeis_a157751.main := by
  open OMA.P_oeis_a157751 OMA.S_oeis_a157751 in
  refine ⟨fun n _ hn x => even_case n hn x, fun n _ hn => ⟨?_, ?_⟩⟩
  · obtain ⟨v, hv0, hv1, hv⟩ := exists_v n
    have hne : (1 - v ^ 2) ≠ 0 := by nlinarith
    refine ⟨-2 * v / (1 - v ^ 2), ?_, ?_⟩
    · exact root_of_v n hn v _ hv0 hv1 hv (by field_simp)
    · intro y hy
      obtain ⟨w, hw0, hw1, hw, hyw⟩ := odd_root n hn y hy
      have hvw : w = v := by
        rcases lt_trichotomy w v with l | e | l
        · have := h_anti n hw0.le l; linarith
        · exact e
        · have := h_anti n hv0.le l; linarith
      subst hvw
      rw [eq_div_iff hne]; exact hyw
  · intro h4 r hr
    obtain ⟨v, hv0, hv1, hv, hrv⟩ := odd_root n hn r hr
    have hpos : 0 < 1 - v ^ 2 := by nlinarith
    constructor
    · by_contra hc
      rw [not_lt] at hc
      nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ r) hpos.le]
    · by_contra hc
      rw [not_lt] at hc
      have := bound n hn h4 v hv0 hv1 (by nlinarith [mul_le_mul_of_nonneg_right hc hpos.le])
      linarith
