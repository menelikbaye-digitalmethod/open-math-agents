import OMAStatements.S_oeis_a340163
import Mathlib

/-!
OEIS A340163. Write `x = m^(1/n)`, `y = (m+1)^(1/n)`, `P = 2^n` and `R = P m + P/2 - 1`. From
`(x + y)^2 ≥ 4 x y` we get `((x + y)^n)^2 ≥ 4^n x^n y^n = P^2 m (m + 1)`, and
`R^2 ≤ P^2 m (m + 1)` is `P^2/4 + 1 ≤ P (2 m + 1)`, which holds as soon as `m ≥ P/8 = 2^(n-3)`.
So `R ≤ (x + y)^n`, and taking `n`-th roots gives the inequality for every `m ≥ 2^(n-3)`.
-/

open OMA.S_oeis_a340163 in
theorem OMA.solution : type_of% @OMA.S_oeis_a340163.main := by
  intro n hn
  unfold a
  apply Nat.sInf_le
  intro m hm
  have hn0 : n ≠ 0 := by omega
  have hmR : (2 : ℝ) ^ ((n : ℤ) - 3) ≤ (m : ℝ) := Nat.ceil_le.1 hm
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = (2 : ℝ) ^ n := ⟨_, rfl⟩
  have hP4 : 4 ≤ P := by
    rw [hP]
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
  have hmP : P ≤ 8 * (m : ℝ) := by
    have e : (2 : ℝ) ^ ((n : ℤ) - 3) = P / 8 := by
      rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, hP]
      norm_num
    rw [e] at hmR
    linarith
  have hhalf : (2 : ℝ) ^ (n - 1) = P / 2 := by
    rw [hP]
    obtain ⟨t, rfl⟩ : ∃ t, n = t + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ]
    ring
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (m : ℝ) ^ ((1 : ℝ) / n) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = ((m : ℝ) + 1) ^ ((1 : ℝ) / n) := ⟨_, rfl⟩
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hx0 : 0 ≤ x := by
    rw [hx]
    positivity
  have hy0 : 0 ≤ y := by
    rw [hy]
    positivity
  have hxn : x ^ n = (m : ℝ) := by
    rw [hx, one_div]
    exact Real.rpow_inv_natCast_pow hm0 hn0
  have hyn : y ^ n = (m : ℝ) + 1 := by
    rw [hy, one_div]
    exact Real.rpow_inv_natCast_pow (by positivity) hn0
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = (2 : ℝ) ^ n * m + 2 ^ (n - 1) - 1 := ⟨_, rfl⟩
  have hR' : R = P * m + P / 2 - 1 := by rw [hR, hhalf, hP]
  have hR0 : 0 ≤ R := by
    rw [hR']
    nlinarith
  have hkey : R ≤ (x + y) ^ n := by
    have h1 : (4 * (x * y)) ^ n ≤ ((x + y) ^ 2) ^ n :=
      pow_le_pow_left₀ (by positivity) (by nlinarith [sq_nonneg (x - y)]) n
    have h2 : (4 * (x * y)) ^ n = P ^ 2 * ((m : ℝ) * ((m : ℝ) + 1)) := by
      have e4 : (4 : ℝ) ^ n = (2 ^ n) ^ 2 := by
        rw [← pow_mul, mul_comm, pow_mul]
        norm_num
      rw [mul_pow, mul_pow, hxn, hyn, hP, e4]
    have h3 : ((x + y) ^ 2) ^ n = ((x + y) ^ n) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]
    rw [h2, h3] at h1
    have h4 : R ^ 2 ≤ P ^ 2 * ((m : ℝ) * ((m : ℝ) + 1)) := by
      rw [hR']
      nlinarith [mul_le_mul_of_nonneg_left hmP (by linarith : (0 : ℝ) ≤ P)]
    exact (pow_le_pow_iff_left₀ hR0 (by positivity) (by norm_num : (2 : ℕ) ≠ 0)).1
      (le_trans h4 h1)
  show (m : ℝ) ^ ((1 : ℝ) / n) + ((m : ℝ) + 1) ^ ((1 : ℝ) / n) ≥
    ((2 : ℝ) ^ n * m + 2 ^ (n - 1) - 1) ^ ((1 : ℝ) / n)
  rw [← hx, ← hy, ← hR, ge_iff_le]
  calc R ^ ((1 : ℝ) / n) ≤ ((x + y) ^ n) ^ ((1 : ℝ) / n) :=
        Real.rpow_le_rpow hR0 hkey (by positivity)
    _ = x + y := by
        rw [one_div]
        exact Real.pow_rpow_inv_natCast (by positivity) hn0
