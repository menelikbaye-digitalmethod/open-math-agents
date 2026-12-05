import OMAStatements.S_mo_24517
import Mathlib

open OMA.S_mo_24517 Finset

theorem OMA.m24517_s1 (m : ℕ) : ∑ j ∈ range m, (j : ℝ) = m * (m - 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih]
    push_cast
    ring

theorem OMA.m24517_s2 (m : ℕ) :
    ∑ j ∈ range m, (j : ℝ) ^ 2 = m * (m - 1) * (2 * m - 1) / 6 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih]
    push_cast
    ring

theorem OMA.m24517_shift (g : ℕ → ℝ) (q : ℕ) (hper : ∀ j, g (j + q) = g j)
    (h0 : ∑ j ∈ range q, g j = 0) (J : ℕ) :
    ∑ j ∈ range (J + q), g j = ∑ j ∈ range J, g j := by
  induction J with
  | zero => simpa using h0
  | succ J ih =>
    rw [show J + 1 + q = (J + q) + 1 by ring, sum_range_succ, sum_range_succ, ih, hper]

theorem OMA.m24517_shiftk (g : ℕ → ℝ) (q : ℕ) (hper : ∀ j, g (j + q) = g j)
    (h0 : ∑ j ∈ range q, g j = 0) (k J : ℕ) :
    ∑ j ∈ range (J + q * k), g j = ∑ j ∈ range J, g j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show J + q * (k + 1) = (J + q * k) + q by ring,
      OMA.m24517_shift g q hper h0, ih]

theorem OMA.m24517_Gbound (g : ℕ → ℝ) (q : ℕ) (hq : 0 < q) (hper : ∀ j, g (j + q) = g j)
    (h0 : ∑ j ∈ range q, g j = 0) (hg : ∀ j, |g j| ≤ 1) (J : ℕ) :
    |∑ j ∈ range J, g j| ≤ q := by
  have hJ : J = J % q + q * (J / q) := (Nat.mod_add_div J q).symm
  rw [hJ, OMA.m24517_shiftk g q hper h0]
  calc |∑ j ∈ range (J % q), g j| ≤ ∑ j ∈ range (J % q), |g j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ range (J % q), (1 : ℝ) := sum_le_sum (fun j _ => hg j)
    _ = ((J % q : ℕ) : ℝ) := by simp
    _ ≤ q := by exact_mod_cast (Nat.mod_lt J hq).le

theorem OMA.m24517_abel (g : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ range (n + 1), (j : ℝ) * g j =
      n * ∑ j ∈ range (n + 1), g j - ∑ i ∈ range n, ∑ j ∈ range (i + 1), g j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ (fun j => (j : ℝ) * g j), ih, sum_range_succ (fun i => ∑ j ∈ range (i + 1), g j),
      sum_range_succ g (n + 1)]
    push_cast
    ring

theorem OMA.m24517_D (g : ℕ → ℝ) (q : ℕ) (hq : 0 < q) (hper : ∀ j, g (j + q) = g j)
    (h0 : ∑ j ∈ range q, g j = 0) (hg : ∀ j, |g j| ≤ 1) (n : ℕ) :
    |∑ j ∈ range (n + 1), (2 * (j : ℝ) - n) * g j| ≤ 3 * q * n := by
  have hG := OMA.m24517_Gbound g q hq hper h0 hg
  have e1 : ∑ j ∈ range (n + 1), (2 * (j : ℝ) - n) * g j =
      2 * ∑ j ∈ range (n + 1), (j : ℝ) * g j - n * ∑ j ∈ range (n + 1), g j := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl (fun j _ => by ring)
  rw [e1, OMA.m24517_abel]
  have hA : |∑ i ∈ range n, ∑ j ∈ range (i + 1), g j| ≤ n * q := by
    calc |∑ i ∈ range n, ∑ j ∈ range (i + 1), g j|
        ≤ ∑ i ∈ range n, |∑ j ∈ range (i + 1), g j| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ range n, (q : ℝ) := sum_le_sum (fun i _ => hG (i + 1))
      _ = n * q := by simp
  have hB := hG (n + 1)
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  set X := ∑ i ∈ range n, ∑ j ∈ range (i + 1), g j
  set Y := ∑ j ∈ range (n + 1), g j
  have e2 : 2 * (n * Y - X) - n * Y = n * Y - 2 * X := by ring
  rw [e2]
  have hY : |n * Y| ≤ n * q := by
    rw [abs_mul, abs_of_nonneg hn]
    exact mul_le_mul_of_nonneg_left hB hn
  calc |n * Y - 2 * X| ≤ |n * Y| + |2 * X| := abs_sub _ _
    _ = |n * Y| + 2 * |X| := by rw [abs_mul]; norm_num
    _ ≤ n * q + 2 * (n * q) := by linarith
    _ = 3 * q * n := by ring

theorem OMA.solution : type_of% @OMA.S_mo_24517.main := by
  intro a b
  set q : ℕ := a.den with hqdef
  have hq : 0 < q := a.den_pos
  let e : ℕ → ℝ := fun j => (round ((a : ℝ) * j + b) : ℝ) - ((a : ℝ) * j + b)
  have he_per : ∀ j, e (j + q) = e j := by
    intro j
    have hnum : (a : ℝ) * (q : ℝ) = (a.num : ℝ) := by
      have := Rat.mul_den_eq_num a
      have h2 : ((a * a.den : ℚ) : ℝ) = ((a.num : ℚ) : ℝ) := by rw [this]
      push_cast at h2
      simpa [hqdef] using h2
    have hx : (a : ℝ) * ((j + q : ℕ) : ℝ) + b = ((a : ℝ) * j + b) + (a.num : ℝ) := by
      push_cast
      linarith [hnum]
    simp only [e]
    rw [hx, round_add_intCast]
    push_cast
    ring
  have he_bd : ∀ j, |e j| ≤ 1 / 2 := by
    intro j
    simp only [e]
    rw [abs_sub_comm]
    exact abs_sub_round _
  set μ : ℝ := (∑ j ∈ range q, e j) / q with hμ
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hμ_bd : |μ| ≤ 1 / 2 := by
    rw [hμ, abs_div, abs_of_pos (by exact_mod_cast hq : (0 : ℝ) < q), div_le_iff₀ (by exact_mod_cast hq)]
    calc |∑ j ∈ range q, e j| ≤ ∑ j ∈ range q, |e j| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ range q, (1 / 2 : ℝ) := sum_le_sum (fun j _ => he_bd j)
      _ = 1 / 2 * q := by simp; ring
  let g : ℕ → ℝ := fun j => e j - μ
  have hg_per : ∀ j, g (j + q) = g j := by intro j; simp only [g, he_per]
  have hg0 : ∑ j ∈ range q, g j = 0 := by
    simp only [g, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
    rw [hμ]
    field_simp
    ring
  have hg_bd : ∀ j, |g j| ≤ 1 := by
    intro j
    calc |g j| = |e j - μ| := rfl
      _ ≤ |e j| + |μ| := abs_sub _ _
      _ ≤ 1 / 2 + 1 / 2 := add_le_add (he_bd j) hμ_bd
      _ = 1 := by norm_num
  refine ⟨3 * q, fun n => ?_⟩
  have hS : S a b n = ∑ j ∈ range (n + 1), (2 * (j : ℝ) - n) * (f a b j : ℝ) := by
    unfold S
    rw [← sum_range_reflect (fun j => (2 * (j : ℝ) - n) * (f a b j : ℝ)) (n + 1)]
    refine sum_congr rfl (fun k hk => ?_)
    have hk' : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [show n + 1 - 1 - k = n - k by omega, Nat.cast_sub hk']
    ring
  have hsplit : ∀ j : ℕ, (f a b j : ℝ) = ((a : ℝ) * j + b) + μ + g j := by
    intro j; simp only [g, e, f]; ring
  have hmain : S a b n - (a : ℝ) * n * (n + 1) * (n + 2) / 6 =
      ∑ j ∈ range (n + 1), (2 * (j : ℝ) - n) * g j := by
    rw [hS]
    have h1 : ∑ j ∈ range (n + 1), (2 * (j : ℝ) - n) * (f a b j : ℝ) =
        ∑ j ∈ range (n + 1), (2 * (a : ℝ) * (j : ℝ) ^ 2 + (2 * b + 2 * μ - n * a) * j
          - n * (b + μ)) + ∑ j ∈ range (n + 1), (2 * (j : ℝ) - n) * g j := by
      rw [← sum_add_distrib]
      refine sum_congr rfl (fun j _ => ?_)
      rw [hsplit]
      ring
    rw [h1, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, OMA.m24517_s1,
      OMA.m24517_s2, sum_const, card_range, nsmul_eq_mul]
    push_cast
    ring
  rw [hmain]
  exact OMA.m24517_D g q hq hg_per hg0 hg_bd n
