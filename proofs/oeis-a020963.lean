import OMAStatements.S_oeis_a020963

/-! Wu's recurrence and g.f. for A020963 via floor(2u^m) = Q(m) - [m even], Q the companion Pell numbers. -/

open OMA.S_oeis_a020963 PowerSeries

noncomputable def u : ℝ := 1 + √2
noncomputable def v : ℝ := 1 - √2

noncomputable def b (m : ℤ) : ℤ := ⌊2 * u ^ m⌋

lemma s : (1.4 : ℝ) < √2 ∧ √2 < 1.5 := by
  constructor <;> nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]

lemma bn (m : ℤ) (hm : m ≤ -1) : b m = 0 := by
  have h : (2 : ℝ) < u := by unfold u; linarith [s.1]
  have l : u ^ m ≤ u ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by linarith) hm
  have : 2 * u⁻¹ < 1 := by
    rwa [← div_eq_mul_inv, div_lt_one (by linarith)]
  rw [zpow_neg_one] at l
  have := zpow_pos (by linarith : (0 : ℝ) < u) m
  rw [b, Int.floor_eq_iff]
  constructor <;> push_cast <;> linarith

lemma st (n : ℕ) : Summable (fun j : ℕ => ⌊2 * (1 + √2) ^ ((n : ℤ) - ((j : ℤ) + 1))⌋) :=
  summable_of_finite_support ((Set.finite_Iio n).subset fun j hj =>
    (lt_of_not_ge fun h => hj (bn _ (by omega)) : j < n))

lemma as (n : ℕ) : a (n + 1) = b n + a n := by
  rw [a, (st _).tsum_eq_zero_add]
  simp [b, u, a]

lemma az : a 0 = 0 := (tsum_congr fun j => bn _ (by omega)).trans tsum_zero

def Q : ℕ → ℤ
  | 0 => 4
  | 1 => 4
  | m + 2 => 2 * Q (m + 1) + Q m

lemma Qc (m : ℕ) : (Q m : ℝ) = 2 * (u ^ m + v ^ m) := by
  have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have h : u ^ 2 = 2 * u + 1 := by unfold u; nlinarith
  have k : v ^ 2 = 2 * v + 1 := by unfold v; nlinarith
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases m with _ | _ | m
    · norm_num [Q]
    · norm_num [Q, u, v]
    · rw [Q]
      push_cast
      rw [ih (m + 1) (by omega), ih m (by omega), pow_add u m 2, pow_add v m 2, h, k]
      ring

lemma bp (m : ℕ) (hm : 1 ≤ m) : b m = Q m - (if m % 2 = 0 then 1 else 0) := by
  have : -(1 / 2 : ℝ) < v := by unfold v; linarith [s.2]
  have q : v < 0 := by unfold v; linarith [s.1]
  have : |v| < 1 / 2 := by rw [abs_of_neg q]; linarith
  have := pow_le_of_le_one (abs_nonneg v) (by linarith) (by omega : m ≠ 0)
  have h : |2 * v ^ m| < 1 := by
    rw [abs_mul, abs_pow]; norm_num; linarith
  have e : 2 * u ^ (m : ℤ) = (Q m : ℝ) - 2 * v ^ m := by
    rw [zpow_natCast, Qc]; ring
  rw [b, e, Int.floor_eq_iff]
  have := abs_lt.mp h
  rcases Nat.even_or_odd m with he | ho
  · have := he.pow_pos (ne_of_lt q)
    rw [if_pos (Nat.even_iff.mp he)]
    push_cast
    constructor <;> linarith
  · have := ho.pow_neg q
    rw [if_neg (by rw [Nat.odd_iff] at ho; omega)]
    push_cast
    constructor <;> linarith

lemma rc (m : ℕ) : a (m + 6) = 3 * a (m + 5) - 4 * a (m + 3) + a (m + 2) + a (m + 1) := by
  have s5 := as (m + 5)
  have s4 := as (m + 4)
  have s3 := as (m + 3)
  have s2 := as (m + 2)
  have s1 := as (m + 1)
  rw [bp _ (by omega)] at s1 s2 s3 s4 s5
  simp only [Q] at s1 s2 s3 s4 s5
  grind

lemma av : a 1 = 2 ∧ a 2 = 6 ∧ a 3 = 17 ∧ a 4 = 45 ∧ a 5 = 112 := by
  have h1 := as 0
  have h2 := as 1
  have h3 := as 2
  have h4 := as 3
  have h5 := as 4
  rw [bp _ (by norm_num)] at h2 h3 h4 h5
  simp [Q, az, b] at h1 h2 h3 h4 h5
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a020963.main := by
  refine ⟨fun n hn => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
    exact rc m, ?_⟩
  rw [show ((X - 1) ^ 2 * (X + 1) * (X ^ 2 + 2 * X - 1) : ℚ⟦X⟧) =
      -1 + 3 • X ^ 1 - 4 • X ^ 3 + X ^ 4 + X ^ 5 by ring,
    show (X * (X ^ 4 - 2 * X ^ 3 + X ^ 2 - 2) : ℚ⟦X⟧) = -(2 • X ^ 1) + X ^ 3 - 2 • X ^ 4 + X ^ 5 by ring]
  ext n
  simp only [mul_add, mul_sub, mul_neg, mul_one, mul_smul_comm, map_sub, map_neg, map_add,
    map_nsmul, coeff_mul_X_pow', coeff_X_pow, coeff_mk]
  rcases Nat.lt_or_ge n 6 with hn | hn
  · interval_cases n <;> norm_num [av]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
    simp [rc]
    ring
