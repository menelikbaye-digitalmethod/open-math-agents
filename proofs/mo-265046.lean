import OMAStatements.S_mo_265046

namespace OMA.P_mo_265046

open OMA.S_mo_265046

theorem tsum_ite_lt (m : ℕ) (F : ℕ → ℝ) :
    (∑' n : ℕ, if m < n then F n else 0) = ∑' d : ℕ, F (m + 1 + d) := by
  have hinj : Function.Injective (fun d : ℕ => m + 1 + d) := fun x y h => by simpa using h
  have hsupp : Function.support (fun n : ℕ => if m < n then F n else 0) ⊆
      Set.range (fun d : ℕ => m + 1 + d) := by
    intro n hn
    by_cases h : m < n
    · exact ⟨n - (m + 1), by show m + 1 + (n - (m + 1)) = n; omega⟩
    · rw [Function.mem_support] at hn
      simp [h] at hn
  calc (∑' n : ℕ, if m < n then F n else 0)
      = ∑' d : ℕ, (if m < m + 1 + d then F (m + 1 + d) else 0) := (hinj.tsum_eq hsupp).symm
    _ = ∑' d : ℕ, F (m + 1 + d) := by
      apply tsum_congr
      intro d
      rw [if_pos (by omega)]

theorem sum2_gap (f : ℕ → ℕ → ℝ) :
    sum2 f = ∑' i : ℕ, ∑' d : ℕ, f i (i + 1 + d) := by
  unfold sum2
  apply tsum_congr
  intro i
  exact tsum_ite_lt i (f i)

theorem sum3_gap (f : ℕ → ℕ → ℕ → ℝ) :
    sum3 f = ∑' i : ℕ, ∑' d1 : ℕ, ∑' d2 : ℕ, f i (i + 1 + d1) (i + 1 + d1 + 1 + d2) := by
  unfold sum3
  apply tsum_congr
  intro i
  have h1 : ∀ j : ℕ, (∑' k : ℕ, if i < j ∧ j < k then f i j k else 0) =
      if i < j then ∑' e : ℕ, f i j (j + 1 + e) else 0 := by
    intro j
    by_cases hij : i < j
    · rw [if_pos hij]
      have h2 : ∀ k : ℕ, (if i < j ∧ j < k then f i j k else 0) = if j < k then f i j k else 0 := by
        intro k
        simp [hij]
      simp_rw [h2]
      exact tsum_ite_lt j (f i j)
    · rw [if_neg hij]
      simp [hij]
  rw [tsum_congr h1]
  rw [tsum_ite_lt i (fun j => ∑' e : ℕ, f i j (j + 1 + e))]

theorem sum4_gap (f : ℕ → ℕ → ℕ → ℕ → ℝ) :
    sum4 f = ∑' i : ℕ, ∑' d1 : ℕ, ∑' d2 : ℕ, ∑' d3 : ℕ,
      f i (i + 1 + d1) (i + 1 + d1 + 1 + d2) (i + 1 + d1 + 1 + d2 + 1 + d3) := by
  unfold sum4
  apply tsum_congr
  intro i
  have h1 : ∀ j : ℕ, (∑' k : ℕ, ∑' l : ℕ, if i < j ∧ j < k ∧ k < l then f i j k l else 0) =
      if i < j then ∑' e1 : ℕ, ∑' e2 : ℕ, f i j (j + 1 + e1) (j + 1 + e1 + 1 + e2) else 0 := by
    intro j
    by_cases hij : i < j
    · rw [if_pos hij]
      have h2 : ∀ k : ℕ, (∑' l : ℕ, if i < j ∧ j < k ∧ k < l then f i j k l else 0) =
          if j < k then ∑' e : ℕ, f i j k (k + 1 + e) else 0 := by
        intro k
        by_cases hjk : j < k
        · rw [if_pos hjk]
          have h3 : ∀ l : ℕ, (if i < j ∧ j < k ∧ k < l then f i j k l else 0) =
              if k < l then f i j k l else 0 := by
            intro l
            simp [hij, hjk]
          simp_rw [h3]
          exact tsum_ite_lt k (f i j k)
        · rw [if_neg hjk]
          simp [hjk]
      rw [tsum_congr h2]
      rw [tsum_ite_lt j (fun k => ∑' e : ℕ, f i j k (k + 1 + e))]
    · rw [if_neg hij]
      simp [hij]
  rw [tsum_congr h1]
  rw [tsum_ite_lt i
    (fun j => ∑' e1 : ℕ, ∑' e2 : ℕ, f i j (j + 1 + e1) (j + 1 + e1 + 1 + e2))]

theorem sum2_eval (f : ℕ → ℕ → ℝ) (K u : ℝ) (g : ℕ → ℝ)
    (h : ∀ i d : ℕ, f i (i + 1 + d) = K * u ^ i * g d) :
    sum2 f = K * (∑' i : ℕ, u ^ i) * ∑' d : ℕ, g d := by
  rw [sum2_gap]
  simp_rw [h]
  simp only [tsum_mul_left, tsum_mul_right]

theorem sum3_eval (f : ℕ → ℕ → ℕ → ℝ) (K u : ℝ) (g1 g2 : ℕ → ℝ)
    (h : ∀ i d1 d2 : ℕ,
      f i (i + 1 + d1) (i + 1 + d1 + 1 + d2) = K * u ^ i * g1 d1 * g2 d2) :
    sum3 f = K * (∑' i : ℕ, u ^ i) * (∑' d : ℕ, g1 d) * ∑' d : ℕ, g2 d := by
  rw [sum3_gap]
  simp_rw [h]
  simp only [tsum_mul_left, tsum_mul_right]

theorem sum4_eval (f : ℕ → ℕ → ℕ → ℕ → ℝ) (K u : ℝ) (g1 g2 g3 : ℕ → ℝ)
    (h : ∀ i d1 d2 d3 : ℕ,
      f i (i + 1 + d1) (i + 1 + d1 + 1 + d2) (i + 1 + d1 + 1 + d2 + 1 + d3) =
        K * u ^ i * g1 d1 * g2 d2 * g3 d3) :
    sum4 f = K * (∑' i : ℕ, u ^ i) * (∑' d : ℕ, g1 d) * (∑' d : ℕ, g2 d) * ∑' d : ℕ, g3 d := by
  rw [sum4_gap]
  simp_rw [h]
  simp only [tsum_mul_left, tsum_mul_right]

theorem gap_raw (x ρ : ℝ) (hx : |x| < 1) (hxρ : |x * ρ| < 1) :
    ∑' d : ℕ, x ^ d * (1 - ρ ^ (d + 1)) = (1 - x)⁻¹ - ρ * (1 - x * ρ)⁻¹ := by
  have e : ∀ d : ℕ, x ^ d * (1 - ρ ^ (d + 1)) = x ^ d - ρ * (x * ρ) ^ d := by
    intro d
    rw [mul_pow]
    ring
  simp_rw [e]
  rw [Summable.tsum_sub (summable_geometric_of_abs_lt_one hx)
      ((summable_geometric_of_abs_lt_one hxρ).mul_left ρ),
    tsum_mul_left, tsum_geometric_of_abs_lt_one hx, tsum_geometric_of_abs_lt_one hxρ]

theorem aux_abs (b ρ : ℝ) (hb : |b| < 1) (hbρ : |b * ρ| < 1) (m : ℕ) (hm : 1 ≤ m) :
    |b ^ m| < 1 ∧ |b ^ m * ρ| < 1 := by
  have h0 : 0 ≤ |b| := abs_nonneg b
  constructor
  · rw [abs_pow]
    have h1 : |b| ^ m ≤ |b| := pow_le_of_le_one h0 hb.le (by omega)
    linarith
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have e : b ^ (k + 1) * ρ = b ^ k * (b * ρ) := by ring
    rw [e, abs_mul, abs_pow]
    have hk : |b| ^ k ≤ 1 := pow_le_one₀ h0 hb.le
    have hn : 0 ≤ |b * ρ| := abs_nonneg _
    nlinarith

theorem T1_val (b : ℝ) (hb : |b| < 1) : ∑' i : ℕ, geom b i = 1 := by
  unfold geom
  rw [tsum_mul_left, tsum_geometric_of_abs_lt_one hb]
  have h : (1 - b) ≠ 0 := (sub_pos.mpr (abs_lt.mp hb).2).ne'
  field_simp

theorem T2_val (b ρ : ℝ) (hb : |b| < 1) (hbρ : |b * ρ| < 1) :
    sum2 (fun i j => geom b i * geom b j * (1 - ρ ^ (j - i))) =
      (1 - b) ^ 2 * b * (1 - b ^ 2)⁻¹ * ((1 - b)⁻¹ - ρ * (1 - b * ρ)⁻¹) := by
  have h2 := (aux_abs b ρ hb hbρ 2 (by norm_num)).1
  rw [sum2_eval _ ((1 - b) ^ 2 * b) (b ^ 2) (fun d => b ^ d * (1 - ρ ^ (d + 1))) (by
    intro i d
    have h1 : i + 1 + d - i = d + 1 := by omega
    simp only [geom, h1]
    ring)]
  simp only [tsum_geometric_of_abs_lt_one h2, gap_raw b ρ hb hbρ]

theorem T3_val (b ρ : ℝ) (hb : |b| < 1) (hbρ : |b * ρ| < 1) :
    sum3 (fun i j k => geom b i * geom b j * geom b k * (1 - ρ ^ (j - i)) *
        (1 - ρ ^ (k - j))) =
      (1 - b) ^ 3 * b ^ 3 * (1 - b ^ 3)⁻¹ *
        ((1 - b ^ 2)⁻¹ - ρ * (1 - b ^ 2 * ρ)⁻¹) * ((1 - b)⁻¹ - ρ * (1 - b * ρ)⁻¹) := by
  have h2 := aux_abs b ρ hb hbρ 2 (by norm_num)
  have h3 := (aux_abs b ρ hb hbρ 3 (by norm_num)).1
  rw [sum3_eval _ ((1 - b) ^ 3 * b ^ 3) (b ^ 3) (fun d => (b ^ 2) ^ d * (1 - ρ ^ (d + 1)))
    (fun d => b ^ d * (1 - ρ ^ (d + 1))) (by
    intro i d1 d2
    have h1 : i + 1 + d1 - i = d1 + 1 := by omega
    have h1' : i + 1 + d1 + 1 + d2 - (i + 1 + d1) = d2 + 1 := by omega
    simp only [geom, h1, h1']
    ring)]
  simp only [tsum_geometric_of_abs_lt_one h3, gap_raw (b ^ 2) ρ h2.1 h2.2,
    gap_raw b ρ hb hbρ]

theorem T4_val (b ρ : ℝ) (hb : |b| < 1) (hbρ : |b * ρ| < 1) :
    sum4 (fun i j k l => geom b i * geom b j * geom b k * geom b l * (1 - ρ ^ (j - i)) *
        (1 - ρ ^ (k - j)) * (1 - ρ ^ (l - k))) =
      (1 - b) ^ 4 * b ^ 6 * (1 - b ^ 4)⁻¹ *
        ((1 - b ^ 3)⁻¹ - ρ * (1 - b ^ 3 * ρ)⁻¹) * ((1 - b ^ 2)⁻¹ - ρ * (1 - b ^ 2 * ρ)⁻¹) *
          ((1 - b)⁻¹ - ρ * (1 - b * ρ)⁻¹) := by
  have h2 := aux_abs b ρ hb hbρ 2 (by norm_num)
  have h3 := aux_abs b ρ hb hbρ 3 (by norm_num)
  have h4 := (aux_abs b ρ hb hbρ 4 (by norm_num)).1
  rw [sum4_eval _ ((1 - b) ^ 4 * b ^ 6) (b ^ 4) (fun d => (b ^ 3) ^ d * (1 - ρ ^ (d + 1)))
    (fun d => (b ^ 2) ^ d * (1 - ρ ^ (d + 1))) (fun d => b ^ d * (1 - ρ ^ (d + 1))) (by
    intro i d1 d2 d3
    have h1 : i + 1 + d1 - i = d1 + 1 := by omega
    have h1' : i + 1 + d1 + 1 + d2 - (i + 1 + d1) = d2 + 1 := by omega
    have h1'' : i + 1 + d1 + 1 + d2 + 1 + d3 - (i + 1 + d1 + 1 + d2) = d3 + 1 := by omega
    simp only [geom, h1, h1', h1'']
    ring)]
  simp only [tsum_geometric_of_abs_lt_one h4, gap_raw (b ^ 3) ρ h3.1 h3.2,
    gap_raw (b ^ 2) ρ h2.1 h2.2, gap_raw b ρ hb hbρ]


def fs2 (N : ℕ) (f : ℕ → ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, if i < j then f i j else 0

def fs3 (N : ℕ) (f : ℕ → ℕ → ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
    if i < j ∧ j < k then f i j k else 0

theorem fs2_succ (N : ℕ) (f : ℕ → ℕ → ℝ) :
    fs2 (N + 1) f = fs2 N f + ∑ i ∈ Finset.range N, f i N := by
  unfold fs2
  rw [Finset.sum_range_succ]
  have h0 : (∑ j ∈ Finset.range (N + 1), if N < j then f N j else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    rw [Finset.mem_range] at hj
    rw [if_neg (by omega)]
  have h1 : ∀ i ∈ Finset.range N, (∑ j ∈ Finset.range (N + 1), if i < j then f i j else 0) =
      (∑ j ∈ Finset.range N, if i < j then f i j else 0) + f i N := by
    intro i hi
    rw [Finset.sum_range_succ, if_pos (Finset.mem_range.mp hi)]
  rw [h0, add_zero, Finset.sum_congr rfl h1, Finset.sum_add_distrib]

theorem fs3_succ (N : ℕ) (f : ℕ → ℕ → ℕ → ℝ) :
    fs3 (N + 1) f = fs3 N f + fs2 N (fun i j => f i j N) := by
  unfold fs3 fs2
  rw [Finset.sum_range_succ]
  have h0 : (∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
      if N < j ∧ j < k then f N j k else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    apply Finset.sum_eq_zero
    intro k hk
    rw [Finset.mem_range] at hj
    rw [if_neg (by omega)]
  have h1 : ∀ i ∈ Finset.range N, (∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
      if i < j ∧ j < k then f i j k else 0) =
      (∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, if i < j ∧ j < k then f i j k else 0) +
        ∑ j ∈ Finset.range N, if i < j then f i j N else 0 := by
    intro i hi
    rw [Finset.sum_range_succ]
    have h2 : (∑ k ∈ Finset.range (N + 1), if i < N ∧ N < k then f i N k else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      rw [Finset.mem_range] at hk
      rw [if_neg (by omega)]
    rw [h2, add_zero, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    rw [Finset.sum_range_succ]
    congr 1
    by_cases hij : i < j
    · rw [if_pos ⟨hij, hj⟩, if_pos hij]
    · rw [if_neg (by tauto), if_neg hij]
  rw [h0, add_zero, Finset.sum_congr rfl h1, Finset.sum_add_distrib]

theorem fs2_add (N : ℕ) (f g : ℕ → ℕ → ℝ) :
    fs2 N (fun i j => f i j + g i j) = fs2 N f + fs2 N g := by
  unfold fs2
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  split_ifs <;> simp

theorem fs2_const_mul (N : ℕ) (c : ℝ) (f : ℕ → ℕ → ℝ) :
    fs2 N (fun i j => c * f i j) = c * fs2 N f := by
  unfold fs2
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  split_ifs <;> simp

theorem fs2_congr (N : ℕ) (f g : ℕ → ℕ → ℝ) (h : ∀ i j, i < j → j < N → f i j = g i j) :
    fs2 N f = fs2 N g := by
  unfold fs2
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j hj
  by_cases hij : i < j
  · rw [if_pos hij, if_pos hij]
    exact h i j hij (Finset.mem_range.mp hj)
  · rw [if_neg hij, if_neg hij]

theorem qs11 (u v : ℕ → ℝ) (N : ℕ) :
    (∑ i ∈ Finset.range N, u i) * (∑ j ∈ Finset.range N, v j) =
      ∑ i ∈ Finset.range N, u i * v i + fs2 N (fun i j => u i * v j + u j * v i) := by
  induction N with
  | zero => simp [fs2]
  | succ N ih =>
    have e : ∑ i ∈ Finset.range N, (u i * v N + u N * v i) =
        (∑ i ∈ Finset.range N, u i) * v N + u N * ∑ i ∈ Finset.range N, v i := by
      rw [Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_range_succ u, Finset.sum_range_succ v,
      Finset.sum_range_succ (fun i => u i * v i), fs2_succ, e]
    linear_combination ih

theorem G2fin (a : ℕ → ℝ) (ρ : ℝ) (N : ℕ) :
    (∑ i ∈ Finset.range N, a i) ^ 2 - 2 * fs2 N (fun i j => a i * a j * (1 - ρ ^ (j - i))) =
      (∑ i ∈ Finset.range N, a i ^ 2) + 2 * fs2 N (fun i j => a i * a j * ρ ^ (j - i)) := by
  induction N with
  | zero => simp [fs2]
  | succ N ih =>
    have hA : fs2 (N + 1) (fun i j => a i * a j * (1 - ρ ^ (j - i))) =
        fs2 N (fun i j => a i * a j * (1 - ρ ^ (j - i))) +
          a N * ((∑ i ∈ Finset.range N, a i) - ∑ i ∈ Finset.range N, a i * ρ ^ (N - i)) := by
      rw [fs2_succ, ← Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      ring
    have hM : fs2 (N + 1) (fun i j => a i * a j * ρ ^ (j - i)) =
        fs2 N (fun i j => a i * a j * ρ ^ (j - i)) +
          a N * ∑ i ∈ Finset.range N, a i * ρ ^ (N - i) := by
      rw [fs2_succ, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      ring
    have hS : ∑ i ∈ Finset.range (N + 1), a i = ∑ i ∈ Finset.range N, a i + a N :=
      Finset.sum_range_succ _ _
    have hZ : ∑ i ∈ Finset.range (N + 1), a i ^ 2 = ∑ i ∈ Finset.range N, a i ^ 2 + a N ^ 2 :=
      Finset.sum_range_succ _ _
    rw [hA, hM, hS, hZ]
    linear_combination ih

theorem G3fin (a : ℕ → ℝ) (ρ : ℝ) (N : ℕ) :
    (∑ i ∈ Finset.range N, a i) ^ 3
      - 3 * (∑ i ∈ Finset.range N, a i) * fs2 N (fun i j => a i * a j * (1 - ρ ^ (j - i)))
      + 3 * fs3 N (fun i j k => a i * a j * a k * (1 - ρ ^ (j - i)) * (1 - ρ ^ (k - j))) =
    (∑ i ∈ Finset.range N, a i ^ 3)
      + 3 * fs2 N (fun i j => a i * a j ^ 2 * ρ ^ (j - i))
      + 3 * fs2 N (fun i j => a i ^ 2 * a j * ρ ^ (j - i))
      + 6 * fs3 N (fun i j k => a i * a j * a k * ρ ^ (k - i)) := by
  induction N with
  | zero => simp [fs2, fs3]
  | succ N ih =>
    have hA : fs2 (N + 1) (fun i j => a i * a j * (1 - ρ ^ (j - i))) =
        fs2 N (fun i j => a i * a j * (1 - ρ ^ (j - i))) +
          a N * ((∑ i ∈ Finset.range N, a i) - ∑ i ∈ Finset.range N, a i * ρ ^ (N - i)) := by
      rw [fs2_succ, ← Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      ring
    have hB : fs3 (N + 1) (fun i j k =>
          a i * a j * a k * (1 - ρ ^ (j - i)) * (1 - ρ ^ (k - j))) =
        fs3 N (fun i j k => a i * a j * a k * (1 - ρ ^ (j - i)) * (1 - ρ ^ (k - j))) +
          a N * (fs2 N (fun i j => a i * a j * (1 - ρ ^ (j - i)))
            + (-1) * fs2 N (fun i j => a i * a j * ρ ^ (N - j))
            + fs2 N (fun i j => a i * a j * ρ ^ (N - i))) := by
      rw [fs3_succ]
      congr 1
      have h : fs2 N (fun i j => a i * a j * a N * (1 - ρ ^ (j - i)) * (1 - ρ ^ (N - j))) =
          fs2 N (fun i j => a N * (a i * a j * (1 - ρ ^ (j - i))
            + (-1) * (a i * a j * ρ ^ (N - j)) + a i * a j * ρ ^ (N - i))) := by
        apply fs2_congr
        intro i j hij hjN
        have e : N - i = (j - i) + (N - j) := by omega
        rw [e, pow_add]
        ring
      rw [h, fs2_const_mul, fs2_add, fs2_add, fs2_const_mul]
    have hX : fs2 (N + 1) (fun i j => a i * a j ^ 2 * ρ ^ (j - i)) =
        fs2 N (fun i j => a i * a j ^ 2 * ρ ^ (j - i)) +
          a N ^ 2 * ∑ i ∈ Finset.range N, a i * ρ ^ (N - i) := by
      rw [fs2_succ, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      ring
    have hY : fs2 (N + 1) (fun i j => a i ^ 2 * a j * ρ ^ (j - i)) =
        fs2 N (fun i j => a i ^ 2 * a j * ρ ^ (j - i)) +
          a N * ∑ i ∈ Finset.range N, a i ^ 2 * ρ ^ (N - i) := by
      rw [fs2_succ, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      ring
    have hW : fs3 (N + 1) (fun i j k => a i * a j * a k * ρ ^ (k - i)) =
        fs3 N (fun i j k => a i * a j * a k * ρ ^ (k - i)) +
          a N * fs2 N (fun i j => a i * a j * ρ ^ (N - i)) := by
      rw [fs3_succ]
      congr 1
      rw [← fs2_const_mul]
      apply fs2_congr
      intro i j _ _
      ring
    have hS : ∑ i ∈ Finset.range (N + 1), a i = ∑ i ∈ Finset.range N, a i + a N :=
      Finset.sum_range_succ _ _
    have hZ : ∑ i ∈ Finset.range (N + 1), a i ^ 3 = ∑ i ∈ Finset.range N, a i ^ 3 + a N ^ 3 :=
      Finset.sum_range_succ _ _
    have hR1 : (∑ i ∈ Finset.range N, a i) * (∑ i ∈ Finset.range N, a i * ρ ^ (N - i)) =
        (∑ i ∈ Finset.range N, a i ^ 2 * ρ ^ (N - i)) +
          fs2 N (fun i j => a i * a j * ρ ^ (N - i)) +
          fs2 N (fun i j => a i * a j * ρ ^ (N - j)) := by
      have h : (∑ i ∈ Finset.range N, a i) * (∑ j ∈ Finset.range N, a j * ρ ^ (N - j)) =
          ∑ i ∈ Finset.range N, a i * (a i * ρ ^ (N - i)) +
            fs2 N (fun i j => a i * (a j * ρ ^ (N - j)) + a j * (a i * ρ ^ (N - i))) :=
        qs11 a (fun j => a j * ρ ^ (N - j)) N
      have e : fs2 N (fun i j => a i * (a j * ρ ^ (N - j)) + a j * (a i * ρ ^ (N - i))) =
          fs2 N (fun i j => a i * a j * ρ ^ (N - j))
            + fs2 N (fun i j => a i * a j * ρ ^ (N - i)) := by
        rw [← fs2_add]
        apply fs2_congr
        intro i j _ _
        ring
      have e2 : ∑ i ∈ Finset.range N, a i * (a i * ρ ^ (N - i)) =
          ∑ i ∈ Finset.range N, a i ^ 2 * ρ ^ (N - i) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [h, e, e2]
      ring
    rw [hS, hZ, hA, hB, hX, hY, hW]
    linear_combination ih + 3 * a N * hR1

theorem conv_single (g : ℕ → ℝ) (N : ℕ) (hg : ∀ i, N ≤ i → g i = 0) :
    ∑' i, g i = ∑ i ∈ Finset.range N, g i := by
  apply tsum_eq_sum
  intro i hi
  exact hg i (by simpa using hi)

theorem conv2 (f : ℕ → ℕ → ℝ) (N : ℕ) (hf : ∀ i j, (N ≤ i ∨ N ≤ j) → f i j = 0) :
    sum2 f = fs2 N f := by
  unfold sum2 fs2
  rw [tsum_eq_sum (s := Finset.range N)]
  · apply Finset.sum_congr rfl
    intro i _
    rw [tsum_eq_sum (s := Finset.range N)]
    intro j hj
    have hj' : N ≤ j := by simpa using hj
    by_cases hij : i < j
    · rw [if_pos hij]
      exact hf i j (Or.inr hj')
    · rw [if_neg hij]
  · intro i hi
    have hi' : N ≤ i := by simpa using hi
    have h0 : ∀ j : ℕ, (if i < j then f i j else 0) = 0 := by
      intro j
      by_cases hij : i < j
      · rw [if_pos hij]
        exact hf i j (Or.inl hi')
      · rw [if_neg hij]
    simp [h0]

theorem conv3 (f : ℕ → ℕ → ℕ → ℝ) (N : ℕ)
    (hf : ∀ i j k, (N ≤ i ∨ N ≤ j ∨ N ≤ k) → f i j k = 0) : sum3 f = fs3 N f := by
  unfold sum3 fs3
  rw [tsum_eq_sum (s := Finset.range N)]
  · apply Finset.sum_congr rfl
    intro i _
    rw [tsum_eq_sum (s := Finset.range N)]
    · apply Finset.sum_congr rfl
      intro j _
      rw [tsum_eq_sum (s := Finset.range N)]
      intro k hk
      have hk' : N ≤ k := by simpa using hk
      by_cases h : i < j ∧ j < k
      · rw [if_pos h]
        exact hf i j k (Or.inr (Or.inr hk'))
      · rw [if_neg h]
    · intro j hj
      have hj' : N ≤ j := by simpa using hj
      have h0 : ∀ k : ℕ, (if i < j ∧ j < k then f i j k else 0) = 0 := by
        intro k
        by_cases h : i < j ∧ j < k
        · rw [if_pos h]
          exact hf i j k (Or.inr (Or.inl hj'))
        · rw [if_neg h]
      simp [h0]
  · intro i hi
    have hi' : N ≤ i := by simpa using hi
    have h0 : ∀ j k : ℕ, (if i < j ∧ j < k then f i j k else 0) = 0 := by
      intro j k
      by_cases h : i < j ∧ j < k
      · rw [if_pos h]
        exact hf i j k (Or.inl hi')
      · rw [if_neg h]
    simp [h0]

theorem G_part (a : ℕ → ℝ) (ρ : ℝ) (hfin : ∃ N : ℕ, ∀ i : ℕ, N ≤ i → a i = 0) :
    bracket2 a ρ = simple2 a ρ ∧ bracket3 a ρ = simple3 a ρ := by
  obtain ⟨N, hN⟩ := hfin
  have e1 : ∑' i, a i = ∑ i ∈ Finset.range N, a i := conv_single a N hN
  have e2 : ∑' i, a i ^ 2 = ∑ i ∈ Finset.range N, a i ^ 2 :=
    conv_single (fun i => a i ^ 2) N (fun i hi => by simp [hN i hi])
  have e3 : ∑' i, a i ^ 3 = ∑ i ∈ Finset.range N, a i ^ 3 :=
    conv_single (fun i => a i ^ 3) N (fun i hi => by simp [hN i hi])
  have c1 : sum2 (fun i j => a i * a j * (1 - ρ ^ (j - i))) =
      fs2 N (fun i j => a i * a j * (1 - ρ ^ (j - i))) :=
    conv2 _ N (fun i j h => by rcases h with h | h <;> simp [hN _ h])
  have c2 : sum2 (fun i j => a i * a j * ρ ^ (j - i)) =
      fs2 N (fun i j => a i * a j * ρ ^ (j - i)) :=
    conv2 _ N (fun i j h => by rcases h with h | h <;> simp [hN _ h])
  have c3 : sum2 (fun i j => a i * a j ^ 2 * ρ ^ (j - i)) =
      fs2 N (fun i j => a i * a j ^ 2 * ρ ^ (j - i)) :=
    conv2 _ N (fun i j h => by rcases h with h | h <;> simp [hN _ h])
  have c4 : sum2 (fun i j => a i ^ 2 * a j * ρ ^ (j - i)) =
      fs2 N (fun i j => a i ^ 2 * a j * ρ ^ (j - i)) :=
    conv2 _ N (fun i j h => by rcases h with h | h <;> simp [hN _ h])
  have d1 : sum3 (fun i j k => a i * a j * a k * (1 - ρ ^ (j - i)) * (1 - ρ ^ (k - j))) =
      fs3 N (fun i j k => a i * a j * a k * (1 - ρ ^ (j - i)) * (1 - ρ ^ (k - j))) :=
    conv3 _ N (fun i j k h => by rcases h with h | h | h <;> simp [hN _ h])
  have d2 : sum3 (fun i j k => a i * a j * a k * ρ ^ (k - i)) =
      fs3 N (fun i j k => a i * a j * a k * ρ ^ (k - i)) :=
    conv3 _ N (fun i j k h => by rcases h with h | h | h <;> simp [hN _ h])
  unfold bracket2 simple2 bracket3 simple3
  rw [e1, e2, e3, c1, c2, c3, c4, d1, d2]
  exact ⟨G2fin a ρ N, G3fin a ρ N⟩

theorem fs3_add (N : ℕ) (f g : ℕ → ℕ → ℕ → ℝ) :
    fs3 N (fun i j k => f i j k + g i j k) = fs3 N f + fs3 N g := by
  unfold fs3
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  split_ifs <;> simp

theorem fs3_const_mul (N : ℕ) (c : ℝ) (f : ℕ → ℕ → ℕ → ℝ) :
    fs3 N (fun i j k => c * f i j k) = c * fs3 N f := by
  unfold fs3
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  split_ifs <;> simp

theorem fs3_congr (N : ℕ) (f g : ℕ → ℕ → ℕ → ℝ)
    (h : ∀ i j k, i < j → j < k → k < N → f i j k = g i j k) : fs3 N f = fs3 N g := by
  unfold fs3
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k hk
  by_cases hijk : i < j ∧ j < k
  · rw [if_pos hijk, if_pos hijk]
    exact h i j k hijk.1 hijk.2 (Finset.mem_range.mp hk)
  · rw [if_neg hijk, if_neg hijk]

theorem fs2_eq1 (N : ℕ) (F f1 : ℕ → ℕ → ℝ) (c1 : ℝ)
    (h : ∀ i j, i < j → j < N → F i j = c1 * f1 i j) : fs2 N F = c1 * fs2 N f1 := by
  rw [fs2_congr N F (fun i j => c1 * f1 i j) h, fs2_const_mul]

theorem fs2_eq2 (N : ℕ) (F f1 f2 : ℕ → ℕ → ℝ) (c1 c2 : ℝ)
    (h : ∀ i j, i < j → j < N → F i j = c1 * f1 i j + c2 * f2 i j) :
    fs2 N F = c1 * fs2 N f1 + c2 * fs2 N f2 := by
  rw [fs2_congr N F (fun i j => c1 * f1 i j + c2 * f2 i j) h, fs2_add, fs2_const_mul,
    fs2_const_mul]

theorem fs2_eq4 (N : ℕ) (F f1 f2 f3 f4 : ℕ → ℕ → ℝ) (c1 c2 c3 c4 : ℝ)
    (h : ∀ i j, i < j → j < N →
      F i j = c1 * f1 i j + c2 * f2 i j + c3 * f3 i j + c4 * f4 i j) :
    fs2 N F = c1 * fs2 N f1 + c2 * fs2 N f2 + c3 * fs2 N f3 + c4 * fs2 N f4 := by
  rw [fs2_congr N F (fun i j => c1 * f1 i j + c2 * f2 i j + c3 * f3 i j + c4 * f4 i j) h,
    fs2_add, fs2_add, fs2_add, fs2_const_mul, fs2_const_mul, fs2_const_mul, fs2_const_mul]

theorem fs2_eq5 (N : ℕ) (F f1 f2 f3 f4 f5 : ℕ → ℕ → ℝ) (c1 c2 c3 c4 c5 : ℝ)
    (h : ∀ i j, i < j → j < N →
      F i j = c1 * f1 i j + c2 * f2 i j + c3 * f3 i j + c4 * f4 i j + c5 * f5 i j) :
    fs2 N F = c1 * fs2 N f1 + c2 * fs2 N f2 + c3 * fs2 N f3 + c4 * fs2 N f4 +
      c5 * fs2 N f5 := by
  rw [fs2_congr N F
      (fun i j => c1 * f1 i j + c2 * f2 i j + c3 * f3 i j + c4 * f4 i j + c5 * f5 i j) h,
    fs2_add, fs2_add, fs2_add, fs2_add, fs2_const_mul, fs2_const_mul, fs2_const_mul,
    fs2_const_mul, fs2_const_mul]

theorem fs3_eq2 (N : ℕ) (F f1 f2 : ℕ → ℕ → ℕ → ℝ) (c1 c2 : ℝ)
    (h : ∀ i j k, i < j → j < k → k < N → F i j k = c1 * f1 i j k + c2 * f2 i j k) :
    fs3 N F = c1 * fs3 N f1 + c2 * fs3 N f2 := by
  rw [fs3_congr N F (fun i j k => c1 * f1 i j k + c2 * f2 i j k) h, fs3_add, fs3_const_mul,
    fs3_const_mul]

theorem fs3_eq3 (N : ℕ) (F f1 f2 f3 : ℕ → ℕ → ℕ → ℝ) (c1 c2 c3 : ℝ)
    (h : ∀ i j k, i < j → j < k → k < N →
      F i j k = c1 * f1 i j k + c2 * f2 i j k + c3 * f3 i j k) :
    fs3 N F = c1 * fs3 N f1 + c2 * fs3 N f2 + c3 * fs3 N f3 := by
  rw [fs3_congr N F (fun i j k => c1 * f1 i j k + c2 * f2 i j k + c3 * f3 i j k) h,
    fs3_add, fs3_add, fs3_const_mul, fs3_const_mul, fs3_const_mul]

def fs4 (N : ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, ∑ l ∈ Finset.range N,
    if i < j ∧ j < k ∧ k < l then f i j k l else 0

theorem fs4_succ (N : ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℝ) :
    fs4 (N + 1) f = fs4 N f + fs3 N (fun i j k => f i j k N) := by
  unfold fs4 fs3
  rw [Finset.sum_range_succ]
  have h0 : (∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
      ∑ l ∈ Finset.range (N + 1), if N < j ∧ j < k ∧ k < l then f N j k l else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    apply Finset.sum_eq_zero
    intro k hk
    apply Finset.sum_eq_zero
    intro l hl
    rw [Finset.mem_range] at hj
    rw [if_neg (by omega)]
  have h1 : ∀ i ∈ Finset.range N, (∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
      ∑ l ∈ Finset.range (N + 1), if i < j ∧ j < k ∧ k < l then f i j k l else 0) =
      (∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, ∑ l ∈ Finset.range N,
        if i < j ∧ j < k ∧ k < l then f i j k l else 0) +
        ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, if i < j ∧ j < k then f i j k N else 0 := by
    intro i hi
    rw [Finset.sum_range_succ]
    have h2 : (∑ k ∈ Finset.range (N + 1), ∑ l ∈ Finset.range (N + 1),
        if i < N ∧ N < k ∧ k < l then f i N k l else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      apply Finset.sum_eq_zero
      intro l hl
      rw [Finset.mem_range] at hk
      rw [if_neg (by omega)]
    rw [h2, add_zero, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.sum_range_succ]
    have h3 : (∑ l ∈ Finset.range (N + 1), if i < j ∧ j < N ∧ N < l then f i j N l else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro l hl
      rw [Finset.mem_range] at hl
      rw [if_neg (by omega)]
    rw [h3, add_zero, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    rw [Finset.sum_range_succ]
    congr 1
    by_cases hijk : i < j ∧ j < k
    · rw [if_pos ⟨hijk.1, hijk.2, hk⟩, if_pos hijk]
    · rw [if_neg (by tauto), if_neg hijk]
  rw [h0, add_zero, Finset.sum_congr rfl h1, Finset.sum_add_distrib]

theorem qs12 (u : ℕ → ℝ) (F : ℕ → ℕ → ℝ) (N : ℕ) :
    (∑ m ∈ Finset.range N, u m) * fs2 N F =
      fs3 N (fun i j k => u i * F j k + u j * F i k + u k * F i j) +
        fs2 N (fun i j => u i * F i j + u j * F i j) := by
  induction N with
  | zero => simp [fs2, fs3]
  | succ N ih =>
    have e1 : fs3 (N + 1) (fun i j k => u i * F j k + u j * F i k + u k * F i j) =
        fs3 N (fun i j k => u i * F j k + u j * F i k + u k * F i j) +
          (fs2 N (fun i j => u i * F j N + u j * F i N) + u N * fs2 N F) := by
      rw [fs3_succ]
      congr 1
      rw [fs2_add, fs2_const_mul]
    have e2 : fs2 (N + 1) (fun i j => u i * F i j + u j * F i j) =
        fs2 N (fun i j => u i * F i j + u j * F i j) +
          ((∑ i ∈ Finset.range N, u i * F i N) + u N * ∑ i ∈ Finset.range N, F i N) := by
      rw [fs2_succ]
      congr 1
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    have e3 : fs2 (N + 1) F = fs2 N F + ∑ i ∈ Finset.range N, F i N := fs2_succ N F
    have e4 : ∑ m ∈ Finset.range (N + 1), u m = ∑ m ∈ Finset.range N, u m + u N :=
      Finset.sum_range_succ _ _
    have e5 : (∑ m ∈ Finset.range N, u m) * (∑ j ∈ Finset.range N, F j N) =
        ∑ i ∈ Finset.range N, u i * F i N + fs2 N (fun i j => u i * F j N + u j * F i N) :=
      qs11 u (fun j => F j N) N
    rw [e1, e2, e3, e4]
    linear_combination ih + e5

theorem G4alg (S A B C x P1 P2 P3 P2p Q R Qp Ya Yb Yc Yd T1 T2 T3 Y AT AP Z4 F2s F3s F4s : ℝ)
    (R1 : S * P1 = P2 + Q + R) (R2 : P1 * P1 = P2p + 2 * Qp) (R3 : S * P2 = P3 + Yd + Ya)
    (R4 : S * Q = T3 + 2 * T1 + Ya + Yc) (R5 : P1 * A = AT + AP)
    (Xt : 2 * T3 + Y = AT + 2 * T2) (Xp : Yd + Ya = Yb + Yc + AP)
    (ih : S ^ 4 - 4 * S ^ 2 * A + 4 * S * B + 2 * A ^ 2 - 4 * C = Z4 + F2s + F3s + F4s) :
    (S + x) ^ 4 - 4 * (S + x) ^ 2 * (A + x * (S - P1))
        + 4 * (S + x) * (B + x * (A + (-1) * R + Q))
        + 2 * (A + x * (S - P1)) ^ 2 - 4 * (C + x * (B + (-1) * Y)) =
      (Z4 + x ^ 4) + (F2s + (4 * x * P3 + 4 * x ^ 3 * P1 + 4 * x ^ 2 * P2 + 2 * x ^ 2 * P2p))
        + (F3s + (x * (8 * Ya + 4 * Yb + 12 * Yc) + x ^ 2 * (8 * Q + 4 * Qp)))
        + (F4s + x * (16 * T1 + 8 * T2)) := by
  linear_combination ih + (4 * x * (S + x)) * R1 + (2 * x ^ 2) * R2 + (4 * x) * R3
    + (8 * x) * R4 + (-4 * x) * R5 + (4 * x) * Xt + (4 * x) * Xp

theorem G4fin (a : ℕ → ℝ) (ρ : ℝ) (N : ℕ) :
    (∑ i ∈ Finset.range N, a i) ^ 4
      - 4 * (∑ i ∈ Finset.range N, a i) ^ 2 * fs2 N (fun i j => a i * a j * (1 - ρ ^ (j - i)))
      + 4 * (∑ i ∈ Finset.range N, a i) * fs3 N (fun i j k => a i * a j * a k * (1 - ρ ^ (j - i)) * (1 - ρ ^ (k - j)))
      + 2 * (fs2 N (fun i j => a i * a j * (1 - ρ ^ (j - i)))) ^ 2
      - 4 * fs4 N (fun i j k l => a i * a j * a k * a l * (1 - ρ ^ (j - i)) * (1 - ρ ^ (k - j)) * (1 - ρ ^ (l - k))) =
    (∑ i ∈ Finset.range N, a i ^ 4) + fs2 N (fun i j => 4 * (a i ^ 3 * a j + a i * a j ^ 3) * ρ ^ (j - i) + a i ^ 2 * a j ^ 2 * (4 * ρ ^ (j - i) + 2 * ρ ^ (2 * (j - i)))) + fs3 N (fun i j k => a i ^ 2 * a j * a k * (8 * ρ ^ (k - i) + 4 * ρ ^ ((j - i) + (k - i))) + 12 * a i * a j ^ 2 * a k * ρ ^ (k - i) + a i * a j * a k ^ 2 * (8 * ρ ^ (k - i) + 4 * ρ ^ ((k - i) + (k - j)))) + fs4 N (fun i j k l => a i * a j * a k * a l * (16 * ρ ^ (l - i) + 8 * ρ ^ ((l - i) + (k - j)))) := by
  induction N with
  | zero => simp [fs2, fs3, fs4]
  | succ N ih =>
    have hS : ∑ i ∈ Finset.range (N + 1), a i = ∑ i ∈ Finset.range N, a i + a N :=
      Finset.sum_range_succ _ _
    have hZ4 : ∑ i ∈ Finset.range (N + 1), a i ^ 4 = ∑ i ∈ Finset.range N, a i ^ 4 + a N ^ 4 :=
      Finset.sum_range_succ _ _
    have hA : fs2 (N + 1) (fun i j => a i * a j * (1 - ρ ^ (j - i))) =
        fs2 N (fun i j => a i * a j * (1 - ρ ^ (j - i))) + a N * ((∑ i ∈ Finset.range N, a i) - (∑ i ∈ Finset.range N, a i * ρ ^ (N - i))) := by
      rw [fs2_succ, ← Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      ring
    have hB : fs3 (N + 1) (fun i j k => a i * a j * a k * (1 - ρ ^ (j - i)) * (1 - ρ ^ (k - j))) =
        fs3 N (fun i j k => a i * a j * a k * (1 - ρ ^ (j - i)) * (1 - ρ ^ (k - j))) + a N * (fs2 N (fun i j => a i * a j * (1 - ρ ^ (j - i))) + (-1) * fs2 N (fun i j => a i * a j * ρ ^ (N - j)) + fs2 N (fun i j => a i * a j * ρ ^ (N - i))) := by
      rw [fs3_succ]
      congr 1
      have h : fs2 N (fun i j => a i * a j * a N * (1 - ρ ^ (j - i)) * (1 - ρ ^ (N - j))) =
          fs2 N (fun i j => a N * (a i * a j * (1 - ρ ^ (j - i))
            + (-1) * (a i * a j * ρ ^ (N - j)) + a i * a j * ρ ^ (N - i))) := by
        apply fs2_congr
        intro i j hij hjN
        have e : N - i = (j - i) + (N - j) := by omega
        rw [e, pow_add]
        ring
      rw [h, fs2_const_mul, fs2_add, fs2_add, fs2_const_mul]
    have hC : fs4 (N + 1) (fun i j k l => a i * a j * a k * a l * (1 - ρ ^ (j - i)) * (1 - ρ ^ (k - j)) * (1 - ρ ^ (l - k))) =
        fs4 N (fun i j k l => a i * a j * a k * a l * (1 - ρ ^ (j - i)) * (1 - ρ ^ (k - j)) * (1 - ρ ^ (l - k))) + a N * (fs3 N (fun i j k => a i * a j * a k * (1 - ρ ^ (j - i)) * (1 - ρ ^ (k - j))) + (-1) * fs3 N (fun i j k => a i * a j * a k * (1 - ρ ^ (j - i)) * (1 - ρ ^ (k - j)) * ρ ^ (N - k))) := by
      rw [fs4_succ]
      congr 1
      have h : fs3 N (fun i j k => a i * a j * a k * a N * (1 - ρ ^ (j - i)) *
          (1 - ρ ^ (k - j)) * (1 - ρ ^ (N - k))) =
          fs3 N (fun i j k => a N * (a i * a j * a k * (1 - ρ ^ (j - i)) * (1 - ρ ^ (k - j))
            + (-1) * (a i * a j * a k * (1 - ρ ^ (j - i)) * (1 - ρ ^ (k - j)) *
              ρ ^ (N - k)))) := by
        apply fs3_congr
        intro i j k _ _ _
        ring
      rw [h, fs3_const_mul, fs3_add, fs3_const_mul]
    have hF2 : fs2 (N + 1) (fun i j => 4 * (a i ^ 3 * a j + a i * a j ^ 3) * ρ ^ (j - i) + a i ^ 2 * a j ^ 2 * (4 * ρ ^ (j - i) + 2 * ρ ^ (2 * (j - i)))) = fs2 N (fun i j => 4 * (a i ^ 3 * a j + a i * a j ^ 3) * ρ ^ (j - i) + a i ^ 2 * a j ^ 2 * (4 * ρ ^ (j - i) + 2 * ρ ^ (2 * (j - i)))) +
        (4 * a N * (∑ i ∈ Finset.range N, a i ^ 3 * ρ ^ (N - i)) + 4 * a N ^ 3 * (∑ i ∈ Finset.range N, a i * ρ ^ (N - i)) + 4 * a N ^ 2 * (∑ i ∈ Finset.range N, a i ^ 2 * ρ ^ (N - i)) + 2 * a N ^ 2 * (∑ i ∈ Finset.range N, a i ^ 2 * ρ ^ (2 * (N - i)))) := by
      rw [fs2_succ]
      congr 1
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    have hF3 : fs3 (N + 1) (fun i j k => a i ^ 2 * a j * a k * (8 * ρ ^ (k - i) + 4 * ρ ^ ((j - i) + (k - i))) + 12 * a i * a j ^ 2 * a k * ρ ^ (k - i) + a i * a j * a k ^ 2 * (8 * ρ ^ (k - i) + 4 * ρ ^ ((k - i) + (k - j)))) = fs3 N (fun i j k => a i ^ 2 * a j * a k * (8 * ρ ^ (k - i) + 4 * ρ ^ ((j - i) + (k - i))) + 12 * a i * a j ^ 2 * a k * ρ ^ (k - i) + a i * a j * a k ^ 2 * (8 * ρ ^ (k - i) + 4 * ρ ^ ((k - i) + (k - j)))) +
        (a N * (8 * fs2 N (fun i j => a i ^ 2 * a j * ρ ^ (N - i)) + 4 * fs2 N (fun i j => a i ^ 2 * a j * ρ ^ ((j - i) + (N - i))) + 12 * fs2 N (fun i j => a i * a j ^ 2 * ρ ^ (N - i))) + a N ^ 2 * (8 * fs2 N (fun i j => a i * a j * ρ ^ (N - i)) + 4 * fs2 N (fun i j => a i * a j * ρ ^ ((N - i) + (N - j))))) := by
      rw [fs3_succ]
      congr 1
      have e : fs2 N (fun i j => a i ^ 2 * a j * a N * (8 * ρ ^ (N - i) + 4 * ρ ^ ((j - i) + (N - i))) + 12 * a i * a j ^ 2 * a N * ρ ^ (N - i) + a i * a j * a N ^ 2 * (8 * ρ ^ (N - i) + 4 * ρ ^ ((N - i) + (N - j)))) = (a N * 8) * fs2 N (fun i j => a i ^ 2 * a j * ρ ^ (N - i)) + (a N * 4) * fs2 N (fun i j => a i ^ 2 * a j * ρ ^ ((j - i) + (N - i))) +
          (a N * 12) * fs2 N (fun i j => a i * a j ^ 2 * ρ ^ (N - i)) + (a N ^ 2 * 8) * fs2 N (fun i j => a i * a j * ρ ^ (N - i)) + (a N ^ 2 * 4) * fs2 N (fun i j => a i * a j * ρ ^ ((N - i) + (N - j))) := by
        apply fs2_eq5
        intro i j _ _
        ring
      rw [e]
      ring
    have hF4 : fs4 (N + 1) (fun i j k l => a i * a j * a k * a l * (16 * ρ ^ (l - i) + 8 * ρ ^ ((l - i) + (k - j)))) = fs4 N (fun i j k l => a i * a j * a k * a l * (16 * ρ ^ (l - i) + 8 * ρ ^ ((l - i) + (k - j)))) + a N * (16 * fs3 N (fun i j k => a i * a j * a k * ρ ^ (N - i)) + 8 * fs3 N (fun i j k => a i * a j * a k * ρ ^ ((N - i) + (k - j)))) := by
      rw [fs4_succ]
      congr 1
      have e : fs3 N (fun i j k => a i * a j * a k * a N * (16 * ρ ^ (N - i) + 8 * ρ ^ ((N - i) + (k - j)))) = (a N * 16) * fs3 N (fun i j k => a i * a j * a k * ρ ^ (N - i)) + (a N * 8) * fs3 N (fun i j k => a i * a j * a k * ρ ^ ((N - i) + (k - j))) := by
        apply fs3_eq2
        intro i j k _ _ _
        ring
      rw [e]
      ring
    have R1 : (∑ i ∈ Finset.range N, a i) * (∑ i ∈ Finset.range N, a i * ρ ^ (N - i)) = (∑ i ∈ Finset.range N, a i ^ 2 * ρ ^ (N - i)) + fs2 N (fun i j => a i * a j * ρ ^ (N - i)) + fs2 N (fun i j => a i * a j * ρ ^ (N - j)) := by
      have h : (∑ i ∈ Finset.range N, a i) * (∑ j ∈ Finset.range N, a j * ρ ^ (N - j)) =
          ∑ i ∈ Finset.range N, a i * (a i * ρ ^ (N - i)) +
            fs2 N (fun i j => a i * (a j * ρ ^ (N - j)) + a j * (a i * ρ ^ (N - i))) :=
        qs11 a (fun j => a j * ρ ^ (N - j)) N
      have e : fs2 N (fun i j => a i * (a j * ρ ^ (N - j)) + a j * (a i * ρ ^ (N - i))) =
          1 * fs2 N (fun i j => a i * a j * ρ ^ (N - j)) + 1 * fs2 N (fun i j => a i * a j * ρ ^ (N - i)) := by
        apply fs2_eq2
        intro i j _ _
        ring
      have e2 : ∑ i ∈ Finset.range N, a i * (a i * ρ ^ (N - i)) =
          ∑ i ∈ Finset.range N, a i ^ 2 * ρ ^ (N - i) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [h, e, e2]
      ring
    have R2 : (∑ i ∈ Finset.range N, a i * ρ ^ (N - i)) * (∑ i ∈ Finset.range N, a i * ρ ^ (N - i)) = (∑ i ∈ Finset.range N, a i ^ 2 * ρ ^ (2 * (N - i))) + 2 * fs2 N (fun i j => a i * a j * ρ ^ ((N - i) + (N - j))) := by
      have h : (∑ i ∈ Finset.range N, a i * ρ ^ (N - i)) *
          (∑ j ∈ Finset.range N, a j * ρ ^ (N - j)) =
          ∑ i ∈ Finset.range N, a i * ρ ^ (N - i) * (a i * ρ ^ (N - i)) +
            fs2 N (fun i j => a i * ρ ^ (N - i) * (a j * ρ ^ (N - j)) +
              a j * ρ ^ (N - j) * (a i * ρ ^ (N - i))) :=
        qs11 (fun i => a i * ρ ^ (N - i)) (fun j => a j * ρ ^ (N - j)) N
      have e : fs2 N (fun i j => a i * ρ ^ (N - i) * (a j * ρ ^ (N - j)) +
          a j * ρ ^ (N - j) * (a i * ρ ^ (N - i))) = 2 * fs2 N (fun i j => a i * a j * ρ ^ ((N - i) + (N - j))) := by
        apply fs2_eq1
        intro i j _ _
        ring
      have e2 : ∑ i ∈ Finset.range N, a i * ρ ^ (N - i) * (a i * ρ ^ (N - i)) =
          ∑ i ∈ Finset.range N, a i ^ 2 * ρ ^ (2 * (N - i)) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [h, e, e2]
    have R3 : (∑ i ∈ Finset.range N, a i) * (∑ i ∈ Finset.range N, a i ^ 2 * ρ ^ (N - i)) = (∑ i ∈ Finset.range N, a i ^ 3 * ρ ^ (N - i)) + fs2 N (fun i j => a i * a j ^ 2 * ρ ^ (N - j)) + fs2 N (fun i j => a i ^ 2 * a j * ρ ^ (N - i)) := by
      have h : (∑ i ∈ Finset.range N, a i) * (∑ j ∈ Finset.range N, a j ^ 2 * ρ ^ (N - j)) =
          ∑ i ∈ Finset.range N, a i * (a i ^ 2 * ρ ^ (N - i)) +
            fs2 N (fun i j => a i * (a j ^ 2 * ρ ^ (N - j)) + a j * (a i ^ 2 * ρ ^ (N - i))) :=
        qs11 a (fun j => a j ^ 2 * ρ ^ (N - j)) N
      have e : fs2 N (fun i j => a i * (a j ^ 2 * ρ ^ (N - j)) +
          a j * (a i ^ 2 * ρ ^ (N - i))) = 1 * fs2 N (fun i j => a i * a j ^ 2 * ρ ^ (N - j)) + 1 * fs2 N (fun i j => a i ^ 2 * a j * ρ ^ (N - i)) := by
        apply fs2_eq2
        intro i j _ _
        ring
      have e2 : ∑ i ∈ Finset.range N, a i * (a i ^ 2 * ρ ^ (N - i)) =
          ∑ i ∈ Finset.range N, a i ^ 3 * ρ ^ (N - i) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [h, e, e2]
      ring
    have R4 : (∑ i ∈ Finset.range N, a i) * fs2 N (fun i j => a i * a j * ρ ^ (N - i)) = fs3 N (fun i j k => a i * a j * a k * ρ ^ (N - j)) + 2 * fs3 N (fun i j k => a i * a j * a k * ρ ^ (N - i)) + fs2 N (fun i j => a i ^ 2 * a j * ρ ^ (N - i)) + fs2 N (fun i j => a i * a j ^ 2 * ρ ^ (N - i)) := by
      have h : (∑ i ∈ Finset.range N, a i) * fs2 N (fun i j => a i * a j * ρ ^ (N - i)) =
          fs3 N (fun i j k => a i * (a j * a k * ρ ^ (N - j)) +
            a j * (a i * a k * ρ ^ (N - i)) + a k * (a i * a j * ρ ^ (N - i))) +
          fs2 N (fun i j => a i * (a i * a j * ρ ^ (N - i)) +
            a j * (a i * a j * ρ ^ (N - i))) :=
        qs12 a (fun p q => a p * a q * ρ ^ (N - p)) N
      have e1 : fs3 N (fun i j k => a i * (a j * a k * ρ ^ (N - j)) +
          a j * (a i * a k * ρ ^ (N - i)) + a k * (a i * a j * ρ ^ (N - i))) =
          1 * fs3 N (fun i j k => a i * a j * a k * ρ ^ (N - j)) + 2 * fs3 N (fun i j k => a i * a j * a k * ρ ^ (N - i)) := by
        apply fs3_eq2
        intro i j k _ _ _
        ring
      have e2 : fs2 N (fun i j => a i * (a i * a j * ρ ^ (N - i)) +
          a j * (a i * a j * ρ ^ (N - i))) = 1 * fs2 N (fun i j => a i ^ 2 * a j * ρ ^ (N - i)) + 1 * fs2 N (fun i j => a i * a j ^ 2 * ρ ^ (N - i)) := by
        apply fs2_eq2
        intro i j _ _
        ring
      rw [h, e1, e2]
      ring
    have R5 : (∑ i ∈ Finset.range N, a i * ρ ^ (N - i)) * fs2 N (fun i j => a i * a j * (1 - ρ ^ (j - i))) = fs3 N (fun i j k => a i * ρ ^ (N - i) * (a j * a k * (1 - ρ ^ (k - j))) + a j * ρ ^ (N - j) * (a i * a k * (1 - ρ ^ (k - i))) + a k * ρ ^ (N - k) * (a i * a j * (1 - ρ ^ (j - i)))) + fs2 N (fun i j => a i * ρ ^ (N - i) * (a i * a j * (1 - ρ ^ (j - i))) + a j * ρ ^ (N - j) * (a i * a j * (1 - ρ ^ (j - i)))) :=
      qs12 (fun m => a m * ρ ^ (N - m)) (fun p q => a p * a q * (1 - ρ ^ (q - p))) N
    have Xt : 2 * fs3 N (fun i j k => a i * a j * a k * ρ ^ (N - j)) + fs3 N (fun i j k => a i * a j * a k * (1 - ρ ^ (j - i)) * (1 - ρ ^ (k - j)) * ρ ^ (N - k)) = fs3 N (fun i j k => a i * ρ ^ (N - i) * (a j * a k * (1 - ρ ^ (k - j))) + a j * ρ ^ (N - j) * (a i * a k * (1 - ρ ^ (k - i))) + a k * ρ ^ (N - k) * (a i * a j * (1 - ρ ^ (j - i)))) + 2 * fs3 N (fun i j k => a i * a j * a k * ρ ^ ((N - i) + (k - j))) := by
      have e : fs3 N (fun i j k => a i * a j * a k * ρ ^ ((N - i) + (k - j))) = 1 * fs3 N (fun i j k => a i * a j * a k * ρ ^ (N - j)) + (1 / 2) * fs3 N (fun i j k => a i * a j * a k * (1 - ρ ^ (j - i)) * (1 - ρ ^ (k - j)) * ρ ^ (N - k)) + (-1 / 2) * fs3 N (fun i j k => a i * ρ ^ (N - i) * (a j * a k * (1 - ρ ^ (k - j))) + a j * ρ ^ (N - j) * (a i * a k * (1 - ρ ^ (k - i))) + a k * ρ ^ (N - k) * (a i * a j * (1 - ρ ^ (j - i)))) := by
        apply fs3_eq3
        intro i j k hij hjk hkN
        have hNi : ρ ^ (N - i) = ρ ^ (j - i) * ρ ^ (k - j) * ρ ^ (N - k) := by
          rw [← pow_add, ← pow_add]
          congr 1
          omega
        have hNj : ρ ^ (N - j) = ρ ^ (k - j) * ρ ^ (N - k) := by
          rw [← pow_add]
          congr 1
          omega
        have hki : ρ ^ (k - i) = ρ ^ (j - i) * ρ ^ (k - j) := by
          rw [← pow_add]
          congr 1
          omega
        rw [pow_add, hNi, hNj, hki]
        ring
      linear_combination (-2) * e
    have Xp : fs2 N (fun i j => a i * a j ^ 2 * ρ ^ (N - j)) + fs2 N (fun i j => a i ^ 2 * a j * ρ ^ (N - i)) = fs2 N (fun i j => a i ^ 2 * a j * ρ ^ ((j - i) + (N - i))) + fs2 N (fun i j => a i * a j ^ 2 * ρ ^ (N - i)) + fs2 N (fun i j => a i * ρ ^ (N - i) * (a i * a j * (1 - ρ ^ (j - i))) + a j * ρ ^ (N - j) * (a i * a j * (1 - ρ ^ (j - i)))) := by
      have e : fs2 N (fun i j => a i * a j ^ 2 * ρ ^ (N - j)) = 1 * fs2 N (fun i j => a i ^ 2 * a j * ρ ^ ((j - i) + (N - i))) + 1 * fs2 N (fun i j => a i * a j ^ 2 * ρ ^ (N - i)) + 1 * fs2 N (fun i j => a i * ρ ^ (N - i) * (a i * a j * (1 - ρ ^ (j - i))) + a j * ρ ^ (N - j) * (a i * a j * (1 - ρ ^ (j - i)))) + (-1) * fs2 N (fun i j => a i ^ 2 * a j * ρ ^ (N - i)) := by
        apply fs2_eq4
        intro i j hij hjN
        have hNi : ρ ^ (N - i) = ρ ^ (j - i) * ρ ^ (N - j) := by
          rw [← pow_add]
          congr 1
          omega
        rw [pow_add, hNi]
        ring
      linear_combination e
    rw [hS, hA, hB, hC, hZ4, hF2, hF3, hF4]
    exact G4alg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R1 R2 R3 R4 R5 Xt Xp ih

theorem conv4 (f : ℕ → ℕ → ℕ → ℕ → ℝ) (N : ℕ)
    (hf : ∀ i j k l, (N ≤ i ∨ N ≤ j ∨ N ≤ k ∨ N ≤ l) → f i j k l = 0) :
    sum4 f = fs4 N f := by
  unfold sum4 fs4
  rw [tsum_eq_sum (s := Finset.range N)]
  · apply Finset.sum_congr rfl
    intro i _
    rw [tsum_eq_sum (s := Finset.range N)]
    · apply Finset.sum_congr rfl
      intro j _
      rw [tsum_eq_sum (s := Finset.range N)]
      · apply Finset.sum_congr rfl
        intro k _
        rw [tsum_eq_sum (s := Finset.range N)]
        intro l hl
        have hl' : N ≤ l := by simpa using hl
        by_cases h : i < j ∧ j < k ∧ k < l
        · rw [if_pos h]
          exact hf i j k l (Or.inr (Or.inr (Or.inr hl')))
        · rw [if_neg h]
      · intro k hk
        have hk' : N ≤ k := by simpa using hk
        have h0 : ∀ l : ℕ, (if i < j ∧ j < k ∧ k < l then f i j k l else 0) = 0 := by
          intro l
          by_cases h : i < j ∧ j < k ∧ k < l
          · rw [if_pos h]
            exact hf i j k l (Or.inr (Or.inr (Or.inl hk')))
          · rw [if_neg h]
        simp [h0]
    · intro j hj
      have hj' : N ≤ j := by simpa using hj
      have h0 : ∀ k l : ℕ, (if i < j ∧ j < k ∧ k < l then f i j k l else 0) = 0 := by
        intro k l
        by_cases h : i < j ∧ j < k ∧ k < l
        · rw [if_pos h]
          exact hf i j k l (Or.inr (Or.inl hj'))
        · rw [if_neg h]
      simp [h0]
  · intro i hi
    have hi' : N ≤ i := by simpa using hi
    have h0 : ∀ j k l : ℕ, (if i < j ∧ j < k ∧ k < l then f i j k l else 0) = 0 := by
      intro j k l
      by_cases h : i < j ∧ j < k ∧ k < l
      · rw [if_pos h]
        exact hf i j k l (Or.inl hi')
      · rw [if_neg h]
    simp [h0]

theorem G4_part (a : ℕ → ℝ) (ρ : ℝ) (hfin : ∃ N : ℕ, ∀ i : ℕ, N ≤ i → a i = 0) :
    bracket4 a ρ = simple4 a ρ := by
  obtain ⟨N, hN⟩ := hfin
  have e1 : ∑' i, a i = ∑ i ∈ Finset.range N, a i := conv_single a N hN
  have e4 : ∑' i, a i ^ 4 = ∑ i ∈ Finset.range N, a i ^ 4 :=
    conv_single (fun i => a i ^ 4) N (fun i hi => by simp [hN i hi])
  have c1 : sum2 (fun i j => a i * a j * (1 - ρ ^ (j - i))) = fs2 N (fun i j => a i * a j * (1 - ρ ^ (j - i))) :=
    conv2 _ N (fun i j h => by rcases h with h | h <;> simp [hN _ h])
  have c2 : sum2 (fun i j => 4 * (a i ^ 3 * a j + a i * a j ^ 3) * ρ ^ (j - i) + a i ^ 2 * a j ^ 2 * (4 * ρ ^ (j - i) + 2 * ρ ^ (2 * (j - i)))) = fs2 N (fun i j => 4 * (a i ^ 3 * a j + a i * a j ^ 3) * ρ ^ (j - i) + a i ^ 2 * a j ^ 2 * (4 * ρ ^ (j - i) + 2 * ρ ^ (2 * (j - i)))) :=
    conv2 _ N (fun i j h => by rcases h with h | h <;> simp [hN _ h])
  have d1 : sum3 (fun i j k => a i * a j * a k * (1 - ρ ^ (j - i)) * (1 - ρ ^ (k - j))) = fs3 N (fun i j k => a i * a j * a k * (1 - ρ ^ (j - i)) * (1 - ρ ^ (k - j))) :=
    conv3 _ N (fun i j k h => by rcases h with h | h | h <;> simp [hN _ h])
  have d2 : sum3 (fun i j k => a i ^ 2 * a j * a k * (8 * ρ ^ (k - i) + 4 * ρ ^ ((j - i) + (k - i))) + 12 * a i * a j ^ 2 * a k * ρ ^ (k - i) + a i * a j * a k ^ 2 * (8 * ρ ^ (k - i) + 4 * ρ ^ ((k - i) + (k - j)))) = fs3 N (fun i j k => a i ^ 2 * a j * a k * (8 * ρ ^ (k - i) + 4 * ρ ^ ((j - i) + (k - i))) + 12 * a i * a j ^ 2 * a k * ρ ^ (k - i) + a i * a j * a k ^ 2 * (8 * ρ ^ (k - i) + 4 * ρ ^ ((k - i) + (k - j)))) :=
    conv3 _ N (fun i j k h => by rcases h with h | h | h <;> simp [hN _ h])
  have q1 : sum4 (fun i j k l => a i * a j * a k * a l * (1 - ρ ^ (j - i)) * (1 - ρ ^ (k - j)) * (1 - ρ ^ (l - k))) = fs4 N (fun i j k l => a i * a j * a k * a l * (1 - ρ ^ (j - i)) * (1 - ρ ^ (k - j)) * (1 - ρ ^ (l - k))) :=
    conv4 _ N (fun i j k l h => by rcases h with h | h | h | h <;> simp [hN _ h])
  have q2 : sum4 (fun i j k l => a i * a j * a k * a l * (16 * ρ ^ (l - i) + 8 * ρ ^ ((l - i) + (k - j)))) = fs4 N (fun i j k l => a i * a j * a k * a l * (16 * ρ ^ (l - i) + 8 * ρ ^ ((l - i) + (k - j)))) :=
    conv4 _ N (fun i j k l h => by rcases h with h | h | h | h <;> simp [hN _ h])
  unfold bracket4 simple4
  rw [e1, e4, c1, c2, d1, d2, q1, q2]
  exact G4fin a ρ N

end OMA.P_mo_265046

theorem OMA.solution : type_of% @OMA.S_mo_265046.main := by
  refine ⟨fun a ρ hfin => ⟨(OMA.P_mo_265046.G_part a ρ hfin).1,
    (OMA.P_mo_265046.G_part a ρ hfin).2, OMA.P_mo_265046.G4_part a ρ hfin⟩, ?_⟩
  intro p α b ρ hb hbρ
  have hb1 : 1 - b ≠ 0 := (sub_pos.mpr (abs_lt.mp hb).2).ne'
  obtain ⟨hb2a, hb2b⟩ := OMA.P_mo_265046.aux_abs b ρ hb hbρ 2 (by norm_num)
  obtain ⟨hb3a, hb3b⟩ := OMA.P_mo_265046.aux_abs b ρ hb hbρ 3 (by norm_num)
  obtain ⟨hb4a, hb4b⟩ := OMA.P_mo_265046.aux_abs b ρ hb hbρ 4 (by norm_num)
  have h2 : 1 - b ^ 2 ≠ 0 := (sub_pos.mpr (abs_lt.mp hb2a).2).ne'
  have h3 : 1 - b ^ 3 ≠ 0 := (sub_pos.mpr (abs_lt.mp hb3a).2).ne'
  have h4 : 1 - b ^ 4 ≠ 0 := (sub_pos.mpr (abs_lt.mp hb4a).2).ne'
  have e1 : 1 - b * ρ ≠ 0 := (sub_pos.mpr (abs_lt.mp hbρ).2).ne'
  have e2 : 1 - b ^ 2 * ρ ≠ 0 := (sub_pos.mpr (abs_lt.mp hb2b).2).ne'
  have e3 : 1 - b ^ 3 * ρ ≠ 0 := (sub_pos.mpr (abs_lt.mp hb3b).2).ne'
  have e22 : 1 - b ^ 2 * ρ ^ 2 ≠ 0 := by
    have hh : (b * ρ) ^ 2 < 1 := by
      have := abs_lt.mp hbρ
      nlinarith [this.1, this.2]
    have e : b ^ 2 * ρ ^ 2 = (b * ρ) ^ 2 := by ring
    rw [e]
    exact (sub_pos.mpr hh).ne'
  have T1 := OMA.P_mo_265046.T1_val b hb
  have T2 := OMA.P_mo_265046.T2_val b ρ hb hbρ
  have T3 := OMA.P_mo_265046.T3_val b ρ hb hbρ
  have T4 := OMA.P_mo_265046.T4_val b ρ hb hbρ
  refine ⟨?_, ?_, ?_⟩
  · unfold OMA.S_mo_265046.k2 OMA.S_mo_265046.bracket2
    rw [T1, T2]
    field_simp
    ring
  · unfold OMA.S_mo_265046.k3 OMA.S_mo_265046.bracket3
    rw [T1, T2, T3]
    field_simp
    ring
  · unfold OMA.S_mo_265046.k4 OMA.S_mo_265046.bracket4 OMA.S_mo_265046.tail
    rw [T1, T2, T3, T4]
    field_simp
    ring
