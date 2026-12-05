import OMAStatements.S_oeis_a175705
import Mathlib

namespace OMA.P_oeis_a175705

open Filter Finset
open scoped ArithmeticFunction.sigma

/-- sigma_2 as a real function; `s 0 = 0`. -/
noncomputable def s (i : ℕ) : ℝ := (σ 2 i : ℝ)

/-- Partial sums `S m = Σ_{j ≤ m} σ₂ j`. -/
noncomputable def S (m : ℕ) : ℝ := ∑ j ∈ range (m + 1), s j

/-- `w t = t^3 - (t-1)^3` for `t ≥ 1`, `w 0 = 0`. -/
noncomputable def w (t : ℕ) : ℝ := if t = 0 then 0 else 3 * (t : ℝ) ^ 2 - 3 * t + 1

noncomputable def Z : ℝ := OMA.S_oeis_a175705.zeta3
noncomputable def Z2 : ℝ := ∑' m : ℕ, 1 / ((m : ℝ) + 1) ^ 2
noncomputable def K : ℝ := 2 * Z2 + 1


lemma s_nonneg (i : ℕ) : 0 ≤ s i := by
  unfold s
  exact Nat.cast_nonneg _

lemma s_zero : s 0 = 0 := by
  simp [s]

lemma S_zero : S 0 = 0 := by
  simp [S, s_zero]

lemma S_succ (m : ℕ) : S (m + 1) = S m + s (m + 1) := by
  unfold S
  rw [sum_range_succ]

lemma w_nonneg (t : ℕ) : 0 ≤ w t := by
  unfold w
  split_ifs with h
  · exact le_refl _
  · have ht : (1 : ℝ) ≤ t := by
      have : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr h
      exact_mod_cast this
    nlinarith

lemma w_succ (t : ℕ) : w (t + 1) = 3 * ((t : ℝ) + 1) ^ 2 - 3 * ((t : ℝ) + 1) + 1 := by
  unfold w
  simp

lemma sum_w (M : ℕ) : ∑ t ∈ range (M + 1), w t = (M : ℝ) ^ 3 := by
  induction M with
  | zero => simp [w]
  | succ M ih =>
    rw [sum_range_succ, ih, w_succ]
    push_cast
    ring

lemma inner_ite (g : ℕ → ℝ) (N i : ℕ) (hi : i ≤ N) :
    ∑ j ∈ range (N - i + 1), g j = ∑ j ∈ range (N + 1), if i + j ≤ N then g j else 0 := by
  rw [← sum_filter]
  congr 1
  ext j
  simp only [mem_range, mem_filter]
  omega

lemma swap (f g : ℕ → ℝ) (N : ℕ) :
    ∑ i ∈ range (N + 1), f i * ∑ j ∈ range (N - i + 1), g j =
      ∑ j ∈ range (N + 1), g j * ∑ i ∈ range (N - j + 1), f i := by
  have hL : ∑ i ∈ range (N + 1), f i * ∑ j ∈ range (N - i + 1), g j =
      ∑ i ∈ range (N + 1), ∑ j ∈ range (N + 1), f i * (if i + j ≤ N then g j else 0) := by
    refine sum_congr rfl (fun i hi => ?_)
    rw [inner_ite g N i (by rw [mem_range] at hi; omega), mul_sum]
  have hR : ∑ j ∈ range (N + 1), g j * ∑ i ∈ range (N - j + 1), f i =
      ∑ j ∈ range (N + 1), ∑ i ∈ range (N + 1), g j * (if j + i ≤ N then f i else 0) := by
    refine sum_congr rfl (fun j hj => ?_)
    rw [inner_ite f N j (by rw [mem_range] at hj; omega), mul_sum]
  rw [hL, hR, sum_comm]
  refine sum_congr rfl (fun j _ => sum_congr rfl (fun i _ => ?_))
  by_cases h : i + j ≤ N
  · rw [if_pos h, if_pos (by omega)]
    ring
  · rw [if_neg h, if_neg (by omega)]
    ring

lemma a_cast (k : ℕ) :
    ((OMA.S_oeis_a175705.a k : ℕ) : ℝ) = ∑ i ∈ range (k + 1), s i * s (k + 1 - i) := by
  unfold OMA.S_oeis_a175705.a
  push_cast
  have hI : Ico (0 + 1) (k + 1) = Icc 1 k := by
    ext j
    simp only [mem_Ico, mem_Icc]
    omega
  rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega), s_zero, zero_mul, zero_add, hI]
  rfl

lemma psum_eq (n : ℕ) :
    ((∑ k ∈ Icc 1 n, OMA.S_oeis_a175705.a k : ℕ) : ℝ) =
      ∑ i ∈ range (n + 2), s i * S (n + 1 - i) := by
  induction n with
  | zero =>
    simp [sum_range_succ, s_zero, S_zero]
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega), Nat.cast_add, ih, a_cast, sum_range_succ _ (n + 2),
      show n + 1 + 1 - (n + 2) = 0 by omega, S_zero, mul_zero, add_zero, ← sum_add_distrib]
    refine sum_congr rfl (fun i hi => ?_)
    rw [mem_range] at hi
    rw [show n + 1 + 1 - i = (n + 1 - i) + 1 by omega, S_succ]
    ring

lemma E_eq (N : ℕ) :
    ∑ i ∈ range (N + 1), s i * ((N - i : ℕ) : ℝ) ^ 3 =
      ∑ t ∈ range (N + 1), w t * S (N - t) := by
  simp_rw [← sum_w]
  rw [swap s w N]
  rfl

lemma Q_poly (X : ℝ) (M : ℕ) :
    ∑ t ∈ range (M + 1), w t * (X - t) ^ 3 =
      X ^ 3 * (M : ℝ) ^ 3
      + X ^ 2 * (3 / 4 * (M : ℝ) ^ 2 - 3 / 2 * (M : ℝ) ^ 3 - 9 / 4 * (M : ℝ) ^ 4)
      + X * (1 / 5 * (M : ℝ) - 3 / 4 * (M : ℝ) ^ 2 - 1 / 2 * (M : ℝ) ^ 3
        + 9 / 4 * (M : ℝ) ^ 4 + 9 / 5 * (M : ℝ) ^ 5)
      + (-1 / 10 * (M : ℝ) + 1 / 2 * (M : ℝ) ^ 3 - 9 / 10 * (M : ℝ) ^ 5
        - 1 / 2 * (M : ℝ) ^ 6) := by
  induction M with
  | zero => simp [w]
  | succ M ih =>
    rw [sum_range_succ, ih, w_succ]
    push_cast
    ring

lemma Q_eq (N : ℕ) :
    ∑ t ∈ range (N + 1), w t * ((N - t : ℕ) : ℝ) ^ 3 =
      (N : ℝ) ^ 6 / 20 - 3 * (N : ℝ) ^ 5 / 20 + (N : ℝ) ^ 4 / 4 - (N : ℝ) ^ 3 / 4
        + (N : ℝ) ^ 2 / 5 - (N : ℝ) / 10 := by
  have h : ∑ t ∈ range (N + 1), w t * ((N - t : ℕ) : ℝ) ^ 3 =
      ∑ t ∈ range (N + 1), w t * ((N : ℝ) - t) ^ 3 := by
    refine sum_congr rfl (fun t ht => ?_)
    rw [mem_range] at ht
    rw [Nat.cast_sub (by omega)]
  rw [h, Q_poly]
  ring

lemma summ3 : Summable (fun m : ℕ => 1 / ((m : ℝ) + 1) ^ 3) := by
  have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 3))
  simpa using this

lemma summ2 : Summable (fun m : ℕ => 1 / ((m : ℝ) + 1) ^ 2) := by
  have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 2))
  simpa using this

lemma Z2_nonneg : 0 ≤ Z2 := tsum_nonneg (fun m => by positivity)

lemma nat_swap (m : ℕ) :
    ∑ j ∈ range (m + 1), σ 2 j = ∑ e ∈ Ioc 0 m, ∑ q ∈ Ioc 0 (m / e), q ^ 2 := by
  have h1 : ∑ j ∈ range (m + 1), σ 2 j = ∑ j ∈ Ioc 0 m, σ 2 j := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    simp only [ArithmeticFunction.map_zero, zero_add]
    rfl
  rw [h1, ← ArithmeticFunction.zeta_mul_pow_eq_sigma, ArithmeticFunction.sum_Ioc_mul_eq_sum_sum]
  refine sum_congr rfl fun e he => ?_
  have : e ≠ 0 := by simp at he; omega
  simp [ArithmeticFunction.zeta_apply, this, ArithmeticFunction.pow_apply]

lemma F_eq (t : ℕ) :
    ((∑ q ∈ Ioc 0 t, q ^ 2 : ℕ) : ℝ) = (t : ℝ) ^ 3 / 3 + (t : ℝ) ^ 2 / 2 + (t : ℝ) / 6 := by
  induction t with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Ioc_succ_top (by omega), Nat.cast_add, ih]
    push_cast; ring

lemma S_eq (m : ℕ) : S m = ∑ i ∈ range m, (((m / (i + 1) : ℕ) : ℝ) ^ 3 / 3 +
    ((m / (i + 1) : ℕ) : ℝ) ^ 2 / 2 + ((m / (i + 1) : ℕ) : ℝ) / 6) := by
  have h : S m = ((∑ j ∈ range (m + 1), σ 2 j : ℕ) : ℝ) := by
    simp [S, s]
  rw [h, nat_swap, Nat.cast_sum]
  simp_rw [F_eq]
  rw [Finset.range_eq_Ico, Finset.sum_Ico_add'
    (fun x => ((m / x : ℕ) : ℝ) ^ 3 / 3 + ((m / x : ℕ) : ℝ) ^ 2 / 2 + ((m / x : ℕ) : ℝ) / 6) 0 m 1,
    zero_add]
  congr 1

lemma t_le (m i : ℕ) : ((m / (i + 1) : ℕ) : ℝ) ≤ (m : ℝ) / ((i : ℝ) + 1) := by
  have := Nat.cast_div_le (α := ℝ) (m := m) (n := i + 1)
  simpa using this

lemma t_gt (m i : ℕ) : (m : ℝ) / ((i : ℝ) + 1) - 1 < ((m / (i + 1) : ℕ) : ℝ) := by
  have h := Nat.lt_floor_add_one ((m : ℝ) / ((i + 1 : ℕ) : ℝ))
  rw [Nat.floor_div_eq_div] at h
  push_cast at h
  linarith

lemma P3_le (m : ℕ) : ∑ i ∈ range m, 1 / ((i : ℝ) + 1) ^ 3 ≤ Z :=
  summ3.sum_le_tsum _ (fun i _ => by positivity)

lemma P2_le (m : ℕ) : ∑ i ∈ range m, 1 / ((i : ℝ) + 1) ^ 2 ≤ Z2 :=
  summ2.sum_le_tsum _ (fun i _ => by positivity)

lemma P1_le (m : ℕ) : ∑ i ∈ range m, 1 / ((i : ℝ) + 1) ≤ m := by
  calc ∑ i ∈ range m, 1 / ((i : ℝ) + 1) ≤ ∑ i ∈ range m, (1 : ℝ) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [div_le_one (by positivity)]
        have : (0 : ℝ) ≤ i := by positivity
        linarith
    _ = m := by simp

lemma tail_pt (m i : ℕ) :
    1 / (((i + m : ℕ) : ℝ) + 1) ^ 3 ≤ 1 / ((m : ℝ) + 1) * (1 / ((i : ℝ) + 1) ^ 2) := by
  push_cast
  have hi : (0 : ℝ) ≤ i := by positivity
  have hm : (0 : ℝ) ≤ m := by positivity
  rw [one_div_mul_one_div]
  apply one_div_le_one_div_of_le (by positivity)
  have h1 : ((m : ℝ) + 1) ≤ (i : ℝ) + m + 1 := by linarith
  have h2 : ((i : ℝ) + 1) ^ 2 ≤ ((i : ℝ) + m + 1) ^ 2 := by
    apply pow_le_pow_left₀ (by positivity); linarith
  calc ((m : ℝ) + 1) * ((i : ℝ) + 1) ^ 2 ≤ ((i : ℝ) + m + 1) * ((i : ℝ) + m + 1) ^ 2 := by
        apply mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = ((i : ℝ) + m + 1) ^ 3 := by ring

lemma P3_ge (m : ℕ) : Z - Z2 / ((m : ℝ) + 1) ≤ ∑ i ∈ range m, 1 / ((i : ℝ) + 1) ^ 3 := by
  have h := summ3.sum_add_tsum_nat_add m
  have hs : Summable (fun i : ℕ => 1 / (((i + m : ℕ) : ℝ) + 1) ^ 3) :=
    (summable_nat_add_iff m).2 summ3
  have ht : ∑' i : ℕ, 1 / (((i + m : ℕ) : ℝ) + 1) ^ 3 ≤ Z2 / ((m : ℝ) + 1) := by
    calc ∑' i : ℕ, 1 / (((i + m : ℕ) : ℝ) + 1) ^ 3
        ≤ ∑' i : ℕ, 1 / ((m : ℝ) + 1) * (1 / ((i : ℝ) + 1) ^ 2) :=
          hs.tsum_le_tsum (tail_pt m) (summ2.mul_left _)
      _ = Z2 / ((m : ℝ) + 1) := by rw [tsum_mul_left, Z2]; ring
  have hZ : Z = ∑' m : ℕ, 1 / ((m : ℝ) + 1) ^ 3 := rfl
  have h' : Z = ∑ i ∈ range m, 1 / ((i : ℝ) + 1) ^ 3 +
      ∑' i : ℕ, 1 / (((i + m : ℕ) : ℝ) + 1) ^ 3 := by
    rw [hZ, ← h]
  linarith

lemma F_upper (t : ℝ) (x : ℝ) (h0 : 0 ≤ t) (h : t ≤ x) :
    t ^ 3 / 3 + t ^ 2 / 2 + t / 6 ≤ x ^ 3 / 3 + x ^ 2 / 2 + x / 6 := by
  have h3 : t ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ h0 h 3
  have h2 : t ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ h0 h 2
  linarith

lemma F_lower (t : ℝ) (x : ℝ) (h0 : 0 ≤ t) (h : x - 1 < t) :
    x ^ 3 / 3 - x ^ 2 ≤ t ^ 3 / 3 + t ^ 2 / 2 + t / 6 := by
  have ht3 : 0 ≤ t ^ 3 := by positivity
  have ht2 : 0 ≤ t ^ 2 := by positivity
  rcases le_or_gt 1 x with hx1 | hx1
  · have h3 : (x - 1) ^ 3 ≤ t ^ 3 := pow_le_pow_left₀ (by linarith) h.le 3
    nlinarith
  · nlinarith

lemma S_upper (m : ℕ) : S m ≤ Z * (m : ℝ) ^ 3 / 3 + K * (m : ℝ) ^ 2 := by
  have hm : (0 : ℝ) ≤ m := by positivity
  have h1 : S m ≤ ∑ i ∈ range m, (((m : ℝ) / ((i : ℝ) + 1)) ^ 3 / 3 +
      ((m : ℝ) / ((i : ℝ) + 1)) ^ 2 / 2 + ((m : ℝ) / ((i : ℝ) + 1)) / 6) := by
    rw [S_eq]
    exact Finset.sum_le_sum fun i _ => F_upper _ _ (by positivity) (t_le m i)
  have h2 : ∑ i ∈ range m, (((m : ℝ) / ((i : ℝ) + 1)) ^ 3 / 3 +
      ((m : ℝ) / ((i : ℝ) + 1)) ^ 2 / 2 + ((m : ℝ) / ((i : ℝ) + 1)) / 6) =
      (m : ℝ) ^ 3 / 3 * ∑ i ∈ range m, 1 / ((i : ℝ) + 1) ^ 3 +
      (m : ℝ) ^ 2 / 2 * ∑ i ∈ range m, 1 / ((i : ℝ) + 1) ^ 2 +
      (m : ℝ) / 6 * ∑ i ∈ range m, 1 / ((i : ℝ) + 1) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : (i : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  have a3 := mul_le_mul_of_nonneg_left (P3_le m) (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ 3 / 3)
  have a2 := mul_le_mul_of_nonneg_left (P2_le m) (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ 2 / 2)
  have a1 := mul_le_mul_of_nonneg_left (P1_le m) (by positivity : (0 : ℝ) ≤ (m : ℝ) / 6)
  have hZ2 := Z2_nonneg
  have hm2 : (0 : ℝ) ≤ (m : ℝ) ^ 2 * Z2 := by positivity
  rw [K]
  nlinarith

lemma S_lower (m : ℕ) : Z * (m : ℝ) ^ 3 / 3 - K * (m : ℝ) ^ 2 ≤ S m := by
  have hm : (0 : ℝ) ≤ m := by positivity
  have h1 : ∑ i ∈ range m, (((m : ℝ) / ((i : ℝ) + 1)) ^ 3 / 3 -
      ((m : ℝ) / ((i : ℝ) + 1)) ^ 2) ≤ S m := by
    rw [S_eq]
    exact Finset.sum_le_sum fun i _ => F_lower _ _ (by positivity) (t_gt m i)
  have h2 : ∑ i ∈ range m, (((m : ℝ) / ((i : ℝ) + 1)) ^ 3 / 3 -
      ((m : ℝ) / ((i : ℝ) + 1)) ^ 2) =
      (m : ℝ) ^ 3 / 3 * ∑ i ∈ range m, 1 / ((i : ℝ) + 1) ^ 3 -
      (m : ℝ) ^ 2 * ∑ i ∈ range m, 1 / ((i : ℝ) + 1) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : (i : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  have a3 := mul_le_mul_of_nonneg_left (P3_ge m) (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ 3 / 3)
  have a2 := mul_le_mul_of_nonneg_left (P2_le m) (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ 2)
  have hZ2 := Z2_nonneg
  have hq : (m : ℝ) ^ 3 / 3 * (Z2 / ((m : ℝ) + 1)) ≤ (m : ℝ) ^ 2 * Z2 / 3 := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    have : (0 : ℝ) ≤ (m : ℝ) ^ 2 * Z2 := by positivity
    nlinarith
  have hm2 : (0 : ℝ) ≤ (m : ℝ) ^ 2 * Z2 := by positivity
  rw [K]
  nlinarith

lemma Z_pos : 0 < Z :=
  summ3.tsum_pos (fun _ => by positivity) 0 (by positivity)

lemma K_nonneg : 0 ≤ K := by
  rw [K]; linarith [Z2_nonneg]

lemma isEquivalent_of_bound (u : ℕ → ℝ) (b C : ℝ) (hb : b ≠ 0)
    (h : ∀ n : ℕ, |u n - b * (n : ℝ) ^ 6| ≤ C * ((n : ℝ) + 1) ^ 5) :
    Asymptotics.IsEquivalent atTop u (fun n : ℕ => b * (n : ℝ) ^ 6) := by
  have h1 : (u - fun n : ℕ => b * (n : ℝ) ^ 6) =O[atTop] (fun n : ℕ => ((n : ℝ) + 1) ^ 5) := by
    refine Asymptotics.IsBigO.of_bound C (Eventually.of_forall fun n => ?_)
    have hp : (0 : ℝ) ≤ ((n : ℝ) + 1) ^ 5 := by positivity
    simp only [Pi.sub_apply, Real.norm_eq_abs]
    rw [abs_of_nonneg hp]
    exact h n
  have h2 : (fun n : ℕ => ((n : ℝ) + 1) ^ 5) =O[atTop] (fun n : ℕ => (n : ℝ) ^ 5) := by
    refine Asymptotics.IsBigO.of_bound 32 ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hp : (0 : ℝ) ≤ ((n : ℝ) + 1) ^ 5 := by positivity
    have hq : (0 : ℝ) ≤ (n : ℝ) ^ 5 := by positivity
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hp, abs_of_nonneg hq]
    have : (n : ℝ) + 1 ≤ 2 * n := by linarith
    calc ((n : ℝ) + 1) ^ 5 ≤ (2 * (n : ℝ)) ^ 5 := pow_le_pow_left₀ (by positivity) this 5
      _ = 32 * (n : ℝ) ^ 5 := by ring
  have h3 : (fun n : ℕ => (n : ℝ) ^ 5) =o[atTop] (fun n : ℕ => (n : ℝ) ^ 6) :=
    (Asymptotics.isLittleO_pow_pow_atTop_of_lt (𝕜 := ℝ) (by norm_num : 5 < 6)).comp_tendsto
      tendsto_natCast_atTop_atTop
  have h4 : (fun n : ℕ => (n : ℝ) ^ 6) =O[atTop] (fun n : ℕ => b * (n : ℝ) ^ 6) :=
    Asymptotics.isBigO_self_const_mul hb _ _
  exact (h1.trans h2).trans_isLittleO (h3.trans_isBigO h4)

lemma cast_sub_le (N i : ℕ) : ((N - i : ℕ) : ℝ) ≤ (N : ℝ) := by
  exact_mod_cast Nat.sub_le N i

lemma cast_sub_sq_le (N i : ℕ) : ((N - i : ℕ) : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 :=
  pow_le_pow_left₀ (Nat.cast_nonneg _) (cast_sub_le N i) 2

/-- pointwise upper bound for `S` with an `N^2` error. -/
lemma S_upper' (N i : ℕ) :
    S (N - i) ≤ Z / 3 * ((N - i : ℕ) : ℝ) ^ 3 + K * (N : ℝ) ^ 2 := by
  have h := S_upper (N - i)
  have h2 := mul_le_mul_of_nonneg_left (cast_sub_sq_le N i) K_nonneg
  linarith

/-- pointwise lower bound for `S` with an `N^2` error. -/
lemma S_lower' (N i : ℕ) :
    Z / 3 * ((N - i : ℕ) : ℝ) ^ 3 - K * (N : ℝ) ^ 2 ≤ S (N - i) := by
  have h := S_lower (N - i)
  have h2 := mul_le_mul_of_nonneg_left (cast_sub_sq_le N i) K_nonneg
  linarith

/-- the weighted sum `E`. -/
noncomputable def E (N : ℕ) : ℝ := ∑ i ∈ range (N + 1), s i * ((N - i : ℕ) : ℝ) ^ 3

/-- the convolution `DD`. -/
noncomputable def DD (N : ℕ) : ℝ := ∑ i ∈ range (N + 1), s i * S (N - i)

/-- the weighted sum `Q`. -/
noncomputable def Q (N : ℕ) : ℝ := ∑ t ∈ range (N + 1), w t * ((N - t : ℕ) : ℝ) ^ 3

lemma DD_upper (N : ℕ) : DD N ≤ Z / 3 * E N + K * (N : ℝ) ^ 2 * S N := by
  unfold DD E
  rw [S, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have h := mul_le_mul_of_nonneg_left (S_upper' N i) (s_nonneg i)
  linarith

lemma DD_lower (N : ℕ) : Z / 3 * E N - K * (N : ℝ) ^ 2 * S N ≤ DD N := by
  unfold DD E
  rw [S, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  have h := mul_le_mul_of_nonneg_left (S_lower' N i) (s_nonneg i)
  linarith

lemma E_upper (N : ℕ) : E N ≤ Z / 3 * Q N + K * (N : ℝ) ^ 5 := by
  have hw : ∑ t ∈ range (N + 1), w t * (K * (N : ℝ) ^ 2) = K * (N : ℝ) ^ 5 := by
    rw [← Finset.sum_mul, sum_w]; ring
  unfold E Q
  rw [E_eq, ← hw, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro t _
  have h := mul_le_mul_of_nonneg_left (S_upper' N t) (w_nonneg t)
  linarith

lemma E_lower (N : ℕ) : Z / 3 * Q N - K * (N : ℝ) ^ 5 ≤ E N := by
  have hw : ∑ t ∈ range (N + 1), w t * (K * (N : ℝ) ^ 2) = K * (N : ℝ) ^ 5 := by
    rw [← Finset.sum_mul, sum_w]; ring
  unfold E Q
  rw [E_eq, ← hw, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro t _
  have h := mul_le_mul_of_nonneg_left (S_lower' N t) (w_nonneg t)
  linarith

lemma S_N_upper (N : ℕ) (hN : 1 ≤ (N : ℝ)) : S N ≤ (Z / 3 + K) * (N : ℝ) ^ 3 := by
  have h := S_upper N
  have h2 : (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 3 := pow_le_pow_right₀ hN (by norm_num)
  have h3 := mul_le_mul_of_nonneg_left h2 K_nonneg
  linarith

lemma S_N_nonneg (N : ℕ) : 0 ≤ S N := Finset.sum_nonneg (fun j _ => s_nonneg j)

lemma DD_close (N : ℕ) (hN : 1 ≤ (N : ℝ)) :
    |DD N - (Z / 3) ^ 2 * Q N| ≤ (2 * (Z / 3) * K + K ^ 2) * (N : ℝ) ^ 5 := by
  have hc : 0 ≤ Z / 3 := by have := Z_pos; positivity
  have hK := K_nonneg
  have hS := S_N_upper N hN
  have hS0 := S_N_nonneg N
  have hu := DD_upper N
  have hl := DD_lower N
  have heu := mul_le_mul_of_nonneg_left (E_upper N) hc
  have hel := mul_le_mul_of_nonneg_left (E_lower N) hc
  have hKN : 0 ≤ K * (N : ℝ) ^ 2 := by positivity
  have hb := mul_le_mul_of_nonneg_left hS hKN
  have hb0 := mul_nonneg hKN hS0
  have hb' : K * (N : ℝ) ^ 2 * ((Z / 3 + K) * (N : ℝ) ^ 3)
      = (Z / 3 * K + K ^ 2) * (N : ℝ) ^ 5 := by ring
  have e1 : Z / 3 * (Z / 3 * Q N + K * (N : ℝ) ^ 5)
      = (Z / 3) ^ 2 * Q N + Z / 3 * K * (N : ℝ) ^ 5 := by ring
  have e2 : Z / 3 * (Z / 3 * Q N - K * (N : ℝ) ^ 5)
      = (Z / 3) ^ 2 * Q N - Z / 3 * K * (N : ℝ) ^ 5 := by ring
  have e3 : (2 * (Z / 3) * K + K ^ 2) * (N : ℝ) ^ 5
      = Z / 3 * K * (N : ℝ) ^ 5 + (Z / 3 * K + K ^ 2) * (N : ℝ) ^ 5 := by ring
  rw [abs_sub_le_iff, e3]
  constructor <;> linarith

lemma Q_close (N : ℕ) (hN : 1 ≤ (N : ℝ)) :
    |Q N - (N : ℝ) ^ 6 / 20| ≤ (N : ℝ) ^ 5 := by
  have hQ : Q N - (N : ℝ) ^ 6 / 20 = - 3 * (N : ℝ) ^ 5 / 20 + (N : ℝ) ^ 4 / 4
      - (N : ℝ) ^ 3 / 4 + (N : ℝ) ^ 2 / 5 - (N : ℝ) / 10 := by
    unfold Q; rw [Q_eq]; ring
  have h4 : (N : ℝ) ^ 4 ≤ (N : ℝ) ^ 5 := pow_le_pow_right₀ hN (by norm_num)
  have h3 : (N : ℝ) ^ 3 ≤ (N : ℝ) ^ 5 := pow_le_pow_right₀ hN (by norm_num)
  have h2 : (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 5 := pow_le_pow_right₀ hN (by norm_num)
  have h1 : (N : ℝ) ≤ (N : ℝ) ^ 5 := by
    calc (N : ℝ) = (N : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (N : ℝ) ^ 5 := pow_le_pow_right₀ hN (by norm_num)
  have h0 : (0 : ℝ) ≤ N := by positivity
  have h3' : (0 : ℝ) ≤ (N : ℝ) ^ 3 := by positivity
  have h4' : (0 : ℝ) ≤ (N : ℝ) ^ 4 := by positivity
  have h2' : (0 : ℝ) ≤ (N : ℝ) ^ 2 := by positivity
  have h5' : (0 : ℝ) ≤ (N : ℝ) ^ 5 := by positivity
  rw [hQ, abs_le]
  constructor <;> linarith

lemma shift_close (x : ℝ) (hx : 0 ≤ x) : |(x + 1) ^ 6 - x ^ 6| ≤ 6 * (x + 1) ^ 5 := by
  have h1 : 0 ≤ (x + 1) ^ 6 - x ^ 6 := by
    have : x ^ 6 ≤ (x + 1) ^ 6 := pow_le_pow_left₀ hx (by linarith) 6
    linarith
  rw [abs_of_nonneg h1]
  have e : 6 * (x + 1) ^ 5 - ((x + 1) ^ 6 - x ^ 6)
      = 15 * x ^ 4 + 40 * x ^ 3 + 45 * x ^ 2 + 24 * x + 5 := by ring
  have : 0 ≤ 15 * x ^ 4 + 40 * x ^ 3 + 45 * x ^ 2 + 24 * x + 5 := by positivity
  linarith

lemma main_bound : ∃ C : ℝ, ∀ n : ℕ,
    |((∑ k ∈ Icc 1 n, OMA.S_oeis_a175705.a k : ℕ) : ℝ) - Z ^ 2 / 180 * (n : ℝ) ^ 6|
      ≤ C * ((n : ℝ) + 1) ^ 5 := by
  refine ⟨2 * (Z / 3) * K + K ^ 2 + (Z / 3) ^ 2 + 6 * ((Z / 3) ^ 2 / 20), fun n => ?_⟩
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hN : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
  have hP : ((∑ k ∈ Icc 1 n, OMA.S_oeis_a175705.a k : ℕ) : ℝ) = DD (n + 1) := by
    rw [psum_eq]; rfl
  have h1 := DD_close (n + 1) hN
  have h2 := Q_close (n + 1) hN
  have h3 := shift_close (n : ℝ) hn0
  rw [hcast] at h1 h2
  have hc2 : 0 ≤ (Z / 3) ^ 2 := by positivity
  have h2' : |(Z / 3) ^ 2 * Q (n + 1) - (Z / 3) ^ 2 * (((n : ℝ) + 1) ^ 6 / 20)|
      ≤ (Z / 3) ^ 2 * ((n : ℝ) + 1) ^ 5 := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hc2]
    exact mul_le_mul_of_nonneg_left h2 hc2
  have hc20 : 0 ≤ (Z / 3) ^ 2 / 20 := by positivity
  have h3' : |(Z / 3) ^ 2 * (((n : ℝ) + 1) ^ 6 / 20) - Z ^ 2 / 180 * (n : ℝ) ^ 6|
      ≤ 6 * ((Z / 3) ^ 2 / 20) * ((n : ℝ) + 1) ^ 5 := by
    have e : (Z / 3) ^ 2 * (((n : ℝ) + 1) ^ 6 / 20) - Z ^ 2 / 180 * (n : ℝ) ^ 6
        = (Z / 3) ^ 2 / 20 * (((n : ℝ) + 1) ^ 6 - (n : ℝ) ^ 6) := by ring
    rw [e, abs_mul, abs_of_nonneg hc20]
    calc (Z / 3) ^ 2 / 20 * |((n : ℝ) + 1) ^ 6 - (n : ℝ) ^ 6|
        ≤ (Z / 3) ^ 2 / 20 * (6 * ((n : ℝ) + 1) ^ 5) := mul_le_mul_of_nonneg_left h3 hc20
      _ = 6 * ((Z / 3) ^ 2 / 20) * ((n : ℝ) + 1) ^ 5 := by ring
  rw [hP]
  have t1 := abs_sub_le (DD (n + 1)) ((Z / 3) ^ 2 * Q (n + 1))
    ((Z / 3) ^ 2 * (((n : ℝ) + 1) ^ 6 / 20))
  have t2 := abs_sub_le (DD (n + 1)) ((Z / 3) ^ 2 * (((n : ℝ) + 1) ^ 6 / 20))
    (Z ^ 2 / 180 * (n : ℝ) ^ 6)
  have e4 : (2 * (Z / 3) * K + K ^ 2 + (Z / 3) ^ 2 + 6 * ((Z / 3) ^ 2 / 20))
      * ((n : ℝ) + 1) ^ 5 = (2 * (Z / 3) * K + K ^ 2) * ((n : ℝ) + 1) ^ 5
        + (Z / 3) ^ 2 * ((n : ℝ) + 1) ^ 5 + 6 * ((Z / 3) ^ 2 / 20) * ((n : ℝ) + 1) ^ 5 := by
    ring
  rw [e4]
  linarith

end OMA.P_oeis_a175705

theorem OMA.solution : type_of% @OMA.S_oeis_a175705.main := by
  obtain ⟨C, hC⟩ := OMA.P_oeis_a175705.main_bound
  have h := OMA.P_oeis_a175705.isEquivalent_of_bound _ (OMA.P_oeis_a175705.Z ^ 2 / 180) C
    (by have := OMA.P_oeis_a175705.Z_pos; positivity) hC
  refine h.congr_right ?_
  filter_upwards with n
  simp only [OMA.P_oeis_a175705.Z]
  ring
