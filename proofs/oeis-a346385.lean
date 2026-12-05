import OMAStatements.S_oeis_a346385

namespace OMA.P346385

open OMA.S_oeis_a346385 Filter Asymptotics Topology

/-- Delannoy numbers as a binomial sum. -/
def D (a b : ℕ) : ℕ := ∑ i ∈ Finset.range (a + 1), a.choose i * b.choose i * 2 ^ i

/-- D shifted in the second argument, with value 0 at -1. -/
def D1 (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => D a j

lemma D_eq_range (a b N : ℕ) (h : a + 1 ≤ N) :
    D a b = ∑ i ∈ Finset.range N, a.choose i * b.choose i * 2 ^ i := by
  unfold D
  apply Finset.sum_subset
  · intro x hx
    simp only [Finset.mem_range] at hx ⊢
    omega
  · intro x hx hx'
    simp only [Finset.mem_range] at hx hx'
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp

lemma D_zero_left (b : ℕ) : D 0 b = 1 := by
  simp [D]

lemma D_zero_right (a : ℕ) : D a 0 = 1 := by
  simp [D, Finset.sum_range_succ']

lemma D_succ (a b : ℕ) : D (a + 1) (b + 1) = D a (b + 1) + D (a + 1) b + D a b := by
  set M := a + 2 with hM
  rw [D_eq_range (a + 1) (b + 1) (M + 1) (by omega), D_eq_range a (b + 1) (M + 1) (by omega),
    D_eq_range (a + 1) b (M + 1) (by omega), D_eq_range a b (M + 1) (by omega)]
  have key : ∑ i ∈ Finset.range M, a.choose i * b.choose i * 2 ^ i =
      ∑ i ∈ Finset.range M, a.choose (i + 1) * b.choose (i + 1) * 2 ^ (i + 1) + 1 := by
    rw [← D_eq_range a b M (by omega), D_eq_range a b (M + 1) (by omega),
      Finset.sum_range_succ']
    simp
  simp only [Finset.sum_range_succ', Nat.choose_succ_succ', Nat.choose_zero_right, pow_zero,
    mul_one]
  have h1 : ∑ i ∈ Finset.range M, (a.choose i + a.choose (i + 1)) *
        (b.choose i + b.choose (i + 1)) * 2 ^ (i + 1) +
      2 * ∑ i ∈ Finset.range M, a.choose (i + 1) * b.choose (i + 1) * 2 ^ (i + 1) =
      ∑ i ∈ Finset.range M, a.choose (i + 1) * (b.choose i + b.choose (i + 1)) * 2 ^ (i + 1) +
      ∑ i ∈ Finset.range M, (a.choose i + a.choose (i + 1)) * b.choose (i + 1) * 2 ^ (i + 1) +
      ∑ i ∈ Finset.range M, a.choose (i + 1) * b.choose (i + 1) * 2 ^ (i + 1) +
      2 * ∑ i ∈ Finset.range M, a.choose i * b.choose i * 2 ^ i := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  omega

/-- Auxiliary sequence. -/
def W : ℕ → ℕ → ℕ
  | 0, d => if d = 0 then 1 else 0
  | m + 1, d => D m d + D1 m d

/-- Auxiliary sum. -/
def H (m n : ℕ) : ℕ := ∑ j ∈ Finset.range n, (n - j) ^ (n - j) * W m j

/-- Auxiliary diagonal part. -/
def E : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | m + 1, n + 1 => D m n

lemma W_zero_right (m : ℕ) : W m 0 = 1 := by
  cases m <;> simp [W, D1, D_zero_right]

lemma W_rec (m d : ℕ) : W (m + 1) (d + 1) = W m (d + 1) + W (m + 1) d + W m d := by
  rcases m with _ | k
  · rcases d with _ | e
    · simp [W, D1, D_zero_left]
    · simp [W, D1, D_zero_left]
  · rcases d with _ | e
    · have := D_succ k 0
      simp only [W, D1, D_zero_right] at this ⊢
      omega
    · have h1 := D_succ k (e + 1)
      have h2 := D_succ k e
      simp only [W, D1]
      omega

lemma H_rec (m n : ℕ) : H (m + 1) (n + 1) = H m (n + 1) + H (m + 1) n + H m n := by
  unfold H
  rw [Finset.sum_range_succ', Finset.sum_range_succ' (fun j => (n + 1 - j) ^ (n + 1 - j) * W m j)]
  simp only [Nat.add_sub_add_right, W_rec, W_zero_right, mul_add, Finset.sum_add_distrib]
  ring

lemma E_rec (m n : ℕ) : E (m + 1) (n + 1) = E m (n + 1) + E (m + 1) n + E m n := by
  rcases m with _ | k <;> rcases n with _ | e
  · simp [E, D_zero_left]
  · simp [E, D_zero_left]
  · simp [E, D_zero_right]
  · simp only [E]
    exact D_succ k e

lemma H_zero_right (m : ℕ) : H m 0 = 0 := by
  simp [H]

lemma H_zero_left (n : ℕ) : H 0 (n + 1) = (n + 1) ^ (n + 1) := by
  simp [H, W]

lemma f_eq (m n : ℕ) : f m n = E m n + H m n + H n m := by
  induction m generalizing n with
  | zero =>
    rcases n with _ | n
    · simp [f, E, H_zero_right]
    · simp [f, E, H_zero_right, H_zero_left]
  | succ m ih =>
    induction n with
    | zero => simp [f, E, H_zero_right, H_zero_left]
    | succ n ihn =>
      rw [show f (m + 1) (n + 1) = f m (n + 1) + f (m + 1) n + f m n by rw [f], ih, ih, ihn,
        E_rec, H_rec, H_rec n m]
      ring

theorem a_formula (n : ℕ) : a (n + 1) = D n n + 2 * ∑ j ∈ Finset.range (n + 1),
    (n + 1 - j) ^ (n + 1 - j) * (D n j + D1 n j) := by
  unfold a
  rw [f_eq]
  simp only [E, H, W]
  ring

theorem D_eq_range_le {n j : ℕ} (h : j ≤ n) :
    D n j = ∑ i ∈ Finset.range (j + 1), n.choose i * j.choose i * 2 ^ i := by
  unfold D
  symm
  apply Finset.sum_subset
  · intro x hx
    simp only [Finset.mem_range] at hx ⊢
    omega
  · intro x _ hx
    simp only [Finset.mem_range, not_lt] at hx
    rw [Nat.choose_eq_zero_of_lt (by omega : j < x)]
    simp

theorem spow_mono {m m' : ℕ} (h : m ≤ m') : m ^ m ≤ m' ^ m' := by
  rcases Nat.eq_zero_or_pos m' with rfl | hm'
  · rw [show m = 0 by omega]
  · calc m ^ m ≤ m' ^ m := Nat.pow_le_pow_left h m
      _ ≤ m' ^ m' := Nat.pow_le_pow_right hm' h

theorem key_le {i j n : ℕ} (hij : i ≤ j) (hjn : j ≤ n) :
    n.choose i * (n + 1 - j) ^ (n + 1 - j) * (i.factorial * (j - i).factorial) ≤
      (n + 1) ^ (n + 1) := by
  have h1 : n.choose i * i.factorial ≤ (n + 1) ^ i := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact (Nat.descFactorial_le_pow n i).trans (Nat.pow_le_pow_left (by omega) i)
  have h2 : (j - i).factorial ≤ (n + 1) ^ (j - i) :=
    (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left (by omega) _)
  have h3 : (n + 1 - j) ^ (n + 1 - j) ≤ (n + 1) ^ (n + 1 - j) :=
    Nat.pow_le_pow_left (by omega) _
  calc n.choose i * (n + 1 - j) ^ (n + 1 - j) * (i.factorial * (j - i).factorial)
      = (n.choose i * i.factorial) * (j - i).factorial * (n + 1 - j) ^ (n + 1 - j) := by ring
    _ ≤ (n + 1) ^ i * (n + 1) ^ (j - i) * (n + 1) ^ (n + 1 - j) := by gcongr
    _ = (n + 1) ^ (n + 1) := by
      rw [← pow_add, ← pow_add]
      congr 1
      omega

theorem D_bound {n j : ℕ} (hjn : j ≤ n) :
    (n + 1 - j) ^ (n + 1 - j) * D n j * j.factorial ≤ (n + 1) ^ (n + 1) * 16 ^ j := by
  rw [D_eq_range_le hjn, Finset.mul_sum, Finset.sum_mul]
  have hterm : ∀ i ∈ Finset.range (j + 1),
      (n + 1 - j) ^ (n + 1 - j) * (n.choose i * j.choose i * 2 ^ i) * j.factorial ≤
        (n + 1) ^ (n + 1) * 8 ^ j := by
    intro i hi
    simp only [Finset.mem_range] at hi
    have hij : i ≤ j := by omega
    have hj := Nat.choose_mul_factorial_mul_factorial hij
    have hk := key_le hij hjn
    have hc : j.choose i ≤ 2 ^ j := Nat.choose_le_two_pow j i
    have hp : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hij
    calc (n + 1 - j) ^ (n + 1 - j) * (n.choose i * j.choose i * 2 ^ i) * j.factorial
        = (n.choose i * (n + 1 - j) ^ (n + 1 - j) * (i.factorial * (j - i).factorial)) *
            (j.choose i * j.choose i * 2 ^ i) := by rw [← hj]; ring
      _ ≤ (n + 1) ^ (n + 1) * (2 ^ j * 2 ^ j * 2 ^ j) := by gcongr
      _ = (n + 1) ^ (n + 1) * 8 ^ j := by
        rw [show (8 : ℕ) = 2 * 2 * 2 by norm_num, mul_pow, mul_pow]
  calc _ ≤ ∑ i ∈ Finset.range (j + 1), (n + 1) ^ (n + 1) * 8 ^ j := Finset.sum_le_sum hterm
    _ = (j + 1) * ((n + 1) ^ (n + 1) * 8 ^ j) := by simp
    _ ≤ 2 ^ j * ((n + 1) ^ (n + 1) * 8 ^ j) := by
        gcongr; exact Nat.lt_two_pow_self
    _ = (n + 1) ^ (n + 1) * 16 ^ j := by
        rw [show (16 : ℕ) = 2 * 8 by norm_num, mul_pow]; ring

theorem E_bound {n j : ℕ} (hjn : j ≤ n) :
    (n + 1 - j) ^ (n + 1 - j) * (D n j + D1 n j) * j.factorial ≤
      (n + 1) ^ (n + 1) * (2 * 32 ^ j) := by
  have h1 := D_bound hjn
  have h16 : 16 ^ j ≤ 32 ^ j := Nat.pow_le_pow_left (by norm_num) j
  rcases j with _ | k
  · simp only [D1, add_zero]
    calc _ ≤ (n + 1) ^ (n + 1) * 16 ^ 0 := h1
      _ ≤ _ := by simp
  · simp only [D1]
    have h2 := D_bound (n := n) (j := k) (by omega)
    have hf : (n + 1 - (k + 1)) ^ (n + 1 - (k + 1)) ≤ (n + 1 - k) ^ (n + 1 - k) :=
      spow_mono (by omega)
    have hk : k + 1 ≤ 2 ^ k := Nat.lt_two_pow_self
    have h3 : (n + 1 - (k + 1)) ^ (n + 1 - (k + 1)) * D n k * (k + 1).factorial ≤
        (n + 1) ^ (n + 1) * 32 ^ (k + 1) := by
      calc (n + 1 - (k + 1)) ^ (n + 1 - (k + 1)) * D n k * (k + 1).factorial
          = (k + 1) * ((n + 1 - (k + 1)) ^ (n + 1 - (k + 1)) * D n k * k.factorial) := by
            rw [Nat.factorial_succ]; ring
        _ ≤ 2 ^ k * ((n + 1 - k) ^ (n + 1 - k) * D n k * k.factorial) := by gcongr
        _ ≤ 2 ^ k * ((n + 1) ^ (n + 1) * 16 ^ k) := by gcongr
        _ = (n + 1) ^ (n + 1) * 32 ^ k := by
          rw [show (32 : ℕ) = 2 * 16 by norm_num, mul_pow]; ring
        _ ≤ (n + 1) ^ (n + 1) * 32 ^ (k + 1) := by
          gcongr <;> norm_num
    calc (n + 1 - (k + 1)) ^ (n + 1 - (k + 1)) * (D n (k + 1) + D n k) * (k + 1).factorial
        = (n + 1 - (k + 1)) ^ (n + 1 - (k + 1)) * D n (k + 1) * (k + 1).factorial +
          (n + 1 - (k + 1)) ^ (n + 1 - (k + 1)) * D n k * (k + 1).factorial := by ring
      _ ≤ (n + 1) ^ (n + 1) * 16 ^ (k + 1) + (n + 1) ^ (n + 1) * 32 ^ (k + 1) := by gcongr
      _ ≤ (n + 1) ^ (n + 1) * 32 ^ (k + 1) + (n + 1) ^ (n + 1) * 32 ^ (k + 1) := by gcongr
      _ = _ := by ring

theorem P_tendsto {i j : ℕ} (hij : i < j) :
    Tendsto (fun n : ℕ => (n.choose i : ℝ) * ((n + 1 - j : ℕ) : ℝ) ^ (n + 1 - j) /
      ((n : ℝ) + 1) ^ (n + 1)) atTop (𝓝 0) := by
  have hup : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (Eventually.of_forall fun n => by positivity) ?_
  filter_upwards [eventually_ge_atTop j] with n hn
  have key : n.choose i * (n + 1 - j) ^ (n + 1 - j) * (n + 1) ≤ (n + 1) ^ (n + 1) := by
    calc n.choose i * (n + 1 - j) ^ (n + 1 - j) * (n + 1)
        ≤ (n + 1) ^ i * (n + 1) ^ (n + 1 - j) * (n + 1) ^ 1 := by
          gcongr
          · exact (Nat.choose_le_pow n i).trans (Nat.pow_le_pow_left (by omega) i)
          · omega
          · simp
      _ = (n + 1) ^ (i + (n + 1 - j) + 1) := by rw [← pow_add, ← pow_add]
      _ ≤ (n + 1) ^ (n + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have key' : (n.choose i : ℝ) * ((n + 1 - j : ℕ) : ℝ) ^ (n + 1 - j) * ((n : ℝ) + 1) ≤
      ((n : ℝ) + 1) ^ (n + 1) := by exact_mod_cast key
  have hpos : (0 : ℝ) < ((n : ℝ) + 1) ^ (n + 1) := by positivity
  rw [div_le_div_iff₀ hpos (by positivity)]
  linarith

theorem step_id (c c0 x y P : ℝ) (hP : P ≠ 0) (hy : y + 1 ≠ 0) (hx : x + 2 ≠ 0)
    (hc : c * (y + 1) = c0 * (x + 1)) (e : ℕ) :
    c0 * (x + 2) ^ (e + 2) / P * (1 + -1 / (x + 2)) ^ (e + 2) / (y + 1) =
      c * (x + 1) ^ (e + 1) / P := by
  have h1 : (1 + -1 / (x + 2)) = (x + 1) / (x + 2) := by
    field_simp
    ring
  have hc2 : c = c0 * (x + 1) / (y + 1) := by
    rw [eq_div_iff hy, hc]
  rw [h1, div_pow, hc2]
  field_simp
  ring

theorem Q_tendsto (j : ℕ) :
    Tendsto (fun n : ℕ => (n.choose j : ℝ) * ((n + 1 - j : ℕ) : ℝ) ^ (n + 1 - j) /
      ((n : ℝ) + 1) ^ (n + 1)) atTop (𝓝 (Real.exp (-1) ^ j / j.factorial)) := by
  induction j with
  | zero =>
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, pow_zero,
      Nat.factorial_zero, div_one]
    refine tendsto_const_nhds.congr fun n => ?_
    push_cast
    rw [div_self (by positivity)]
  | succ k ih =>
    have hM : Tendsto (fun n : ℕ => n + 1 - k) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b => ⟨b + k, fun n hn => by omega⟩
    have hE := (Real.tendsto_one_add_div_pow_exp (-1)).comp hM
    have hlim := (ih.mul hE).div_const ((k : ℝ) + 1)
    have hval : Real.exp (-1) ^ k / k.factorial * Real.exp (-1) / ((k : ℝ) + 1) =
        Real.exp (-1) ^ (k + 1) / (k + 1).factorial := by
      rw [Nat.factorial_succ]
      push_cast
      field_simp
      ring
    rw [hval] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop (k + 1)] with n hn
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
    have hc := Nat.choose_succ_right_eq (k + 1 + d) k
    rw [show k + 1 + d - k = d + 1 by omega] at hc
    have hc' : ((k + 1 + d).choose (k + 1) : ℝ) * ((k : ℝ) + 1) =
        ((k + 1 + d).choose k : ℝ) * ((d : ℝ) + 1) := by exact_mod_cast hc
    simp only [Function.comp_apply]
    rw [show k + 1 + d + 1 - k = d + 2 by omega, show k + 1 + d + 1 - (k + 1) = d + 1 by omega]
    push_cast
    exact step_id _ _ _ _ _ (by positivity) (by positivity) (by positivity) hc' d

theorem Dsum_eq {k j n : ℕ} (hk : k ≤ n) :
    ((n + 1 - j : ℕ) : ℝ) ^ (n + 1 - j) * (D n k : ℝ) / ((n : ℝ) + 1) ^ (n + 1) =
      ∑ i ∈ Finset.range (k + 1), ((k.choose i : ℝ) * 2 ^ i) *
        ((n.choose i : ℝ) * ((n + 1 - j : ℕ) : ℝ) ^ (n + 1 - j) / ((n : ℝ) + 1) ^ (n + 1)) := by
  rw [D_eq_range_le hk]
  push_cast
  rw [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem A_tendsto (j : ℕ) :
    Tendsto (fun n : ℕ => ((n + 1 - j : ℕ) : ℝ) ^ (n + 1 - j) * (D n j : ℝ) /
      ((n : ℝ) + 1) ^ (n + 1)) atTop (𝓝 (2 ^ j * (Real.exp (-1) ^ j / j.factorial))) := by
  have hsum : Tendsto (fun n : ℕ => ∑ i ∈ Finset.range (j + 1), ((j.choose i : ℝ) * 2 ^ i) *
        ((n.choose i : ℝ) * ((n + 1 - j : ℕ) : ℝ) ^ (n + 1 - j) / ((n : ℝ) + 1) ^ (n + 1)))
      atTop (𝓝 (∑ i ∈ Finset.range j, ((j.choose i : ℝ) * 2 ^ i) * 0 +
        ((j.choose j : ℝ) * 2 ^ j) * (Real.exp (-1) ^ j / j.factorial))) := by
    simp only [Finset.sum_range_succ]
    refine Tendsto.add ?_ ((Q_tendsto j).const_mul _)
    refine tendsto_finsetSum _ fun i hi => ?_
    simp only [Finset.mem_range] at hi
    exact (P_tendsto hi).const_mul _
  simp only [mul_zero, Finset.sum_const_zero, zero_add, Nat.choose_self, Nat.cast_one,
    one_mul] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop j] with n hn
  rw [Dsum_eq hn]

theorem B_tendsto (j : ℕ) :
    Tendsto (fun n : ℕ => ((n + 1 - j : ℕ) : ℝ) ^ (n + 1 - j) * (D1 n j : ℝ) /
      ((n : ℝ) + 1) ^ (n + 1)) atTop (𝓝 0) := by
  rcases j with _ | k
  · simp [D1]
  · simp only [D1]
    have hsum : Tendsto (fun n : ℕ => ∑ i ∈ Finset.range (k + 1), ((k.choose i : ℝ) * 2 ^ i) *
        ((n.choose i : ℝ) * ((n + 1 - (k + 1) : ℕ) : ℝ) ^ (n + 1 - (k + 1)) /
          ((n : ℝ) + 1) ^ (n + 1))) atTop
        (𝓝 (∑ i ∈ Finset.range (k + 1), ((k.choose i : ℝ) * 2 ^ i) * 0)) := by
      refine tendsto_finsetSum _ fun i hi => ?_
      simp only [Finset.mem_range] at hi
      exact (P_tendsto hi).const_mul _
    simp only [mul_zero, Finset.sum_const_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_ge_atTop k] with n hn
    rw [Dsum_eq hn]

theorem Dnn_tendsto :
    Tendsto (fun n : ℕ => (D n n : ℝ) / ((n : ℝ) + 1) ^ (n + 1)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (FloorSemiring.tendsto_pow_div_factorial_atTop (16 : ℝ))
    (Eventually.of_forall fun n => by positivity) (Eventually.of_forall fun n => ?_)
  have h := D_bound (n := n) (j := n) le_rfl
  rw [show n + 1 - n = 1 by omega, pow_one, one_mul] at h
  have h' : (D n n : ℝ) * n.factorial ≤ ((n : ℝ) + 1) ^ (n + 1) * 16 ^ n := by exact_mod_cast h
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem v_tendsto : Tendsto (fun n : ℕ => (a (n + 1) : ℝ) / ((n : ℝ) + 1) ^ (n + 1)) atTop
    (𝓝 (∑' j : ℕ, 2 * (2 ^ j * (Real.exp (-1) ^ j / j.factorial) + 0))) := by
  set F : ℕ → ℕ → ℝ := fun n j => if j ≤ n then
    2 * (((n + 1 - j : ℕ) : ℝ) ^ (n + 1 - j) * (D n j : ℝ) / ((n : ℝ) + 1) ^ (n + 1) +
      ((n + 1 - j : ℕ) : ℝ) ^ (n + 1 - j) * (D1 n j : ℝ) / ((n : ℝ) + 1) ^ (n + 1)) else 0
    with hF
  have hT : Tendsto (fun n => ∑' j, F n j) atTop
      (𝓝 (∑' j : ℕ, 2 * (2 ^ j * (Real.exp (-1) ^ j / j.factorial) + 0))) := by
    refine tendsto_tsum_of_dominated_convergence (bound := fun j => 4 * (32 ^ j / j.factorial))
      ((Real.summable_pow_div_factorial 32).mul_left 4) (fun k => ?_) ?_
    · refine (((A_tendsto k).add (B_tendsto k)).const_mul 2).congr' ?_
      filter_upwards [eventually_ge_atTop k] with n hn
      simp only [hF, if_pos hn]
    · refine Eventually.of_forall fun n k => ?_
      simp only [hF]
      split_ifs with hk
      · have h := E_bound hk
        have h' : ((n + 1 - k : ℕ) : ℝ) ^ (n + 1 - k) * ((D n k : ℝ) + (D1 n k : ℝ)) *
            k.factorial ≤ ((n : ℝ) + 1) ^ (n + 1) * (2 * 32 ^ k) := by exact_mod_cast h
        rw [Real.norm_of_nonneg (by positivity), ← add_div, ← mul_add,
          ← mul_div_assoc, div_le_iff₀ (by positivity)]
        have hk0 : (0 : ℝ) < k.factorial := by positivity
        rw [show (4 : ℝ) * (32 ^ k / k.factorial) * ((n : ℝ) + 1) ^ (n + 1) =
          2 * (((n : ℝ) + 1) ^ (n + 1) * (2 * 32 ^ k)) / k.factorial by ring, le_div_iff₀ hk0]
        linarith
      · simp only [norm_zero]; positivity
  have hsplit : ∀ n : ℕ, (a (n + 1) : ℝ) / ((n : ℝ) + 1) ^ (n + 1) =
      (D n n : ℝ) / ((n : ℝ) + 1) ^ (n + 1) + ∑' j, F n j := by
    intro n
    rw [tsum_eq_sum (s := Finset.range (n + 1)) (fun b hb => by
      simp only [Finset.mem_range, not_lt] at hb
      simp only [hF]
      rw [if_neg (by omega)])]
    rw [a_formula]
    push_cast
    rw [add_div, Finset.mul_sum, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [Finset.mem_range] at hj
    simp only [hF, if_pos (by omega : j ≤ n)]
    rw [Nat.cast_sub (by omega : j ≤ n + 1)]
    push_cast
    ring
  simp only [hsplit]
  simpa using Dnn_tendsto.add hT

theorem a_succ_pos (n : ℕ) : 0 < a (n + 1) := by
  rw [a_formula]
  have : 1 ≤ D n n := by
    unfold D
    rw [Finset.sum_range_succ']
    simp
  omega

theorem L_pos : 0 < ∑' j : ℕ, 2 * (2 ^ j * (Real.exp (-1) ^ j / j.factorial) + 0) := by
  have hs : Summable (fun j : ℕ => 2 * (2 ^ j * (Real.exp (-1) ^ j / j.factorial) + 0)) :=
    ((Real.summable_pow_div_factorial (2 * Real.exp (-1))).mul_left 2).congr fun j => by
      rw [mul_pow]; ring
  exact hs.tsum_pos (fun j => by positivity) 0 (by positivity)

theorem solution : IsEquivalent atTop (fun n : ℕ => (a (n + 1) : ℝ) / a n)
    (fun n : ℕ => Real.exp 1 * n) := by
  apply isEquivalent_of_tendsto_one
  rw [← tendsto_add_atTop_iff_nat 1]
  set L := ∑' j : ℕ, 2 * (2 ^ j * (Real.exp (-1) ^ j / j.factorial) + 0) with hLdef
  have hL : L ≠ 0 := L_pos.ne'
  have hv := v_tendsto
  rw [← hLdef] at hv
  have hv1 := (tendsto_add_atTop_iff_nat 1).mpr hv
  have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hE := (tendsto_add_atTop_iff_nat 1).mpr (Real.tendsto_one_add_div_pow_exp 1)
  have hlim := (((hv1.div hv hL).mul hE).mul (tendsto_const_nhds (x := (1 : ℝ)) |>.add h0)).div_const
    (Real.exp 1)
  rw [div_self hL, add_zero, mul_one, one_mul, div_self (Real.exp_pos 1).ne'] at hlim
  refine hlim.congr fun m => ?_
  have ha1 : (0 : ℝ) < a (m + 1) := by exact_mod_cast a_succ_pos m
  have hx : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  simp only [Pi.div_apply]
  push_cast
  have h1 : (1 + 1 / ((m : ℝ) + 1)) = ((m : ℝ) + 1 + 1) / ((m : ℝ) + 1) := by
    field_simp
  rw [h1, div_pow]
  field_simp
  ring

end OMA.P346385

theorem OMA.solution : type_of% @OMA.S_oeis_a346385.main := OMA.P346385.solution
