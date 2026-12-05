import OMAStatements.S_oeis_a319515

namespace A319515

open Filter

/-- `S n = 1^1 + 2^2 + ... + n^n`. -/
def S (n : ℕ) : ℕ := ∑ k ∈ Finset.Icc 1 n, k ^ k

theorem S_succ (n : ℕ) : S (n + 1) = S n + (n + 1) ^ (n + 1) := by
  unfold S
  rw [Finset.sum_Icc_succ_top (by omega)]

theorem S_le (n : ℕ) (hn : 1 ≤ n) : S n ≤ 2 * n ^ n := by
  induction n, hn using Nat.le_induction with
  | base => simp [S]
  | succ k hk ih =>
    rw [S_succ]
    have h1 : k ^ k ≤ (k + 1) ^ k := Nat.pow_le_pow_left (by omega) k
    have h2 : (k + 1) ^ (k + 1) = (k + 1) ^ k * (k + 1) := pow_succ _ _
    have h3 : (k + 1) ^ k * 2 ≤ (k + 1) ^ k * (k + 1) := Nat.mul_le_mul_left _ (by omega)
    omega

theorem S_lt (m : ℕ) (hm : 1 ≤ m) : S m < (m + 1) ^ (m + 1) := by
  have h := S_le m hm
  have h1 : m ^ m < (m + 1) ^ m := Nat.pow_lt_pow_left (by omega) (by omega)
  have h2 : (m + 1) ^ (m + 1) = (m + 1) ^ m * (m + 1) := pow_succ _ _
  have h3 : (m + 1) ^ m * 2 ≤ (m + 1) ^ m * (m + 1) := Nat.mul_le_mul_left _ (by omega)
  omega

theorem S_ge (m : ℕ) (hm : 1 ≤ m) : m ^ m ≤ S m := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  rw [S_succ]
  exact Nat.le_add_left _ _

theorem S_mul_le (j : ℕ) (hj : 1 ≤ j) :
    S (j + 1) * (j + 1) ≤ (j + 3) * (j + 1) ^ (j + 1) := by
  rw [S_succ]
  have h := S_le j hj
  have h1 : j ^ j ≤ (j + 1) ^ j := Nat.pow_le_pow_left (by omega) j
  have h2 : (j + 1) ^ (j + 1) = (j + 1) ^ j * (j + 1) := pow_succ _ _
  have h3 : S j ≤ 2 * (j + 1) ^ j := by omega
  calc (S j + (j + 1) ^ (j + 1)) * (j + 1)
      ≤ (2 * (j + 1) ^ j + (j + 1) ^ (j + 1)) * (j + 1) :=
        Nat.mul_le_mul_right _ (Nat.add_le_add_right h3 _)
    _ = (j + 3) * (j + 1) ^ (j + 1) := by rw [h2]; ring

theorem a_eq (m : ℕ) (hm : 1 ≤ m) :
    OMA.S_oeis_a319515.a (m + 1) = (m + 1) ^ (m + 1) / S m := by
  unfold OMA.S_oeis_a319515.a
  have h1 : m + 1 ≠ 1 := by omega
  have h2 : ∑ k ∈ Finset.Icc 1 (m + 1), k ^ k = S m + (m + 1) ^ (m + 1) := S_succ m
  rw [if_neg h1, h2, Nat.add_mod_right, Nat.mod_eq_of_lt (S_lt m hm)]

theorem bounds (j : ℕ) (hj : 1 ≤ j) :
    (1 + 1 / ((j : ℝ) + 1)) ^ (j + 1) * (((j : ℝ) + 1) / ((j : ℝ) + 3)) - 1 / ((j : ℝ) + 2)
      ≤ (OMA.S_oeis_a319515.a (j + 2) : ℝ) / ((j : ℝ) + 2) ∧
    (OMA.S_oeis_a319515.a (j + 2) : ℝ) / ((j : ℝ) + 2) ≤ (1 + 1 / ((j : ℝ) + 1)) ^ (j + 1) := by
  have ha : OMA.S_oeis_a319515.a (j + 2) = (j + 2) ^ (j + 2) / S (j + 1) :=
    a_eq (j + 1) (by omega)
  have h3 : (j + 1) ^ (j + 1) ≤ S (j + 1) := S_ge (j + 1) (by omega)
  have hB0 : 0 < S (j + 1) := lt_of_lt_of_le (by positivity) h3
  have h1 : OMA.S_oeis_a319515.a (j + 2) * S (j + 1) ≤ (j + 2) ^ (j + 2) := by
    rw [ha]
    exact Nat.div_mul_le_self _ _
  have h2 : (j + 2) ^ (j + 2)
      < OMA.S_oeis_a319515.a (j + 2) * S (j + 1) + S (j + 1) := by
    rw [ha]
    exact Nat.lt_div_mul_add hB0
  have h4 : S (j + 1) * (j + 1) ≤ (j + 3) * (j + 1) ^ (j + 1) := S_mul_le j hj
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = (OMA.S_oeis_a319515.a (j + 2) : ℝ) := ⟨_, rfl⟩
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = (S (j + 1) : ℝ) := ⟨_, rfl⟩
  have r1 : q * B ≤ ((j : ℝ) + 2) ^ (j + 2) := by
    have := (Nat.cast_le (α := ℝ)).mpr h1
    push_cast at this
    rw [hq, hBdef]
    exact this
  have r2 : ((j : ℝ) + 2) ^ (j + 2) < q * B + B := by
    have := (Nat.cast_lt (α := ℝ)).mpr h2
    push_cast at this
    rw [hq, hBdef]
    exact this
  have r3 : ((j : ℝ) + 1) ^ (j + 1) ≤ B := by
    have := (Nat.cast_le (α := ℝ)).mpr h3
    push_cast at this
    rw [hBdef]
    exact this
  have r4 : B * ((j : ℝ) + 1) ≤ ((j : ℝ) + 3) * ((j : ℝ) + 1) ^ (j + 1) := by
    have := (Nat.cast_le (α := ℝ)).mpr h4
    push_cast at this
    rw [hBdef]
    exact this
  rw [← hq]
  have hj0 : (0:ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
  have hq0 : 0 ≤ q := by rw [hq]; exact Nat.cast_nonneg _
  have hM1 : (0:ℝ) < (j : ℝ) + 1 := by linarith
  have hM2 : (0:ℝ) < (j : ℝ) + 2 := by linarith
  have hM3 : (0:ℝ) < (j : ℝ) + 3 := by linarith
  have hY : (0:ℝ) < ((j : ℝ) + 1) ^ (j + 1) := by positivity
  have hX : (0:ℝ) < ((j : ℝ) + 2) ^ (j + 1) := by positivity
  have hB : 0 < B := lt_of_lt_of_le hY r3
  have hpow : ((j : ℝ) + 2) ^ (j + 2) = ((j : ℝ) + 2) ^ (j + 1) * ((j : ℝ) + 2) := pow_succ _ _
  have e : (1 + 1 / ((j : ℝ) + 1)) = ((j : ℝ) + 2) / ((j : ℝ) + 1) := by
    field_simp
    ring
  rw [e, div_pow]
  constructor
  · -- lower bound
    have key : ((j : ℝ) + 2) ^ (j + 1) / ((j : ℝ) + 1) ^ (j + 1) * (((j : ℝ) + 1) / ((j : ℝ) + 3))
        ≤ (q + 1) / ((j : ℝ) + 2) := by
      rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) hM2]
      -- X (j+1) (j+2) ≤ (q+1) (Y (j+3))
      have a1 : ((j : ℝ) + 2) ^ (j + 2) * ((j : ℝ) + 1) ≤ (q * B + B) * ((j : ℝ) + 1) :=
        mul_le_mul_of_nonneg_right r2.le hM1.le
      have a2 : (q + 1) * (B * ((j : ℝ) + 1))
          ≤ (q + 1) * (((j : ℝ) + 3) * ((j : ℝ) + 1) ^ (j + 1)) :=
        mul_le_mul_of_nonneg_left r4 (by linarith)
      rw [hpow] at a1
      linarith
    have e2 : (q + 1) / ((j : ℝ) + 2) = q / ((j : ℝ) + 2) + 1 / ((j : ℝ) + 2) := by ring
    linarith
  · -- upper bound
    rw [div_le_div_iff₀ hM2 hY]
    have a1 : q * ((j : ℝ) + 1) ^ (j + 1) ≤ q * B := mul_le_mul_of_nonneg_left r3 hq0
    rw [hpow] at r1
    linarith

theorem upper_tendsto :
    Tendsto (fun j : ℕ => (1 + 1 / ((j : ℝ) + 1)) ^ (j + 1)) atTop (nhds (Real.exp 1)) := by
  have h := (Real.tendsto_one_add_div_pow_exp 1).comp (tendsto_add_atTop_nat 1)
  refine h.congr (fun j => ?_)
  simp

theorem ratio_tendsto :
    Tendsto (fun j : ℕ => ((j : ℝ) + 1) / ((j : ℝ) + 3)) atTop (nhds 1) := by
  have h : Tendsto (fun j : ℕ => (1:ℝ) - 2 / ((j : ℝ) + 3)) atTop (nhds (1 - 0)) := by
    apply Tendsto.const_sub
    have h0 := (tendsto_const_div_atTop_nhds_zero_nat (2:ℝ)).comp (tendsto_add_atTop_nat 3)
    refine h0.congr (fun j => ?_)
    simp
  rw [sub_zero] at h
  refine h.congr (fun j => ?_)
  have hpos : (0:ℝ) < (j : ℝ) + 3 := by positivity
  field_simp
  ring

theorem inv_tendsto :
    Tendsto (fun j : ℕ => (1:ℝ) / ((j : ℝ) + 2)) atTop (nhds 0) := by
  have h0 := (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).comp (tendsto_add_atTop_nat 2)
  refine h0.congr (fun j => ?_)
  simp

end A319515

theorem OMA.solution : type_of% @OMA.S_oeis_a319515.main := by
  rw [← Filter.tendsto_add_atTop_iff_nat 2]
  have hl : Filter.Tendsto (fun j : ℕ =>
      (1 + 1 / ((j : ℝ) + 1)) ^ (j + 1) * (((j : ℝ) + 1) / ((j : ℝ) + 3)) - 1 / ((j : ℝ) + 2))
      Filter.atTop (nhds (Real.exp 1)) := by
    have h := (A319515.upper_tendsto.mul A319515.ratio_tendsto).sub A319515.inv_tendsto
    rw [mul_one, sub_zero] at h
    exact h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl A319515.upper_tendsto ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with j hj
    have h := (A319515.bounds j hj).1
    push_cast
    exact h
  · filter_upwards [Filter.eventually_ge_atTop 1] with j hj
    have h := (A319515.bounds j hj).2
    push_cast
    exact h
