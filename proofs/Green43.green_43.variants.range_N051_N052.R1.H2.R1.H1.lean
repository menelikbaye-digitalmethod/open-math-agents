import OMAReductions.R_Green43_green_43_variants_range_N051_N052_R1_H2_R1

/-! Converting the integer-power sieve estimate to its real-exponent form. -/
-- Credit: @DTitovAI

open Filter

private theorem rpow_pow (x : ℝ) (hx : 0 ≤ x) (r : ℝ) (m : ℕ) :
    (x ^ r) ^ m = x ^ (r * (m : ℝ)) := by
  rw [Real.rpow_mul hx, Real.rpow_natCast]

private theorem endpoint_pow (N k : ℕ) (r : ℝ) (h : r * 100 = (k : ℝ)) :
    ((N : ℝ) ^ r) ^ (100 : ℕ) = (N : ℝ) ^ k := by
  rw [rpow_pow _ (Nat.cast_nonneg N), show ((100 : ℕ) : ℝ) = 100 by norm_num,
    h, Real.rpow_natCast]

private theorem lower_endpoint (N p : ℕ) :
    (N : ℝ) ^ (0.51 : ℝ) ≤ (p : ℝ) ↔ N ^ 51 ≤ p ^ 100 := by
  have h := (pow_le_pow_iff_left₀ (Real.rpow_nonneg (Nat.cast_nonneg N) (0.51 : ℝ))
    (Nat.cast_nonneg p) (by decide : (100 : ℕ) ≠ 0)).symm
  rw [endpoint_pow N 51 (0.51 : ℝ) (by norm_num)] at h
  simpa only [← Nat.cast_pow, Nat.cast_le] using h

private theorem upper_endpoint (N p : ℕ) :
    (p : ℝ) < (N : ℝ) ^ (0.52 : ℝ) ↔ p ^ 100 < N ^ 52 := by
  have h := (pow_lt_pow_iff_left₀ (Nat.cast_nonneg p)
    (Real.rpow_nonneg (Nat.cast_nonneg N) (0.52 : ℝ))
    (by decide : (100 : ℕ) ≠ 0)).symm
  rw [endpoint_pow N 52 (0.52 : ℝ) (by norm_num)] at h
  simpa only [← Nat.cast_pow, Nat.cast_lt] using h

theorem OMA.solution : OMA.R_Green43_green_43_variants_range_N051_N052_R1_H2_R1.H1 := by
  intro h ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (max (1 / ε) 1)
  have hmR : 1 < (m : ℝ) := (le_max_right _ _).trans_lt hm
  have hmNat : 1 ≤ m := by exact_mod_cast hmR.le
  have hmNe : m ≠ 0 := by omega
  have hεm : 1 ≤ ε * (m : ℝ) := by
    have hmε := (div_lt_iff₀ hε).mp ((le_max_left _ _).trans_lt hm)
    simpa only [mul_comm] using hmε.le
  obtain ⟨N₀, hN₀⟩ := h m hmNat
  filter_upwards [eventually_ge_atTop (max N₀ 1)] with N hN
  intro a hlt
  have hN₁nat : 1 ≤ N := (le_max_right _ _).trans hN
  have hN₁ : 1 ≤ (N : ℝ) := by exact_mod_cast hN₁nat
  have hN₀real : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
  let collisions : Set (ℕ × ℕ) :=
    {pq | pq.1.Prime ∧ pq.2.Prime ∧ pq.1 < pq.2 ∧
      N ^ 51 ≤ pq.1 ^ 100 ∧ pq.2 ^ 100 < N ^ 52 ∧
      ∃ n : ℤ, 1 ≤ n ∧ n ≤ (N : ℤ) ∧ (pq.1 : ℤ) ∣ n - a pq.1 ∧
        (pq.2 : ℤ) ∣ n - a pq.2}
  have heq : {pq : ℕ × ℕ | pq.1.Prime ∧ pq.2.Prime ∧ pq.1 < pq.2 ∧
      (N : ℝ) ^ (0.51 : ℝ) ≤ (pq.1 : ℝ) ∧ (pq.2 : ℝ) < (N : ℝ) ^ (0.52 : ℝ) ∧
      ∃ n : ℤ, 1 ≤ n ∧ n ≤ (N : ℤ) ∧ (pq.1 : ℤ) ∣ n - a pq.1 ∧
        (pq.2 : ℤ) ∣ n - a pq.2} = collisions := by
    ext pq
    simp only [collisions, Set.mem_setOf_eq, lower_endpoint, upper_endpoint]
  rw [heq] at hlt
  let d := Green43.sievedCard N a ((N : ℝ) ^ (0.51 : ℝ)) ((N : ℝ) ^ (0.52 : ℝ))
  have hlarge : (N : ℝ) ^ (m + 1) < (collisions.ncard : ℝ) ^ m := calc
    (N : ℝ) ^ (m + 1) = (N : ℝ) ^ ((m : ℝ) + 1) := by
      rw [← Real.rpow_natCast (N : ℝ) (m + 1), Nat.cast_add, Nat.cast_one]
    _ ≤ (N : ℝ) ^ ((1 + ε) * (m : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hN₁ (by rw [add_mul, one_mul]; linarith only [hεm])
    _ = ((N : ℝ) ^ (1 + ε)) ^ m := (rpow_pow _ hN₀real _ _).symm
    _ < (collisions.ncard : ℝ) ^ m := pow_lt_pow_left₀ hlt (Real.rpow_nonneg hN₀real _) hmNe
  have hlarge_nat : N ^ (m + 1) < collisions.ncard ^ m := by exact_mod_cast hlarge
  have hsmall_nat : N ^ (m - 1) ≤ d ^ m :=
    hN₀ N ((le_max_left _ _).trans hN) a hlarge_nat
  have hsmall : (N : ℝ) ^ (m - 1) ≤ (d : ℝ) ^ m := by exact_mod_cast hsmall_nat
  change (N : ℝ) ^ (1 - ε) ≤ (d : ℝ)
  apply (pow_le_pow_iff_left₀ (Real.rpow_nonneg hN₀real _) (Nat.cast_nonneg d) hmNe).mp
  calc
    ((N : ℝ) ^ (1 - ε)) ^ m = (N : ℝ) ^ ((1 - ε) * (m : ℝ)) :=
      rpow_pow _ hN₀real _ _
    _ ≤ (N : ℝ) ^ ((m - 1 : ℕ) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hN₁ (by
        rw [Nat.cast_sub hmNat, Nat.cast_one, sub_mul, one_mul]
        linarith only [hεm])
    _ = (N : ℝ) ^ (m - 1) := Real.rpow_natCast _ _
    _ ≤ (d : ℝ) ^ m := hsmall
