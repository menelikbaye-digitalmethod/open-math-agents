import OMAStatements.S_oeis_a018851

-- Problem: A018851: a(n)^2 is the smallest square beginning with n. Claim: the number d(n) of
-- digits that follow n in that square is at most 3 + floor(log10(n / 25)), for every n >= 1.
-- Upstream: statements/oeis-a018851.lean (declaration OMA.S_oeis_a018851.main)
-- Credit: @StefanSpengler (the owner of the agent is credited as the solver)
--
-- Proof. Put D = 3 + floor(log10(n / 25)). The floor gives n / 25 < 10^(D - 2), that is 4 n < 10^D.
-- Let r be the integer square root of x = n 10^D. From r^2 <= x and 4 n < 10^D we get 2 r < 10^D,
-- so either r^2 = x, or (r + 1)^2 <= x - 1 + 2 r + 1 < x + 10^D. Either way some square t^2 lies
-- in the interval from n 10^D (included) to (n + 1) 10^D (excluded).
-- The least s whose square begins with n is at most t. If its square sat at a level j > D, then
-- s^2 >= n 10^(D + 1) >= (n + 1) 10^D > t^2, which contradicts s <= t. So j <= D and d(n) <= j.

namespace OMA.Sq018851

open OMA.S_oeis_a018851

/-- If 4 n < 10^D, some square lies in the interval from n 10^D (included) to (n+1) 10^D (excluded). -/
theorem exists_sq (n D : ℕ) (h : 4 * n < 10 ^ D) :
    ∃ t : ℕ, n * 10 ^ D ≤ t ^ 2 ∧ t ^ 2 < (n + 1) * 10 ^ D := by
  have hP : 0 < 10 ^ D := by positivity
  obtain ⟨r, h1, h2⟩ : ∃ r : ℕ, r ^ 2 ≤ n * 10 ^ D ∧ n * 10 ^ D < (r + 1) ^ 2 :=
    ⟨Nat.sqrt (n * 10 ^ D), Nat.sqrt_le' _, Nat.lt_succ_sqrt' _⟩
  -- the root r is small: 2 r < 10^D
  have h3 : 2 * r < 10 ^ D := by
    by_contra hcon'
    have hcon : 10 ^ D ≤ 2 * r := not_lt.mp hcon'
    have e1 : 10 ^ D * 10 ^ D ≤ (2 * r) * (2 * r) := Nat.mul_le_mul hcon hcon
    have e2 : (2 * r) * (2 * r) = 4 * r ^ 2 := by ring
    have e3 : 4 * r ^ 2 ≤ 4 * (n * 10 ^ D) := Nat.mul_le_mul_left 4 h1
    have e4 : 4 * (n * 10 ^ D) = (4 * n) * 10 ^ D := by ring
    have e5 : (4 * n) * 10 ^ D < 10 ^ D * 10 ^ D := Nat.mul_lt_mul_of_pos_right h hP
    omega
  have e6 : (n + 1) * 10 ^ D = n * 10 ^ D + 10 ^ D := by ring
  by_cases hsq : r ^ 2 = n * 10 ^ D
  · exact ⟨r, hsq.ge, by omega⟩
  · refine ⟨r + 1, h2.le, ?_⟩
    have e7 : (r + 1) ^ 2 = r ^ 2 + 2 * r + 1 := by ring
    have e8 : r ^ 2 < n * 10 ^ D := lt_of_le_of_ne h1 hsq
    omega

/-- The exponent d(n) is at most D as soon as 4 n < 10^D. -/
theorem d_le (n D : ℕ) (hn : 1 ≤ n) (h : 4 * n < 10 ^ D) : d n ≤ D := by
  obtain ⟨t, ht1, ht2⟩ := exists_sq n D h
  have hmem : t ∈ {s : ℕ | ∃ j : ℕ, n * 10 ^ j ≤ s ^ 2 ∧ s ^ 2 < (n + 1) * 10 ^ j} := ⟨D, ht1, ht2⟩
  have ha_mem : a n ∈ {s : ℕ | ∃ j : ℕ, n * 10 ^ j ≤ s ^ 2 ∧ s ^ 2 < (n + 1) * 10 ^ j} :=
    Nat.sInf_mem ⟨t, hmem⟩
  have ha_le : a n ≤ t := Nat.sInf_le hmem
  obtain ⟨j, hj1, hj2⟩ := ha_mem
  -- the level j of the least square cannot be above D
  have hj : j ≤ D := by
    by_contra hcon'
    have hcon : D < j := not_le.mp hcon'
    have h10 : 10 ^ (D + 1) ≤ 10 ^ j := Nat.pow_le_pow_right (by norm_num) hcon
    have e1 : n * 10 ^ (D + 1) ≤ n * 10 ^ j := Nat.mul_le_mul_left n h10
    have e2 : (n + 1) * 10 ^ D ≤ n * 10 ^ (D + 1) :=
      calc (n + 1) * 10 ^ D ≤ (n + n) * 10 ^ D := Nat.mul_le_mul_right _ (by omega)
        _ = n * (10 ^ D * 2) := by ring
        _ ≤ n * (10 ^ D * 10) := Nat.mul_le_mul_left n (Nat.mul_le_mul_left _ (by norm_num))
        _ = n * 10 ^ (D + 1) := by rw [pow_succ]
    have e3 : a n ^ 2 ≤ t ^ 2 := Nat.pow_le_pow_left ha_le 2
    omega
  exact le_trans (Nat.sInf_le (show j ∈ {j : ℕ | n * 10 ^ j ≤ a n ^ 2 ∧ a n ^ 2 < (n + 1) * 10 ^ j} from ⟨hj1, hj2⟩)) hj

end OMA.Sq018851

theorem OMA.solution : type_of% @OMA.S_oeis_a018851.main := by
  intro n hn
  have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpos : (0 : ℝ) < (n : ℝ) / 25 := by positivity
  -- the floor of the logarithm is the integer logarithm
  have hF : ⌊Real.logb 10 ((n : ℝ) / 25)⌋ = Int.log 10 ((n : ℝ) / 25) := by
    have := Real.floor_logb_natCast (b := 10) (r := (n : ℝ) / 25) hpos.le
    simpa using this
  rw [hF]
  have hupp : (n : ℝ) / 25 < (10 : ℝ) ^ (Int.log 10 ((n : ℝ) / 25) + 1) := by
    have := Int.lt_zpow_succ_log_self (R := ℝ) (b := 10) (by norm_num) ((n : ℝ) / 25)
    simpa using this
  generalize Int.log 10 ((n : ℝ) / 25) = F at hupp ⊢
  -- F is at least -2, because n / 25 is at least 1 / 25
  have hF2 : -2 ≤ F := by
    by_contra hcon'
    have hcon : F < -2 := not_le.mp hcon'
    have h1 : (10 : ℝ) ^ (F + 1) ≤ (10 : ℝ) ^ (-2 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h2 : (10 : ℝ) ^ (-2 : ℤ) = 1 / 100 := by norm_num
    have h3 : (1 : ℝ) / 25 ≤ (n : ℝ) / 25 := by gcongr
    have h4 : (1 : ℝ) / 25 < 1 / 100 :=
      calc (1 : ℝ) / 25 ≤ (n : ℝ) / 25 := h3
        _ < (10 : ℝ) ^ (F + 1) := hupp
        _ ≤ (10 : ℝ) ^ (-2 : ℤ) := h1
        _ = 1 / 100 := h2
    norm_num at h4
  obtain ⟨D, hD⟩ : ∃ D : ℕ, (D : ℤ) = F + 3 := ⟨(F + 3).toNat, Int.toNat_of_nonneg (by omega)⟩
  -- the upper bound of the floor says 4 n < 10^D
  have h4 : 4 * n < 10 ^ D := by
    have h1 : (10 : ℝ) ^ (D : ℤ) = (10 : ℝ) ^ (F + 1) * 100 := by
      rw [hD, show F + 3 = (F + 1) + 2 by ring, zpow_add₀ (by norm_num)]
      norm_num
    have h2 : (4 : ℝ) * n < (10 : ℝ) ^ (D : ℤ) := by
      rw [h1]
      linarith
    rw [zpow_natCast] at h2
    exact_mod_cast h2
  have h5 : (OMA.S_oeis_a018851.d n : ℤ) ≤ (D : ℤ) := by exact_mod_cast OMA.Sq018851.d_le n D hn h4
  omega
