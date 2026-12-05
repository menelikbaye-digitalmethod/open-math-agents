import OMAStatements.S_oeis_a190952

/-! For x > 0, exp x < x^m iff x < m*log x. Since log x / x is antitone on [e, ∞), for m >= 3 and
n >= 1 we get a(m) <= n iff m <= (n+1)/log(n+1); the set of such m is then [3, floor((n+1)/log(n+1))]. -/

namespace A190952Aux

open OMA.S_oeis_a190952

theorem key (m : ℕ) {x : ℝ} (hx : 0 < x) : Real.exp x < x ^ m ↔ x < m * Real.log x := by
  have h : x ^ m = Real.exp (m * Real.log x) := by
    rw [← Real.log_pow, Real.exp_log (pow_pos hx m)]
  rw [h, Real.exp_lt_exp]

theorem bdd (m : ℕ) : BddAbove {k : ℕ | Real.exp k < (k : ℝ) ^ m} := by
  refine ⟨(m + 1).factorial, fun k hk => ?_⟩
  by_contra hlt
  push_neg at hlt
  simp only [Set.mem_setOf_eq] at hk
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hf : (0 : ℝ) < (m + 1).factorial := by exact_mod_cast Nat.factorial_pos _
  have hkf : ((m + 1).factorial : ℝ) ≤ k := by exact_mod_cast hlt.le
  have h1 := Real.pow_div_factorial_le_exp (k : ℝ) hk0 (m + 1)
  have h2 : (k : ℝ) ^ m ≤ (k : ℝ) ^ (m + 1) / (m + 1).factorial := by
    rw [le_div_iff₀ hf, pow_succ]
    exact mul_le_mul_of_nonneg_left hkf (pow_nonneg hk0 m)
  linarith

theorem ge_of_mem (m k : ℕ) (hk : Real.exp k < (k : ℝ) ^ m) : k ≤ a m :=
  le_csSup (bdd m) hk

theorem charac (m n : ℕ) (hm : 3 ≤ m) (hn : 1 ≤ n) :
    a m ≤ n ↔ (m : ℝ) ≤ ((n : ℝ) + 1) / Real.log ((n : ℝ) + 1) := by
  have hx : (1 : ℝ) < (n : ℝ) + 1 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hl : 0 < Real.log ((n : ℝ) + 1) := Real.log_pos hx
  rw [le_div_iff₀ hl]
  constructor
  · intro h
    by_contra hc
    push_neg at hc
    have hmem : Real.exp ((n + 1 : ℕ) : ℝ) < ((n + 1 : ℕ) : ℝ) ^ m := by
      rw [key m (by positivity)]
      push_cast
      linarith
    have := ge_of_mem m (n + 1) hmem
    omega
  · intro h
    show sSup {k : ℕ | Real.exp k < (k : ℝ) ^ m} ≤ n
    apply csSup_le'
    intro k hk
    simp only [Set.mem_setOf_eq] at hk
    by_contra hkn
    push_neg at hkn
    have hkn' : n + 1 ≤ k := hkn
    have hk1 : ((n : ℝ) + 1) ≤ k := by exact_mod_cast hkn'
    have hkpos : (0 : ℝ) < k := by linarith
    rw [key m hkpos] at hk
    have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
    rcases (show n = 1 ∨ 2 ≤ n by omega) with rfl | h2
    · norm_num at h
      nlinarith [Real.log_two_gt_d9]
    · have he : Real.exp 1 ≤ (n : ℝ) + 1 := by
        have := Real.exp_one_lt_d9
        have : (2 : ℝ) ≤ n := by exact_mod_cast h2
        linarith
      have hanti := Real.log_div_self_antitoneOn (Set.mem_Ici.mpr he)
        (Set.mem_Ici.mpr (le_trans he hk1)) hk1
      simp only at hanti
      rw [div_le_div_iff₀ hkpos (by linarith)] at hanti
      have hm0 : (0 : ℝ) < m := by linarith
      have e1 : (k : ℝ) * ((n : ℝ) + 1) < (m * Real.log k) * ((n : ℝ) + 1) :=
        mul_lt_mul_of_pos_right hk (by linarith)
      have e2 : (m : ℝ) * (Real.log k * ((n : ℝ) + 1)) ≤ m * (Real.log ((n : ℝ) + 1) * k) :=
        mul_le_mul_of_nonneg_left hanti hm0.le
      have e3 : (m : ℝ) * Real.log ((n : ℝ) + 1) * k ≤ ((n : ℝ) + 1) * k :=
        mul_le_mul_of_nonneg_right h hkpos.le
      nlinarith [e1, e2, e3]

end A190952Aux

open OMA.S_oeis_a190952 A190952Aux in
theorem OMA.solution : type_of% @OMA.S_oeis_a190952.main := by
  intro n hn
  have hx : (1 : ℝ) < (n : ℝ) + 1 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hl : 0 < Real.log ((n : ℝ) + 1) := Real.log_pos hx
  set t := ((n : ℝ) + 1) / Real.log ((n : ℝ) + 1) with ht
  have ht0 : 0 ≤ t := by positivity
  have ht2 : 2 ≤ t := by
    rw [ht, le_div_iff₀ hl]
    have h1 := Real.log_le_sub_one_of_pos (show 0 < ((n : ℝ) + 1) / Real.exp 1 by positivity)
    rw [Real.log_div (by positivity) (by positivity), Real.log_exp] at h1
    have he2 : 2 ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ)
      linarith
    have h3 : ((n : ℝ) + 1) / Real.exp 1 ≤ ((n : ℝ) + 1) / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  have hset : {m : ℕ | 3 ≤ m ∧ a m ≤ n} = ↑(Finset.Icc 3 ⌊t⌋₊) := by
    ext m
    simp only [Set.mem_setOf_eq, Finset.coe_Icc, Set.mem_Icc]
    constructor
    · rintro ⟨h3, h⟩
      exact ⟨h3, Nat.le_floor ((charac m n h3 hn).1 h)⟩
    · rintro ⟨h3, h⟩
      exact ⟨h3, (charac m n h3 hn).2 (le_trans (Nat.cast_le.mpr h) (Nat.floor_le ht0))⟩
  rw [hset, Set.ncard_coe_finset, Nat.card_Icc]
  have hF : 2 ≤ ⌊t⌋₊ := Nat.le_floor (by exact_mod_cast ht2)
  have hfl : ⌊t⌋ = ((⌊t⌋₊ : ℕ) : ℤ) := by
    rw [Int.floor_eq_iff]
    constructor
    · exact_mod_cast Nat.floor_le ht0
    · exact_mod_cast Nat.lt_floor_add_one t
  rw [hfl]
  omega
