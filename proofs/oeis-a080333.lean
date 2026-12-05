import OMAStatements.S_oeis_a080333
import Mathlib

namespace A080333Proof

open OMA.S_oeis_a080333 Finset Filter

theorem geom3 (m : ℕ) : ∑ j ∈ range m, 3 ^ j = (3 ^ m - 1) / 2 := by
  rw [Nat.geomSum_eq (show 2 ≤ 3 by norm_num)]

theorem f_eq (n k : ℕ) (hk : k ∈ Icc 1 n) :
    A080278 k = ∑ j ∈ range (n + 1), if 3 ^ j ∣ k then 3 ^ j else 0 := by
  have hk1 : 1 ≤ k ∧ k ≤ n := mem_Icc.mp hk
  have hk0 : k ≠ 0 := by omega
  unfold A080278
  rw [← sum_filter]
  have hfilt : (range (n + 1)).filter (fun j => 3 ^ j ∣ k)
      = range (padicValNat 3 k + 1) := by
    ext j
    simp only [mem_filter, mem_range, padicValNat_dvd_iff_le hk0, Nat.lt_succ_iff]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨?_, h⟩
      have h1 : 3 ^ j ∣ k := (padicValNat_dvd_iff_le hk0).mpr h
      have h2 : 3 ^ j ≤ k := Nat.le_of_dvd (by omega) h1
      have h3 : j < 3 ^ j := Nat.lt_pow_self (by norm_num)
      omega
  rw [hfilt, geom3]

theorem a_eq (n : ℕ) : a n = ∑ j ∈ range (n + 1), 3 ^ j * (n / 3 ^ j) := by
  unfold a
  rw [sum_congr rfl (f_eq n), sum_comm]
  refine sum_congr rfl ?_
  intro j _
  rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
  congr 1
  have : Icc 1 n = Ioc 0 n := by
    ext x; simp only [mem_Icc, mem_Ioc]; omega
  rw [this, Nat.Ioc_filter_dvd_card_eq_div]

theorem a_eq' (n : ℕ) :
    a n = ∑ j ∈ range (Nat.log 3 n + 1), 3 ^ j * (n / 3 ^ j) := by
  rw [a_eq]
  symm
  apply sum_subset
  · intro j hj
    have := Nat.log_le_self 3 n
    simp only [mem_range] at hj ⊢
    omega
  · intro j _ hj
    simp only [mem_range, not_lt] at hj
    have : n < 3 ^ j := Nat.lt_pow_of_log_lt (by norm_num) (by omega)
    rw [Nat.div_eq_of_lt this, mul_zero]

theorem upper (n : ℕ) : a n ≤ (Nat.log 3 n + 1) * n := by
  rw [a_eq']
  have := sum_le_card_nsmul (range (Nat.log 3 n + 1))
    (fun j => 3 ^ j * (n / 3 ^ j)) n (fun j _ => Nat.mul_div_le n (3 ^ j))
  simpa using this

theorem lower (n : ℕ) (hn : n ≠ 0) : (Nat.log 3 n + 1) * n ≤ a n + 2 * n := by
  rw [a_eq']
  have h1 : ∀ j ∈ range (Nat.log 3 n + 1), n ≤ 3 ^ j * (n / 3 ^ j) + 3 ^ j := by
    intro j _
    have := Nat.div_add_mod n (3 ^ j)
    have := Nat.mod_lt n (show 3 ^ j > 0 by positivity)
    omega
  have h2 := sum_le_sum h1
  rw [sum_const, card_range, smul_eq_mul, sum_add_distrib,
    geom3] at h2
  have h3 : 3 ^ Nat.log 3 n ≤ n := Nat.pow_log_le_self 3 hn
  have h4 : 3 ^ (Nat.log 3 n + 1) = 3 * 3 ^ Nat.log 3 n := by ring
  omega

theorem main' : Tendsto (fun n : ℕ => (a n : ℝ) / (n * Real.log n / Real.log 3))
    atTop (nhds 1) := by
  have hl3 : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num)
  have hx : Tendsto (fun n : ℕ => Real.log n / Real.log 3) atTop atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const hl3
  have hlo : Tendsto (fun n : ℕ => 1 - 2 / (Real.log n / Real.log 3))
      atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hx.const_div_atTop 2)
  have hhi : Tendsto (fun n : ℕ => 1 + 1 / (Real.log n / Real.log 3))
      atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (hx.const_div_atTop 1)
  have key : ∀ n : ℕ, 2 ≤ n →
      1 - 2 / (Real.log n / Real.log 3) ≤ (a n : ℝ) / (n * Real.log n / Real.log 3) ∧
      (a n : ℝ) / (n * Real.log n / Real.log 3) ≤ 1 + 1 / (Real.log n / Real.log 3) := by
    intro n hn
    have hn0 : n ≠ 0 := by omega
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hlogn : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    set x := Real.log n / Real.log 3 with hxdef
    have hxpos : 0 < x := div_pos hlogn hl3
    have hL1 : (Nat.log 3 n : ℝ) ≤ x := by
      rw [hxdef, le_div_iff₀ hl3, ← Real.log_pow]
      apply Real.log_le_log (by positivity)
      exact_mod_cast Nat.pow_log_le_self 3 hn0
    have hL2 : x ≤ (Nat.log 3 n : ℝ) + 1 := by
      rw [hxdef, div_le_iff₀ hl3]
      have : Real.log ((3 : ℝ) ^ (Nat.log 3 n + 1)) = ((Nat.log 3 n : ℝ) + 1) * Real.log 3 := by
        rw [Real.log_pow]; push_cast; ring
      rw [← this]
      apply Real.log_le_log hnpos
      exact_mod_cast (Nat.lt_pow_succ_log_self (by norm_num) n).le
    have hu : (a n : ℝ) ≤ ((Nat.log 3 n : ℝ) + 1) * n := by exact_mod_cast upper n
    have hlw : ((Nat.log 3 n : ℝ) + 1) * n ≤ (a n : ℝ) + 2 * n := by exact_mod_cast lower n hn0
    have hden : (n : ℝ) * Real.log n / Real.log 3 = n * x := by rw [hxdef]; ring
    rw [hden]
    have hnx : 0 < (n : ℝ) * x := mul_pos hnpos hxpos
    constructor
    · rw [le_div_iff₀ hnx]
      have : (1 - 2 / x) * (n * x) = n * x - 2 * n := by field_simp
      rw [this]
      nlinarith
    · rw [div_le_iff₀ hnx]
      have : (1 + 1 / x) * (n * x) = n * x + n := by field_simp
      rw [this]
      nlinarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn using (key n hn).1
  · filter_upwards [eventually_ge_atTop 2] with n hn using (key n hn).2

end A080333Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a080333.main := A080333Proof.main'
