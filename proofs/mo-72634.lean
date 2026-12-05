import OMAStatements.S_mo_72634

/-!
Disproof at `N = 2325` (the interval reported in the source): `⌈log₂ 2325⌉ = 12`, and none of
`2313, …, 2325` is a power of two or a power of two times an odd prime.
-/

namespace OMA.P72634

open OMA.S_mo_72634

theorem clog_val : Nat.clog 2 2325 = 12 := by
  apply le_antisymm
  · exact Nat.clog_le_of_le_pow (by norm_num)
  · exact Nat.succ_le_of_lt ((Nat.lt_clog_iff_pow_lt (by norm_num)).2 (by norm_num))

theorem smooth_pow {n : ℕ} (h : IsSmooth 2 n) : n = 2 ^ n.primeFactorsList.length := by
  apply Nat.eq_prime_pow_of_unique_prime_dvd h.1.ne'
  intro d hd hdn
  have := h.2 d hd hdn
  have := hd.two_le
  omega

end OMA.P72634

open OMA.S_mo_72634 OMA.P72634 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_72634.main) := by
  intro h
  obtain ⟨m, h1, h2, P, n, hm, hs, hP⟩ := h 2325 (by norm_num)
  rw [clog_val] at h1
  norm_num at h1
  have hn := smooth_pow hs
  set k := n.primeFactorsList.length
  rw [hn] at hm
  have hk : k ≤ 12 := by
    by_contra hk
    push Not at hk
    have : 2 ^ 13 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    have hP0 : P ≠ 0 := by
      rintro rfl
      omega
    have : 2 ^ k ≤ m := by
      rw [hm]
      exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hP0)
    omega
  have hPm : P = m / 2 ^ k := by
    rw [hm, Nat.mul_div_cancel _ (by positivity)]
  rw [hPm] at hP hm
  clear hPm hn hs
  clear_value k
  interval_cases m <;> interval_cases k <;> (try norm_num at hm) <;> norm_num at hP
