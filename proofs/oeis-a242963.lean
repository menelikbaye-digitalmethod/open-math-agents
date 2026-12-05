import OMAStatements.S_oeis_a242963
import Mathlib

namespace OMA.P_oeis_a242963

open OMA.S_oeis_a242963 Finset

theorem two_tri (n : ℕ) : tri n * 2 = n * (n + 1) := by
  unfold tri
  exact Nat.div_mul_cancel (Nat.even_mul_succ_self n).two_dvd

theorem anti_add (n : ℕ) (hn : 0 < n) : antisigma n + sigma n = tri n := by
  have h1 : (∑ k ∈ range (n + 1), k) * 2 = tri n * 2 := by
    rw [Finset.sum_range_id_mul_two, two_tri]; simp [mul_comm]
  have h2 : ∑ k ∈ range (n + 1), k
      = ∑ k ∈ (range (n + 1)).filter (fun k => k ∣ n), k
        + ∑ k ∈ (range (n + 1)).filter (fun k => ¬ k ∣ n), k :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have h3 : (range (n + 1)).filter (fun k => k ∣ n) = Nat.divisors n := by
    ext k
    simp only [mem_filter, mem_range, Nat.mem_divisors]
    constructor
    · rintro ⟨_, h⟩; exact ⟨h, by omega⟩
    · rintro ⟨h, _⟩; exact ⟨Nat.lt_succ_of_le (Nat.le_of_dvd hn h), h⟩
  have h4 : (range (n + 1)).filter (fun k => ¬ k ∣ n) = (range n).filter (fun k => ¬ k ∣ n) := by
    ext k
    simp only [mem_filter, mem_range]
    constructor
    · rintro ⟨h, h'⟩
      refine ⟨?_, h'⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | h
      · exact h
      · exact absurd (h ▸ dvd_refl k) h'
    · rintro ⟨h, h'⟩; exact ⟨by omega, h'⟩
  rw [h3, h4] at h2
  unfold antisigma sigma
  omega

theorem sigma_bound (n : ℕ) (hn : 9 ≤ n) : 2 * sigma n < tri n := by
  have hsub : Nat.divisors n ⊆ insert n (range (n / 2 + 1)) := by
    intro d hd
    rw [Nat.mem_divisors] at hd
    obtain ⟨⟨c, rfl⟩, h0⟩ := hd
    rw [mem_insert, mem_range]
    rcases Nat.lt_or_ge c 2 with hc | hc
    · left
      have : c = 1 := by
        rcases c with _ | _ | c
        · simp at h0
        · rfl
        · omega
      subst this; simp
    · right
      have : d * 2 ≤ d * c := Nat.mul_le_mul_left d hc
      omega
  have h1 : sigma n ≤ n + ∑ k ∈ range (n / 2 + 1), k := by
    unfold sigma
    calc ∑ d ∈ Nat.divisors n, d ≤ ∑ d ∈ insert n (range (n / 2 + 1)), d :=
          Finset.sum_le_sum_of_subset hsub
      _ ≤ n + ∑ k ∈ range (n / 2 + 1), k := by
          by_cases hmem : n ∈ range (n / 2 + 1)
          · rw [insert_eq_of_mem hmem]; omega
          · rw [Finset.sum_insert hmem]
  have h2 := Finset.sum_range_id_mul_two (n / 2 + 1)
  have h3 := two_tri n
  simp only [Nat.add_sub_cancel] at h2
  have hm : 2 * (n / 2) ≤ n := Nat.mul_div_le n 2
  generalize n / 2 = m at *
  generalize ∑ k ∈ range (m + 1), k = s at *
  nlinarith

theorem mem_S_iff (n : ℕ) : n ∈ S ↔ n = 5 ∨ 7 ≤ n := by
  show (0 < n ∧ b n = sigma n) ↔ _
  rcases Nat.lt_or_ge n 9 with h | h
  · interval_cases n <;> decide
  · have h1 := anti_add n (by omega)
    have h2 := sigma_bound n h
    have h3 : b n = sigma n := by
      unfold b
      rw [if_neg (by omega), ← h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    constructor
    · intro _; right; omega
    · intro _; exact ⟨by omega, h3⟩

theorem den_gt (n : ℕ) (hn : n = 5 ∨ 7 ≤ n) : 3 < ((2 : ℚ) / (n : ℚ)).den := by
  by_contra hd
  have hd := not_lt.mp hd
  set r : ℚ := (2 : ℚ) / (n : ℚ) with hr
  have hn0 : (n : ℚ) ≠ 0 := by
    have : 0 < n := by omega
    exact_mod_cast this.ne'
  have h1 : r * (r.den : ℚ) = (r.num : ℚ) := Rat.mul_den_eq_num r
  have h2 : (2 * (r.den : ℤ) : ℚ) = (r.num : ℚ) * (n : ℤ) := by
    rw [← h1, hr]; field_simp; push_cast; ring
  have h3 : (2 * (r.den : ℤ) : ℤ) = r.num * (n : ℤ) := by exact_mod_cast h2
  have hpos : 0 < r.den := r.den_pos
  have h4 : (n : ℤ) ∣ 2 * (r.den : ℤ) := ⟨r.num, by rw [h3]; ring⟩
  have h5 : n ∣ 2 * r.den := by exact_mod_cast h4
  have h6 := Nat.le_of_dvd (by omega) h5
  rcases hn with rfl | hn
  · obtain ⟨c, hc⟩ := h5; omega
  · omega

theorem irr_side (n : ℕ) (hn : n = 5 ∨ 7 ≤ n) :
    ∃ k : ℤ, Irrational (Real.sin ((k : ℝ) * Real.pi / (n : ℝ)) ^ 2) := by
  refine ⟨1, ?_⟩
  have h := irrational_cos_rat_mul_pi (den_gt n hn)
  intro ⟨q, hq⟩
  apply h
  refine ⟨1 - 2 * q, ?_⟩
  have e : (((2 : ℚ) / (n : ℚ) : ℚ) : ℝ) * Real.pi = 2 * (((1 : ℤ) : ℝ) * Real.pi / (n : ℝ)) := by
    push_cast; ring
  rw [e, Real.cos_two_mul, Real.cos_sq', ← hq]
  push_cast; ring

theorem rat_side (n : ℕ) (hn : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 6) (k : ℤ) :
    ∃ q : ℚ, Real.sin ((k : ℝ) * Real.pi / (n : ℝ)) ^ 2 = (q : ℝ) := by
  set x : ℝ := (k : ℝ) * Real.pi / (n : ℝ) with hx
  have hsc := Real.sin_sq_add_cos_sq x
  have hk := Real.sin_int_mul_pi k
  have h2 := Real.sin_two_mul x
  have hc2 := Real.cos_two_mul x
  set s := Real.sin x with hs
  set c := Real.cos x with hc
  have hc' : c ^ 2 = 1 - s ^ 2 := by linarith
  rcases hn with rfl | rfl | rfl | rfl | rfl
  · refine ⟨0, ?_⟩
    have : x = (k : ℝ) * Real.pi := by rw [hx]; simp
    rw [hs, this, hk]; simp
  · have e : 2 * x = (k : ℝ) * Real.pi := by rw [hx]; push_cast; ring
    rw [e, hk] at h2
    have h : s ^ 2 * (1 - s ^ 2) = 0 := by
      rw [← hc']; nlinarith
    rcases mul_eq_zero.mp h with h | h
    · exact ⟨0, by simpa using h⟩
    · exact ⟨1, by push_cast; linarith⟩
  · have h3 := Real.sin_three_mul x
    have e : 3 * x = (k : ℝ) * Real.pi := by rw [hx]; push_cast; field_simp
    rw [e, hk] at h3
    have h : s ^ 2 * (3 - 4 * s ^ 2) = 0 := by
      have : s * (3 - 4 * s ^ 2) = 0 := by rw [hs]; linarith
      linear_combination s * this
    rcases mul_eq_zero.mp h with h | h
    · exact ⟨0, by simpa using h⟩
    · exact ⟨3 / 4, by push_cast; linarith⟩
  · have h4 := Real.sin_two_mul (2 * x)
    have e : 2 * (2 * x) = (k : ℝ) * Real.pi := by rw [hx]; push_cast; field_simp; ring
    rw [e, hk, h2, hc2] at h4
    have h : s ^ 2 * ((1 - s ^ 2) * (1 - 2 * s ^ 2) ^ 2) = 0 := by
      rw [← hc']
      have : s * c * (2 * c ^ 2 - 1) = 0 := by linarith
      have e2 : 1 - 2 * s ^ 2 = 2 * c ^ 2 - 1 := by linarith
      rw [e2]
      linear_combination s * c * (2 * c ^ 2 - 1) * this
    rcases mul_eq_zero.mp h with h | h
    · exact ⟨0, by simpa using h⟩
    rcases mul_eq_zero.mp h with h | h
    · exact ⟨1, by push_cast; linarith⟩
    · have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h
      exact ⟨1 / 2, by push_cast; linarith⟩
  · have h6 := Real.sin_three_mul (2 * x)
    have e : 3 * (2 * x) = (k : ℝ) * Real.pi := by rw [hx]; push_cast; field_simp; ring
    rw [e, hk, h2] at h6
    have h : s ^ 2 * ((1 - s ^ 2) * ((4 * s ^ 2 - 1) * (4 * s ^ 2 - 3)) ^ 2) = 0 := by
      have t : s * c * (3 - 16 * s ^ 2 * c ^ 2) = 0 := by linear_combination (-1 / 2 : ℝ) * h6
      have e2 : (4 * s ^ 2 - 1) * (4 * s ^ 2 - 3) = 3 - 16 * s ^ 2 * c ^ 2 := by
        rw [hc']; ring
      rw [e2, ← hc']
      linear_combination s * c * (3 - 16 * s ^ 2 * c ^ 2) * t
    rcases mul_eq_zero.mp h with h | h
    · exact ⟨0, by simpa using h⟩
    rcases mul_eq_zero.mp h with h | h
    · exact ⟨1, by push_cast; linarith⟩
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h
    rcases mul_eq_zero.mp this with h | h
    · exact ⟨1 / 4, by push_cast; linarith⟩
    · exact ⟨3 / 4, by push_cast; linarith⟩

end OMA.P_oeis_a242963

theorem OMA.solution : type_of% @OMA.S_oeis_a242963.main := by
  ext n
  rw [OMA.P_oeis_a242963.mem_S_iff]
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro h
    exact ⟨by omega, OMA.P_oeis_a242963.irr_side n h⟩
  · rintro ⟨h0, k, hk⟩
    by_contra hcon
    have hn : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 6 := by omega
    obtain ⟨q, hq⟩ := OMA.P_oeis_a242963.rat_side n hn k
    exact hk ⟨q, hq.symm⟩
