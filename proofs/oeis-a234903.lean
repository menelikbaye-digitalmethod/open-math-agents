import OMAStatements.S_oeis_a234903
import Mathlib

namespace OMA.S_oeis_a234903

lemma start_period : ∀ k, start (ctr place) 2 (k + 6) = start (ctr place) 2 k := by
  intro k
  induction k with
  | zero => simp [start, ctr, place]
  | succ k ih =>
    have h1 : ctr place (k + 6) = ctr place k := by
      unfold ctr
      congr 2
      omega
    show 2 * ctr place (k + 6) - start (ctr place) 2 (k + 6) = 2 * ctr place k - start (ctr place) 2 k
    rw [h1, ih]

lemma radius_period (k : ℕ) : radius (k + 6) = radius k := by
  unfold radius
  have h1 : ctr place (k + 6) = ctr place k := by
    unfold ctr
    congr 2
    omega
  rw [h1, start_period]

lemma radius_mul (q r : ℕ) : radius (6 * q + r) = radius r := by
  induction q with
  | zero => simp
  | succ q ih =>
    have : 6 * (q + 1) + r = (6 * q + r) + 6 := by ring
    rw [this, radius_period, ih]

lemma radius_vals : radius 0 = 1 ∧ radius 1 = 3 ∧ radius 2 = 4 ∧ radius 3 = 3 ∧ radius 4 = 1 ∧ radius 5 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [radius, start, ctr, place]

lemma count6 (q : ℕ) : Nat.count (fun k => radius k ≠ 0) (6 * q) = 5 * q := by
  induction q with
  | zero => simp
  | succ q ih =>
    have e1 : 6 * (q + 1) = 6 * q + 6 := by ring
    rw [e1, Nat.count_add, ih]
    simp only [radius_mul]
    obtain ⟨a, b, c, d, e, f⟩ := radius_vals
    simp [Nat.count_succ, a, b, c, d, e, f]
    ring

lemma countj (q j : ℕ) (hj : j ≤ 5) :
    Nat.count (fun k => radius k ≠ 0) (6 * q + j) = 5 * q + Nat.count (fun k => radius k ≠ 0) j := by
  rw [Nat.count_add, count6]
  simp only [radius_mul]

lemma nz_eq (i : ℕ) : nz i = 6 * (i / 5) + i % 5 := by
  have hj : i % 5 < 5 := Nat.mod_lt _ (by norm_num)
  have hc : Nat.count (fun k => radius k ≠ 0) (6 * (i / 5) + i % 5) = i := by
    rw [countj _ _ (by omega)]
    obtain ⟨a, b, c, d, e, f⟩ := radius_vals
    have : i % 5 = 0 ∨ i % 5 = 1 ∨ i % 5 = 2 ∨ i % 5 = 3 ∨ i % 5 = 4 := by omega
    rcases this with h | h | h | h | h <;> simp [h, Nat.count_succ, a, b, c, d, e, f] <;> omega
  have hp : radius (6 * (i / 5) + i % 5) ≠ 0 := by
    rw [radius_mul]
    obtain ⟨a, b, c, d, e, f⟩ := radius_vals
    have : i % 5 = 0 ∨ i % 5 = 1 ∨ i % 5 = 2 ∨ i % 5 = 3 ∨ i % 5 = 4 := by omega
    rcases this with h | h | h | h | h <;> simp [h, a, b, c, d, e, f]
  unfold nz
  conv_lhs => rw [← hc]
  exact Nat.nth_count hp

lemma r_eq (i : ℕ) : radius (nz i) = ![1, 3, 4, 3, 1] ⟨i % 5, Nat.mod_lt _ (by norm_num)⟩ := by
  rw [nz_eq, radius_mul]
  obtain ⟨a, b, c, d, e, f⟩ := radius_vals
  have : i % 5 = 0 ∨ i % 5 = 1 ∨ i % 5 = 2 ∨ i % 5 = 3 ∨ i % 5 = 4 := by omega
  rcases this with h | h | h | h | h <;> simp [h, a, b, c, d, e, f]

lemma a_succ (m : ℕ) : a (m + 1) = a m + (radius (nz (2 * m)) + radius (nz (2 * m + 1))) := by
  unfold a
  have : 2 * (m + 1) = 2 * m + 1 + 1 := by ring
  rw [this, Finset.sum_range_succ, Finset.sum_range_succ]
  ring

def rr (i : ℕ) : ℤ := ![1, 3, 4, 3, 1] ⟨i % 5, Nat.mod_lt _ (by norm_num)⟩

lemma rr_add5 (i : ℕ) : rr (i + 5) = rr i := by
  unfold rr
  simp only [Nat.add_mod_right]

lemma d_period (m : ℕ) : radius (nz (2 * (m + 5))) + radius (nz (2 * (m + 5) + 1)) = radius (nz (2 * m)) + radius (nz (2 * m + 1)) := by
  have e1 : 2 * (m + 5) = 2 * m + 5 + 5 := by ring
  have e2 : 2 * m + 5 + 5 + 1 = 2 * m + 1 + 5 + 5 := by ring
  have h : ∀ i, radius (nz i) = rr i := fun i => r_eq i
  rw [e1, e2, h, h, h, h, rr_add5, rr_add5, rr_add5, rr_add5]

open PowerSeries in
theorem main_aux :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) *
        ((1 - X) * (1 - X ^ 5)) =
      X * (4 * X ^ 4 + 7 * X ^ 3 + 2 * X ^ 2 + 7 * X + 4) := by
  have hX : (1 - X) * (1 - X ^ 5) = (1 - X ^ 1 - X ^ 5 + X ^ 6 : PowerSeries ℚ) := by ring
  have hR : X * (4 * X ^ 4 + 7 * X ^ 3 + 2 * X ^ 2 + 7 * X + 4) = (C (4:ℚ) * X ^ 5 + C 7 * X ^ 4 + C 2 * X ^ 3 + C 7 * X ^ 2 + C 4 * X ^ 1 : PowerSeries ℚ) := by
    simp only [map_ofNat]; ring
  rw [hX, hR]
  ext m
  simp only [mul_add, mul_sub, mul_one, map_add, map_sub, coeff_mul_X_pow', coeff_mk, coeff_C_mul, coeff_X_pow]
  have h : ∀ i, radius (nz i) = rr i := fun i => r_eq i
  have a0 : a 0 = 0 := by simp [a]
  have rr0 : rr 0 = 1 := by decide
  have rr1 : rr 1 = 3 := by decide
  have rr2 : rr 2 = 4 := by decide
  have rr3 : rr 3 = 3 := by decide
  have rr4 : rr 4 = 1 := by decide
  have rr5 : rr 5 = 1 := by decide
  have rr6 : rr 6 = 3 := by decide
  have rr7 : rr 7 = 4 := by decide
  have rr8 : rr 8 = 3 := by decide
  have rr9 : rr 9 = 1 := by decide
  have rr10 : rr 10 = 1 := by decide
  have rr11 : rr 11 = 3 := by decide
  have a1 : a 1 = 4 := by
    have := a_succ 0; simp only [h, a0, Nat.mul_zero, Nat.zero_add, rr0, rr1] at this; simpa using this
  have a2 : a 2 = 11 := by
    have := a_succ 1; simp only [h, a1, rr2, rr3] at this; norm_num at this; linarith
  have a3 : a 3 = 13 := by
    have := a_succ 2; simp only [h, a2, rr4, rr5] at this; norm_num at this; linarith
  have a4 : a 4 = 20 := by
    have := a_succ 3; simp only [h, a3, rr6, rr7] at this; norm_num at this; linarith
  have a5 : a 5 = 24 := by
    have := a_succ 4; simp only [h, a4, rr8, rr9] at this; norm_num at this; linarith
  have a6 : a 6 = 28 := by
    have := a_succ 5; simp only [h, a5, rr10, rr11] at this; norm_num at this; linarith
  by_cases hm : m ≤ 6
  · interval_cases m <;> simp [a0, a1, a2, a3, a4, a5, a6] <;> norm_num
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 7 := ⟨m - 7, by omega⟩
    have e1 : k + 7 - 1 = k + 6 := by omega
    have e2 : k + 7 - 5 = k + 2 := by omega
    have e3 : k + 7 - 6 = k + 1 := by omega
    have hs1 := a_succ (k + 6)
    have hs2 := a_succ (k + 1)
    have hd := d_period (k + 1)
    have e4 : k + 1 + 5 = k + 6 := by ring
    rw [e4] at hd
    simp [e1, e2, e3, coeff_C]
    have h7 : (a (k + 7) : ℚ) = a (k + 6) + (radius (nz (2 * (k + 6))) + radius (nz (2 * (k + 6) + 1)) : ℤ) := by
      exact_mod_cast hs1
    have h8 : (a (k + 2) : ℚ) = a (k + 1) + (radius (nz (2 * (k + 1))) + radius (nz (2 * (k + 1) + 1)) : ℤ) := by
      exact_mod_cast hs2
    rw [h7, h8]
    have hd' : ((radius (nz (2 * (k + 6))) + radius (nz (2 * (k + 6) + 1)) : ℤ) : ℚ) = ((radius (nz (2 * (k + 1))) + radius (nz (2 * (k + 1) + 1)) : ℤ) : ℚ) := by
      exact_mod_cast hd
    rw [hd']
    ring

end OMA.S_oeis_a234903

theorem OMA.solution : type_of% @OMA.S_oeis_a234903.main := by
  exact OMA.S_oeis_a234903.main_aux
