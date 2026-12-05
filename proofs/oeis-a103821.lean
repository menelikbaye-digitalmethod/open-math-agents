import OMAStatements.S_oeis_a103821
import Mathlib
open Finset Nat

namespace OMA.S_oeis_a103821

lemma chr (N m : ℕ) : (choose N (m + 1) : ℚ) * ((m : ℚ) + 1) = ((N : ℚ) - m) * choose N m := by
  rcases lt_or_ge N m with h | h
  · rw [choose_eq_zero_of_lt (by omega), choose_eq_zero_of_lt h]; simp
  · have h1 := choose_succ_right_eq N m
    have h2 : ((choose N (m + 1) * (m + 1) : ℕ) : ℚ) = ((choose N m * (N - m) : ℕ) : ℚ) := by rw [h1]
    rw [cast_mul, cast_mul, cast_sub h] at h2
    push_cast at h2; linarith

lemma pas (k n : ℕ) : (choose (2 * (k + 1)) (n + 2) : ℚ)
    = choose (2 * k) n + 2 * choose (2 * k) (n + 1) + choose (2 * k) (n + 2) := by
  have e : 2 * (k + 1) = 2 * k + 1 + 1 := by ring
  rw [e]
  simp only [choose_succ_succ']
  push_cast; ring

lemma ch_succ (N k : ℕ) (hk : k ≤ N + 1) :
    (choose N k : ℚ) * ((N : ℚ) + 1) = choose (N + 1) k * (((N : ℚ) + 1) - k) := by
  have h := choose_mul_succ_eq N k
  have h' : ((choose N k * (N + 1) : ℕ) : ℚ) = ((choose (N + 1) k * (N + 1 - k) : ℕ) : ℚ) := by
    rw [h]
  rw [cast_mul, cast_mul, cast_sub hk] at h'
  push_cast at h'
  exact h'

lemma ch_up (N k : ℕ) :
    ((choose (N + 1) (k + 1) : ℚ)) * ((k : ℚ) + 1) = ((N : ℚ) + 1) * choose N k := by
  have h := add_one_mul_choose_eq N k
  have h' : (((N + 1) * choose N k : ℕ) : ℚ) = ((choose (N + 1) (k + 1) * (k + 1) : ℕ) : ℚ) := by
    rw [h]
  push_cast at h'
  linarith

noncomputable def F (n k : ℕ) : ℚ := (choose n k : ℚ) * choose (2 * k) n
noncomputable def G (n k : ℕ) : ℚ := ((n : ℚ) + 2) * (choose (n + 2) k : ℚ) * choose (2 * k) (n + 2)

lemma term (n k : ℕ) :
    4 * ((n : ℚ) + 1) * F n k + 2 * (2 * (n : ℚ) + 3) * F (n + 1) k - ((n : ℚ) + 2) * F (n + 2) k
      = G n (k + 1) - G n k := by
  unfold F G
  have hB := chr (2 * k) n
  have hD := chr (2 * k) (n + 1)
  have hE := pas k n
  push_cast at hB hD hE
  set A : ℚ := (choose (2 * k) n : ℚ) with hA
  set B : ℚ := (choose (2 * k) (n + 1) : ℚ) with hBd
  set D : ℚ := (choose (2 * k) (n + 2) : ℚ) with hDd
  have hn1 : ((n : ℚ) + 1) ≠ 0 := by positivity
  have hn2 : ((n : ℚ) + 2) ≠ 0 := by positivity
  have hB' : B = ((2 * (k : ℚ)) - n) * A / ((n : ℚ) + 1) := by
    rw [eq_div_iff hn1]; push_cast at hB; linarith
  have hD' : D = ((2 * (k : ℚ)) - (n + 1)) * B / ((n : ℚ) + 2) := by
    rw [eq_div_iff hn2]; push_cast at hD; linarith
  rw [hE]
  rcases lt_or_ge n k with h | h
  · -- k > n
    rcases lt_or_ge (n + 1) k with h1 | h1
    · rcases lt_or_ge (n + 2) k with h2 | h2
      · rw [choose_eq_zero_of_lt h, choose_eq_zero_of_lt h1, choose_eq_zero_of_lt h2,
          choose_eq_zero_of_lt (show n + 2 < k + 1 by omega)]
        simp
      · have hk : k = n + 2 := by omega
        subst hk
        rw [choose_eq_zero_of_lt (show n < n + 2 by omega), choose_eq_zero_of_lt (show n + 1 < n + 2 by omega),
          choose_self, choose_eq_zero_of_lt (show n + 2 < n + 2 + 1 by omega)]
        have hr := hD'; have hb := hB'
        rw [hb] at hr
        push_cast
        rw [hr, hb]; push_cast; field_simp; ring
    · have hk : k = n + 1 := by omega
      subst hk
      have e1 : choose (n + 2) (n + 1) = n + 2 := by simpa using choose_succ_self_right (n + 1)
      rw [choose_eq_zero_of_lt (show n < n + 1 by omega), choose_self, e1,
        show n + 1 + 1 = n + 2 from rfl, choose_self]
      have hr := hD'; have hb := hB'
      rw [hb] at hr
      push_cast
      rw [hr, hb]; push_cast; field_simp; ring
  · have hk1 : k ≤ n + 1 := by omega
    have c1 := ch_succ n k hk1
    have c2 := ch_succ (n + 1) k (by omega)
    have c3 := ch_up (n + 1) k
    push_cast at c1 c2 c3
    set X : ℚ := (choose n k : ℚ) with hX
    set Y : ℚ := (choose (n + 1) k : ℚ) with hY
    set Z : ℚ := (choose (n + 1 + 1) k : ℚ) with hZ
    have hkk : (0 : ℚ) < (k : ℚ) + 1 := by positivity
    have hk' : (k : ℚ) ≤ n := by exact_mod_cast h
    have p1 : ((n : ℚ) + 1 - k) ≠ 0 := by linarith
    have p2 : ((n : ℚ) + 1 + 1 - k) ≠ 0 := by linarith
    have hY' : Y = X * ((n : ℚ) + 1) / ((n : ℚ) + 1 - k) := by
      rw [eq_div_iff p1]; linarith
    have hZ' : Z = Y * ((n : ℚ) + 1 + 1) / ((n : ℚ) + 1 + 1 - k) := by
      rw [eq_div_iff p2]; linarith
    have hW : (choose (n + 1 + 1) (k + 1) : ℚ) = ((n : ℚ) + 1 + 1) * Y / ((k : ℚ) + 1) := by
      rw [eq_div_iff hkk.ne']; linarith
    have e2 : n + 2 = n + 1 + 1 := rfl
    rw [e2, hW, hZ', hY', hD', hB']
    push_cast
    field_simp
    ring

noncomputable def S (n : ℕ) : ℚ := ∑ k ∈ range (n + 1), F n k

lemma F_zero (n k : ℕ) (h : n < k) : F n k = 0 := by
  unfold F; rw [choose_eq_zero_of_lt h]; simp

lemma S_ext (n N : ℕ) (hN : n + 1 ≤ N) : ∑ k ∈ range N, F n k = S n := by
  unfold S
  symm
  apply sum_subset (range_subset_range.mpr hN)
  intro k _ hk
  exact F_zero n k (by simpa using hk)

lemma rec_S (m : ℕ) :
    4 * ((m : ℚ) + 1) * S m + 2 * (2 * (m : ℚ) + 3) * S (m + 1) - ((m : ℚ) + 2) * S (m + 2) = 0 := by
  rw [← S_ext m (m + 3) (by omega), ← S_ext (m + 1) (m + 3) (by omega), ← S_ext (m + 2) (m + 3) (by omega)]
  rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  rw [sum_congr rfl (fun k _ => term m k)]
  rw [sum_range_sub (fun k => G m k)]
  have h0 : G m 0 = 0 := by simp [G]
  have h1 : G m (m + 3) = 0 := by
    simp [G, choose_eq_zero_of_lt (show m + 2 < m + 3 by omega)]
  rw [h0, h1]; ring

def cf (n : ℕ) : ℤ := ∑ k ∈ range (n + 1), ((2 * k).choose k : ℤ) * (k.choose (n - k) : ℤ)

lemma sw (n k : ℕ) (hk : k ≤ n) : ((2 * k).choose k : ℕ) * k.choose (n - k) = n.choose k * (2 * k).choose n := by
  have := choose_mul (n := 2 * k) (k := n) (s := k) hk
  rw [show 2 * k - k = k by omega] at this
  rw [mul_comm (n.choose k), this]

lemma S_cf (n : ℕ) : S n = (cf n : ℚ) := by
  unfold S cf
  push_cast
  apply sum_congr rfl
  intro k hk
  have hk := mem_range.mp hk
  have := sw n k (by omega)
  unfold F
  have h2 : (((2 * k).choose k : ℕ) : ℚ) * (k.choose (n - k) : ℕ) = (n.choose k : ℕ) * ((2 * k).choose n : ℕ) := by
    exact_mod_cast this
  rw [← h2]

lemma a_diff (n : ℕ) : a (n + 1) - a n = cf (n + 1) := by
  unfold a cf
  rw [sum_range_succ, sum_range_succ (fun k => ((2 * k).choose k : ℤ) * (k.choose (n + 1 - k) : ℤ))]
  have h : ∀ k ∈ range (n + 1), ((2 * k).choose k : ℤ) * ∑ i ∈ Finset.Icc k (n + 1), (k.choose (i - k) : ℤ)
      = ((2 * k).choose k : ℤ) * ∑ i ∈ Finset.Icc k n, (k.choose (i - k) : ℤ) + ((2 * k).choose k : ℤ) * (k.choose (n + 1 - k) : ℤ) := by
    intro k hk
    have hk := mem_range.mp hk
    rw [sum_Icc_succ_top (by omega), mul_add]
  rw [sum_congr rfl h, sum_add_distrib]
  simp
  ring

end OMA.S_oeis_a103821

theorem OMA.solution : type_of% @OMA.S_oeis_a103821.main := by
  intro n hn
  open OMA.S_oeis_a103821 in
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have h := rec_S (m + 1)
  rw [S_cf, S_cf, S_cf] at h
  have d1 := a_diff (m + 2)
  have d2 := a_diff (m + 1)
  have d3 := a_diff m
  have h' : (4 * ((m : ℤ) + 2) * cf (m + 1) + 2 * (2 * ((m : ℤ) + 1) + 3) * cf (m + 1 + 1) - ((m : ℤ) + 1 + 2) * cf (m + 1 + 2) : ℤ) = 0 := by
    have : ((4 * ((m : ℤ) + 2) * cf (m + 1) + 2 * (2 * ((m : ℤ) + 1) + 3) * cf (m + 1 + 1) - ((m : ℤ) + 1 + 2) * cf (m + 1 + 2) : ℤ) : ℚ) = 0 := by
      push_cast at h ⊢
      linarith
    exact_mod_cast this
  have e1 : m + 3 - 1 = m + 2 := rfl
  have e2 : m + 3 - 2 = m + 1 := rfl
  have e3 : m + 3 - 3 = m := rfl
  rw [e1, e2, e3]
  have f1 : cf (m + 1 + 2) = a (m + 3) - a (m + 2) := by rw [← d1]
  have f2 : cf (m + 1 + 1) = a (m + 2) - a (m + 1) := by rw [← d2]
  have f3 : cf (m + 1) = a (m + 1) - a m := by rw [← d3]
  rw [f1, f2, f3] at h'
  push_cast
  linear_combination (-1 : ℤ) * h'
