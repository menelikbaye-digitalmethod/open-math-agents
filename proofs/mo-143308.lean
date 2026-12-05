import OMAStatements.S_mo_143308
import Mathlib

/-!
Write c = (2 - m)/2 for x_0. Every index occurring in the last four conditions is nonzero mod m,
so those read 1 * 1 = 1, 1 = 1, 1 * 1 = 1 * 1 and 1 = 1. In the k-th sum the index pair
(j, 2k - j) contains 0 exactly for j = 0 and j = 2k (and 0 < 2k < m), so the sum is
2c + (m - 2) = 0.
-/

namespace OMA.Q143308

theorem idx_ne (m k j : ℕ) (hj : j < m) (hk : 2 * k < m) (hne : j ≠ 2 * k) :
    (2 * k + m - j) % m ≠ 0 := by
  by_cases h : j ≤ 2 * k
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega

end OMA.Q143308

theorem OMA.solution : type_of% @OMA.S_mo_143308.main := by
  intro m hm he
  obtain ⟨r, hr⟩ := he
  have hh : m / 2 = r := by omega
  set c : ℂ := (2 - (m : ℂ)) / 2 with hc
  unfold OMA.S_mo_143308.IsSolution
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    rw [Finset.mem_Icc] at hk
    have hterm : ∀ j ∈ Finset.range m,
        (if j = 0 then c else 1) * (if (2 * k + m - j) % m = 0 then c else 1) =
          1 + (if j = 0 then c - 1 else 0) + (if j = 2 * k then c - 1 else 0) := by
      intro j hj
      rw [Finset.mem_range] at hj
      by_cases h0 : j = 0
      · subst h0
        have e : (2 * k + m - 0) % m = 2 * k := by
          rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [e, if_pos rfl, if_neg (by omega), if_pos rfl, if_neg (by omega)]
        ring
      · by_cases h2 : j = 2 * k
        · subst h2
          have e : (2 * k + m - 2 * k) % m = 0 := by
            rw [Nat.add_sub_cancel_left, Nat.mod_self]
          rw [e, if_neg h0, if_pos rfl, if_neg h0, if_pos rfl]
          ring
        · rw [if_neg h0, if_neg (OMA.Q143308.idx_ne m k j hj (by omega) h2), if_neg h0,
            if_neg h2]
          ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_ite_eq' (Finset.range m) 0, Finset.sum_ite_eq' (Finset.range m) (2 * k),
      if_pos (Finset.mem_range.mpr (by omega)), if_pos (Finset.mem_range.mpr (by omega))]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    rw [hc]
    ring
  · intro k hk
    rw [Finset.mem_Icc] at hk
    beta_reduce
    rw [Nat.mod_eq_of_lt (show k < m by omega), Nat.mod_eq_of_lt (show m - k < m by omega)]
    rw [if_neg (show k ≠ 0 by omega), if_neg (show m - k ≠ 0 by omega), mul_one]
  · beta_reduce
    rw [Nat.mod_eq_of_lt (show m / 2 < m by omega), if_neg (show m / 2 ≠ 0 by omega)]
  · intro k hk
    rw [Finset.mem_Icc] at hk
    beta_reduce
    rw [Nat.mod_eq_of_lt (show k < m by omega), Nat.mod_eq_of_lt (show m / 2 + k < m by omega),
      Nat.mod_eq_of_lt (show 2 * k < m by omega)]
    rw [if_neg (show k ≠ 0 by omega), if_neg (show m / 2 + k ≠ 0 by omega),
      if_neg (show 2 * k ≠ 0 by omega), one_pow, mul_one]
  · exact one_pow _
