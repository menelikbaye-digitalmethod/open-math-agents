import OMAStatements.S_mo_424029
import Mathlib

open scoped BigOperators

private theorem row (i m : ℕ) :
    (∏ j ∈ Finset.range m, ((i : ℚ) + j + 2) / ((i : ℚ) + j + 1)) =
      ((i : ℚ) + m + 1) / ((i : ℚ) + 1) := by
  induction m with
  | zero => simp; field_simp
  | succ m ih =>
    rw [Finset.prod_range_succ, ih]
    push_cast
    have hi : (i : ℚ) + 1 ≠ 0 := by positivity
    have hm : (i : ℚ) + m + 1 ≠ 0 := by positivity
    field_simp
    <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_424029.main := by
  constructor
  · intro R I _ _ _ c x
    dsimp only
    intro hh
    rw [← Finset.prod_div_distrib]
    have hs (a : R) :
        (∑ i : I, (c a i : ℚ) * (1 + if i = x then 1 else 0)) =
          (∑ i : I, (c a i : ℚ)) + c a x := by
      simp [mul_add, Finset.sum_add_distrib, mul_ite]
    simp_rw [hs]
    rw [Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro a ha
    split_ifs with h
    · rfl
    · have hz : c a x = 0 := not_ne_iff.mp h
      simpa [hz] using div_self (hh a)
  · intro k m
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ, ih, row]
      have h := Nat.choose_succ_right_eq (k + 1 + m) k
      have he : k + 1 + m - k = m + 1 := by omega
      rw [he] at h
      have h' : (((k + 1 + m).choose (k + 1) : ℕ) : ℚ) * ((k : ℚ) + 1) =
          (((k + 1 + m).choose k : ℕ) : ℚ) * ((m : ℚ) + 1) := by exact_mod_cast h
      have hp := Nat.choose_succ_succ (k + m) k
      have hq : k + 1 + m = k + m + 1 := by omega
      rw [hq] at h' ⊢
      have hp' : (((k + m + 1).choose (k + 1) : ℕ) : ℚ) =
          ((k + m).choose k : ℚ) + ((k + m).choose (k + 1) : ℚ) := by exact_mod_cast hp
      have ht := Nat.choose_succ_right_eq (k + m) k
      rw [show k + m - k = m by omega] at ht
      have ht' : (((k + m).choose (k + 1) : ℕ) : ℚ) * ((k : ℚ) + 1) =
          ((k + m).choose k : ℚ) * (m : ℚ) := by exact_mod_cast ht
      rw [hp']
      have hk : (k : ℚ) + 1 ≠ 0 := by positivity
      field_simp
      nlinarith
