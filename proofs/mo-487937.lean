import OMAStatements.S_mo_487937

-- Credit: @marcusbuffett

open Polynomial OMA.S_mo_487937

private lemma hs (m : ℕ) : ∀ N : ℕ,
    ∑ t ∈ Finset.range (N + 1), (t + m).choose (2 * m) = (N + m + 1).choose (2 * m + 1)
  | 0 => by rcases eq_or_ne m 0 with rfl | hm <;> [simp; simp [Nat.choose_eq_zero_of_lt (by omega : m < 2 * m),
      Nat.choose_eq_zero_of_lt (by omega : m + 1 < 2 * m + 1)]]
  | N + 1 => by
      rw [Finset.sum_range_succ, hs m N, show N + 1 + m + 1 = (N + m + 1) + 1 by omega,
        Nat.choose_succ_succ (N + m + 1) (2 * m), show N + 1 + m = N + m + 1 by omega, add_comm]

private lemma gs (m : ℕ) : ∀ i : ℕ,
    ∑ t ∈ Finset.range (i + 1), (i + 1 - t) * (t + m).choose (2 * m) = (i + m + 2).choose (2 * m + 2)
  | 0 => by rcases eq_or_ne m 0 with rfl | hm <;> [simp; simp [Nat.choose_eq_zero_of_lt (by omega : m < 2 * m),
      Nat.choose_eq_zero_of_lt (by omega : m + 2 < 2 * m + 2)]]
  | i + 1 => by
      have h : ∑ t ∈ Finset.range (i + 2), (i + 2 - t) * (t + m).choose (2 * m) =
          (∑ t ∈ Finset.range (i + 2), (i + 1 - t) * (t + m).choose (2 * m)) +
            ∑ t ∈ Finset.range (i + 2), (t + m).choose (2 * m) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun t ht => by
          rw [show i + 2 - t = i + 1 - t + 1 by have := Finset.mem_range.mp ht; omega]; ring
      rw [h, Finset.sum_range_succ (fun t => (i + 1 - t) * _), Nat.sub_self, zero_mul, add_zero,
        gs m i, hs m (i + 1), show i + 1 + m + 2 = i + m + 2 + 1 by omega,
        Nat.choose_succ_succ (i + m + 2) (2 * m + 1), show i + 1 + m + 1 = i + m + 2 by omega, add_comm]

theorem OMA.solution : type_of% @OMA.S_mo_487937.main := by
  intro n; induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro k; rcases n with _ | i
    · rcases k with _ | k
      · simp [rho]
      · rw [rho, coeff_one, Nat.choose_eq_zero_of_lt (by omega)]; simp
    · rw [rho, Fin.sum_univ_eq_sum_range (fun j => C ((j : ℤ) + 1) * X * rho (i - j))]
      rcases k with _ | m
      · simp [mul_assoc]
      · simp only [coeff_add, coeff_one, finsetSum_coeff, mul_assoc, coeff_C_mul, coeff_X_mul,
          if_neg (Nat.succ_ne_zero m), zero_add]
        have hsum : (∑ j ∈ Finset.range (i + 1), ((j : ℤ) + 1) * (rho (i - j)).coeff m) =
            ∑ j ∈ Finset.range (i + 1), (((j + 1) * (i - j + m).choose (2 * m) : ℕ) : ℤ) :=
          Finset.sum_congr rfl fun j hj => by
            rw [ih (i - j) (by have := Finset.mem_range.mp hj; omega)]; push_cast; ring
        have hkey : (∑ j ∈ Finset.range (i + 1), (j + 1) * (i - j + m).choose (2 * m)) =
            (i + m + 2).choose (2 * m + 2) := by
          rw [← gs m i, ← Finset.sum_range_reflect]
          exact Finset.sum_congr rfl fun j hj => by
            have := Finset.mem_range.mp hj
            rw [show i + 1 - 1 - j = i - j by omega, show i - (i - j) = j by omega, show i - j + 1 = i + 1 - j by omega]
        rw [hsum, ← Nat.cast_sum, hkey, show i + 1 + (m + 1) = i + m + 2 by omega,
          show 2 * (m + 1) = 2 * m + 2 by omega]
