import OMAStatements.S_oeis_a135231
import Mathlib

open PowerSeries OMA.S_oeis_a135231

open Finset in
theorem closed (n : ℕ) (hn : 0 < n) : a n = A001045 (n + 1) + 1 := by
  have g (n) : ∑ j ∈ range (n + 1), S n j * 2 ^ j = A001045 (n + 1) ∧ A001045 (n + 1) + A001045 n = 2 ^ n := by
    induction n with
    | zero => decide
    | succ n ih =>
      rw [sum_range_succ, sum_congr rfl fun j hj => show S (n+1) j * 2^j = -(S n j * 2^j) by
        have := mem_range.1 hj
        simp [S, show j ≤ n by omega, show j ≤ n + 1 by omega, show n + 1 - j = n - j + 1 by omega, pow_succ], sum_neg_distrib, ih.1]
      simp [S, show A001045 (n+2) = A001045 (n+1) + 2 * A001045 n from rfl, pow_succ]
      omega
  have h (i) : ∑ k ∈ range (n+1), ∑ j ∈ range (n+1), A103451 n i * S i j * j.choose k = A103451 n i * ∑ j ∈ range (n+1), S i j * 2^j := by
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [← mul_sum, ← sum_subset (range_mono (mem_range.1 hj)) fun k _ hk => by simp_all [Nat.choose_eq_zero_of_lt], ← Nat.cast_sum, Nat.sum_range_choose]
    push_cast
    ring
  unfold a T
  rw [sum_comm, sum_eq_add 0 n (by omega) (fun c _ h => sum_eq_zero fun k _ => sum_eq_zero fun j _ => by simp [A103451, h]) (by simp) (by simp), h, h, (g n).1]
  simp [A103451, S]
  ring

theorem rc (n : ℕ) (hn : 3 < n) : a n = 2 * a (n - 1) + a (n - 2) - 2 * a (n - 3) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  simp (disch := omega) only [Nat.add_sub_assoc, closed]
  have h (k : ℕ) : A001045 (k + 2) = A001045 (k + 1) + 2 * A001045 k := rfl
  norm_num [Nat.add_assoc, h (m + 3), h (m + 2)]
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a135231.main := by
  refine ⟨?_, rc, closed⟩
  rw [show (-2 * X ^ 3 - X ^ 2 + 1 : ℤ⟦X⟧) = 1 - X ^ 2 - C 2 * X ^ 3 by rw [map_ofNat C 2]; ring,
    show mk a * ((X - 1) * (X + 1) * (2 * X - 1)) = mk a - C 2 * (X ^ 1 * mk a) - X ^ 2 * mk a + C 2 * (X ^ 3 * mk a) by rw [map_ofNat C 2]; ring]
  ext n
  simp only [map_add, map_sub, coeff_C_mul, coeff_X_pow_mul', coeff_mk, coeff_one, coeff_X_pow]
  by_cases hn : n < 4
  · interval_cases n <;> decide
  · simp (disch := omega)
    have := rc n (by omega)
    omega
