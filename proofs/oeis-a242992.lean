import OMAStatements.S_oeis_a242992

-- A proper divisor d of n-1 corresponds to the admissible index k = n-d, since
-- (2^(n-k)-1) ∣ 2^k-2 = 2(2^(k-1)-1) iff (n-k) ∣ (k-1).

open OMA.S_oeis_a242992

theorem OMA.solution : type_of% @OMA.S_oeis_a242992.main := by
  intro n hn
  have P : ∀ k, n / 2 < k → k < n →
      ((2 ^ (n - k) - 1) ∣ (2 ^ k - 2) ↔ n - k ∈ (n - 1).properDivisors) := fun k h1 h2 => by
    have := Nat.two_pow_pred_mul_two (w := k) (by omega)
    have := Nat.two_pow_pred_mul_two (w := n - k) (by omega)
    have := @Nat.one_le_two_pow (n - k - 1)
    rw [show 2 ^ k - 2 = 2 * (2 ^ (k - 1) - 1) by omega,
      (Nat.coprime_two_right.2 ⟨2 ^ (n - k - 1) - 1, by omega⟩).dvd_mul_left, Nat.dvd_iff_mod_eq_zero,
      Nat.pow_sub_one_mod_pow_sub_one, Nat.mem_properDivisors, show n - 1 = n - k + (k - 1) by omega,
      Nat.dvd_add_right dvd_rfl, Nat.dvd_iff_mod_eq_zero]
    have := @Nat.one_lt_two_pow_iff ((k - 1) % (n - k))
    omega
  rw [a, b, if_neg (by omega : n - 1 ≠ 1)]
  set D := (n - 1).properDivisors.sup id
  have hD : D ∈ (n - 1).properDivisors := by
    simpa [D] using Finset.sup_mem_of_nonempty (f := id)
      ⟨1, Nat.one_mem_properDivisors_iff_one_lt.2 (by omega : 1 < n - 1)⟩
  obtain ⟨t, ht, he⟩ := (Nat.mem_properDivisors_iff_exists (by omega)).1 hD
  have := Nat.mul_le_mul_left D (show 2 ≤ t by omega)
  have := Nat.pos_of_mem_properDivisors hD
  refine IsLeast.csInf_eq ⟨⟨by omega, by omega, (P _ (by omega) (by omega)).2
    (by rwa [show n - (n - D) = D by omega])⟩, fun k ⟨h1, h2, h3⟩ => ?_⟩
  have : n - k ≤ D := Finset.le_sup (f := id) ((P k h1 h2).1 h3)
  omega
