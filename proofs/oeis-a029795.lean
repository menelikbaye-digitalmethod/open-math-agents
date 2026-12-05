import OMAStatements.S_oeis_a029795

/-! A positive power of ten contributes just the digit 0 to any one-digit multiple.
Thus every positive power of ten qualifies, but twice such a power never does. -/

namespace OMA.S_oeis_a029795

private theorem digitSet (j d : ℕ) (hj : 0 < j) (hd : 0 < d) (h : d < 10) :
    (Nat.digits 10 (10 ^ j * d)).toFinset = {0, d} := by
  rw [Nat.digits_base_pow_mul (by norm_num) hd, Nat.digits_of_lt 10 d (by omega) h]
  ext x
  simp [Nat.ne_of_gt hj, or_comm]

private theorem qualifies (j : ℕ) (hj : 0 < j) : P (10 ^ j) := by
  have digits (i : ℕ) (hi : 0 < i) : (Nat.digits 10 (10 ^ i)).toFinset = {0, 1} := by
    simpa using digitSet i 1 hi (by decide) (by decide)
  unfold P
  rw [← pow_mul, digits j hj, digits (j * 3) (by omega)]

private theorem excluded (j : ℕ) (hj : 0 < j) : ¬ P (10 ^ j * 2) := by
  unfold P
  rw [mul_pow, ← pow_mul, digitSet j 2 hj (by decide) (by decide)]
  rw [show (2 : ℕ)^3 = 8 by decide, digitSet (j * 3) 8 (by omega) (by decide) (by decide)]
  decide

theorem counter : ¬ (type_of% @main) := by
  rintro ⟨m, N, h⟩
  have inf : (Set.ofPred P).Infinite := Set.infinite_of_forall_exists_gt fun x =>
    ⟨10 ^ (x + 1), qualifies _ (by omega), by
      have := Nat.lt_pow_self (by decide : 1 < 10) (n := x + 1)
      omega⟩
  let j := m + N + 1
  have hj : j < 10 ^ j := Nat.lt_pow_self (by decide)
  let k := 10 ^ j * 2
  have hk : m + N ≤ k := by dsimp [k, j] at *; omega
  have mem : P (a (k - m)) := Nat.nth_mem_of_infinite inf _
  rw [h (k - m) (by omega), Nat.add_sub_of_le (by omega : m ≤ k)] at mem
  exact excluded j (by dsimp [j]; omega) mem

end OMA.S_oeis_a029795

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a029795.main) := OMA.S_oeis_a029795.counter
