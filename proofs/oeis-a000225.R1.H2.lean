import OMAReductions.R_oeis_a000225_R1

/-!
# The Fermat divisor for A000225

The divisor argument follows the proof by @ehsanmok. For its size, put
`k-j = 2^t u` with `u` odd. Since `t < n` and `n ≥ 3`,
the exponent gap `2^n - 2^t` is at least four. This bounds the Fermat
divisor directly, without decomposing the outer power into a square.
Shorter proof: @William7743.
-/

private lemma double_pow_le {a b : ℕ} (h : a < b) : 2 * 2^a ≤ 2^b := by
  rw [← pow_succ']
  exact Nat.pow_le_pow_right (by decide) h

theorem OMA.solution : OMA.R_oeis_a000225_R1.H2 := by
  intro n hn j k hjk hk hprime
  rw [Nat.sub_add_cancel Nat.one_le_two_pow] at hprime
  obtain ⟨t, u, hu, hd⟩ := Nat.exists_eq_two_pow_mul_odd (n := k-j) (by omega)
  have step := Nat.le_mul_of_pos_right (2^t) hu.pos
  have ht : t < n := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by omega)
  have hF := Finset.dvd_prod_of_mem Nat.fermatNumber (Finset.mem_range.mpr ht)
  rw [Nat.prod_fermatNumber] at hF
  simp only [Nat.fermatNumber] at hF
  have hsum := (hu.nat_add_dvd_pow_add_pow (2^(2^t)) 1).mul_left (2^j)
  rw [one_pow, ← pow_mul, ← hd, Nat.mul_add, mul_one, ← pow_add,
    Nat.add_sub_of_le hjk.le] at hsum
  have divisor : 2^(2^t)+1 ∣ 2^(2^n)-2^j-2^k-1 := by
    convert Nat.dvd_sub hF hsum using 1
    omega
  have gap : 2^t+4 ≤ 2^n := by
    have half := double_pow_le ht
    have eight := Nat.pow_le_pow_right (by decide : 0 < 2) hn
    omega
  have room : 16 * 2^(2^t) ≤ 2^(2^n) := by
    simpa [pow_add, Nat.mul_comm, Nat.reducePow] using Nat.pow_le_pow_right (by decide : 0 < 2) gap
  have below := double_pow_le hjk
  have above := double_pow_le (show k < 2^n by omega)
  have positive := Nat.one_le_two_pow (n := 2^t)
  rcases hprime.eq_one_or_self_of_dvd _ divisor with h | h <;> omega
