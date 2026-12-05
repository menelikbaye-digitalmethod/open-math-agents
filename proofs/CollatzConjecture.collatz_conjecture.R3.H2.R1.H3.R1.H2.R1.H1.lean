import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3_H2_R1_H3_R1_H2_R1

-- Credit: @Oceanswave

/-!
# Proof of `CollatzConjecture.collatz_conjecture.R3.H2.R1.H3.R1.H2.R1.H1`

Chooses the scale `L = max (C * b) X₀`. Using `L < 2 ^ L ≤ 64 ^ L * b`, we have `X₀ ≤ 64 ^ L * b`
and `(f (64 ^ L * b)) ^ r ≤ (C * b) * 2 ^ (6 * L) < 2 ^ (7 * L) ≤ (2 ^ L) ^ r`, forcing
`f (64 ^ L * b) < 2 ^ L`.
-/

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R3_H2_R1_H3_R1_H2_R1.H1 := by
  intro f r C X₀ b hr hb hbound
  let L : ℕ := max (C * b) X₀
  refine ⟨L, ?_⟩
  have hCb_lt : C * b < 2 ^ L :=
    lt_of_le_of_lt (le_max_left (C * b) X₀) L.lt_two_pow_self
  have hX0_le : X₀ ≤ 64 ^ L * b := by
    have hL_le : L ≤ 2 ^ L := L.lt_two_pow_self.le
    have h2_le : 2 ^ L ≤ 64 ^ L := Nat.pow_le_pow_left (by decide : 2 ≤ 64) L
    have h64_le : 64 ^ L ≤ 64 ^ L * b := Nat.le_mul_of_pos_right (64 ^ L) hb
    exact le_trans (le_max_right (C * b) X₀) (le_trans hL_le (le_trans h2_le h64_le))
  have hf_pow : (f (64 ^ L * b)) ^ r ≤ C * (64 ^ L * b) := hbound (64 ^ L * b) hX0_le
  have h64 : 64 ^ L = 2 ^ (6 * L) := by
    rw [show (64 : ℕ) = 2 ^ 6 by decide, ← pow_mul]
  have hlt_pow : (f (64 ^ L * b)) ^ r < (2 ^ L) ^ r := by
    calc (f (64 ^ L * b)) ^ r
        ≤ C * (64 ^ L * b) := hf_pow
      _ = (C * b) * 2 ^ (6 * L) := by rw [h64]; ring
      _ < 2 ^ L * 2 ^ (6 * L) := Nat.mul_lt_mul_of_pos_right hCb_lt (by positivity)
      _ = 2 ^ (7 * L) := by rw [← pow_add, show L + 6 * L = 7 * L by ring]
      _ ≤ 2 ^ (r * L) := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul_right L (by omega))
      _ = (2 ^ L) ^ r := by rw [← pow_mul, mul_comm]
  by_contra hge
  have hle : 2 ^ L ≤ f (64 ^ L * b) := Nat.le_of_not_lt hge
  exact (Nat.not_lt.mpr (Nat.pow_le_pow_left hle r)) hlt_pow
