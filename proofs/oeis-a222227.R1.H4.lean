import OMAReductions.R_oeis_a222227_R1

-- Credit: @manolosake

theorem OMA.solution : OMA.R_oeis_a222227_R1.H4 := by
  apply (Set.finite_lt_nat 6).subset
  intro k hk
  change k < 6
  obtain ⟨hmod, hprime, _⟩ := hk
  by_contra! hlarge
  let y := (2 : ℕ) ^ (k / 2)
  have hy : 8 ≤ y := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega : 3 ≤ k / 2)
  have hpow : y ^ 2 = (2 : ℕ) ^ k := by
    dsimp [y]
    rw [← pow_mul, show k / 2 * 2 = k by omega]
  let t := y - 3
  have ht : y = t + 3 := (Nat.sub_add_cancel (by omega)).symm
  have hfac : y ^ 2 - 9 = t * (y + 3) := by
    rw [ht, show (t + 3) ^ 2 = t * (t + 3 + 3) + 9 by ring]
    simp
  rw [← hpow, hfac] at hprime
  exact (Nat.not_prime_mul (show t ≠ 1 by omega) (show y + 3 ≠ 1 by omega)) hprime
