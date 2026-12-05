import OMAStatements.S_oeis_a213244

-- Original formalization by @ivillar.
open PowerSeries OMA.S_oeis_a213244

private theorem cp (n : ℕ) (hn : n ≠ 0) : a n = (2 ^ n - 1) / (2 ^ n - 1).gcd 5 := by
  let G := GaloisField 2 n
  let P := (powMonoidHom 5 : Gˣ →* Gˣ).range
  let f (u : P) : {x : G // x ≠ 0 ∧ ∃ y : G, y ^ 5 = x} :=
    ⟨u.1, u.1.ne_zero, by obtain ⟨v, hv⟩ := u.2; exact ⟨v, by simp [← hv]⟩⟩
  have e := Equiv.ofBijective f ⟨fun u v h => Subtype.ext (Units.ext (congrArg Subtype.val h)), by
    rintro ⟨x, hx, y, rfl⟩
    have hy : y ≠ 0 := by rintro rfl; exact hx (by simp)
    exact ⟨⟨_, ⟨Units.mk0 y hy, rfl⟩⟩, rfl⟩⟩
  unfold a
  rw [← Nat.card_congr e, IsCyclic.card_powMonoidHom_range, Nat.card_units, GaloisField.card 2 n hn]

theorem OMA.solution : type_of% @OMA.S_oeis_a213244.main := by
  have g (m : ℕ) : (2 ^ (m + 4) - 1).gcd 5 = (2 ^ m - 1).gcd 5 := by
    rw [show 2 ^ (m+4) - 1 = (2^m - 1) + (2^m * 3) * 5 by
      have := @Nat.one_le_two_pow m
      rw [pow_add]
      omega, Nat.gcd_add_mul_right_left]
  have c n (hn : n ≠ 0) : ((2 ^ n - 1).gcd 5 : ℤ) * a n = 2 ^ n - 1 := by
    rw [cp n hn, ← Nat.cast_mul, Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
    push_cast [Nat.cast_sub Nat.one_le_two_pow]
    ring
  have r m : (a (m + 9) : ℤ) = 17 * a (m + 5) - 16 * a (m + 1) := by
    have h0 := c (m + 1) (by omega)
    have h1 := c (m + 1 + 4) (by omega)
    have h2 := c (m + 1 + 4 + 4) (by omega)
    simp only [g] at h1 h2
    apply mul_left_cancel₀ (show ((2 ^ (m + 1) - 1).gcd 5 : ℤ) ≠ 0 by simp)
    linear_combination h2 - 17 * h1 + 16 * h0
  refine ⟨fun n hn => ?_, ?_⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simpa using r m
  let F := mk (fun n => if n = 0 then (0 : ℚ) else a n)
  have h : F - C 17 * (X^4 * F) + C 16 * (X^8 * F) =
      X^1 + C 3 * X^2 + C 7 * X^3 + C 3 * X^4 + C 14 * X^5 + C 12 * X^6 + C 8 * X^7 := by
    ext n
    simp only [F, map_add, map_sub, coeff_C_mul, coeff_mk, coeff_X_pow_mul', coeff_X_pow]
    rcases lt_or_ge n 9 with hn | hn
    · interval_cases n <;> norm_num [cp]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have := congrArg (Int.cast : ℤ → ℚ) (r m)
    push_cast at this
    simp
    linarith
  rw [eq_mul_inv_iff_mul_eq (by simp)]
  convert h using 1 <;> simp only [map_ofNat] <;> ring
