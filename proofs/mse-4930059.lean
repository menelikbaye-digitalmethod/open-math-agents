import OMAStatements.S_mse_4930059

theorem OMA.disproof : ¬ (type_of% @OMA.S_mse_4930059.main) := by
  rintro ⟨p, P, R⟩
  have B : ∀ n, n + 2 ≤ p n := Nat.rec (P 0).two_le fun k _ => by rw [Nat.succ_eq_add_one]; have := R k; omega
  have := Fact.mk (P 2)
  have := B 2
  obtain ⟨e, _, t⟩ : ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ 3 ∣ (p 2 : ℤ) - e :=
    ⟨3 - 2 * (p 2 % 3 : ℕ), by have := (P 2).eq_one_or_self_of_dvd 3; omega⟩
  have K : ∀ j, (p (j + 2) : ℤ) = (p 2 - e) * 2 ^ j + e := fun j => by
    induction j with
    | zero => simp
    | succ k _ =>
      have := (P (k + 3)).eq_one_or_self_of_dvd 3
      have := B (k + 2)
      have := t.mul_right (2 ^ k)
      have := R (k + 2)
      ring_nf at *
      omega
  have := B (p 2 - 1 + 2)
  have := (Nat.dvd_prime (P (p 2 - 1 + 2))).1 <| (ZMod.natCast_eq_zero_iff _ (p 2)).1 <| by
    rw [← Int.cast_natCast, K]
    simp [ZMod.pow_card_sub_one_eq_one (p := p 2) (Ring.two_ne_zero (by rw [ZMod.ringChar_zmod_n]; omega))]
  omega
