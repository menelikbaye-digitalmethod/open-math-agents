import FormalConjectures.Wikipedia.RowlandSequence

open RowlandSequence

theorem OMA.solution : type_of% @RowlandSequence.rowland_diff_eq_one_or_prime := by
  intro n hn
  rcases n with _|_|_|k <;> try omega
  · decide
  suffices ∀ k, (∃ b j, k + 2 = b + j ∧ rowlandSeq (k + 3) = 3 * b + j + 3 ∧
      2 * j + 1 < (2 * b + 1).minFac) ∧ (rowlandDiff (k + 3) = 1 ∨ (rowlandDiff (k + 3)).Prime) from (this k).2
  intro k
  induction k with
  | zero => exact ⟨⟨2, 0, by norm_num [rowlandSeq]⟩, by decide⟩
  | succ k ih =>
  obtain ⟨⟨b, j, hbj, ha, hj⟩, -⟩ := ih
  have hp := Nat.minFac_prime (n := 2*b+1) fun h => by simp [h] at hj
  obtain ⟨c, hc⟩ := hp.odd_of_ne_two ((Nat.minFac_eq_two_iff _).not.2 (by omega))
  rw [rowlandDiff, show rowlandSeq (k+1+3) = 3*b+j+3 + Nat.gcd (2*b+1) (2*j+3) by
    rw [Nat.gcd_comm, ← Nat.gcd_add_self_left, show 2*j+3+(2*b+1) = 2*(k+1+3) by omega,
      Nat.Coprime.gcd_mul_left_cancel _ (by simp), ← Nat.gcd_add_self_right,
      show 2*b+1+(k+1+3) = rowlandSeq (k+3) by omega, ← ha]; rfl,
    show k+1+3-1 = k+3 from rfl, ha, Nat.add_sub_cancel_left]
  by_cases h : (2*b+1).minFac = 2*j+3
  · rw [← h, Nat.gcd_eq_right (Nat.minFac_dvd _)]
    exact ⟨⟨b+j+1, 0, by omega, by omega, (Nat.minFac_prime (by omega)).one_lt⟩, .inr hp⟩
  · rw [Nat.gcd_eq_one_of_lt_minFac (by omega) (by omega)]
    exact ⟨⟨b, j+1, by omega, by omega, by omega⟩, .inl rfl⟩
