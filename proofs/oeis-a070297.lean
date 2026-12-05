import OMAStatements.S_oeis_a070297

open OMA.S_oeis_a070297

-- Original proof: @avivorly.
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a070297.main := by
  suffices ∀ m, unrelated m ≠ 2 ∧ unrelated m ≠ 13 from ⟨fun m => (this m).1, fun m => (this m).2⟩
  intro m
  rcases lt_or_ge m 2 with h | h
  · interval_cases m <;> decide
  by_cases hm : m.Prime
  · suffices unrelated m = 0 by omega
    simp only [unrelated, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_Ico]
    exact fun k hk h => h.1 (Nat.coprime_of_lt_prime (by omega) hk.2 hm).symm
  let p := m.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  obtain ⟨M, hM⟩ : p ∣ m := Nat.minFac_dvd m
  have hM1 : M ≠ 1 := fun e => hm (by simpa [hM, e] using hp)
  have hq : p ≤ M.minFac := Nat.minFac_le_of_dvd (Nat.minFac_prime hM1).two_le
    (hM ▸ dvd_mul_of_dvd_right (Nat.minFac_dvd M) p)
  -- In the upper half of the cofactor range, no index divides M.
  have lower : (Finset.Ioo (M / 2) M).card ≤ unrelated m := by
    rw [hM, unrelated]
    refine Finset.card_le_card_of_injOn (p * ·) (fun j hj => ?_)
      (fun a _ b _ e => Nat.eq_of_mul_eq_mul_left hp.pos e)
    obtain ⟨lo, hi⟩ := Finset.mem_Ioo.mp hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr
      ⟨Nat.mul_pos hp.pos (by omega), Nat.mul_lt_mul_of_pos_left hi hp.pos⟩, ?_⟩
    rw [Nat.gcd_mul_left, Nat.mul_dvd_mul_iff_left hp.pos]
    refine ⟨fun e => hp.ne_one (Nat.eq_one_of_mul_eq_one_right e), fun dvd => ?_⟩
    have := Nat.eq_of_dvd_of_lt_two_mul (by omega) dvd (by omega)
    omega
  rcases lt_or_ge (unrelated m) 14 with small | large
  · simp only [Nat.card_Ioo] at lower
    have : M ≤ 28 := by omega
    have := hp.two_le
    rw [hM]
    interval_cases M <;> norm_num at hq <;> interval_cases p <;>
      first | (norm_num at hp; done) | decide
  · omega
