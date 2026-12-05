import OMAStatements.S_oeis_a228916

open OMA.S_oeis_a228916 in
theorem OMA.solution : type_of% @OMA.S_oeis_a228916.main := fun n hn => by
  show 3 ∣ Nat.nth (fun m => (u m).Prime) (n - 1)
  by_cases hk : Nat.nth (fun m => (u m).Prime) (n - 1) = 0
  · rw [hk]; exact dvd_zero 3
  have hp := Nat.nth_mem_of_ne_zero hk
  have hlt := Nat.nth_lt_nth' (p := fun m => (u m).Prime) (show 0 < n - 1 by omega) (Nat.lt_card_toFinset_of_nth_ne_zero hk)
  have hp12 (m : ℕ) : u (m + 12) % 10 = u m % 10 ∧ u (m + 13) % 10 = u (m + 1) % 10 := by
    induction m with | zero => decide | succ k ih =>
      have : u (k + 14) = 3 * u (k + 13) + u (k + 12) := rfl
      have : u (k + 2) = 3 * u (k + 1) + u k := rfl
      show u (k + 13) % 10 = u (k + 1) % 10 ∧ u (k + 14) % 10 = u (k + 2) % 10
      exact ⟨ih.2, by omega⟩
  have hmd (q r : ℕ) : u (r + 12 * q) % 10 = u r % 10 := by
    induction q with | zero => simp | succ q ih => rw [show r + 12 * (q + 1) = r + 12 * q + 12 by ring, (hp12 _).1, ih]
  have hmo : Monotone u := monotone_nat_of_le_succ fun k => by
    cases k with | zero => decide | succ k => have : u (k + 2) = 3 * u (k + 1) + u k := rfl; show u (k + 1) ≤ u (k + 2); omega
  set m := Nat.nth (fun m => (u m).Prime) (n - 1)
  have hm : u m % 10 = u (m % 12) % 10 := by have h := hmd (m / 12) (m % 12); rwa [Nat.mod_add_div] at h
  have hr := (by decide : ∀ r < 12, (r % 3 = 2 → u r % 10 % 2 = 0) ∧ (r % 3 = 1 → u r % 10 % 5 = 0)) (m % 12) (Nat.mod_lt _ (by decide))
  rcases (by omega : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2) with h | h | h
  · exact Nat.dvd_of_mod_eq_zero h
  · by_cases hm1 : m = 1
    · exact absurd (Nat.nth_eq_zero_mono (show ¬(u 0).Prime from Nat.not_prime_one) (Nat.zero_le _) (by omega)) hk
    · have := hmo (show 4 ≤ m by omega); have : u 4 = 175 := rfl; have := hr.2 (by omega)
      rcases hp.eq_one_or_self_of_dvd 5 (by omega) with h' | h' <;> omega
  · have := hmo (show 2 ≤ m by omega); have : u 2 = 16 := rfl; have := hr.1 (by omega)
    rcases hp.eq_one_or_self_of_dvd 2 (by omega) with h' | h' <;> omega
