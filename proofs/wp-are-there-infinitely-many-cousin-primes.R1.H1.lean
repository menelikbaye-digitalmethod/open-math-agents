import OMAReductions.R_wp_are_there_infinitely_many_cousin_primes_R1

theorem P (m) (h : m % 6 = 1 ∨ m % 6 = 5) (H : ∀ q : ℕ, q.Prime → 5 ≤ q → q ^ 2 ≤ m → ¬ q ∣ m) (h1 : 1 < m) : m.Prime := by
  by_contra hp
  have p := Nat.minFac_prime (by omega : m ≠ 1)
  have d := Nat.minFac_dvd m
  refine H _ p (by_contra fun _ => ?_) (Nat.minFac_sq_le_self (by omega) hp) d
  have := p.two_le
  interval_cases m.minFac <;> first | omega | norm_num at p

theorem OMA.solution : OMA.R_wp_are_there_infinitely_many_cousin_primes_R1.H1 := fun h => Set.infinite_of_forall_exists_gt fun N => by
  obtain ⟨k, hk, hq⟩ := h N
  exact ⟨6 * k + 1, ⟨P _ (by omega) (fun q a b c => (hq q a b (by omega)).1) (by omega), P _ (by omega) (fun q a b c => (hq q a b c).2) (by omega)⟩, by omega⟩
