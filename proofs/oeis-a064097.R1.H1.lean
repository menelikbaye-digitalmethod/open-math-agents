import OMAReductions.R_oeis_a064097_R1

theorem OMA.solution : OMA.R_oeis_a064097_R1.H1 := by
  intro a h p m
  have k (n) : n ≤ 2 ^ a n := by
    induction n using Nat.strong_induction_on with | _ n ih =>
    by_cases q : n.Prime
    · have := q.two_le
      have := ih (n - 1) (by omega)
      rw [p n q, pow_add]; omega
    obtain g | g := le_or_gt n 1
    · interval_cases n <;> simp [h]
    obtain ⟨d, ⟨c, rfl⟩, e, f⟩ := Nat.exists_dvd_of_not_prime2 g q
    rw [m d c e (by nlinarith), pow_add]
    exact Nat.mul_le_mul (ih d f) (ih c (by nlinarith))
  exact fun n _ => (Nat.log_mono_right (k n)).trans (Nat.log_pow one_lt_two _).le
