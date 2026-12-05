import OMAReductions.R_OeisA236998_conjecture_1_R2

-- Step H1 of reduction OeisA236998.conjecture_1.R2 (reductions/OeisA236998.conjecture_1.R2.lean)
-- Credit: @julianibarz

theorem OMA.solution : OMA.R_OeisA236998_conjecture_1_R2.H1 := by
  intro n p _ hp h hpos
  rw [OeisA236998.a] at hpos
  obtain ⟨k, hk, hterm⟩ :=
    (Finset.sum_pos_iff_of_nonneg fun _ _ => Nat.zero_le _).mp hpos
  have hs : IsSquare (k.totient * (n - k).totient) := by
    by_contra hn
    simp [hn] at hterm
  rw [Finset.mem_Icc] at hk
  have hdiv : p ∣ k ↔ p ∣ n - k := by
    rcases h with hd | hlarge
    · rw [← Nat.add_sub_of_le (show k ≤ n by omega)] at hd
      exact ⟨fun hdk => (Nat.dvd_add_iff_right hdk).mpr hd,
        fun hdy => (Nat.dvd_add_iff_left hdy).mpr hd⟩
    · have hk' : ¬ p ∣ k := fun hdk =>
        (show k < p by omega).not_ge (Nat.le_of_dvd (by omega) hdk)
      have hy' : ¬ p ∣ n - k := fun hdy =>
        (show n - k < p by omega).not_ge (Nat.le_of_dvd (by omega) hdy)
      simp [hk', hy']
  have hscaled : IsSquare ((p * k).totient * (p * (n - k)).totient) := by
    obtain ⟨c, hc, hc'⟩ : ∃ c : ℕ,
        (p * k).totient = c * k.totient ∧
          (p * (n - k)).totient = c * (n - k).totient := by
      by_cases hdk : p ∣ k
      · exact ⟨p, Nat.totient_mul_of_prime_of_dvd hp hdk,
          Nat.totient_mul_of_prime_of_dvd hp (hdiv.mp hdk)⟩
      · exact ⟨p - 1, Nat.totient_mul_of_prime_of_not_dvd hp hdk,
          Nat.totient_mul_of_prime_of_not_dvd hp (fun hdy => hdk (hdiv.mpr hdy))⟩
    obtain ⟨r, hr⟩ := hs
    refine ⟨c * r, ?_⟩
    rw [hc, hc', mul_mul_mul_comm, hr]
    exact (mul_mul_mul_comm c c r r)
  have hbound : 2 * (p * k) < p * n := by
    simpa only [mul_left_comm 2 p k] using
      Nat.mul_lt_mul_of_pos_left (show 2 * k < n by omega) hp.pos
  have hpk : 0 < p * k := Nat.mul_pos hp.pos (by omega)
  rw [OeisA236998.a]
  apply (Finset.sum_pos_iff_of_nonneg fun _ _ => Nat.zero_le _).mpr
  refine ⟨p * k, Finset.mem_Icc.mpr ?_, ?_⟩
  · omega
  · rw [← Nat.mul_sub_left_distrib]
    simp [hscaled]
