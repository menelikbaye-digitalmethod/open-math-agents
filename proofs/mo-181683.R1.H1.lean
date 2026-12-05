import OMAReductions.R_mo_181683_R1

lemma L {r a b : ℕ} (h : r ^ 2 ∣ a * b) (hb : 0 < b) (hl : b < r ^ 2) : ∃ p, p.Prime ∧ p ∣ r ∧ p ∣ a :=
  Nat.Prime.not_coprime_iff_dvd.1 fun c => by
    have := Nat.le_of_dvd hb ((c.pow_left 2).dvd_of_dvd_mul_left h); omega

theorem OMA.solution : OMA.R_mo_181683_R1.H1 := by
  intro r s _ _ _ h
  obtain ⟨k, e | e⟩ := Nat.even_or_odd' (r - s)
  · rw [show (r : ℤ) - s = 2 * k by omega] at h
    have := (Dvd.intro _ rfl).trans ((Dvd.intro _ rfl).trans h)
    ring_nf at this; omega
  rw [show (r : ℤ) - s = 2 * k + 1 by omega, show (2 * (k : ℤ) + 1) ^ 4 - 1 = 4 * (2 * k * (k + 1) * (2 * k * (k + 1) + 1)) by ring] at h
  have h : r ^ 2 ∣ 2 * k * (k + 1) * (2 * k * (k + 1) + 1) := by
    exact_mod_cast (mul_dvd_mul_iff_left four_ne_zero).1 ((Dvd.intro _ rfl).trans h)
  have : 2 * k + 1 < r := by omega
  rw [e, show (2 * k + 1) ^ 2 / 2 = 2 * k * (k + 1) by ring_nf; omega]
  have : 0 < k := by omega
  obtain ⟨p, hp, a, b⟩ := L h (by positivity) (by nlinarith)
  obtain ⟨q, hq, c, d⟩ := L (by rwa [mul_comm] at h) (by positivity) (by nlinarith)
  exact ⟨p, q, hp, hq, by rintro rfl; exact hp.not_dvd_one ((Nat.dvd_add_right b).1 d), a, c, b, d⟩
