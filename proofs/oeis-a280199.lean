import OMAStatements.S_oeis_a280199

lemma G {m x : ℕ} (h : x < m) : (1 < x ∧ x < m - 1) ↔ ∀ c : ℤ, c.natAbs ≤ 1 → ¬ (m:ℤ) ∣ x - c :=
  ⟨fun ⟨h1, h2⟩ c hc hd => by have := Int.le_of_dvd (by omega) hd; omega, fun H => by
    by_contra
    rcases (by omega : x ≤ 1 ∨ x = m - 1) with h' | h'
    exacts [H x (by omega) (by simp), H (-1) (by simp) ⟨1, by omega⟩]⟩

lemma P {n m a : ℕ} (h0 : n ≠ 0) (h : a ^ (n - 1) ≡ 1 [MOD m]) : a ^ n ≡ a [MOD m] := by
  simpa [pow_sub_one_mul h0] using h.mul_right a

theorem OMA.solution : type_of% @OMA.S_oeis_a280199.main := fun n => ⟨fun ⟨hn, hp, a, h1, h2, h3⟩ => by
    have h4 := Nat.modEq_iff_dvd.1 (P (by omega) h3)
    push_cast at h4
    have := (G (a.mod_lt (by omega : n > 0))).2 fun c hc hd => (G (by omega)).1 ⟨h1, h2⟩ (c ^ n)
      (Int.natAbs_pow c n ▸ pow_le_one₀ (by omega) hc) (by
        have := dvd_sub_pow_of_dvd_sub (by simpa using (Nat.modEq_iff_dvd.1 (Nat.mod_modEq a n)).add hd) 1
        simp at this
        simpa using h4.add this)
    exact ⟨hn, hp, a % n, this.1, by omega, ((Nat.mod_modEq a n).pow _).trans (h3.of_dvd ⟨n, sq n⟩)⟩,
  fun ⟨hn, hp, b, h1, h2, h3⟩ => by
    have := (G ((b ^ n).mod_lt (by positivity : n ^ 2 > 0))).2 fun c hc hd => (G (by omega : b < n)).1 ⟨h1, by omega⟩ c hc (by
      simpa using (dvd_trans ⟨(n:ℤ), by push_cast; ring⟩ hd).sub (Nat.modEq_iff_dvd.1
        ((P (by omega) h3).symm.trans ((Nat.mod_modEq _ _).symm.of_dvd ⟨n, sq n⟩))))
    exact ⟨hn, hp, _, this.1, this.2, ((Nat.mod_modEq _ _).pow _).trans (Nat.modEq_iff_dvd.2 (by
      simpa [← pow_mul, mul_comm] using dvd_sub_pow_of_dvd_sub (Nat.modEq_iff_dvd.1 h3) 1))⟩⟩
