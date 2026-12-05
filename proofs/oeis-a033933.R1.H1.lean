import OMAReductions.R_oeis_a033933_R1

-- Step oeis-a033933.R1.H1: hypothesis H1 of reduction oeis-a033933.R1
-- Credit: @Value-DD
-- H1 := ∀ n m : ℕ, 3 ≤ n → IsLeast {k : ℕ | (n.factorial - k).Prime} m → m = 1 ∨ m.Prime ∨ (n + 1) ^ 2 ≤ m

theorem a0339_factorial_not_prime (n : ℕ) (hn : 3 ≤ n) : ¬ (Nat.factorial n).Prime := by
  intro h
  have h2 := h.eq_one_or_self_of_dvd 2 (Nat.dvd_factorial (by norm_num) (by omega))
  have h3 := h.eq_one_or_self_of_dvd 3 (Nat.dvd_factorial (by norm_num) hn)
  omega

theorem OMA.solution : OMA.R_oeis_a033933_R1.H1 := by
  intro n m hn h
  obtain ⟨hmem, hleast⟩ := h
  simp only [Set.mem_ofPred] at hmem
  by_contra hcon
  push Not at hcon
  obtain ⟨hne1, hnp, hlt⟩ := hcon
  have hnf := a0339_factorial_not_prime n hn
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp at hmem
    exact hnf hmem
  have hmlt : m < Nat.factorial n := by
    by_contra hge
    have : Nat.factorial n - m = 0 := by omega
    rw [this] at hmem
    exact Nat.not_prime_zero hmem
  have hp : (Nat.minFac m).Prime := Nat.minFac_prime hne1
  have hsq : Nat.minFac m ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hnp
  have hpn : Nat.minFac m < n + 1 :=
    lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) (lt_of_le_of_lt hsq hlt)
  have hdvdF : Nat.minFac m ∣ Nat.factorial n :=
    Nat.dvd_factorial hp.pos (by omega)
  have hdvd : Nat.minFac m ∣ Nat.factorial n - m :=
    Nat.dvd_sub hdvdF (Nat.minFac_dvd m)
  rcases hmem.eq_one_or_self_of_dvd _ hdvd with h1 | h2
  · exact hp.one_lt.ne' h1
  obtain ⟨q, hq, hnq, hq2⟩ := Nat.exists_prime_lt_and_le_two_mul n (by omega)
  have hfac : 2 * n ≤ Nat.factorial n := by
    have e := Nat.mul_factorial_pred (show n ≠ 0 by omega)
    have f : Nat.factorial 2 ≤ Nat.factorial (n - 1) := Nat.factorial_le (by omega)
    have : 2 * n ≤ n * Nat.factorial (n - 1) := by
      rw [Nat.mul_comm 2 n]
      exact Nat.mul_le_mul_left n (by simpa using f)
    omega
  have hqne : q ≠ Nat.factorial n := fun e => hnf (e ▸ hq)
  have hk : (Nat.factorial n - q) ∈ {k : ℕ | (n.factorial - k).Prime} := by
    simp only [Set.mem_ofPred]
    rwa [Nat.sub_sub_self (by omega)]
  have := hleast hk
  omega
