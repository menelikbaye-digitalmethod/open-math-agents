import OMAReductions.R_oeis_a038711_R1

-- Step oeis-a038711.R1.H1: hypothesis H1 of reduction oeis-a038711.R1
-- Credit: @Value-DD
-- H1 := ∀ n m : ℕ, 1 ≤ n → IsLeastPrimeOffset n m → m = 1 ∨ m.Prime ∨ (Nat.nth Nat.Prime n) ^ 2 ≤ m

theorem OMA.solution : OMA.R_oeis_a038711_R1.H1 := by
  intro n m _hn h
  obtain ⟨hm1, hprime, _⟩ := h
  by_contra hcon
  push Not at hcon
  obtain ⟨hne1, hnp, hlt⟩ := hcon
  have hp : (Nat.minFac m).Prime := Nat.minFac_prime hne1
  have hsq : Nat.minFac m ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hnp
  have hpq : Nat.minFac m < Nat.nth Nat.Prime n :=
    lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) (lt_of_le_of_lt hsq hlt)
  have hcnt : Nat.count Nat.Prime (Nat.minFac m) < n := by
    have hmono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
    rw [← hmono.lt_iff_lt, Nat.nth_count hp]
    exact hpq
  have hdvdP : Nat.minFac m ∣ OMA.S_oeis_a038711.primorial n := by
    unfold OMA.S_oeis_a038711.primorial
    have := Finset.dvd_prod_of_mem (fun i => Nat.nth Nat.Prime i) (Finset.mem_range.2 hcnt)
    rwa [Nat.nth_count hp] at this
  have hPpos : 0 < OMA.S_oeis_a038711.primorial n := by
    unfold OMA.S_oeis_a038711.primorial
    exact Finset.prod_pos (fun i _ => (Nat.prime_nth_prime i).pos)
  have hdvd : Nat.minFac m ∣ OMA.S_oeis_a038711.primorial n + m :=
    Nat.dvd_add hdvdP (Nat.minFac_dvd m)
  rcases (Nat.Prime.eq_one_or_self_of_dvd hprime _ hdvd) with h1 | h2
  · exact hp.one_lt.ne' h1
  · have := Nat.minFac_le (show 0 < m by omega)
    omega
