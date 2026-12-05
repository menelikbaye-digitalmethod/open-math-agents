import OMAStatements.S_oeis_a364824

open OMA.S_oeis_a364824 in
theorem OMA.solution : type_of% @OMA.S_oeis_a364824.main := by
  have hnp : ∀ p, p + 1 < nextPrime p ∧ (nextPrime p).Prime := by
    intro p; unfold nextPrime
    exact ⟨Nat.le_nth_count Nat.infinite_setOfPred_prime (p + 2),
      Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _⟩
  have hpos : ∀ n, 0 < prefixProduct n := by
    intro n; induction n with
    | zero => simp [prefixProduct]
    | succ n ih =>
      change 0 < prefixProduct n * term n
      exact Nat.mul_pos ih (by have := (hnp (prefixProduct n)).1; unfold term; omega)
  have hdvd : ∀ {i n}, i < n → term i ∣ prefixProduct n := by
    intro i n h; induction n with
    | zero => omega
    | succ n ih =>
      change term i ∣ prefixProduct n * term n
      rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | rfl
      · exact dvd_mul_of_dvd_left (ih h) _
      · exact dvd_mul_left _ _
  have hne : ∀ {i j}, i < j → term i ≠ term j := by
    intro i j h he
    obtain ⟨h1, hp⟩ := hnp (prefixProduct j)
    have hd : term j ∣ nextPrime (prefixProduct j) := by
      rw [show nextPrime (prefixProduct j) = prefixProduct j + term j by unfold term; omega]
      exact dvd_add (he ▸ hdvd h) (dvd_refl _)
    have := hpos j
    rcases (Nat.dvd_prime hp).mp hd with h | h <;> unfold term at h <;> omega
  intro h n
  have hprime : Nat.nth Nat.Prime (primeRank n - 1) = term n := by
    simpa [primeRank] using Nat.nth_count (h n)
  have hex : ∃ i, term i = Nat.nth Nat.Prime (primeRank n - 1) := ⟨n, hprime.symm⟩
  have hfind : Nat.find hex = n := by
    have he := (Nat.find_spec hex).trans hprime
    rcases lt_trichotomy (Nat.find hex) n with hlt | heq | hlt
    · exact absurd he (hne hlt)
    · exact heq
    · exact absurd he.symm (hne hlt)
  simp [position, hex, hfind]
