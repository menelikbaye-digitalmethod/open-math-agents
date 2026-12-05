import OMAStatements.S_oeis_a100350

open OMA.S_oeis_a100350

-- The first 18 positive powers of 2 cover the units modulo 27.
private theorem power_residue (r : Fin 27) (hr : r.val % 3 ≠ 0) :
    ∃ i : Fin 18, 2 ^ (i.val + 1) % 27 = r.val := by
  have covers : ∀ s : Fin 27, s.val % 3 ≠ 0 →
      ∃ i : Fin 18, 2 ^ (i.val + 1) % 27 = s.val := by decide
  exact covers r hr

private theorem prime_factorization_le_one {n : ℕ} (hn : n.Prime) :
    n.factorization 3 ≤ 1 := by
  rw [hn.factorization, Finsupp.single_apply]
  split <;> omega

theorem OMA.solution : type_of% @OMA.S_oeis_a100350.main := by
  refine (Set.finite_Iic (2 ^ 18 : ℕ)).subset ?_
  intro p hp
  change Good p at hp
  change p ≤ 2 ^ 18
  by_contra! hlarge
  have hthree : Nat.Prime 3 := by decide
  have hnot : ¬ 3 ∣ p := by
    intro hd
    have he := (Nat.prime_dvd_prime_iff_eq hthree hp.1).mp hd
    omega
  obtain ⟨i, hi⟩ := power_residue ⟨p % 27, Nat.mod_lt _ (by decide)⟩ (by
    change (p % 27) % 3 ≠ 0
    omega)
  change 2 ^ (i.val + 1) % 27 = p % 27 at hi
  have hpow : 2 ^ (i.val + 1) < p :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega)) hlarge
  have hd : 3 ^ 3 ∣ p - 2 ^ (i.val + 1) := by
    change 27 ∣ p - 2 ^ (i.val + 1)
    omega
  have hcount := (hthree.pow_dvd_iff_le_factorization
    (Nat.sub_ne_zero_of_lt hpow)).mp hd
  rcases hp.2 (i.val + 1) (by omega) hpow with hprime | ⟨a, b, ha, hb, hab⟩
  · have := prime_factorization_le_one hprime
    omega
  · rw [hab, Nat.factorization_mul ha.ne_zero hb.ne_zero, Finsupp.add_apply] at hcount
    have := prime_factorization_le_one ha
    have := prime_factorization_le_one hb
    omega
