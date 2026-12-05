import OMAStatements.S_oeis_a280738

open OMA.S_oeis_a280738

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a280738.main) := by
  rintro ⟨s, ⟨_, _, _, hpairs⟩, _, _, h⟩
  have hs2 : Squarefree (2 : ℕ) := Nat.prime_two.squarefree
  have hs5 : Squarefree (5 : ℕ) := (by decide : Nat.Prime 5).squarefree
  obtain ⟨n, hn, h2, h6, _⟩ :=
    h 2 6 5 hs2 (by decide +kernel) hs5 (by decide) (by decide) (by decide) 1
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have get (x y : ℕ) (hv : 2 ∣ ((x.gcd y).primeFactors.prod id)) :
      2 ∣ x ∧ 2 ∣ y := by
    obtain ⟨p, hp, hdiv⟩ := (Prime.dvd_finsetProd_iff (Nat.prime_iff.mp Nat.prime_two) id).mp hv
    have hpeq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two
      (Nat.prime_of_mem_primeFactors hp)).mp hdiv
    subst p
    exact Nat.dvd_gcd_iff.mp (Nat.dvd_of_mem_primeFactors hp)
  have l := get (s m) (s (m + 1)) (by rw [← h2]; simp [term])
  have r := get (s (m + 1)) (s (m + 2)) (by
    change 2 ∣ term s (m + 1 + 1)
    rw [h6]
    decide)
  exact (hpairs 2 m Nat.prime_two l.2).mp l.1 r.2
