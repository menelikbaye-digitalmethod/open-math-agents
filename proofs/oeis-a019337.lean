import OMAStatements.S_oeis_a019337

theorem OMA.z : (7 : ZMod 7) = 0 := by decide

theorem OMA.s : ∀ r < 7, IsSquare ((r : ℕ) : ZMod 7) ↔ (r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 4) := by
  decide

theorem OMA.solution : type_of% @OMA.S_oeis_a019337.main := by
  rintro p ⟨hp, hord⟩ hp2
  have := Fact.mk hp
  have := hp.two_le
  have hp7 : p ≠ 7 := by
    rintro rfl
    rw [OMA.z, orderOf_eq_zero_iff'.mpr] at hord
    · norm_num at hord
    · intro n hn h
      rw [zero_pow hn.ne'] at h
      exact zero_ne_one h
  have hd : ¬ 7 ∣ p := fun h => hp7 ((Nat.prime_dvd_prime_iff_eq (by norm_num) hp).1 h).symm
  have h7 : (7 : ZMod p) ≠ 0 := fun h => hp7 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1
    ((ZMod.natCast_eq_zero_iff 7 p).1 (by exact_mod_cast h)))
  have hnsq : ¬ IsSquare (7 : ZMod p) := by
    intro hsq
    rw [ZMod.euler_criterion p h7] at hsq
    have := Nat.le_of_dvd (by omega) (hord ▸ orderOf_dvd_of_pow_eq_one hsq)
    omega
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  have hs := OMA.s (p % 7) (Nat.mod_lt _ (by norm_num))
  rw [ZMod.natCast_mod] at hs
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rcases (by omega : p % 4 = 1 ∨ p % 4 = 3) with h4 | h4
  · have key := ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := p) (q := 7) h4 (by norm_num)
    rw [Nat.cast_ofNat, hs] at key
    have := mt key.2 hnsq
    omega
  · have key := ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three (p := p) (q := 7) h4
      (by norm_num) hp7
    rw [Nat.cast_ofNat, hs] at key
    have := not_not.1 (mt key.2 hnsq)
    omega
