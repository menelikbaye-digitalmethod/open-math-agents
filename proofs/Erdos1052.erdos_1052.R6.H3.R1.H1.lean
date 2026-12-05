import OMAReductions.R_Erdos1052_erdos_1052_R6_H3_R1

/-! In `ZMod 3`, a power of `-1` equals one only at even exponents. The resulting odd square is
one modulo four, so adding one gives exactly one factor of two. -/

-- First proof: @futurum-dev (#64096).
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R6_H3_R1.H1 := by
  intro n _ _ _ h3 p hp
  obtain ⟨hp2, hp⟩ := Finset.mem_erase.mp hp
  obtain ⟨hpp, hpd, hn⟩ := Nat.mem_primeFactors.mp hp
  set e := n.factorization p
  have he : 0 < e := hpp.factorization_pos_of_dvd hn hpd
  have hodd := hpp.odd_of_ne_two hp2
  have h2 := Nat.odd_iff.mp (hodd.pow (n := e))
  have hmod : p ^ e % 3 = 1 := h3 p hp hp2
  have hge := hpp.two_le.trans (Nat.le_self_pow he.ne' p)
  refine ⟨by omega, by omega, fun hp3 => ?_⟩
  have hev : Even e := by
    by_contra h
    have hz : (p : ZMod 3) ^ e = 1 := by
      rw [← Nat.cast_pow, ← ZMod.natCast_mod (p ^ e) 3, hmod, Nat.cast_one]
    rw [← ZMod.natCast_mod p 3, hp3, Nat.cast_ofNat, show (2 : ZMod 3) = -1 by decide,
      (Nat.not_even_iff_odd.mp h).neg_one_pow] at hz
    exact (by decide : (-1 : ZMod 3) ≠ 1) hz
  refine ⟨hev, by obtain ⟨k, hk⟩ := hev; omega, ?_⟩
  have h4 : p ^ e % 4 = 1 := by
    obtain ⟨k, hk⟩ := hev
    rw [hk, pow_add, ← sq]
    exact_mod_cast Int.sq_mod_four_eq_one_of_odd ((Int.odd_coe_nat _).2 (hodd.pow (n := k)))
  have hval (k : ℕ) := Nat.prime_two.pow_dvd_iff_le_factorization (n := 1 + p ^ e)
    (k := k) (by positivity)
  have h₁ := hval 1
  have h₂ := hval 2
  norm_num only [pow_one, Nat.reducePow] at h₁ h₂
  omega
