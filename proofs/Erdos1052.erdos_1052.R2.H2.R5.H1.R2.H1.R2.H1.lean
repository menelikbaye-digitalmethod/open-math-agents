import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R5_H1_R2_H1_R2

/-! Prime divisors of the quotient by three give the required order. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H1_R2_H1_R2.H1 := by
  intro p hp hp3
  have ho := hp.odd_of_ne_two (by omega)
  have hdiv : 3 ∣ 2 ^ p + 1 := by
    simpa using ho.nat_add_dvd_pow_add_pow 2 1
  obtain ⟨m, hm⟩ := hdiv
  have hlarge : 2 ^ 3 ≤ 2 ^ p := Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨q, hq, hqm⟩ := Nat.exists_prime_and_dvd (n := m) (by omega)
  have hqd : q ∣ 2 ^ p + 1 := hm ▸ dvd_mul_of_dvd_right hqm 3
  have hq3 : q ≠ 3 := by
    intro heq
    subst q
    obtain ⟨k, hk⟩ := hqm
    have h9 : 9 ∣ 2 ^ p + 1 := ⟨k, by omega⟩
    have hz := (ZMod.natCast_eq_zero_iff _ _).2 h9
    push_cast at hz
    have expand (n : ℕ) : (-2 : ZMod 9) ^ n = 1 - 3 * n := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, ih, Nat.cast_succ]
        have nine : (9 : ZMod 9) = 0 := by decide
        linear_combination (n : ZMod 9) * nine
    have e := expand p
    rw [ho.neg_pow] at e
    have zero : ((3 * p : ℕ) : ZMod 9) = 0 := by
      push_cast
      linear_combination e + hz
    have hd := (ZMod.natCast_eq_zero_iff _ _).1 zero
    have h3p : 3 ∣ p := by omega
    exact (by omega : 3 ≠ p) ((Nat.prime_dvd_prime_iff_eq (by decide) hp).1 h3p)
  refine ⟨q, hq, hqd, ?_⟩
  let : Fact p.Prime := ⟨hp⟩
  apply orderOf_eq_prime
  · have hz := (ZMod.natCast_eq_zero_iff _ _).2 hqd
    push_cast at hz
    rw [ho.neg_pow]
    linear_combination -hz
  · intro he
    have hz : ((3 : ℕ) : ZMod q) = 0 := by
      push_cast
      linear_combination -he
    exact hq3 ((Nat.prime_dvd_prime_iff_eq hq (by decide)).1
      ((ZMod.natCast_eq_zero_iff _ _).1 hz))
