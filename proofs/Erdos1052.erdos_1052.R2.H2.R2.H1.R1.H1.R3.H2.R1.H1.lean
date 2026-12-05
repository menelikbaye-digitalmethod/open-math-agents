import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R3_H2_R1

-- Step Erdos1052.erdos_1052.R2.H2.R2.H1.R1.H1.R3.H2.R1.H1: for a prime p > 3 dividing 2^a+1 the order of 2 has 2-adic valuation v2(a)+1; -1 is a square for even a, -2 for odd a, giving the residues mod 8

namespace OMA.P_Erdos1052_ordertwo

theorem v2_lt (m k : ℕ) (hm : m ≠ 0) (h : ¬ 2 ^ k ∣ m) : m.factorization 2 < k := by
  by_contra hc
  exact h ((Nat.prime_two.pow_dvd_iff_le_factorization hm).mpr (by omega))

-- For a prime p > 3 dividing 2^a + 1: the order of 2 has 2-adic valuation v2(a) + 1; -1 is a square for even a and -2 is a square for odd a.
theorem main_part : ∀ p a : ℕ, p.Prime → 3 < p → 1 ≤ a → p ∣ 2 ^ a + 1 →
    (orderOf (2 : ZMod p)).factorization 2 = a.factorization 2 + 1 ∧
    p % 8 ≠ 7 ∧ (1 + p).factorization 2 ≤ 2 ∧
    (Even a → p % 4 = 1 ∧ (1 + p).factorization 2 = 1) ∧
    (4 ∣ a → p % 8 = 1) ∧
    (Odd a → (p % 8 = 1 ∨ p % 8 = 3)) := by
  intro p a hp hp3 ha hd
  haveI : Fact p.Prime := ⟨hp⟩
  have ha0 : a ≠ 0 := by omega
  have hpodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · omega
    · exact h
  have h : (2 : ZMod p) ^ a = -1 := by
    have h0 := (ZMod.natCast_eq_zero_iff (2 ^ a + 1) p).mpr hd
    push_cast at h0
    exact eq_neg_of_add_eq_zero_left h0
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h2
    have h2' : ((2 : ℕ) : ZMod p) = 0 := by
      push_cast
      exact h2
    have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 p).mp h2')
    omega
  have hone : (2 : ZMod p) ^ (2 * a) = 1 := by
    rw [mul_comm, pow_mul, h]
    norm_num
  have hdvd : orderOf (2 : ZMod p) ∣ 2 * a := orderOf_dvd_of_pow_eq_one hone
  have h2a0 : 2 * a ≠ 0 := by omega
  have ho0 : orderOf (2 : ZMod p) ≠ 0 := fun h0 => h2a0 (Nat.eq_zero_of_zero_dvd (h0 ▸ hdvd))
  have hnd : ¬ orderOf (2 : ZMod p) ∣ a := by
    intro hda
    have h1 := orderOf_dvd_iff_pow_eq_one.mp hda
    rw [h] at h1
    have h3 : (2 : ZMod p) = 0 := by
      have h4 : (1 : ZMod p) + 1 = 0 := by
        nth_rewrite 1 [← h1]
        norm_num
      rw [← h4]
      norm_num
    exact h2ne h3
  have key : ∀ q, (orderOf (2 : ZMod p)).factorization q ≤
      (if 2 = q then 1 else 0) + a.factorization q := by
    intro q
    have hle := (Nat.factorization_le_iff_dvd ho0 h2a0).mpr hdvd q
    rw [Nat.factorization_mul two_ne_zero ha0, Finsupp.add_apply, Nat.prime_two.factorization,
      Finsupp.single_apply] at hle
    exact hle
  have hv : (orderOf (2 : ZMod p)).factorization 2 = a.factorization 2 + 1 := by
    have k2 := key 2
    rw [if_pos rfl] at k2
    by_contra hne
    apply hnd
    rw [← Nat.factorization_le_iff_dvd ho0 ha0]
    intro q
    by_cases hq : 2 = q
    · subst hq
      omega
    · have kq := key q
      rw [if_neg hq, zero_add] at kq
      exact kq
  have hsub : orderOf (2 : ZMod p) ∣ p - 1 :=
    orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one h2ne)
  have hp1 : 1 + p ≠ 0 := by omega
  have hev : Even a → p % 4 = 1 := by
    rintro ⟨k, hk⟩
    have hsq : IsSquare (-1 : ZMod p) := ⟨2 ^ k, by rw [← pow_add, ← hk, h]⟩
    have := ZMod.exists_sq_eq_neg_one_iff.mp hsq
    omega
  have hod : Odd a → (p % 8 = 1 ∨ p % 8 = 3) := by
    rintro ⟨k, hk⟩
    have hsq : IsSquare (-2 : ZMod p) := by
      refine ⟨2 ^ (k + 1), ?_⟩
      rw [← pow_add]
      have e : k + 1 + (k + 1) = a + 1 := by omega
      rw [e, pow_succ, h]
      norm_num
    exact (ZMod.exists_sq_eq_neg_two_iff (by omega)).mp hsq
  have h7 : p % 8 ≠ 7 := by
    rcases Nat.even_or_odd a with he | ho
    · have := hev he
      omega
    · have := hod ho
      omega
  have e4 : (2 : ℕ) ^ 2 = 4 := by norm_num
  have e8 : (2 : ℕ) ^ 3 = 8 := by norm_num
  refine ⟨hv, h7, ?_, ?_, ?_, hod⟩
  · have := v2_lt (1 + p) 3 hp1 (by rw [e8]; omega)
    omega
  · intro he
    have h4 := hev he
    refine ⟨h4, ?_⟩
    have hlt := v2_lt (1 + p) 2 hp1 (by rw [e4]; omega)
    have hge := (Nat.prime_two.dvd_iff_one_le_factorization hp1).mp (by omega)
    omega
  · intro h4a
    rw [← e4] at h4a
    have hfa := (Nat.prime_two.pow_dvd_iff_le_factorization ha0).mp h4a
    have h8 : 2 ^ 3 ∣ orderOf (2 : ZMod p) :=
      (Nat.prime_two.pow_dvd_iff_le_factorization ho0).mpr (by omega)
    have h8' := h8.trans hsub
    rw [e8] at h8'
    omega

theorem step : (∀ p a : ℕ, p.Prime → 3 < p → 1 ≤ a → p ∣ 2 ^ a + 1 →
    (orderOf (2 : ZMod p)).factorization 2 = a.factorization 2 + 1 ∧
    p % 8 ≠ 7 ∧ (1 + p).factorization 2 ≤ 2 ∧
    (Even a → p % 4 = 1 ∧ (1 + p).factorization 2 = 1) ∧
    (4 ∣ a → p % 8 = 1) ∧
    (Odd a → (p % 8 = 1 ∨ p % 8 = 3))) ∧
  (∀ a : ℕ, Odd a → 3 ∣ 2 ^ a + 1) := by
  refine ⟨main_part, ?_⟩
  intro a ha
  have h := ha.nat_add_dvd_pow_add_pow 2 1
  rw [one_pow] at h
  exact h

end OMA.P_Erdos1052_ordertwo

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R3_H2_R1.H1 :=
  OMA.P_Erdos1052_ordertwo.step
