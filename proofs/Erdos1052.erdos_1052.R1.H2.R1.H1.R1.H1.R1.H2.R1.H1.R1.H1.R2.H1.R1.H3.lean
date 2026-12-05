import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R1

/-! Shorter direct proof of the new-prime lifting step. -/

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R2.H1.R1.H3: with x = 2^(p^j): p does not divide x+1 (Fermat gives x+1 = 3 mod p), so by lifting the exponent every prime q dividing x+1 has the same valuation in x^p+1; if every prime of x^p+1 divided x+1 then x^p+1 would divide x+1, which is smaller.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R1.H3 := by
  intro p hp hp2 hp3 j
  by_contra hcon
  push_neg at hcon
  haveI : Fact p.Prime := ⟨hp⟩
  have hodd : Odd p := hp.odd_of_ne_two hp2
  obtain ⟨x, hx⟩ : ∃ x, x = 2^(p^j) := ⟨_, rfl⟩
  have hN : 2^(p^(j+1)) + 1 = x^p + 1^p := by
    rw [hx, ← pow_mul, ← pow_succ, one_pow]
  have hxe : 2 ∣ x := by
    rw [hx]
    exact dvd_pow_self 2 (pow_ne_zero j hp.ne_zero)
  have hx1 : 1 < x := by
    rw [hx]
    exact Nat.one_lt_two_pow (pow_ne_zero j hp.ne_zero)
  have hpM : ¬ p ∣ x + 1 := by
    intro h
    have h' := (ZMod.natCast_eq_zero_iff (x+1) p).mpr h
    rw [hx] at h'
    push_cast at h'
    rw [ZMod.pow_card_pow] at h'
    have h3 : ((3:ℕ) : ZMod p) = 0 := by
      push_cast
      linear_combination h'
    have h4 := (ZMod.natCast_eq_zero_iff 3 p).mp h3
    exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h4)
  have hdvd : x^p + 1^p ∣ x + 1 := by
    rw [← Nat.factorization_prime_le_iff_dvd (by positivity) (by positivity)]
    intro q hq
    by_cases hqN : q ∣ x^p + 1^p
    · have hqM : q ∣ x + 1 := by
        rw [hx]
        exact hcon q hq (by rw [hN]; exact hqN)
      haveI : Fact q.Prime := ⟨hq⟩
      have hq2 : q ≠ 2 := by
        rintro rfl
        have h1 := (Nat.dvd_add_right hxe).mp hqM
        omega
      have hqx : ¬ q ∣ x := by
        intro h
        rw [hx] at h
        exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h))
      have hl := padicValNat.pow_add_pow (p := q) (x := x) (y := 1) (hq.odd_of_ne_two hq2) hqM hqx hodd
      have hqp : padicValNat q p = 0 := by
        apply padicValNat.eq_zero_of_not_dvd
        intro h
        have h5 := (Nat.prime_dvd_prime_iff_eq hq hp).mp h
        rw [h5] at hqM
        exact hpM hqM
      have hle : padicValNat q (x^p + 1^p) = padicValNat q (x + 1) := by
        rw [hl, hqp, add_zero]
      rw [Nat.factorization_def _ hq, Nat.factorization_def _ hq]
      exact hle.le
    · rw [Nat.factorization_eq_zero_of_not_dvd hqN]
      exact Nat.zero_le _
  have h1 : x < x^p := by
    calc x = x^1 := (pow_one x).symm
      _ < x^p := Nat.pow_lt_pow_right hx1 hp.one_lt
  have h2 := Nat.le_of_dvd (by positivity) hdvd
  rw [one_pow] at h2
  omega
