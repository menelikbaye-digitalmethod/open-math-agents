import OMAReductions.R_Mersenne_squarefree_mersenne_of_prime_R1

/-!
A square prime factor `p` of a prime-exponent Mersenne number `2 ^ q - 1` is a Wieferich prime.

The order of `2` modulo `p` is `q`, so `q ∣ p - 1` by Fermat, and then
`2 ^ (p - 1) = (2 ^ q) ^ m ≡ 1` modulo `p ^ 2`.
-/

theorem OMA.solution : OMA.R_Mersenne_squarefree_mersenne_of_prime_R1.H1 := by
  intro q p hq hp hdvd
  have hmod : 2 ^ q ≡ 1 [MOD p ^ 2] := by
    have h : p ^ 2 ∣ 2 ^ q - 1 := hdvd
    exact ((Nat.modEq_iff_dvd' Nat.one_le_two_pow).2 h).symm
  have hpd : p ∣ mersenne q := (dvd_pow_self p two_ne_zero).trans hdvd
  have hord : orderOf (2 : ZMod p) = q :=
    OMA.R_Mersenne_squarefree_mersenne_of_prime_R1.orderOf_two_eq hq hp hpd
  have := Fact.mk hp
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have h1 : (2 : ZMod p) ^ q = 1 := by rw [← hord]; exact pow_orderOf_eq_one _
    rw [h0, zero_pow hq.ne_zero] at h1
    exact zero_ne_one h1
  have hfermat : (2 : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2
  have hqd : q ∣ p - 1 := by
    rw [← hord]; exact orderOf_dvd_of_pow_eq_one hfermat
  obtain ⟨m, hm⟩ := hqd
  refine IsWieferichPrimeBase.of_pow_modEq hp ?_
  rw [hm, pow_mul]
  simpa using hmod.pow m
