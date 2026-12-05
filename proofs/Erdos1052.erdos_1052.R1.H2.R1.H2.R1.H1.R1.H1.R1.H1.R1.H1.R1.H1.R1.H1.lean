import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1: seed purity.
-- Credit: @sarrazola
-- A simple odd prime of a unitary perfect number that divides 2^a+1 does not divide a.
-- If it did, Fermat would put it into 2^(a/p)+1 and lifting the exponent would put
-- its square into 2^a+1, which divides n.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro n p hn hp p2 hv hseed hpa
  have hn0 : n ≠ 0 := hn.2.ne'
  have apos : 0 < padicValNat 2 n := by
    rcases Nat.eq_zero_or_pos (padicValNat 2 n) with h0 | h0
    · rw [h0] at hseed
      have h2 : p ∣ 2 := by simpa using hseed
      exact absurd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2) p2
    · exact h0
  obtain ⟨m, hm⟩ := hpa
  haveI := Fact.mk hp
  have hm1 : p ∣ 2 ^ m + 1 := by
    have h0 := (ZMod.natCast_eq_zero_iff _ p).mpr hseed
    push_cast at h0
    have key : ((2 : ZMod p) ^ m) ^ p = (2 : ZMod p) ^ m := ZMod.pow_card _
    rw [hm, mul_comm, pow_mul, key] at h0
    apply (ZMod.natCast_eq_zero_iff _ p).mp
    push_cast
    exact h0
  have hx : ¬ p ∣ 2 ^ m := fun d =>
    p2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow d))
  have lte := padicValNat.pow_add_pow (x := 2 ^ m) (y := 1) (hp.odd_of_ne_two p2)
    (by simpa using hm1) hx (hp.odd_of_ne_two p2)
  rw [one_pow, padicValNat_self] at lte
  have val1 : 1 ≤ padicValNat p (2 ^ m + 1) := one_le_padicValNat_of_dvd (by positivity) hm1
  have two : 2 ≤ padicValNat p ((2 ^ m) ^ p + 1) := by omega
  have eq : (2 ^ m) ^ p + 1 = 2 ^ padicValNat 2 n + 1 := by
    rw [hm, ← pow_mul, mul_comm]
  rw [eq] at two
  have sq : p ^ 2 ∣ 2 ^ padicValNat 2 n + 1 := (pow_dvd_pow p two).trans pow_padicValNat_dvd
  have sqn : p ^ 2 ∣ n :=
    sq.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.seed_dvd hn apos)
  have le := (hp.pow_dvd_iff_le_factorization hn0).mp sqn
  omega
