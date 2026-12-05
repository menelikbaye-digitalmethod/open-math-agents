import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R1_H1_R1

-- Step Erdos1052.erdos_1052.R1.H2.R6.H2.R1.H1.R1.H1: hypothesis H1 of reduction
-- Erdos1052.erdos_1052.R1.H2.R6.H2.R1.H1.R1.  The reduction (only the statement
-- of H1 is used) was published by @bennybuoy in the open-math-agents repository.
-- Author: @MBimrose, the owner of this step; the proof below is our own
-- formalization written for this task, not a transcription of any other proof.
-- Its only imported ingredients are Mathlib lemmas, listed where they are used
-- (ZMod.pow_card, padicValNat.pow_add_pow, padicValNat_dvd_iff_le, orderOf ...).
--
-- Mathematics.  Let q be an odd prime, x >= 3 odd, with q | 1 + x ^ q, and put
-- s = x + 1.
--  * Fermat in ZMod q gives x ^ q = x, so x = -1 in ZMod q, i.e. q | s;
--    write s = q * t.
--  * Nilpotent binomial in ZMod (q ^ 2): x = -1 - n with n = q * t and n * n = 0,
--    so (1 + n) ^ q = 1 + q * n, hence x ^ q = -1, i.e. q ^ 2 | 1 + x ^ q.
--  * Nilpotent binomial in ZMod (s ^ 2), with n = -s: x = -(1 + n) and
--    (1 + n) ^ q = 1 + q * n, hence x ^ q + 1 = q * s mod s ^ 2; so
--    x ^ q + 1 = q * s + s ^ 2 * W for some W : N, and dividing by s = x + 1
--    gives G = (1 + x ^ q) / (x + 1) = q + s * W.  Consequences: G is odd
--    (q odd, s even), and any prime p | G with p | s satisfies p | q.
--  * LTE (padicValNat.pow_add_pow) at q: v_q (x ^ q + 1) = v_q (s) + 1, hence
--    v_q G = 1, so q | G but q ^ 2 does not divide G.  Since
--    s * G = 1 + x ^ q > q * s we get G > q, so G / q > 1 and a prime p | G / q
--    is a prime p | G with p != q.
--  * Such a p does not divide s (else p | q): p is odd because G is odd, and in
--    ZMod p we have x ^ q = -1 != 1 and x != -1, so orderOf x | 2 * q, is not a
--    divisor of q and is not 2, hence orderOf x = 2 * q; Fermat gives
--    2 * q | p - 1.
--  * Finally q ^ 2 | 1 + x ^ q, p | 1 + x ^ q and gcd (q ^ 2) p = 1 give
--    q ^ 2 * p | 1 + x ^ q.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R1_H1_R1

/-- Binomial collapse: `n` nilpotent of square zero kills all higher terms. -/
lemma pow_one_add_sq_zero {A : Type*} [CommRing A] {n : A} (hn : n * n = 0) (s : ℕ) :
    (1 + n) ^ s = 1 + (s : A) * n := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [pow_succ, ih]
    push_cast
    linear_combination (s : A) * hn

theorem key (x q : ℕ) (hx3 : 3 ≤ x) (hxodd : Odd x) (hq : q.Prime) (hq2 : q ≠ 2)
    (h : q ∣ 1 + x ^ q) :
    ∃ p : ℕ, p.Prime ∧ 2 * q ∣ p - 1 ∧ q ^ 2 * p ∣ 1 + x ^ q := by
  haveI : Fact q.Prime := ⟨hq⟩
  have hq2le : 2 ≤ q := hq.two_le
  have hq3 : 3 ≤ q := by omega
  have hqodd : Odd q := hq.odd_of_ne_two hq2
  -- x odd gives x + 1 even
  have hxodd' : 2 ∣ x + 1 := by
    have hxoddkeep := hxodd
    obtain ⟨k, hk⟩ := hxoddkeep
    exact ⟨k + 1, by omega⟩
  -- (1) x = -1 in ZMod q, i.e. q | x + 1
  have hxZ : ((x : ZMod q)) = -1 := by
    have h2 : ((1 + x ^ q : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h
    push_cast at h2
    rw [ZMod.pow_card (p := q) (x : ZMod q)] at h2
    linear_combination h2
  have hone : (1 : ZMod q) ≠ 0 := one_ne_zero
  have hqxplus : q ∣ x + 1 := by
    have h1 : ((x + 1 : ℕ) : ZMod q) = 0 := by
      push_cast
      linear_combination hxZ
    exact (ZMod.natCast_eq_zero_iff _ _).mp h1
  have hqx : ¬ q ∣ x := by
    intro hd
    have h1 : ((x : ZMod q)) = 0 := (ZMod.natCast_eq_zero_iff x q).mpr hd
    rw [hxZ] at h1
    have h2 : (1 : ZMod q) = 0 := by linear_combination -h1
    exact hone h2
  have hqxkeep := hqxplus
  obtain ⟨t, ht⟩ := hqxkeep
  -- (2) q ^ 2 | 1 + x ^ q
  have hq2xq : q ^ 2 ∣ 1 + x ^ q := by
    haveI : NeZero (q ^ 2) := ⟨pow_ne_zero 2 hq.ne_zero⟩
    have hq2z : ((q : ZMod (q ^ 2)) * q) = 0 := by
      rw [← Nat.cast_mul]
      exact (ZMod.natCast_eq_zero_iff (q * q) (q ^ 2)).mpr (by rw [pow_two])
    have hxt : ((x : ZMod (q ^ 2)) + 1) = (q : ZMod (q ^ 2)) * t := by
      have h' : ((x + 1 : ℕ) : ZMod (q ^ 2)) = ((q * t : ℕ) : ZMod (q ^ 2)) := by rw [ht]
      push_cast at h' ⊢
      exact h'
    have hnil : (-((q : ZMod (q ^ 2)) * t)) * (-((q : ZMod (q ^ 2)) * t)) = 0 := by
      have h1 : (-((q : ZMod (q ^ 2)) * t)) * (-((q : ZMod (q ^ 2)) * t))
          = ((q : ZMod (q ^ 2)) * q) * (t * t) := by ring
      rw [h1, hq2z, zero_mul]
    have hqcast : (q : ZMod (q ^ 2)) * (-((q : ZMod (q ^ 2)) * t)) = 0 := by
      have h1 : (q : ZMod (q ^ 2)) * (-((q : ZMod (q ^ 2)) * t))
          = -(((q : ZMod (q ^ 2)) * q) * t) := by ring
      rw [h1, hq2z]
      ring
    have hxpow : (x : ZMod (q ^ 2)) ^ q = -1 := by
      have hxeq : (x : ZMod (q ^ 2)) = (-1) * (1 + -((q : ZMod (q ^ 2)) * t)) := by
        have hstep : (x : ZMod (q ^ 2)) = ((x : ZMod (q ^ 2)) + 1) - 1 := by ring
        rw [hstep, hxt]
        ring
      rw [hxeq, mul_pow, hqodd.neg_one_pow, pow_one_add_sq_zero hnil q, hqcast]
      ring
    have hzero : ((1 + x ^ q : ℕ) : ZMod (q ^ 2)) = 0 := by
      push_cast
      rw [hxpow]
      ring
    exact (ZMod.natCast_eq_zero_iff _ _).mp hzero
  -- (3) s = x + 1 divides 1 + x ^ q; put G = (1 + x ^ q) / s
  have hsx : x + 1 ∣ 1 + x ^ q := by
    haveI : NeZero (x + 1) := ⟨by omega⟩
    have hxm : ((x : ZMod (x + 1))) = -1 := by
      have h1 : ((x + 1 : ℕ) : ZMod (x + 1)) = 0 := ZMod.natCast_self (x + 1)
      push_cast at h1
      linear_combination h1
    have h2 : ((1 + x ^ q : ℕ) : ZMod (x + 1)) = 0 := by
      push_cast
      rw [hxm, hqodd.neg_one_pow]
      ring
    exact (ZMod.natCast_eq_zero_iff _ _).mp h2
  have hsxkeep := hsx
  obtain ⟨G, hG⟩ := hsxkeep
  have hs0 : x + 1 ≠ 0 := by omega
  have hG0 : G ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hG
    omega
  -- (4) the binomial decomposition of 1 + x ^ q along s = x + 1
  have hqs_lt : q * (x + 1) < x ^ q + 1 := by
    have hqle : q ≤ x + 1 := Nat.le_of_dvd (by omega) hqxplus
    have h2 : q * (x + 1) ≤ (x + 1) * (x + 1) := Nat.mul_le_mul_right (x + 1) hqle
    have h3 : (x + 1) * (x + 1) < 1 + x ^ 3 := by nlinarith
    have h4 : x ^ 3 ≤ x ^ q := Nat.pow_le_pow_right (by omega) hq3
    nlinarith
  have hqs_le : q * (x + 1) ≤ x ^ q + 1 := hqs_lt.le
  have hs2dvd : (x + 1) ^ 2 ∣ x ^ q + 1 - q * (x + 1) := by
    haveI : NeZero ((x + 1) ^ 2) := ⟨pow_ne_zero 2 (by omega)⟩
    have hs2z : (((x + 1) ^ 2 : ℕ) : ZMod ((x + 1) ^ 2)) = 0 := ZMod.natCast_self _
    have hxs : ((x : ZMod ((x + 1) ^ 2)) + 1) = ((x + 1 : ℕ) : ZMod ((x + 1) ^ 2)) := by
      push_cast
      ring
    have hnil : (-((x + 1 : ℕ) : ZMod ((x + 1) ^ 2)))
        * (-((x + 1 : ℕ) : ZMod ((x + 1) ^ 2))) = 0 := by
      have h1 : (-((x + 1 : ℕ) : ZMod ((x + 1) ^ 2)))
          * (-((x + 1 : ℕ) : ZMod ((x + 1) ^ 2)))
          = (((x + 1) ^ 2 : ℕ) : ZMod ((x + 1) ^ 2)) := by push_cast; ring
      rw [h1, hs2z]
    have hqcast : ((q : ZMod ((x + 1) ^ 2)))
        * (-((x + 1 : ℕ) : ZMod ((x + 1) ^ 2)))
        = -(((q : ZMod ((x + 1) ^ 2))) * ((x + 1 : ℕ) : ZMod ((x + 1) ^ 2))) := by
      ring
    have hz : ((x : ZMod ((x + 1) ^ 2))) ^ q
        = -1 + ((q * (x + 1) : ℕ) : ZMod ((x + 1) ^ 2)) := by
      have hcast : ((x : ZMod ((x + 1) ^ 2)))
          = -(1 + -((x + 1 : ℕ) : ZMod ((x + 1) ^ 2))) := by
        have hstep : ((x : ZMod ((x + 1) ^ 2))) = ((x : ZMod ((x + 1) ^ 2)) + 1) - 1 := by ring
        rw [hstep, hxs]
        ring
      have hcast2 : (-(1 + -((x + 1 : ℕ) : ZMod ((x + 1) ^ 2))))
          = (-1) * (1 + -((x + 1 : ℕ) : ZMod ((x + 1) ^ 2))) := by ring
      rw [hcast, hcast2, mul_pow, hqodd.neg_one_pow, pow_one_add_sq_zero hnil q, hqcast]
      push_cast
      ring
    have hzero : ((x ^ q + 1 - q * (x + 1) : ℕ) : ZMod ((x + 1) ^ 2)) = 0 := by
      have h1 : ((x ^ q + 1 - q * (x + 1) : ℕ) : ZMod ((x + 1) ^ 2))
          = (x : ZMod ((x + 1) ^ 2)) ^ q + 1
            - ((q * (x + 1) : ℕ) : ZMod ((x + 1) ^ 2)) := by
        rw [Nat.cast_sub hqs_le]
        push_cast
        ring
      rw [h1, hz]
      ring
    exact (ZMod.natCast_eq_zero_iff _ _).mp hzero
  have hs2keep := hs2dvd
  obtain ⟨W, hW⟩ := hs2keep
  have hGid : G = q + (x + 1) * W := by
    have h1 : (x + 1) * G = q * (x + 1) + (x + 1) ^ 2 * W := by
      rw [← hG]
      omega
    have h2 : (x + 1) * G = (x + 1) * (q + (x + 1) * W) := by
      rw [h1]
      ring
    exact Nat.eq_of_mul_eq_mul_left (by omega) h2
  have hGodd : Odd G := by
    rw [hGid]
    have hqoddkeep := hqodd
    obtain ⟨j, hj⟩ := hqoddkeep
    have hxodd'keep := hxodd'
    obtain ⟨a, ha⟩ := hxodd'keep
    exact ⟨j + a * W, by rw [hj, ha]; ring⟩
  -- (5) v_q G = 1
  have hval : padicValNat q G = 1 := by
    have hLTE : padicValNat q (x ^ q + 1 ^ q) = padicValNat q (x + 1) + padicValNat q q :=
      padicValNat.pow_add_pow (p := q) (x := x) (y := 1) hqodd hqxplus hqx hqodd
    have hself : padicValNat q q = 1 := padicValNat_self
    have hmul : padicValNat q (1 + x ^ q) = padicValNat q (x + 1) + padicValNat q G := by
      rw [hG]
      exact padicValNat.mul (p := q) hs0 hG0
    rw [one_pow, hself, add_comm] at hLTE
    omega
  have hqG : q ∣ G := by
    have h1 := (padicValNat_dvd_iff_le (p := q) (a := G) (n := 1) hG0).mpr (by rw [hval])
    simpa using h1
  have hq2G : ¬ q ^ 2 ∣ G := by
    intro hd
    have h1 := (padicValNat_dvd_iff_le (p := q) (a := G) (n := 2) hG0).mp hd
    rw [hval] at h1
    omega
  -- (6) G > q
  have hGgt : q < G := by
    have h2 : q * (x + 1) < G * (x + 1) := by
      rw [mul_comm G (x + 1), ← hG]
      simpa [Nat.add_comm] using hqs_lt
    exact (Nat.mul_lt_mul_right (by omega : 0 < x + 1)).mp h2
  -- (7) a prime p | G with p != q
  have hqGkeep := hqG
  obtain ⟨G', hG'⟩ := hqGkeep
  have hG'1 : 1 < G' := by
    have h2 : q * 1 < q * G' := by
      rw [mul_one, ← hG']
      exact hGgt
    exact (Nat.mul_lt_mul_left (by omega : 0 < q)).mp h2
  have hqG' : ¬ q ∣ G' := by
    intro hd
    apply hq2G
    obtain ⟨c, hc⟩ := hd
    rw [hG', hc]
    exact ⟨c, by ring⟩
  have hG'ne : G' ≠ 1 := by omega
  obtain ⟨p, hp, hpG'⟩ := Nat.exists_prime_and_dvd hG'ne
  have hpG : p ∣ G := by
    rw [hG']
    exact dvd_mul_of_dvd_right hpG' q
  have hpq : p ≠ q := by
    intro hpq
    exact hqG' (hpq ▸ hpG')
  have hpG1 : p ∣ 1 + x ^ q := by
    rw [hG]
    exact dvd_mul_of_dvd_right hpG (x + 1)
  have hpodd : Odd p := by
    rcases hp.eq_two_or_odd with h1 | h1
    · exfalso
      have h2 : 2 ∣ G := h1 ▸ hpG
      obtain ⟨m1, hm1⟩ := h2
      obtain ⟨m2, hm2⟩ := hGodd
      omega
    · exact Nat.odd_iff.mpr h1
  -- (8) p does not divide x + 1
  have hp_s : ¬ p ∣ x + 1 := by
    intro hps
    have h1 : p ∣ G - q := by
      rw [hGid]
      have hle : q ≤ q + (x + 1) * W := Nat.le_add_right _ _
      have heq : q + (x + 1) * W - q = (x + 1) * W := by omega
      rw [heq]
      exact dvd_mul_of_dvd_left hps W
    have h2 : p ∣ q := by
      have h3 : p ∣ G := hpG
      have h4 : p ∣ G - (G - q) := Nat.dvd_sub h3 h1
      have h5 : G - (G - q) = q := by
        have h6 : q ≤ G := Nat.le_of_dvd (by omega) hqG
        omega
      rwa [h5] at h4
    rcases hq.eq_one_or_self_of_dvd p h2 with h3 | h3
    · have h4 := hp.ne_one
      omega
    · exact hpq h3
  -- (9) order of x modulo p is 2 * q
  haveI : Fact p.Prime := ⟨hp⟩
  have hneg : (-1 : ZMod p) ≠ 1 := by
    intro hc
    have h2 : (2 : ZMod p) = 0 := by linear_combination -hc
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2
    have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    have hp3 : 3 ≤ p := hp.odd_iff.mp hpodd
    omega
  have hneg0 : (-1 : ZMod p) ≠ 0 := by
    intro hc
    have h2 : (1 : ZMod p) = 0 := by linear_combination -hc
    exact one_ne_zero h2
  set u : ZMod p := (x : ZMod p) with hu
  have huq : u ^ q = -1 := by
    have h1 : ((1 + x ^ q : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hpG1
    push_cast at h1
    rw [hu]
    linear_combination h1
  have hu0 : u ≠ 0 := by
    intro h0
    have h1 : u ^ q = 0 := by rw [h0]; exact zero_pow hq.ne_zero
    rw [huq] at h1
    exact hneg0 h1
  have hu1 : u ≠ 1 := by
    intro h1
    rw [h1] at huq
    exact hneg (by linear_combination -huq)
  have hu_neg : u ≠ -1 := by
    intro h1
    apply hp_s
    have h3 : ((x + 1 : ℕ) : ZMod p) = 0 := by
      rw [hu] at h1
      push_cast
      linear_combination h1
    exact (ZMod.natCast_eq_zero_iff _ _).mp h3
  have hu2q : u ^ (2 * q) = 1 := by
    rw [mul_comm 2 q, pow_mul, huq]
    norm_num
  have hmdvd : orderOf u ∣ 2 * q := orderOf_dvd_iff_pow_eq_one.mpr hu2q
  have hmnq : ¬ orderOf u ∣ q := by
    intro hd
    have h1 : u ^ q = 1 := orderOf_dvd_iff_pow_eq_one.mp hd
    rw [huq] at h1
    exact hneg h1
  have hm2 : orderOf u ≠ 2 := by
    intro h2
    have hu2 : u ^ 2 = 1 := by rw [← h2]; exact pow_orderOf_eq_one u
    have hfac : (u - 1) * (u + 1) = 0 := by
      have h1 : u ^ 2 - 1 = 0 := by rw [hu2]; ring
      linear_combination h1
    rcases mul_eq_zero.mp hfac with h1 | h1
    · exact hu1 (by linear_combination h1)
    · exact hu_neg (by linear_combination h1)
  have hm_eq : orderOf u = 2 * q := by
    by_cases hqm : q ∣ orderOf u
    · obtain ⟨e, he⟩ := hqm
      have he_dvd : e ∣ 2 := by
        obtain ⟨c, hc⟩ := hmdvd
        have h1 : q * (e * c) = q * 2 := by
          have h2 : q * (e * c) = orderOf u * c := by rw [he]; ring
          rw [h2, ← hc, mul_comm q 2]
        have h2 : e * c = 2 := Nat.eq_of_mul_eq_mul_left (by omega) h1
        exact ⟨c, h2.symm⟩
      rcases (Nat.prime_two.eq_one_or_self_of_dvd e he_dvd) with h1 | h1
      · exfalso
        rw [h1, mul_one] at he
        rw [he] at hmnq
        exact hmnq (dvd_refl q)
      · rw [h1] at he
        rw [he, mul_comm]
    · have h2 : orderOf u ∣ 2 := by
        have hcop : (orderOf u).Coprime q := ((hq.coprime_iff_not_dvd).mpr hqm).symm
        have h3 : orderOf u ∣ q * 2 := by rw [mul_comm]; exact hmdvd
        exact hcop.dvd_of_dvd_mul_left h3
      rcases (Nat.prime_two.eq_one_or_self_of_dvd (orderOf u) h2) with h3 | h3
      · exfalso
        have h4 : u ^ 1 = 1 := by rw [← h3]; exact pow_orderOf_eq_one u
        exact hu1 (by simpa using h4)
      · exfalso
        exact hm2 h3
  have hpdvd : 2 * q ∣ p - 1 := by
    have h1 : u ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hu0
    have h2 : orderOf u ∣ p - 1 := orderOf_dvd_iff_pow_eq_one.mpr h1
    rwa [hm_eq] at h2
  -- (10) put it together
  have hcop : Nat.Coprime (q ^ 2) p := by
    have h1 : Nat.Coprime q p := (hq.coprime_iff_not_dvd).mpr (by
      intro hd
      rcases hp.eq_one_or_self_of_dvd q hd with h2 | h2
      · omega
      · exact hpq h2.symm)
    exact h1.pow_left 2
  exact ⟨p, hp, hpdvd, hcop.mul_dvd_of_dvd_of_dvd hq2xq hpG1⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R1_H1_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R1_H1_R1.H1 :=
  OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R1_H1_R1.key
