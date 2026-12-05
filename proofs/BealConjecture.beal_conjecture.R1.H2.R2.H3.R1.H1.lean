import OMAReductions.R_BealConjecture_beal_conjecture_R1_H2_R2_H3_R1

-- Step BealConjecture.beal_conjecture.R1.H2.R2.H3.R1.H1
-- Credit: @Oceanswave

/-!
# Proof of `BealConjecture.beal_conjecture.R1.H2.R2.H3.R1.H1`

Establishes the parity, mod-4, coprimality, and exact sum-of-two-squares descent invariants for
any solution `(u ^ 2) ^ p + (v ^ 2) ^ p = 2 * w ^ p` with prime `p ≥ 5`, `0 < v < u`, `0 < w`,
and `u.Coprime v`:
1. Modulo `2`, `u` and `v` have the same parity, hence both are odd by `u.Coprime v`.
2. Modulo `8`, odd squares are `≡ 1 (mod 8)`, forcing `w ^ p ≡ 1 (mod 4)` and hence `w % 4 = 1`.
3. Expanding `((u ^ 2 : ℤ)) ^ p + ((v ^ 2 : ℤ)) ^ p = (m + (-(v ^ 2 : ℤ))) ^ p + (v ^ 2 : ℤ) ^ p`
   with `m = u ^ 2 + v ^ 2 = 2 * M` yields a positive integer quotient `Q` with `M * Q = w ^ p`
   and `Q = p * (v ^ 2) ^ (p - 1) + m * R`, giving `Nat.gcd M Q ∣ p` and (when `p ∣ M`) exact
   valuation `p ∣ Q ∧ ¬ p ^ 2 ∣ Q` plus `p % 4 = 1` via `ZMod.exists_sq_eq_neg_one_iff`.
4. Splitting on `p ∣ M` and applying `exists_eq_pow_of_mul_eq_pow` gives `u ^ 2 + v ^ 2 = 2 * a ^ p`
   or `2 * p ^ (p - 1) * a ^ p` with `0 < a` and `a ∣ w`.
-/

namespace OMA.BealSquareProgressionDescentH1

private lemma odd_sq_mod_eight {x : ℕ} (hx : x % 2 = 1) : x ^ 2 % 8 = 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, x = 2 * k + 1 := ⟨x / 2, by omega⟩
  have heven : 2 ∣ k * (k + 1) := by
    rcases Nat.mod_two_eq_zero_or_one k with hk | hk
    · exact dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero hk) (k + 1)
    · exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero (by omega)) k
  obtain ⟨t, ht⟩ := heven
  have hsq : (2 * k + 1) ^ 2 = 8 * t + 1 := by nlinarith
  omega

private lemma pow_mod_two {x k : ℕ} (hk : 0 < k) : x ^ k % 2 = x % 2 := by
  rw [Nat.pow_mod]
  rcases Nat.mod_two_eq_zero_or_one x with h | h
  · rw [h, zero_pow (by omega)]; rfl
  · rw [h, one_pow]; rfl

private lemma prime_mod_four_eq_one_of_dvd_sq_add_sq {p u v : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (huv : u.Coprime v) (hdvd : p ∣ u ^ 2 + v ^ 2) : p % 4 = 1 := by
  have _ : Fact p.Prime := ⟨hp⟩
  have hpv : ¬ p ∣ v := by
    intro hdv
    have hdv2 : p ∣ v ^ 2 := dvd_pow hdv (by decide)
    have hdu2 : p ∣ u ^ 2 := (Nat.dvd_add_left hdv2).mp hdvd
    have hdu : p ∣ u := hp.dvd_of_dvd_pow hdu2
    exact hp.not_dvd_one (huv.gcd_eq_one ▸ Nat.dvd_gcd hdu hdv)
  have hv0 : (v : ZMod p) ≠ 0 := (ZMod.natCast_eq_zero_iff v p).not.mpr hpv
  have hsum0 : (u : ZMod p) ^ 2 + (v : ZMod p) ^ 2 = 0 := by
    have hcast : ((u ^ 2 + v ^ 2 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hdvd
    simpa [Nat.cast_add, Nat.cast_pow] using hcast
  have hsq_neg1 : IsSquare (-1 : ZMod p) := by
    refine ⟨(u : ZMod p) / (v : ZMod p), ?_⟩
    rw [div_mul_div_comm, eq_div_iff (mul_ne_zero hv0 hv0)]
    linear_combination -hsum0
  have hne3 : p % 4 ≠ 3 := ZMod.exists_sq_eq_neg_one_iff.mp hsq_neg1
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  omega

private lemma cyclotomic_quotient_int {p u v : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    let m : ℤ := (u : ℤ) ^ 2 + (v : ℤ) ^ 2
    let y : ℤ := (v : ℤ) ^ 2
    ∃ Q R : ℤ,
      ((u : ℤ) ^ 2) ^ p + ((v : ℤ) ^ 2) ^ p = m * Q ∧
      Q = (p : ℤ) * y ^ (p - 1) + m * R ∧
      ((p : ℤ) ∣ m → (p : ℤ) ^ 2 ∣ m * R) := by
  intro m y
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hp1_even : Even (p - 1) := by
    obtain ⟨k, hk⟩ := hp_odd
    exact ⟨k, by omega⟩
  let Q : ℤ := ∑ j ∈ Finset.range p, m ^ j * (-y) ^ (p - 1 - j) * (p.choose (j + 1) : ℤ)
  let R : ℤ := ∑ j ∈ Finset.range (p - 1), m ^ j * (-y) ^ (p - 2 - j) * (p.choose (j + 2) : ℤ)
  refine ⟨Q, R, ?_, ?_, ?_⟩
  · have hu2 : (u : ℤ) ^ 2 = m + (-y) := by dsimp only [m, y]; ring
    rw [hu2, add_pow, Finset.sum_range_succ']
    have h0 : m ^ 0 * (-y) ^ (p - 0) * (p.choose 0 : ℤ) = -(y ^ p) := by
      rw [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
        hp_odd.neg_pow]
    rw [h0]
    have hcancel : (∑ k ∈ Finset.range p, m ^ (k + 1) * (-y) ^ (p - (k + 1)) * (p.choose (k + 1) : ℤ))
        + -(y ^ p) + y ^ p =
        ∑ k ∈ Finset.range p, m ^ (k + 1) * (-y) ^ (p - (k + 1)) * (p.choose (k + 1) : ℤ) := by ring
    rw [hcancel]
    dsimp only [Q]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsub : p - (j + 1) = p - 1 - j := by omega
    rw [hsub, pow_succ']
    ring
  · dsimp only [Q, R]
    have hrange : Finset.range p = Finset.range ((p - 1) + 1) := congrArg Finset.range (by omega)
    rw [hrange, Finset.sum_range_succ']
    have hterm0 : m ^ 0 * (-y) ^ (p - 1 - 0) * (p.choose (0 + 1) : ℤ) = (p : ℤ) * y ^ (p - 1) := by
      rw [pow_zero, one_mul, Nat.sub_zero, zero_add, Nat.choose_one_right, hp1_even.neg_pow, mul_comm]
    rw [hterm0, add_comm, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsub : p - 1 - (j + 1) = p - 2 - j := by omega
    rw [hsub, pow_succ']
    ring
  · intro hpm
    dsimp only [R]
    rw [Finset.mul_sum]
    refine Finset.dvd_sum fun j _ => ?_
    cases j with
    | zero =>
      have hch : p ∣ p.choose 2 := Nat.Prime.dvd_choose_self hp (by decide) (by omega)
      have hch_z : (p : ℤ) ∣ (p.choose 2 : ℤ) := by exact_mod_cast hch
      have hmul : (p : ℤ) * (p : ℤ) ∣ m * (p.choose 2 : ℤ) := mul_dvd_mul hpm hch_z
      rw [← sq] at hmul
      have hrew : m * (m ^ 0 * (-y) ^ (p - 2 - 0) * (p.choose (0 + 2) : ℤ)) =
          (m * (p.choose 2 : ℤ)) * (-y) ^ (p - 2) := by
        simp only [Nat.sub_zero, zero_add]
        ring
      rw [hrew]
      exact dvd_mul_of_dvd_left hmul _
    | succ k =>
      have hp2m : (p : ℤ) ^ 2 ∣ m ^ (k + 2) := by
        have h1 : (p : ℤ) ^ 2 ∣ m ^ 2 := pow_dvd_pow_of_dvd hpm 2
        have h2 : m ^ 2 ∣ m ^ (k + 2) := pow_dvd_pow m (by omega)
        exact dvd_trans h1 h2
      have hrew : m * (m ^ (k + 1) * (-y) ^ (p - 2 - (k + 1)) * (p.choose (k + 1 + 2) : ℤ)) =
          m ^ (k + 2) * ((-y) ^ (p - 2 - (k + 1)) * (p.choose (k + 1 + 2) : ℤ)) := by ring
      rw [hrew]
      exact dvd_mul_of_dvd_left hp2m _

end OMA.BealSquareProgressionDescentH1

open OMA.BealSquareProgressionDescentH1 in
theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R1_H2_R2_H3_R1.H1 := by
  intro p u v w hp hp5 hv hvu hw huv heq
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hu_odd : u % 2 = 1 := by
    have hmod2 : ((u ^ 2) ^ p + (v ^ 2) ^ p) % 2 = 0 := by rw [heq]; omega
    have hu2p : (u ^ 2) ^ p % 2 = u % 2 := by
      rw [← pow_mul]; exact pow_mod_two (by omega)
    have hv2p : (v ^ 2) ^ p % 2 = v % 2 := by
      rw [← pow_mul]; exact pow_mod_two (by omega)
    have hpar : u % 2 = v % 2 := by
      rw [Nat.add_mod, hu2p, hv2p] at hmod2
      omega
    by_contra hne
    have hu0 : u % 2 = 0 := by omega
    have hv0 : v % 2 = 0 := by omega
    exact Nat.prime_two.not_dvd_one
      (huv.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hu0) (Nat.dvd_of_mod_eq_zero hv0))
  have hv_odd : v % 2 = 1 := by
    have hmod2 : ((u ^ 2) ^ p + (v ^ 2) ^ p) % 2 = 0 := by rw [heq]; omega
    have hu2p : (u ^ 2) ^ p % 2 = u % 2 := by
      rw [← pow_mul]; exact pow_mod_two (by omega)
    have hv2p : (v ^ 2) ^ p % 2 = v % 2 := by
      rw [← pow_mul]; exact pow_mod_two (by omega)
    rw [Nat.add_mod, hu2p, hv2p, hu_odd] at hmod2
    omega
  have hu2_8 : u ^ 2 % 8 = 1 := odd_sq_mod_eight hu_odd
  have hv2_8 : v ^ 2 % 8 = 1 := odd_sq_mod_eight hv_odd
  have hwp_4 : w ^ p % 4 = 1 := by
    have h1 : (u ^ 2) ^ p % 8 = 1 := by rw [Nat.pow_mod, hu2_8, one_pow]; decide
    have h2 : (v ^ 2) ^ p % 8 = 1 := by rw [Nat.pow_mod, hv2_8, one_pow]; decide
    have h8 : (2 * w ^ p) % 8 = 2 := by
      rw [← heq, Nat.add_mod, h1, h2]
    omega
  have hw4 : w % 4 = 1 := by
    have hw_odd : w % 2 = 1 := by
      have h1 : w ^ p % 2 = 1 := by omega
      rwa [pow_mod_two (by omega)] at h1
    have hw2_4 : w ^ 2 % 4 = 1 := by
      have h8 := odd_sq_mod_eight hw_odd
      omega
    obtain ⟨k, hk⟩ := hp_odd
    have hpow4 : w ^ p % 4 = w % 4 := by
      rw [hk, pow_add, pow_mul, pow_one, Nat.mul_mod, Nat.pow_mod, hw2_4, one_pow,
        Nat.mod_eq_of_lt (by decide : 1 < 4), one_mul, Nat.mod_mod]
    omega
  have huw : u.Coprime w := by
    refine Nat.coprime_of_dvd fun q hq hqu hqw => ?_
    have hqu2p : q ∣ (u ^ 2) ^ p := dvd_pow (dvd_pow hqu (by decide)) (by omega)
    have hq2wp : q ∣ 2 * w ^ p := dvd_mul_of_dvd_right (dvd_pow hqw (by omega)) 2
    have hqv2p : q ∣ (v ^ 2) ^ p := (Nat.dvd_add_right hqu2p).mp (heq.symm ▸ hq2wp)
    have hqv : q ∣ v := hq.dvd_of_dvd_pow (hq.dvd_of_dvd_pow hqv2p)
    exact hq.not_dvd_one (huv.gcd_eq_one ▸ Nat.dvd_gcd hqu hqv)
  have hvw : v.Coprime w := by
    refine Nat.coprime_of_dvd fun q hq hqv hqw => ?_
    have hqv2p : q ∣ (v ^ 2) ^ p := dvd_pow (dvd_pow hqv (by decide)) (by omega)
    have hq2wp : q ∣ 2 * w ^ p := dvd_mul_of_dvd_right (dvd_pow hqw (by omega)) 2
    have hqu2p : q ∣ (u ^ 2) ^ p := (Nat.dvd_add_left hqv2p).mp (heq.symm ▸ hq2wp)
    have hqu : q ∣ u := hq.dvd_of_dvd_pow (hq.dvd_of_dvd_pow hqu2p)
    exact hq.not_dvd_one (huv.gcd_eq_one ▸ Nat.dvd_gcd hqu hqv)
  refine ⟨hu_odd, hv_odd, hw4, huw, hvw, ?_⟩
  let M : ℕ := (u ^ 2 + v ^ 2) / 2
  have h2M : 2 * M = u ^ 2 + v ^ 2 := by
    have h2dvd : (u ^ 2 + v ^ 2) % 2 = 0 := by omega
    dsimp only [M]
    omega
  have hMpos : 0 < M := by
    have : 0 < v ^ 2 := pow_pos hv 2
    omega
  obtain ⟨Qz, Rz, hfac_z, hQz_eq, hp2R⟩ := cyclotomic_quotient_int (u := u) (v := v) hp hp5
  have hMQz : (M : ℤ) * Qz = (w : ℤ) ^ p := by
    have heq_z : ((u : ℤ) ^ 2) ^ p + ((v : ℤ) ^ 2) ^ p = 2 * (w : ℤ) ^ p := by exact_mod_cast heq
    have h2M_z : (u : ℤ) ^ 2 + (v : ℤ) ^ 2 = 2 * (M : ℤ) := by exact_mod_cast h2M.symm
    rw [h2M_z] at hfac_z
    linarith
  have hQz_pos : 0 < Qz := by
    have hwp_pos : (0 : ℤ) < (w : ℤ) ^ p := pow_pos (by exact_mod_cast hw) p
    have hM_pos_z : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hMpos
    nlinarith
  let Q : ℕ := Qz.toNat
  have hQ_cast : (Q : ℤ) = Qz := Int.toNat_of_nonneg (le_of_lt hQz_pos)
  have hMQ : M * Q = w ^ p := by
    have : ((M * Q : ℕ) : ℤ) = ((w ^ p : ℕ) : ℤ) := by
      push_cast
      rw [hQ_cast]
      exact hMQz
    exact_mod_cast this
  have hgcd_dvd_p : Nat.gcd M Q ∣ p := by
    set d := Nat.gcd M Q
    have hdM : d ∣ M := Nat.gcd_dvd_left M Q
    have hdQ : d ∣ Q := Nat.gcd_dvd_right M Q
    have hdm_z : (d : ℤ) ∣ (u : ℤ) ^ 2 + (v : ℤ) ^ 2 := by
      have : d ∣ u ^ 2 + v ^ 2 := h2M ▸ dvd_mul_of_dvd_right hdM 2
      exact_mod_cast this
    have hdQ_z : (d : ℤ) ∣ Qz := by
      rw [← hQ_cast]
      exact_mod_cast hdQ
    have hdpv_z : (d : ℤ) ∣ (p : ℤ) * ((v : ℤ) ^ 2) ^ (p - 1) := by
      have hsub := dvd_sub hdQ_z (dvd_mul_of_dvd_left hdm_z Rz)
      have hrew : Qz - ((u : ℤ) ^ 2 + (v : ℤ) ^ 2) * Rz = (p : ℤ) * ((v : ℤ) ^ 2) ^ (p - 1) := by
        linarith
      rwa [hrew] at hsub
    have hdpv : d ∣ p * (v ^ 2) ^ (p - 1) := by exact_mod_cast hdpv_z
    have hdv_cop : d.Coprime v := by
      refine Nat.coprime_of_dvd fun q hq hqd hqv => ?_
      have hqsum : q ∣ u ^ 2 + v ^ 2 := dvd_trans hqd (h2M ▸ dvd_mul_of_dvd_right hdM 2)
      have hqu2 : q ∣ u ^ 2 := (Nat.dvd_add_left (dvd_pow hqv (by decide))).mp hqsum
      exact hq.not_dvd_one (huv.gcd_eq_one ▸ Nat.dvd_gcd (hq.dvd_of_dvd_pow hqu2) hqv)
    have hdvpow_cop : d.Coprime ((v ^ 2) ^ (p - 1)) := (hdv_cop.pow_right 2).pow_right (p - 1)
    exact hdvpow_cop.dvd_of_dvd_mul_right hdpv
  by_cases hpM : p ∣ M
  · have hpm : p ∣ u ^ 2 + v ^ 2 := h2M ▸ dvd_mul_of_dvd_right hpM 2
    have hp4 : p % 4 = 1 := prime_mod_four_eq_one_of_dvd_sq_add_sq hp hp5 huv hpm
    have hpw : p ∣ w := hp.dvd_of_dvd_pow (hMQ ▸ dvd_mul_of_dvd_left hpM Q)
    have hpm_z : (p : ℤ) ∣ (u : ℤ) ^ 2 + (v : ℤ) ^ 2 := by exact_mod_cast hpm
    have hp2R' : (p : ℤ) ^ 2 ∣ ((u : ℤ) ^ 2 + (v : ℤ) ^ 2) * Rz := hp2R hpm_z
    have hpQ : p ∣ Q := by
      have hpQz : (p : ℤ) ∣ Qz := by
        rw [hQz_eq]
        exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left hpm_z Rz)
      rw [← hQ_cast] at hpQz
      exact_mod_cast hpQz
    have hnp2Q : ¬ p ^ 2 ∣ Q := by
      intro hp2Q
      have hp2Qz : (p : ℤ) ^ 2 ∣ Qz := by rw [← hQ_cast]; exact_mod_cast hp2Q
      have hp2pv : (p : ℤ) ^ 2 ∣ (p : ℤ) * ((v : ℤ) ^ 2) ^ (p - 1) := by
        have hsub := dvd_sub hp2Qz hp2R'
        have hrew : Qz - ((u : ℤ) ^ 2 + (v : ℤ) ^ 2) * Rz =
            (p : ℤ) * ((v : ℤ) ^ 2) ^ (p - 1) := by linarith
        rwa [hrew] at hsub
      have hppv : p ∣ (v ^ 2) ^ (p - 1) := by
        have hnat : p ^ 2 ∣ p * (v ^ 2) ^ (p - 1) := by exact_mod_cast hp2pv
        rw [sq] at hnat
        exact (Nat.mul_dvd_mul_iff_left hp.pos).mp hnat
      have hpv : p ∣ v := hp.dvd_of_dvd_pow (hp.dvd_of_dvd_pow hppv)
      exact hp.not_dvd_one (hvw.gcd_eq_one ▸ Nat.dvd_gcd hpv hpw)
    obtain ⟨Q', hQQ'⟩ := hpQ
    have hnpQ' : ¬ p ∣ Q' := by
      intro h
      apply hnp2Q
      rw [hQQ', sq]
      exact mul_dvd_mul_left p h
    obtain ⟨w', hww'⟩ := hpw
    have hMQ' : M * Q' = p ^ (p - 1) * w' ^ p := by
      have h1 : p * (M * Q') = p * (p ^ (p - 1) * w' ^ p) := by
        calc p * (M * Q') = M * (p * Q') := by ring
          _ = M * Q := by rw [← hQQ']
          _ = w ^ p := hMQ
          _ = (p * w') ^ p := by rw [hww']
          _ = p ^ p * w' ^ p := mul_pow p w' p
          _ = p * (p ^ (p - 1) * w' ^ p) := by
              rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega)]
      exact Nat.mul_left_cancel hp.pos h1
    have hcop_pQ' : (p ^ (p - 1)).Coprime Q' := (hp.coprime_iff_not_dvd.mpr hnpQ').pow_left (p - 1)
    have hpp1M : p ^ (p - 1) ∣ M :=
      hcop_pQ'.dvd_of_dvd_mul_right ⟨w' ^ p, hMQ'⟩
    obtain ⟨M', hMM'⟩ := hpp1M
    have hM'Q' : M' * Q' = w' ^ p := by
      have hpos : 0 < p ^ (p - 1) := pow_pos hp.pos (p - 1)
      apply Nat.mul_left_cancel hpos
      calc p ^ (p - 1) * (M' * Q') = (p ^ (p - 1) * M') * Q' := by ring
        _ = M * Q' := by rw [← hMM']
        _ = p ^ (p - 1) * w' ^ p := hMQ'
    have hM'Q'_cop : M'.Coprime Q' := by
      refine Nat.coprime_of_dvd fun q hq hqM' hqQ' => ?_
      have hqM : q ∣ M := hMM' ▸ dvd_mul_of_dvd_right hqM' _
      have hqQ : q ∣ Q := hQQ' ▸ dvd_mul_of_dvd_right hqQ' _
      have hqp : q ∣ p := dvd_trans (Nat.dvd_gcd hqM hqQ) hgcd_dvd_p
      have hqeq : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
      exact hnpQ' (hqeq ▸ hqQ')
    obtain ⟨a, ha⟩ := exists_eq_pow_of_mul_eq_pow
      (gcd_isUnit_iff_isRelPrime.mpr (Nat.coprime_iff_isRelPrime.mp hM'Q'_cop)) hM'Q'
    have hapos : 0 < a := by
      by_contra h0
      have ha0 : a = 0 := by omega
      rw [ha0, zero_pow (by omega)] at ha
      rw [ha, mul_zero] at hMM'
      omega
    have haw' : a ∣ w' :=
      (Nat.pow_dvd_pow_iff (by omega : p ≠ 0)).mp (ha ▸ (hM'Q' ▸ dvd_mul_right M' Q'))
    have haw : a ∣ w := hww' ▸ dvd_mul_of_dvd_right haw' p
    refine ⟨a, hapos, haw, Or.inr ⟨hp4, ⟨w', hww'⟩, ?_⟩⟩
    rw [← h2M, hMM', ha]
    ring
  · have hMQ_cop : M.Coprime Q := by
      refine Nat.coprime_of_dvd fun q hq hqM hqQ => ?_
      have hqp : q ∣ p := dvd_trans (Nat.dvd_gcd hqM hqQ) hgcd_dvd_p
      have hqeq : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
      exact hpM (hqeq ▸ hqM)
    obtain ⟨a, ha⟩ := exists_eq_pow_of_mul_eq_pow
      (gcd_isUnit_iff_isRelPrime.mpr (Nat.coprime_iff_isRelPrime.mp hMQ_cop)) hMQ
    have hapos : 0 < a := by
      by_contra h0
      have ha0 : a = 0 := by omega
      rw [ha0, zero_pow (by omega)] at ha
      omega
    have haw : a ∣ w :=
      (Nat.pow_dvd_pow_iff (by omega : p ≠ 0)).mp (ha ▸ (hMQ ▸ dvd_mul_right M Q))
    refine ⟨a, hapos, haw, Or.inl ?_⟩
    rw [← h2M, ha]
