import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1

-- Credit: @Oceanswave

/-!
# Proof of `BealConjecture.beal_conjecture.R2.H3.R1.H2.R1.H2.R1.H2.R1.H1`

Dividing `5 * v ^ 4 + d * (...) = 5 * t ^ 3` (with `d = 25 * m`) by `5` immediately yields
`t ^ 3 = v ^ 4 + 25 * (...)`, giving `t ^ 3 % 25 = v ^ 4 % 25`. For any prime `p ∣ t`, `¬ 5 ∣ t`
forces `p ≠ 5`, whence `¬ p ∣ d` and `¬ p ∣ v`; working in `ZMod p`, `u = (v + d) / v` has exact
order `5` and satisfies `u ^ (p - 1) = 1`, forcing `p % 5 = 1`, `p % 10 = 1`, `t % 10 = 1`, and
`11 ≤ t`.
-/

private lemma mod_ten_eq_one_of_prime_dvd {n : ℕ} (hn : 1 ≤ n)
    (h : ∀ p : ℕ, p.Prime → p ∣ n → p % 10 = 1) : n % 10 = 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h1 : n = 1
    · subst h1; decide
    · let p := n.minFac
      have hp : p.Prime := Nat.minFac_prime h1
      obtain ⟨m, hm⟩ := Nat.minFac_dvd n
      have hm1 : 1 ≤ m := by
        by_contra h0
        have hm0 : m = 0 := by omega
        rw [hm0, mul_zero] at hm
        omega
      have hmlt : m < n := by
        have hp2 : 2 ≤ p := hp.two_le
        nlinarith
      have hpm : m % 10 = 1 := ih m hmlt hm1 fun q hq hqm =>
        h q hq (dvd_trans hqm ⟨p, by rw [mul_comm]; exact hm⟩)
      have hp10 : p % 10 = 1 := h p hp ⟨m, hm⟩
      rw [hm, Nat.mul_mod, hp10, hpm]

theorem OMA.solution :
    OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro v m t hv hm hcop h5t
  dsimp only
  intro heq
  let d : ℕ := 25 * m
  have heq' : 5 * v ^ 4 + d * (10 * v ^ 3 + 10 * v ^ 2 * d + 5 * v * d ^ 2 + d ^ 3) = 5 * t ^ 3 :=
    heq
  have h25_eq : t ^ 3 =
      v ^ 4 + 25 * (2 * m * v ^ 3 + 50 * m ^ 2 * v ^ 2 + 625 * m ^ 3 * v + 3125 * m ^ 4) := by
    have hmul5 : 5 * t ^ 3 =
        5 * (v ^ 4 + 25 * (2 * m * v ^ 3 + 50 * m ^ 2 * v ^ 2 + 625 * m ^ 3 * v + 3125 * m ^ 4)) := by
      rw [← heq']
      dsimp only [d]
      ring
    omega
  have h25 : t ^ 3 % 25 = v ^ 4 % 25 := by
    rw [h25_eq, Nat.add_mul_mod_self_left]
  have hp5 : ∀ p : ℕ, p.Prime → p ∣ t → p % 5 = 1 := by
    intro p hp hpt
    have : Fact p.Prime := ⟨hp⟩
    have hp_ne5 : p ≠ 5 := fun h => h5t (h ▸ hpt)
    have hdivQ : p ∣ 5 * v ^ 4 + d * (10 * v ^ 3 + 10 * v ^ 2 * d + 5 * v * d ^ 2 + d ^ 3) := by
      rw [heq']
      exact dvd_mul_of_dvd_right (dvd_pow hpt (by omega)) 5
    have hnpd : ¬ p ∣ d := by
      intro hpd
      have h5v : p ∣ 5 * v ^ 4 :=
        (Nat.dvd_add_left (dvd_mul_of_dvd_left hpd _)).mp hdivQ
      rcases hp.dvd_mul.mp h5v with hp5' | hpv4
      · exact hp_ne5 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hp5')
      · have hpv : p ∣ v := hp.dvd_of_dvd_pow hpv4
        have hp1 : p ∣ 1 := by
          rw [← hcop.gcd_eq_one]
          exact Nat.dvd_gcd hpd hpv
        exact hp.not_dvd_one hp1
    have hnpv : ¬ p ∣ v := by
      intro hpv
      have hrearr : 5 * v ^ 4 + d * (10 * v ^ 3 + 10 * v ^ 2 * d + 5 * v * d ^ 2 + d ^ 3) =
          v * (5 * v ^ 3 + 10 * d * v ^ 2 + 10 * d ^ 2 * v + 5 * d ^ 3) + d ^ 4 := by ring
      rw [hrearr] at hdivQ
      have hpd4 : p ∣ d ^ 4 := (Nat.dvd_add_right (dvd_mul_of_dvd_left hpv _)).mp hdivQ
      exact hnpd (hp.dvd_of_dvd_pow hpd4)
    have hv0 : (v : ZMod p) ≠ 0 := (ZMod.natCast_eq_zero_iff v p).not.mpr hnpv
    have hd0 : (d : ZMod p) ≠ 0 := (ZMod.natCast_eq_zero_iff d p).not.mpr hnpd
    let u : ZMod p := ((v : ZMod p) + (d : ZMod p)) * (v : ZMod p)⁻¹
    have hu_ne1 : u ≠ 1 := by
      intro hu1
      have hmul : u * (v : ZMod p) = (v : ZMod p) := by rw [hu1, one_mul]
      dsimp [u] at hmul
      rw [mul_assoc, inv_mul_cancel₀ hv0, mul_one] at hmul
      have : (d : ZMod p) = 0 := by linear_combination hmul
      exact hd0 this
    let Q : ℕ := 5 * v ^ 4 + d * (10 * v ^ 3 + 10 * v ^ 2 * d + 5 * v * d ^ 2 + d ^ 3)
    have hdiff_nat : (v + d) ^ 5 = v ^ 5 + d * Q := by
      dsimp only [Q]
      ring
    have hQ0 : (Q : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff Q p).mpr hdivQ
    have hpow_eq : ((v : ZMod p) + (d : ZMod p)) ^ 5 = (v : ZMod p) ^ 5 := by
      have hcast := congr_arg (Nat.cast (R := ZMod p)) hdiff_nat
      simp only [Nat.cast_pow, Nat.cast_add, Nat.cast_mul, hQ0, mul_zero, add_zero] at hcast
      exact hcast
    have hu5 : u ^ 5 = 1 := by
      dsimp [u]
      rw [mul_pow, hpow_eq, inv_pow, mul_inv_cancel₀ (pow_ne_zero 5 hv0)]
    have hu0 : u ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by omega)] at hu5
      exact zero_ne_one hu5
    have hflt : u ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hu0
    have hr : u ^ ((p - 1) % 5) = 1 := by
      have hdiv : p - 1 = 5 * ((p - 1) / 5) + (p - 1) % 5 := (Nat.div_add_mod (p - 1) 5).symm
      rw [hdiv, pow_add, pow_mul, hu5, one_pow, one_mul] at hflt
      exact hflt
    have hmod_lt : (p - 1) % 5 < 5 := Nat.mod_lt _ (by omega)
    have hp2 : 2 ≤ p := hp.two_le
    interval_cases hrem : (p - 1) % 5
    · omega
    · rw [pow_one] at hr
      exact absurd hr hu_ne1
    · have : u = 1 := by
        calc u = 1 ^ 2 * u := by ring
        _ = (u ^ 2) ^ 2 * u := by rw [hr]
        _ = u ^ 5 := by ring
        _ = 1 := hu5
      exact absurd this hu_ne1
    · have : u = 1 := by
        calc u = 1 * u := (one_mul u).symm
        _ = u ^ 5 * u := by rw [hu5]
        _ = (u ^ 3) ^ 2 := by ring
        _ = 1 ^ 2 := by rw [hr]
        _ = 1 := one_pow 2
      exact absurd this hu_ne1
    · have : u = 1 := by
        calc u = 1 * u := (one_mul u).symm
        _ = u ^ 4 * u := by rw [hr]
        _ = u ^ 5 := by ring
        _ = 1 := hu5
      exact absurd this hu_ne1
  have ht_gt1 : 1 < t := by
    have hv4 : 1 ≤ v ^ 4 := Nat.one_le_pow 4 v hv
    have hm1 : 1 ≤ 2 * m * v ^ 3 := by
      have hv3 : 1 ≤ v ^ 3 := Nat.one_le_pow 3 v hv
      nlinarith
    have hge : 2 ≤ t ^ 3 := by omega
    by_contra hle
    have ht1 : t ≤ 1 := by omega
    interval_cases t <;> omega
  have ht10 : t % 10 = 1 := by
    refine mod_ten_eq_one_of_prime_dvd (by omega) fun p hp hpt => ?_
    have h5 := hp5 p hp hpt
    rcases hp.eq_two_or_odd with rfl | hodd
    · omega
    · omega
  exact ⟨h25, hp5, ht10, by omega⟩
