import OMAReductions.R_OeisA232616_conjecture_3_R1_H1_R1_H2_R1

/-!
# Square exponents and primitive norm equations

Factoring the difference of two squares rules out square exponents when the base is a prime
power or is coprime to the exponent. In the remaining shared-prime case, dividing the norm
equation by the square of the common divisor gives coprime numerator and denominator. The
reduced norm is coprime to the base, and each prime of the base still divides the denominator.
-/

namespace OMA.R_OeisA232616_conjecture_3_R1_H1_R1_H2_R1_H2_R2

def H1 : Prop :=
  ∀ base root exponent : ℕ, 1 < base → 1 < root → 1 < exponent → ¬ 2 ∣ exponent →
    Odd base → (base + exponent) % 4 = 0 → ¬ IsSquare base → base % 4 = 3 →
    ((base + exponent) % 3 = 0 ∨ (base + exponent) % 3 = 1) →
    ((base + exponent) % 5 = 0 ∨ (base + exponent) % 5 = 1 ∨ (base + exponent) % 5 = 4) →
    base.Coprime exponent → ¬ IsSquare exponent → IsSquare (base : ZMod exponent) →
    IsSquare (exponent : ZMod base) → base ^ exponent + exponent ≠ root ^ 2

def H2 : Prop :=
  ∀ base exponent scale numer denom core : ℕ, 1 < base → 1 < exponent → ¬ 2 ∣ exponent →
    Odd base → (base + exponent) % 4 = 0 → ¬ IsSquare base → base % 4 = 3 →
    ((base + exponent) % 3 = 0 ∨ (base + exponent) % 3 = 1) →
    ((base + exponent) % 5 = 0 ∨ (base + exponent) % 5 = 1 ∨ (base + exponent) % 5 = 4) →
    1 < scale → 0 < core → scale ^ 2 * core = exponent → scale * denom = base ^ (exponent / 2) →
    numer.Coprime denom → base.Coprime core → (∀ prime : ℕ, prime.Prime → prime ∣ base → prime ∣ denom) →
    (¬ IsSquare exponent ∨ ¬ IsPrimePow base) → IsSquare (base : ZMod core) →
    IsSquare (core : ZMod base) → numer ^ 2 ≠ base * denom ^ 2 + core

theorem common_prime_impossible {prime left right : ℕ} (hp : prime.Prime)
    (hc : left.Coprime right) (hl : prime ∣ left) (hr : prime ∣ right) : False := by
  have hd := Nat.dvd_gcd hl hr
  rw [hc.gcd_eq_one] at hd
  exact hp.not_dvd_one hd

theorem power_gap (small big exponent : ℕ) (hpos : 0 < small) (hlt : small < big)
    (hexp : 2 ≤ exponent) : small ^ exponent + exponent < big ^ exponent := by
  obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le hexp
  clear hexp
  induction extra with
  | zero =>
    simp only [Nat.add_zero, pow_two]
    nlinarith [Nat.mul_self_le_mul_self (show small + 1 ≤ big by omega)]
  | succ extra ih =>
    rw [show 2 + (extra + 1) = (2 + extra) + 1 by omega, pow_succ, pow_succ]
    have lower := Nat.mul_le_mul_right big ih
    have keep := Nat.mul_le_mul_left (small ^ (2 + extra)) (show small ≤ big by omega)
    have twice := Nat.mul_le_mul_left (2 + extra + 1) (show 2 ≤ big by omega)
    nlinarith

theorem square_factors (base root exponent side : ℕ) (hbase : 1 < base)
    (hn : exponent = side * side) (he : base ^ exponent + exponent = root ^ 2) :
    side < root ∧ (root - side) * (root + side) = base ^ exponent ∧
      (root - side) + 2 * side = root + side := by
  have hpos : 0 < base ^ exponent := Nat.pow_pos (by omega)
  have hlt : side < root := by
    by_contra hnlt
    have := Nat.mul_self_le_mul_self (show root ≤ side by omega)
    nlinarith
  refine ⟨hlt, ?_, by omega⟩
  zify [hlt.le] at he hn ⊢
  nlinarith

theorem square_primitive (base root exponent : ℕ) (hbase : 1 < base) (hn : 1 < exponent)
    (hodd : Odd base) (hc : base.Coprime exponent) (hs : IsSquare exponent) :
    base ^ exponent + exponent ≠ root ^ 2 := by
  intro he
  obtain ⟨side, hside⟩ := hs
  obtain ⟨hlt, hprod, hsum⟩ := square_factors base root exponent side hbase hside he
  have hs2 : 2 ≤ side := by by_contra hh; interval_cases side <;> omega
  have hcop : (root - side).Coprime (root + side) := by
    by_contra hncp
    obtain ⟨prime, hp, hlow, hhigh⟩ := Nat.Prime.not_coprime_iff_dvd.mp hncp
    have hd : prime ∣ base ^ exponent := hprod ▸ dvd_mul_of_dvd_left hlow (root + side)
    have hb := hp.dvd_of_dvd_pow hd
    have htw : prime ∣ 2 * side := (Nat.dvd_add_iff_right hlow).mpr (hsum.symm ▸ hhigh)
    rcases hp.dvd_mul.mp htw with ht | hps
    · rcases (Nat.dvd_prime Nat.prime_two).mp ht with hone | htwo
      · exact hp.ne_one hone
      · subst prime
        obtain ⟨part, hpart⟩ := hodd
        omega
    · exact common_prime_impossible hp hc hb (hside.symm ▸ dvd_mul_of_dvd_left hps side)
  have unit_left : IsUnit (gcd (root - side) (root + side)) := by
    change IsUnit (Nat.gcd (root - side) (root + side))
    rw [hcop.gcd_eq_one]; exact isUnit_one
  have unit_right : IsUnit (gcd (root + side) (root - side)) := by rwa [gcd_comm]
  obtain ⟨small, hsmall⟩ := exists_eq_pow_of_mul_eq_pow unit_left hprod
  have hprod' : (root + side) * (root - side) = base ^ exponent := (Nat.mul_comm _ _).trans hprod
  obtain ⟨big, hbig⟩ := exists_eq_pow_of_mul_eq_pow unit_right hprod'
  have hsp : 0 < small := by
    by_contra hh
    have hh' : small = 0 := by omega
    rw [hh', zero_pow (by omega : exponent ≠ 0)] at hsmall
    omega
  have hslt : small < big := by
    by_contra hh
    have := Nat.pow_le_pow_left (show big ≤ small by omega) exponent
    omega
  have hgap := power_gap small big exponent hsp hslt hn
  have hdbl : 2 * side ≤ exponent := by nlinarith [Nat.mul_le_mul_right side hs2]
  omega

theorem square_prime_power (base root exponent : ℕ) (hbase : 3 ≤ base) (hn : 4 ≤ exponent)
    (hb : IsPrimePow base) (hs : IsSquare exponent) : base ^ exponent + exponent ≠ root ^ 2 := by
  intro he
  obtain ⟨side, hside⟩ := hs
  obtain ⟨hlt, hprod, hsum⟩ := square_factors base root exponent side (by omega) hside he
  obtain ⟨prime, power, hp, _, hpower⟩ := (isPrimePow_nat_iff base).mp hb
  have htotal : (root - side) * (root + side) = prime ^ (power * exponent) := by
    rw [hprod, pow_mul, hpower]
  obtain ⟨low, _, hl⟩ := (Nat.dvd_prime_pow hp).mp (htotal ▸ dvd_mul_right (root - side) (root + side))
  obtain ⟨high, _, hh⟩ := (Nat.dvd_prime_pow hp).mp (htotal ▸ dvd_mul_left (root + side) (root - side))
  have hspos : 0 < side := by by_contra hz; simp [show side = 0 by omega] at hside; omega
  have horder : low ≤ high := by
    by_contra hh'
    have := Nat.pow_le_pow_right hp.pos (show high ≤ low by omega)
    omega
  have hd : root - side ∣ root + side := by rw [hl, hh]; exact Nat.pow_dvd_pow prime horder
  have hds : root - side ∣ 2 * side := (Nat.dvd_add_iff_right (dvd_refl (root - side))).mpr (hsum.symm ▸ hd)
  have hbound := Nat.le_of_dvd (by omega : 0 < 2 * side) hds
  have hsq := Nat.mul_self_le_mul_self (show root ≤ 3 * side by omega)
  have fast (extra : ℕ) : 8 * (4 + extra) < 3 ^ (4 + extra) := by
    induction extra with
    | zero => decide
    | succ extra ih => rw [show 4 + (extra + 1) = (4 + extra) + 1 by omega, pow_succ]; omega
  obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hspeed := fast extra
  have hlower := Nat.pow_le_pow_left hbase (4 + extra)
  nlinarith

theorem primitive_norm (base root exponent : ℕ) (hroot : 1 < root)
    (hn : 1 < exponent) (hodd : ¬ 2 ∣ exponent) (he : base ^ exponent + exponent = root ^ 2) :
    ∃ scale numer denom core : ℕ, 0 < scale ∧ 0 < core ∧ scale * numer = root ∧
      scale * denom = base ^ (exponent / 2) ∧ scale ^ 2 * core = exponent ∧
      numer.Coprime denom ∧ base.Coprime core ∧
      (∀ prime : ℕ, prime.Prime → prime ∣ base → prime ∣ denom) ∧
      numer ^ 2 = base * denom ^ 2 + core := by
  let total := base ^ (exponent / 2)
  let scale := Nat.gcd root total
  let numer := root / scale
  let denom := total / scale
  have hs : 0 < scale := Nat.gcd_pos_of_pos_left total (by omega)
  have hroot' : scale * numer = root := Nat.mul_div_cancel' (Nat.gcd_dvd_left root total)
  have hden : scale * denom = total := Nat.mul_div_cancel' (Nat.gcd_dvd_right root total)
  have hpw : base ^ exponent = base * total ^ 2 := by
    calc
      base ^ exponent = base ^ (exponent / 2 * 2 + 1) := by congr 1; omega
      _ = base * total ^ 2 := by rw [pow_succ, pow_mul, mul_comm]
  have hsqdiv : scale ^ 2 ∣ exponent := by
    have hleft : scale ^ 2 ∣ base * total ^ 2 :=
      dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (Nat.gcd_dvd_right root total) 2) base
    have hright := pow_dvd_pow_of_dvd (Nat.gcd_dvd_left root total) 2
    rw [hpw] at he
    exact (Nat.dvd_add_iff_right hleft).mpr (he.symm ▸ hright)
  obtain ⟨core, hcore⟩ := hsqdiv
  have hcp : 0 < core := by by_contra hh; rw [show core = 0 by omega, Nat.mul_zero] at hcore; omega
  have hprim : numer.Coprime denom := Nat.gcd_div_gcd_div_gcd_of_pos_left (by omega : 0 < root)
  have hnorm : numer ^ 2 = base * denom ^ 2 + core := by
    apply Nat.eq_of_mul_eq_mul_left (n := scale ^ 2) (pow_pos hs 2)
    calc
      scale ^ 2 * numer ^ 2 = root ^ 2 := by rw [← hroot']; ring
      _ = base * total ^ 2 + exponent := by rw [← hpw, he]
      _ = scale ^ 2 * (base * denom ^ 2 + core) := by rw [← hden, hcore]; ring
  have hrad (prime : ℕ) (hp : prime.Prime) (hb : prime ∣ base) : prime ∣ denom := by
    by_contra hmiss
    have hpow : prime ^ (exponent / 2) ∣ scale * denom := hden.symm ▸ pow_dvd_pow_of_dvd hb _
    have hcop := (hp.coprime_iff_not_dvd.mpr hmiss).pow_left (exponent / 2)
    have hsize := Nat.le_of_dvd hs (hcop.dvd_of_dvd_mul_right hpow)
    have hexple : exponent / 2 + 1 ≤ scale := by
      have := Nat.lt_pow_self (n := exponent / 2) hp.one_lt
      omega
    have hlow := Nat.mul_self_le_mul_self hexple
    have hbound : scale ^ 2 ≤ exponent := by rw [hcore]; exact Nat.le_mul_of_pos_right _ hcp
    have hh : 1 ≤ exponent / 2 := by omega
    nlinarith [show exponent = 2 * (exponent / 2) + 1 by omega,
      Nat.mul_le_mul_right (exponent / 2) hh]
  have hbcp : base.Coprime core := by
    by_contra hnc
    obtain ⟨prime, hp, hb, hc⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
    have hnum : prime ∣ numer := hp.dvd_of_dvd_pow
      (hnorm.symm ▸ dvd_add (dvd_mul_of_dvd_left hb (denom ^ 2)) hc)
    exact common_prime_impossible hp hprim hnum (hrad prime hp hb)
  exact ⟨scale, numer, denom, core, hs, hcp, hroot', hden, hcore.symm, hprim, hbcp, hrad, hnorm⟩

theorem norm_residues (base numer denom core : ℕ) (hc : denom.Coprime core)
    (he : numer ^ 2 = base * denom ^ 2 + core) : IsSquare (base : ZMod core) ∧ IsSquare (core : ZMod base) := by
  let unit := ZMod.unitOfCoprime denom hc
  have hinv : (denom : ZMod core) * (↑(unit⁻¹) : ZMod core) = 1 := by
    rw [← ZMod.coe_unitOfCoprime denom hc]; exact unit.mul_inv
  have hmod : (numer : ZMod core) ^ 2 = (base : ZMod core) * (denom : ZMod core) ^ 2 := by
    simpa only [Nat.cast_pow, Nat.cast_mul, Nat.cast_add, ZMod.natCast_self, add_zero] using
      congrArg (Nat.cast : ℕ → ZMod core) he
  constructor
  · refine ⟨(numer : ZMod core) * (↑(unit⁻¹) : ZMod core), ?_⟩
    calc
      (base : ZMod core) = base * ((denom : ZMod core) * (↑(unit⁻¹) : ZMod core)) ^ 2 := by rw [hinv]; ring
      _ = ((base : ZMod core) * (denom : ZMod core) ^ 2) * (↑(unit⁻¹) : ZMod core) ^ 2 := by ring
      _ = _ := by rw [← hmod]; ring
  · refine ⟨(numer : ZMod base), ?_⟩
    simpa only [Nat.cast_pow, Nat.cast_mul, Nat.cast_add, ZMod.natCast_self, zero_mul, zero_add, pow_two] using
      (congrArg (Nat.cast : ℕ → ZMod base) he).symm

theorem main : H1 → H2 → OMA.R_OeisA232616_conjecture_3_R1_H1_R1_H2_R1.H2 := by
  intro hprimitive hscaled base root exponent hbase hroot hn hodd hbo hfour hns hthree hmod3 hmod5 he
  obtain ⟨scale, numer, denom, core, hs, hcp, hroot', hden, hcore, hprim, hxc, hrad, hnorm⟩ :=
    primitive_norm base root exponent hroot hn hodd he
  have hdv : denom ∣ base ^ (exponent / 2) := hden ▸ dvd_mul_left denom scale
  have hdenCore := Nat.Coprime.of_dvd_left hdv (hxc.pow_left (exponent / 2))
  obtain ⟨hxqr, hcqr⟩ := norm_residues base numer denom core hdenCore hnorm
  by_cases hone : scale = 1
  · subst scale
    simp only [one_pow, one_mul] at hcore
    subst core
    have hnon : ¬ IsSquare exponent := fun hsq => square_primitive base root exponent hbase hn hbo hxc hsq he
    exact hprimitive base root exponent hbase hroot hn hodd hbo hfour hns hthree hmod3 hmod5 hxc hnon hxqr hcqr he
  · have hor : ¬ IsSquare exponent ∨ ¬ IsPrimePow base := by
      by_cases hsq : IsSquare exponent
      · exact Or.inr fun hpp => square_prime_power base root exponent (by omega) (by omega) hpp hsq he
      · exact Or.inl hsq
    exact hscaled base exponent scale numer denom core hbase hn hodd hbo hfour hns hthree hmod3 hmod5
      (by omega) hcp hcore hden hprim hxc hrad hor hxqr hcqr hnorm

end OMA.R_OeisA232616_conjecture_3_R1_H1_R1_H2_R1_H2_R2
