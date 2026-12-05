import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R11_H2_R2_H1_R1
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Factorization.Basic

open ZMod

/- If d divides twice a but does not divide a, then v2(d) = v2(a) + 1. -/
lemma padicValNat_two_eq_succ_of_dvd_two_mul
    {d a : ℕ} (hd : d ≠ 0) (hdiv : d ∣ 2 * a) (hnd : ¬ d ∣ a) :
    padicValNat 2 d = padicValNat 2 a + 1 := by
  have ha : a ≠ 0 := fun h => hnd (by simp [h])
  obtain ⟨r, t, ht_odd, hd_eq⟩ := Nat.exists_eq_two_pow_mul_odd hd
  have hrt : d = 2 ^ r * t := hd_eq
  have ht_ne : t ≠ 0 := (Odd.pos ht_odd).ne'
  have hcop : Nat.Coprime 2 t :=
    (Nat.coprime_or_dvd_of_prime Nat.prime_two t).resolve_right
      (fun h2 => (Nat.not_even_iff_odd.2 ht_odd) (even_iff_two_dvd.2 h2))
  have ht_dvd_a : t ∣ a := by
    have : t ∣ 2 * a :=
      dvd_trans (dvd_mul_left t (2 ^ r)) (by simpa [hrt] using hdiv)
    exact (Nat.Coprime.dvd_mul_left hcop.symm).mp this
  have hv_d : padicValNat 2 d = r := by
    have hto : padicValNat 2 t = 0 :=
      padicValNat.eq_zero_of_not_dvd (fun h2 =>
        (Nat.not_even_iff_odd.2 ht_odd) (even_iff_two_dvd.2 h2))
    rw [hrt, padicValNat.mul (pow_ne_zero r (by decide : (2 : ℕ) ≠ 0)) ht_ne,
      padicValNat.prime_pow (p := 2) r, hto, add_zero]
  have hv_le : r ≤ padicValNat 2 a + 1 := by
    have hle : d.factorization ≤ (2 * a).factorization :=
      (Nat.factorization_le_iff_dvd hd (Nat.mul_ne_zero (by decide : (2 : ℕ) ≠ 0) ha)).mpr hdiv
    have hv2 : padicValNat 2 (2 * a) = padicValNat 2 a + 1 := by
      rw [padicValNat.mul (by decide : (2 : ℕ) ≠ 0) ha, padicValNat_self (p := 2), add_comm]
    have hle2 := hle 2
    simpa [hv_d, Nat.factorization_def _ Nat.prime_two, hv2] using hle2
  have hnot : ¬ r ≤ padicValNat 2 a := by
    intro hle
    have hpow : 2 ^ r ∣ a :=
      (padicValNat_dvd_iff_le (p := 2) (n := r) (a := a) ha).2
        (by simpa [padicValNat.prime_pow (p := 2) r] using hle)
    have : d ∣ a := by
      rw [hrt]
      exact (hcop.pow_left r).mul_dvd_of_dvd_of_dvd hpow ht_dvd_a
    exact hnd this
  omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H2_R2_H1_R1.H1 := by
  intro a p hp hdvd h8
  have : Fact p.Prime := ⟨hp⟩
  by_cases hp2 : p = 2
  · subst hp2
    have : ¬ 8 ∣ (1 + 2) := by decide +kernel
    exact this h8
  have two_ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
    exact hp2 ((Nat.dvd_prime Nat.prime_two).mp this |>.resolve_left hp.ne_one)
  have ha0 : ((2 ^ a + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff (2 ^ a + 1) p).mpr hdvd
  have ha_pow : (2 : ZMod p) ^ a = -1 := by
    have : (2 : ZMod p) ^ a + 1 = 0 := by
      simpa [Nat.cast_add, Nat.cast_pow, Nat.cast_one] using ha0
    exact eq_neg_iff_add_eq_zero.mpr this
  have ha_ne : (2 : ZMod p) ^ a ≠ 1 := by
    intro h
    have hneg : (-1 : ZMod p) = 1 := ha_pow ▸ h
    have : (1 + 1 : ZMod p) = 0 := eq_neg_iff_add_eq_zero.mp hneg.symm
    exact two_ne (by convert this using 1; norm_num)
  have hu : IsUnit (2 : ZMod p) := IsUnit.mk0 _ two_ne
  let u : (ZMod p)ˣ := hu.unit
  have hu_val : (u : ZMod p) = 2 := rfl
  have hord_dvd : orderOf u ∣ 2 * a := by
    have : (u : ZMod p) ^ (2 * a) = 1 := by
      rw [hu_val, pow_mul', ha_pow, neg_one_sq]
    rwa [orderOf_dvd_iff_pow_eq_one, Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_one]
  have hord_ndvd : ¬ orderOf u ∣ a := by
    intro h
    have : (u : ZMod p) ^ a = 1 := by
      simpa [Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_one] using
        (orderOf_dvd_iff_pow_eq_one (x := u) (n := a)).mp h
    rw [hu_val] at this
    exact ha_ne this
  have hord_ne : orderOf u ≠ 0 := by
    intro hz
    have hz2 : (0 : ℕ) ∣ 2 * a := by simpa [hz] using hord_dvd
    have : a = 0 := (mul_eq_zero.mp (zero_dvd_iff.mp hz2)).resolve_left (by decide)
    exact hord_ndvd (by simp [hz, this])
  have hv : padicValNat 2 (orderOf u) = padicValNat 2 a + 1 :=
    padicValNat_two_eq_succ_of_dvd_two_mul hord_ne hord_dvd hord_ndvd
  have hp8 : p % 8 = 7 := by
    have : (1 + p) % 8 = 0 := Nat.dvd_iff_mod_eq_zero.mp h8
    omega
  have euler : (2 : ZMod p) ^ (p / 2) = 1 := by
    have hls : legendreSym p (2 : ℤ) = χ₈ p := legendreSym.at_two hp2
    have hchi : χ₈ p = 1 := by
      rw [χ₈_nat_eq_if_mod_eight]
      have hodd : p % 2 = 1 := Nat.odd_iff.mp (Nat.Prime.odd_of_ne_two hp hp2)
      simp [hodd, hp8]
    have hcast : (legendreSym p (2 : ℤ) : ZMod p) = 1 := by
      rw [hls, hchi]
      simp
    have : ((2 : ℤ) : ZMod p) ^ (p / 2) = 1 := by
      rwa [legendreSym.eq_pow] at hcast
    simpa using this
  have hord_div : orderOf u ∣ p / 2 := by
    have : (u : ZMod p) ^ (p / 2) = 1 := by
      simpa [hu_val] using euler
    rwa [orderOf_dvd_iff_pow_eq_one, Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_one]
  have hp_pos : 0 < p / 2 := by
    have : 1 < p := hp.one_lt
    omega
  have hv_le : padicValNat 2 (orderOf u) ≤ padicValNat 2 (p / 2) := by
    have hfac : (orderOf u).factorization ≤ (p / 2).factorization :=
      (Nat.factorization_le_iff_dvd hord_ne hp_pos.ne').mpr hord_div
    simpa [Nat.factorization_def _ Nat.prime_two] using (hfac 2)
  have hv_half : padicValNat 2 (p / 2) = 0 := by
    refine padicValNat.eq_zero_of_not_dvd ?_
    intro h2
    have : (p / 2) % 2 = 0 := Nat.mod_eq_zero_of_dvd h2
    omega
  have hle : padicValNat 2 (orderOf u) ≤ 0 := by simpa [hv_half] using hv_le
  have hpos : 0 < padicValNat 2 (orderOf u) := by
    rw [hv]
    exact Nat.succ_pos _
  exact (not_lt_of_ge hle) hpos
