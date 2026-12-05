import OMAStatements.S_oeis_a214758
import Mathlib

open OMA.S_oeis_a214758

theorem a214758_ferm (b p e : ℕ) (hp : p.Prime) (hb : Nat.Coprime b p) (he : (p - 1) ∣ e) :
    b ^ e ≡ 1 [MOD p] := by
  obtain ⟨t, rfl⟩ := he
  rw [pow_mul]
  have h := Nat.ModEq.pow_totient hb
  rw [Nat.totient_prime hp] at h
  simpa using h.pow t

theorem a214758_c3 (p q r n : ℕ) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (hn : n = p * q * r) (h1 : 1 < n)
    (hnp : ¬ n.Prime)
    (dp : (p - 1) ∣ (n - 1)) (dq : (q - 1) ∣ (n - 1)) (dr : (r - 1) ∣ (n - 1)) :
    IsCarmichael n := by
  refine ⟨h1, hnp, fun b hb => ?_⟩
  have cp : Nat.Coprime b p := hb.coprime_dvd_right (by rw [hn]; exact Dvd.intro (q * r) (by ring))
  have cq : Nat.Coprime b q := hb.coprime_dvd_right (by rw [hn]; exact Dvd.intro (p * r) (by ring))
  have cr : Nat.Coprime b r := hb.coprime_dvd_right (by rw [hn]; exact Dvd.intro_left _ rfl)
  have e1 := a214758_ferm b p _ hp cp dp
  have e2 := a214758_ferm b q _ hq cq dq
  have e3 := a214758_ferm b r _ hr cr dr
  have c12 : Nat.Coprime p q := (Nat.coprime_primes hp hq).2 hpq
  have c123 : Nat.Coprime (p * q) r :=
    Nat.Coprime.mul_left ((Nat.coprime_primes hp hr).2 hpr) ((Nat.coprime_primes hq hr).2 hqr)
  have e12 := (Nat.modEq_and_modEq_iff_modEq_mul c12).1 ⟨e1, e2⟩
  have e := (Nat.modEq_and_modEq_iff_modEq_mul c123).1 ⟨e12, e3⟩
  rw [← hn] at e
  rw [e]
  exact Nat.mod_eq_of_lt h1

theorem a214758_c4 (p q r s n : ℕ) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (hps : p ≠ s) (hqs : q ≠ s) (hrs : r ≠ s)
    (hn : n = p * q * r * s) (h1 : 1 < n) (hnp : ¬ n.Prime)
    (dp : (p - 1) ∣ (n - 1)) (dq : (q - 1) ∣ (n - 1)) (dr : (r - 1) ∣ (n - 1))
    (ds : (s - 1) ∣ (n - 1)) :
    IsCarmichael n := by
  refine ⟨h1, hnp, fun b hb => ?_⟩
  have cp : Nat.Coprime b p := hb.coprime_dvd_right (by rw [hn]; exact Dvd.intro (q * r * s) (by ring))
  have cq : Nat.Coprime b q := hb.coprime_dvd_right (by rw [hn]; exact Dvd.intro (p * r * s) (by ring))
  have cr : Nat.Coprime b r := hb.coprime_dvd_right (by rw [hn]; exact Dvd.intro (p * q * s) (by ring))
  have cs : Nat.Coprime b s := hb.coprime_dvd_right (by rw [hn]; exact Dvd.intro_left _ rfl)
  have e1 := a214758_ferm b p _ hp cp dp
  have e2 := a214758_ferm b q _ hq cq dq
  have e3 := a214758_ferm b r _ hr cr dr
  have e4 := a214758_ferm b s _ hs cs ds
  have c12 : Nat.Coprime p q := (Nat.coprime_primes hp hq).2 hpq
  have c123 : Nat.Coprime (p * q) r :=
    Nat.Coprime.mul_left ((Nat.coprime_primes hp hr).2 hpr) ((Nat.coprime_primes hq hr).2 hqr)
  have c1234 : Nat.Coprime (p * q * r) s :=
    Nat.Coprime.mul_left (Nat.Coprime.mul_left ((Nat.coprime_primes hp hs).2 hps)
      ((Nat.coprime_primes hq hs).2 hqs)) ((Nat.coprime_primes hr hs).2 hrs)
  have e12 := (Nat.modEq_and_modEq_iff_modEq_mul c12).1 ⟨e1, e2⟩
  have e123 := (Nat.modEq_and_modEq_iff_modEq_mul c123).1 ⟨e12, e3⟩
  have e := (Nat.modEq_and_modEq_iff_modEq_mul c1234).1 ⟨e123, e4⟩
  rw [← hn] at e
  rw [e]
  exact Nat.mod_eq_of_lt h1

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a214758.main) := by
  intro h
  have k1 : IsCarmichael 46657 :=
    a214758_c3 13 37 97 46657 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have k2 : IsCarmichael 29341 :=
    a214758_c3 13 37 61 29341 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have k3 : IsCarmichael 63973 :=
    a214758_c4 7 13 19 37 63973 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have := (h 46657 29341 63973 k1 k2 k3 (by norm_num) (by norm_num) (by norm_num)).1
  norm_num at this
