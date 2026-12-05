import OMAReductions.R_oeis_a376337_R1

/-!
# Composite terms of A376337

This reduction uses the prime-power classification identified in desk note
499055 by @mattk7. Every odd prime divisor of a term's successor exceeds the
base when the term is an odd prime power. For an odd exponent above one, this
forces the base plus one to be a power of two. The equation for the totient
then gives incompatible divisibility at the next power of two. The same bound
on the odd prime divisors handles the square case.

The two remaining cases are twice an odd prime power and an odd prime power
with even exponent at least four.
-/

-- Credit: @jknollm
-- uses note #499055

namespace OMA.R_oeis_a376337_R1_H2_R1

open OMA.S_oeis_a376337

private theorem totient_prime_mul_bound {p n : ℕ} (hp : p.Prime) :
    (p * n).totient ≤ p * n.totient := by
  by_cases h : p ∣ n
  · rw [Nat.totient_mul_of_prime_of_dvd hp h]
  · rw [Nat.totient_mul_of_prime_of_not_dvd hp h]
    exact Nat.mul_le_mul_right _ (by omega)

private theorem totient_mul_bound (d c : ℕ) : (d*c).totient ≤ c*d.totient := by
  induction c using Nat.strong_induction_on with
  | h c ih =>
    by_cases hc : c ≤ 1
    · interval_cases c <;> simp
    obtain ⟨b, hb⟩ := Nat.minFac_dvd c
    have hp : c.minFac.Prime := Nat.minFac_prime (by omega)
    have hbpos : 0 < b := by
      by_contra! h
      simp [show b = 0 by omega] at hb
      omega
    have hblt : b < c := by
      rw [hb]
      nlinarith [hp.two_le]
    calc
      (d*c).totient = (c.minFac * (d*b)).totient := by
        congr 1
        conv_lhs => rw [hb]
        ac_rfl
      _ ≤ c.minFac * (d*b).totient := totient_prime_mul_bound hp
      _ ≤ c.minFac * (b*d.totient) := Nat.mul_le_mul_left _ (ih _ hblt)
      _ = c*d.totient := by rw [← mul_assoc, ← hb]

private theorem prime_dvd_gt_of_totient_eq {p k q : ℕ}
    (hp : p.Prime) (hpodd : Odd p) (hq : q.Prime) (hqodd : Odd q)
    (hd : q ∣ p^(k+1)+1)
    (hEq : p^k * (p-1) + 2 = 2 * (p^(k+1)+1).totient) :
    p < q := by
  have heven : 2 ∣ p^(k+1)+1 := (hpodd.pow (n := k+1)).add_odd (by decide : Odd (1 : ℕ)) |>.two_dvd
  have hcop : Nat.Coprime 2 q := Nat.coprime_two_left.mpr hqodd
  obtain ⟨c, hc⟩ := hcop.mul_dvd_of_dvd_of_dvd heven hd
  have hφ : (2*q).totient = q-1 := by
    rw [Nat.totient_two_mul_of_odd hqodd, Nat.totient_prime hq]
  have hupper := totient_mul_bound (2*q) c
  rw [← hc, hφ] at hupper
  have hb : 2 * (p^(k+1)+1).totient + 2*c ≤ p^(k+1)+1 := by
    calc
      _ ≤ 2*(c*(q-1)) + 2*c := by omega
      _ = 2*q*c := by
        have he : q-1+1 = q := Nat.sub_add_cancel hq.one_le
        rw [← he]
        have hh : q - 1 + 1 - 1 = q-1 := by omega
        rw [hh]
        ring
      _ = _ := hc.symm
  have hup : 2*c + 1 ≤ p^k := by
    rw [← hEq, pow_succ] at hb
    have hh : p^k * (p-1) + p^k = p^k * p := by
      calc
        _ = p^k * ((p-1)+1) := by ring
        _ = _ := by rw [Nat.sub_add_cancel hp.one_le]
    omega
  by_contra! hqp
  have hprod : 2*q*c ≤ p * p^k := by
    calc
      _ = q * (2*c) := by ring
      _ ≤ _ := Nat.mul_le_mul hqp (by omega)
  rw [← hc, pow_succ, mul_comm (p^k) p] at hprod
  omega

private theorem totient_dvd_of_large_multiple {e t : ℕ} (ht : 1 < t) :
    2^(e+1) ∣ (2^(e+1)*t).totient := by
  rcases Nat.even_or_odd t with he | ho
  · obtain ⟨c, hc⟩ := he.two_dvd
    have hd : 2^(e+1+1) ∣ 2^(e+1)*t := by
      refine ⟨c, ?_⟩
      rw [hc, pow_succ _ (e+1)]; ring
    simpa [Nat.totient_prime_pow_succ Nat.prime_two] using Nat.totient_dvd_of_dvd hd
  · rw [Nat.totient_mul ((Nat.coprime_two_left.mpr ho).pow_left _),
      Nat.totient_prime_pow_succ Nat.prime_two, show 2-1 = 1 by decide, mul_one]
    have htwo : 2 ∣ t.totient := (Nat.totient_even (show 2 < t by
      obtain ⟨r, hr⟩ := ho
      omega)).two_dvd
    simpa only [pow_succ] using mul_dvd_mul_left (2^e) htwo

theorem odd_exponent_impossible {p k : ℕ}
    (hp : p.Prime) (hpodd : Odd p) (hk : Even k) (hk2 : 2 ≤ k)
    (hEq : p^k * (p-1) + 2 = 2 * (p^(k+1)+1).totient) : False := by
  have hkodd : Odd (k+1) := hk.add_odd (by decide : Odd (1 : ℕ))
  have hdiv : p+1 ∣ p^(k+1)+1 := by simpa using hkodd.nat_add_dvd_pow_add_pow p 1
  obtain ⟨e, r, hro, hr⟩ := Nat.exists_eq_two_pow_mul_odd (show p+1 ≠ 0 by omega)
  have he : e ≠ 0 := by
    rintro rfl
    simp at hr
    obtain ⟨x, hx⟩ := hro
    obtain ⟨y, hy⟩ := hpodd
    omega
  have hr1 : r = 1 := by
    by_contra hne
    have hrpos : 0 < r := hro.pos
    have hq : r.minFac.Prime := Nat.minFac_prime hne
    have hdq : r.minFac ∣ r := Nat.minFac_dvd _
    have hqodd : Odd r.minFac := by
      rcases hq.eq_two_or_odd with h | h
      · exact False.elim (hro.not_two_dvd_nat (h ▸ hdq))
      · exact Nat.odd_iff.mpr h
    have hqdiv : r.minFac ∣ p+1 := by rw [hr]; exact dvd_mul_of_dvd_right hdq _
    have hgt := prime_dvd_gt_of_totient_eq hp hpodd hq hqodd (hqdiv.trans hdiv) hEq
    have hqr := Nat.le_of_dvd hrpos hdq
    have he2 : 2 ≤ 2^e := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show 1 ≤ e by omega)
    nlinarith
  rw [hr1, mul_one] at hr
  obtain ⟨e, rfl⟩ : ∃ j, e = j+1 := ⟨e-1, by omega⟩
  obtain ⟨t, ht⟩ := hdiv
  have ht1 : 1 < t := by
    have hpow : p < p^(k+1) := by
      conv_lhs => rw [← pow_one p]
      exact Nat.pow_lt_pow_right hp.one_lt (by omega)
    have ht0 : t ≠ 0 := by
      rintro rfl
      simp at ht
    by_contra! htLe
    have : t = 1 := by omega
    simp [this] at ht
    omega
  have hTd : 2^(e+1) ∣ (p^(k+1)+1).totient := by
    rw [ht, hr]
    exact totient_dvd_of_large_multiple ht1
  have hd2 := mul_dvd_mul_left 2 hTd
  rw [← hEq] at hd2
  have hsquare : p^2 ≡ 1 [MOD 2 * 2^(e+1)] := by
    symm
    apply (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hp.pos)).mpr
    obtain ⟨s, hs⟩ := hpodd
    refine ⟨s, ?_⟩
    have hFactor : p^2-1 = (p+1)*(p-1) := by
      have h1 := Nat.sub_add_cancel hp.one_le
      have h2 : 1 ≤ p^2 := Nat.one_le_pow _ _ hp.pos
      have h3 := Nat.sub_add_cancel h2
      nlinarith
    rw [hFactor, hr, show p-1 = 2*s by omega]
    ring
  have hpow : p^k ≡ 1 [MOD 2 * 2^(e+1)] := by
    obtain ⟨s, hs⟩ := hk
    rw [show k = 2*s by omega, pow_mul]
    simpa using hsquare.pow s
  have hmod := (hpow.mul_right (p-1)).add_right 2
  rw [one_mul, show p-1+2 = p+1 by omega, hr] at hmod
  have hzero := Nat.modEq_zero_iff_dvd.mpr hd2
  have impossible := Nat.modEq_zero_iff_dvd.mp (hmod.symm.trans hzero)
  have hlt : 2^(e+1) < 2 * 2^(e+1) := by
    have : 0 < (2 : ℕ)^(e+1) := by positivity
    omega
  exact hlt.not_ge (Nat.le_of_dvd (by positivity) impossible)

private theorem term_eq {n : ℕ} (hn : IsTerm n) :
    n.totient + 2 = 2 * (n+1).totient := by
  have he : ((n.totient + 2 : ℕ) : ℚ) = ((2 * (n+1).totient : ℕ) : ℚ) := by
    push_cast
    linarith [hn.2]
  exact_mod_cast he

private theorem no_four_dvd {n : ℕ} (hn : IsTerm n) (hn2 : 2 < n) :
    ¬ 4 ∣ n.totient := by
  rintro ⟨c, hc⟩
  obtain ⟨d, hd⟩ := (Nat.totient_even (show 2 < n+1 by omega)).two_dvd
  have he := term_eq hn
  omega

private theorem odd_of_prime_dvd_odd {p m : ℕ} (hp : p.Prime) (hm : Odd m) (hpm : p ∣ m) :
    Odd p := by
  rcases hp.eq_two_or_odd with h | h
  · exact (hm.not_two_dvd_nat (h ▸ hpm)).elim
  · exact Nat.odd_iff.mpr h

private theorem odd_part_shape {m : ℕ} (hm : 1 < m) (ho : Odd m)
    (hφ : ¬ 4 ∣ m.totient) :
    ∃ p r : ℕ, p.Prime ∧ p%4 = 3 ∧ 0 < r ∧ m = p^r := by
  have hUnique : ∃! p : ℕ, p.Prime ∧ p ∣ m := by
    have hp : m.minFac.Prime := Nat.minFac_prime (by omega)
    have hpd : m.minFac ∣ m := Nat.minFac_dvd m
    refine ⟨m.minFac, ⟨hp, hpd⟩, ?_⟩
    rintro q ⟨hq, hqd⟩
    by_contra hne
    have hcop := (Nat.coprime_primes hq hp).mpr hne
    have hmul := hcop.mul_dvd_of_dvd_of_dvd hqd hpd
    have hdiv := Nat.totient_dvd_of_dvd hmul
    rw [Nat.totient_mul hcop] at hdiv
    have hq2 : 2 ∣ q.totient := (Nat.totient_even (by
      have hqOdd := odd_of_prime_dvd_odd hq ho hqd
      have hqge := hq.two_le
      obtain ⟨s, hs⟩ := hqOdd
      omega)).two_dvd
    have hp2 : 2 ∣ m.minFac.totient := (Nat.totient_even (by
      have hpOdd := odd_of_prime_dvd_odd hp ho hpd
      have hpge := hp.two_le
      obtain ⟨s, hs⟩ := hpOdd
      omega)).two_dvd
    exact hφ ((mul_dvd_mul hq2 hp2).trans hdiv)
  obtain ⟨p, r, hp, hr, hpr⟩ := (isPrimePow_nat_iff m).mp
    (isPrimePow_iff_unique_prime_dvd.mpr hUnique)
  have hd : p ∣ m := by rw [← hpr]; exact dvd_pow_self _ hr.ne'
  have hpo := Nat.odd_iff.mp (odd_of_prime_dvd_odd hp ho hd)
  have hnot : ¬ 4 ∣ p-1 := by
    intro h4
    apply hφ
    exact h4.trans (by
      rw [← hpr, Nat.totient_prime_pow hp hr]
      exact dvd_mul_left _ _)
  have hpge := hp.two_le
  refine ⟨p, r, hp, ?_, hr, hpr.symm⟩
  omega

private theorem term_shape {n : ℕ} (hn : IsTerm n) (hn2 : 2 < n) :
    ∃ p r : ℕ, p.Prime ∧ p%4 = 3 ∧ 0 < r ∧ (n = p^r ∨ n = 2*p^r) := by
  have hφ := no_four_dvd hn hn2
  have hn8 : ¬ 8 ∣ n := by
    intro hd
    have h := Nat.totient_dvd_of_dvd hd
    have hval : Nat.totient 8 = 4 := by decide
    exact hφ (hval ▸ h)
  obtain ⟨e, m, hmo, hm⟩ := Nat.exists_eq_two_pow_mul_odd (show n ≠ 0 by omega)
  have he : e ≤ 2 := by
    by_contra! h3
    have hpow : 8 ∣ 2^e := by
      change 2^3 ∣ 2^e
      exact pow_dvd_pow 2 h3
    exact hn8 (hpow.trans (hm ▸ dvd_mul_right (2^e) m))
  have hneq4 : n ≠ 4 := by
    rintro rfl
    have h := term_eq hn
    have h4 : Nat.totient 4 = 2 := by decide
    have h5 : Nat.totient (4+1) = 4 := by decide
    omega
  interval_cases e
  · simp at hm
    obtain ⟨p, r, hp, hp4, hr, hpr⟩ := odd_part_shape (by omega) hmo (hm ▸ hφ)
    exact ⟨p, r, hp, hp4, hr, Or.inl (hm.trans hpr)⟩
  · simp at hm
    have hφm : n.totient = m.totient := by rw [hm, Nat.totient_two_mul_of_odd hmo]
    rw [hφm] at hφ
    obtain ⟨p, r, hp, hp4, hr, hpr⟩ := odd_part_shape (by omega) hmo hφ
    exact ⟨p, r, hp, hp4, hr, Or.inr (hm.trans (congrArg (2 * ·) hpr))⟩
  · have hm' : n = 4*m := hm
    have hm1 : 1 < m := by omega
    have hcop := (Nat.coprime_two_left.mpr hmo).pow_left 2
    have he : n.totient = 2*m.totient := by
      rw [hm, Nat.totient_mul hcop]
      congr
    rw [he] at hφ
    have h2m := (Nat.totient_even (show 2 < m by
      obtain ⟨j, hj⟩ := hmo
      omega)).two_dvd
    exact (hφ (mul_dvd_mul (dvd_refl 2) h2m)).elim

private theorem square_term_eq_nine {p : ℕ} (hp : p.Prime) (hpo : Odd p)
    (ht : IsTerm (p^2)) : p^2 = 9 := by
  have hEq := term_eq ht
  rw [show (2 : ℕ) = 1 + 1 by rfl, Nat.totient_prime_pow_succ hp] at hEq
  obtain ⟨s, hs⟩ := hpo
  let m := 2 * (s*(s+1)) + 1
  have hodd : Odd m := ⟨_, by rfl⟩
  have hNm : p^2+1 = 2*m := by
    rw [hs]
    dsimp [m]
    ring
  have hm1 : 1 < m := by
    have hp2 := hp.two_le
    have hp3 : 3 ≤ p := by omega
    nlinarith
  have hmp : m.Prime := by
    by_contra! hnp
    have hq : m.minFac.Prime := Nat.minFac_prime (by omega)
    have hqm : m.minFac ∣ m := Nat.minFac_dvd _
    have hqo := odd_of_prime_dvd_odd hq hodd hqm
    have hqN : m.minFac ∣ p^(1+1)+1 := by
      change m.minFac ∣ p^2+1
      rw [hNm]
      exact dvd_mul_of_dvd_right hqm _
    have hgt := prime_dvd_gt_of_totient_eq hp ⟨s, hs⟩ hq hqo hqN hEq
    have hmin := Nat.minFac_sq_le_self (by omega : 0 < m) hnp
    nlinarith
  change p^1 * (p-1) + 2 = 2 * (p^2+1).totient at hEq
  rw [hNm, Nat.totient_two_mul_of_odd hodd, Nat.totient_prime hmp, pow_one] at hEq
  have hsubp := Nat.sub_add_cancel hp.one_le
  have hsubm := Nat.sub_add_cancel (show 1 ≤ m by omega)
  have hp3 : p = 3 := by nlinarith
  norm_num [hp3]

/-- Twice an odd prime power cannot be a term. -/
def H1 : Prop :=
  ∀ p r : ℕ, p.Prime → p % 4 = 3 → 0 < r → ¬ IsTerm (2 * p^r)

/-- An odd prime power of even exponent at least four cannot be a term. -/
def H2 : Prop :=
  ∀ p r : ℕ, p.Prime → p % 4 = 3 → Even r → 4 ≤ r → ¬ IsTerm (p^r)


theorem main : H1 → H2 → OMA.R_oeis_a376337_R1.H2 := by
  intro hEven hOdd n hn hnPrime
  have hn2 : 2 < n := by
    by_contra! hle
    have hn0 := hn.1
    interval_cases n
    · have h := term_eq hn
      have ht : Nat.totient (1+1) = 1 := by decide
      rw [Nat.totient_one, ht] at h
      omega
    · exact hnPrime Nat.prime_two
  obtain ⟨p, r, hp, hp4, hr, hnEq | hnEq⟩ := term_shape hn hn2
  · subst n
    have hpo : Odd p := Nat.odd_iff.mpr (by omega)
    have hr2 : 2 ≤ r := by
      by_contra! h
      have : r = 1 := by omega
      simp [this, hp] at hnPrime
    by_cases htwo : r = 2
    · subst r
      exact square_term_eq_nine hp hpo hn
    rcases Nat.even_or_odd r with he | ho
    · exact (hOdd p r hp hp4 he (by obtain ⟨k, hk⟩ := he; omega) hn).elim
    · have he : Even (r-1) := by
        obtain ⟨k, hk⟩ := ho
        exact ⟨k, by omega⟩
      have hR : r-1+1 = r := by omega
      have hEq := term_eq hn
      rw [← hR, Nat.totient_prime_pow_succ hp] at hEq
      exact (odd_exponent_impossible hp hpo he (by omega) hEq).elim
  · exact (hEven p r hp hp4 hr (hnEq ▸ hn)).elim

end OMA.R_oeis_a376337_R1_H2_R1
