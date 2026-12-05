import OMAReductions.R_BealConjecture_beal_conjecture_R1_H2_R2_H1_R1

/-!
# Proof of `BealConjecture.beal_conjecture.R1.H2.R2.H1.R1.H1`

Eliminates signs via oddness of `p, q > 2`, transfers coprimality from `x, y` to all three pairs
`(x.natAbs, y.natAbs)`, `(x.natAbs, w)`, `(y.natAbs, w)`, and proves `2 ∣ x.natAbs * y.natAbs * w`
by reducing modulo `2`.
-/

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R1_H2_R2_H1_R1.H1 := by
  intro p q x y w hp hq hp2 hpq hx hy _ hcop heq
  have ha : 0 < x.natAbs := Int.natAbs_pos.mpr hx
  have hb : 0 < y.natAbs := Int.natAbs_pos.mpr hy
  have hab : x.natAbs.Coprime y.natAbs := Int.isCoprime_iff_nat_coprime.mp hcop
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hq_odd : Odd q := hq.odd_of_ne_two (by omega)
  have hcases :
      x.natAbs ^ p + y.natAbs ^ q = w ^ 4 ∨
        x.natAbs ^ p = y.natAbs ^ q + w ^ 4 ∨
        y.natAbs ^ q = x.natAbs ^ p + w ^ 4 := by
    rcases Int.natAbs_eq x with hxpos | hxneg <;> rcases Int.natAbs_eq y with hypos | hyneg
    · rw [hxpos, hypos] at heq
      left
      exact_mod_cast heq
    · rw [hxpos, hyneg, hq_odd.neg_pow] at heq
      right; left
      have h1 : (x.natAbs : ℤ) ^ p = (y.natAbs : ℤ) ^ q + (w : ℤ) ^ 4 := by linarith
      exact_mod_cast h1
    · rw [hxneg, hypos, hp_odd.neg_pow] at heq
      right; right
      have h1 : (y.natAbs : ℤ) ^ q = (x.natAbs : ℤ) ^ p + (w : ℤ) ^ 4 := by linarith
      exact_mod_cast h1
    · exfalso
      rw [hxneg, hyneg, hp_odd.neg_pow, hq_odd.neg_pow] at heq
      have hpa : (0 : ℤ) < (x.natAbs : ℤ) ^ p := pow_pos (Int.natCast_pos.mpr ha) p
      have hqb : (0 : ℤ) < (y.natAbs : ℤ) ^ q := pow_pos (Int.natCast_pos.mpr hb) q
      have hw4 : (0 : ℤ) ≤ (w : ℤ) ^ 4 := by positivity
      linarith
  have haw : x.natAbs.Coprime w := by
    refine Nat.coprime_of_dvd (fun r hr hra hrw => ?_)
    have hrap : r ∣ x.natAbs ^ p := hra.trans (dvd_pow_self _ (by omega))
    have hrw4 : r ∣ w ^ 4 := hrw.trans (dvd_pow_self _ (by decide))
    have hrbq : r ∣ y.natAbs ^ q := by
      rcases hcases with h | h | h
      · exact (Nat.dvd_add_iff_right hrap).mpr (h ▸ hrw4)
      · exact (Nat.dvd_add_iff_left hrw4).mpr (h ▸ hrap)
      · exact h ▸ dvd_add hrap hrw4
    have hrb : r ∣ y.natAbs := hr.dvd_of_dvd_pow hrbq
    exact hr.not_dvd_one (hab.gcd_eq_one ▸ Nat.dvd_gcd hra hrb)
  have hbw : y.natAbs.Coprime w := by
    refine Nat.coprime_of_dvd (fun r hr hrb hrw => ?_)
    have hrbq : r ∣ y.natAbs ^ q := hrb.trans (dvd_pow_self _ (by omega))
    have hrw4 : r ∣ w ^ 4 := hrw.trans (dvd_pow_self _ (by decide))
    have hrap : r ∣ x.natAbs ^ p := by
      rcases hcases with h | h | h
      · exact (Nat.dvd_add_iff_left hrbq).mpr (h ▸ hrw4)
      · exact h ▸ dvd_add hrbq hrw4
      · exact (Nat.dvd_add_iff_left hrw4).mpr (h ▸ hrbq)
    have hra : r ∣ x.natAbs := hr.dvd_of_dvd_pow hrap
    exact hr.not_dvd_one (hab.gcd_eq_one ▸ Nat.dvd_gcd hra hrb)
  have hev : 2 ∣ x.natAbs * y.natAbs * w := by
    by_contra hodd
    have hna : ¬ 2 ∣ x.natAbs := fun h =>
      hodd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h y.natAbs) w)
    have hnb : ¬ 2 ∣ y.natAbs := fun h =>
      hodd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h x.natAbs) w)
    have hnw : ¬ 2 ∣ w := fun h => hodd (dvd_mul_of_dvd_right h (x.natAbs * y.natAbs))
    have ha1 : x.natAbs % 2 = 1 := by omega
    have hb1 : y.natAbs % 2 = 1 := by omega
    have hw1 : w % 2 = 1 := by omega
    have hap1 : x.natAbs ^ p % 2 = 1 := by rw [Nat.pow_mod, ha1, one_pow]; decide
    have hbq1 : y.natAbs ^ q % 2 = 1 := by rw [Nat.pow_mod, hb1, one_pow]; decide
    have hw41 : w ^ 4 % 2 = 1 := by rw [Nat.pow_mod, hw1, one_pow]; decide
    rcases hcases with h | h | h <;> omega
  exact ⟨ha, hb, hab, haw, hbw, hev, hcases⟩
