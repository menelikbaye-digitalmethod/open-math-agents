import OMAStatements.S_mo_496788

/-!
# Totient quotient of Mersenne numbers: prime-exponent divisibility and B ≤ 10 base cases

Proves:
1. For every prime `r`, `r ∣ (2 ^ r - 1).totient` (via `s = (2 ^ r - 1).minFac`, showing
   `orderOf (2 : ZMod s) = r` so `r ∣ s - 1 = s.totient ∣ (2 ^ r - 1).totient`),
2. Unconditional resolution of `B ≤ 10` via `(n, p, q) = (11, 11, 176)` with
   `(2 ^ 11 - 1).totient = 1936 = 11 * 176`,

and reduces `11 ≤ B` to finding primes `r` and `p > B` (`p ≠ r`) with `p ∣∣ (2 ^ r - 1).totient`,
split by parity of `B` (`H1` for `Even B`, `H2` for `Odd B`).
-/

namespace OMA.R_mo_496788_R1

private lemma prime_dvd_totient_mersenne {r : ℕ} (hr : r.Prime) :
    r ∣ (2 ^ r - 1).totient := by
  have hr2 : 2 ≤ r := hr.two_le
  have h2r_pos : 1 ≤ 2 ^ r := Nat.one_le_pow _ _ (by omega)
  have hm_gt1 : 1 < 2 ^ r - 1 := by
    have : 2 ^ 2 ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) hr2
    omega
  let s := (2 ^ r - 1).minFac
  have hs_prime : s.Prime := Nat.minFac_prime (Nat.ne_of_gt hm_gt1)
  have hs_dvd : s ∣ 2 ^ r - 1 := Nat.minFac_dvd (2 ^ r - 1)
  have hs_ne2 : s ≠ 2 := by
    intro hs2
    have h2dvd : 2 ∣ 2 ^ r - 1 := hs2 ▸ hs_dvd
    have h2pow : 2 ∣ 2 ^ r := dvd_pow_self 2 hr.ne_zero
    have h1 : 2 ∣ 1 := by
      have := Nat.dvd_sub h2pow h2dvd
      rwa [show 2 ^ r - (2 ^ r - 1) = 1 by omega] at this
    omega
  have : Fact s.Prime := ⟨hs_prime⟩
  have hs_gt2 : 2 < s := lt_of_le_of_ne hs_prime.two_le hs_ne2.symm
  let u : (ZMod s)ˣ := Units.mk0 (2 : ZMod s) (by
    intro h0
    have : s ∣ 2 := (ZMod.natCast_eq_zero_iff 2 s).mp (by simpa using h0)
    have := Nat.le_of_dvd (by omega) this
    omega)
  have hu_pow : u ^ r = 1 := by
    ext
    simp only [Units.val_pow_eq_pow_val, u, Units.val_mk0, Units.val_one]
    have hmod : (2 ^ r : ℕ) ≡ 1 [MOD s] := by
      rw [Nat.ModEq.comm, Nat.modEq_iff_dvd' h2r_pos]
      exact hs_dvd
    simpa [Nat.cast_pow, Nat.cast_ofNat] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
  have hu_ne1 : u ≠ 1 := by
    intro h1
    have h1' : (2 : ZMod s) = 1 := congrArg Units.val h1
    have hdvd1 : s ∣ 2 - 1 := (Nat.modEq_iff_dvd' (by omega)).mp
      ((ZMod.natCast_eq_natCast_iff 2 1 s).mp (by simpa using h1')).symm
    have := Nat.le_of_dvd (by omega) hdvd1
    omega
  have hord_dvd : orderOf u ∣ r := orderOf_dvd_of_pow_eq_one hu_pow
  have hord_ne1 : orderOf u ≠ 1 := fun h => hu_ne1 (orderOf_eq_one_iff.mp h)
  have hord_eq : orderOf u = r := (hr.eq_one_or_self_of_dvd _ hord_dvd).resolve_left hord_ne1
  have hr_dvd_card : r ∣ Fintype.card (ZMod s)ˣ := hord_eq ▸ orderOf_dvd_card
  rw [ZMod.card_units_eq_totient] at hr_dvd_card
  exact dvd_trans hr_dvd_card (Nat.totient_dvd_of_dvd hs_dvd)

def H1 : Prop :=
  ∀ B : ℕ, 11 ≤ B → Even B → ∃ r p : ℕ, r.Prime ∧ B < p ∧ p.Prime ∧ p ≠ r ∧
    p ∣ (2 ^ r - 1).totient ∧ ¬ p ^ 2 ∣ (2 ^ r - 1).totient

def H2 : Prop :=
  ∀ B : ℕ, 11 ≤ B → Odd B → ∃ r p : ℕ, r.Prime ∧ B < p ∧ p.Prime ∧ p ≠ r ∧
    p ∣ (2 ^ r - 1).totient ∧ ¬ p ^ 2 ∣ (2 ^ r - 1).totient

theorem main : H1 → H2 → type_of% @OMA.S_mo_496788.main := by
  intro h1 h2 B
  by_cases hB : B ≤ 10
  · refine ⟨11, 11, 176, by omega, ?_, by omega, by decide, ?_, by decide, by decide⟩
    · exact (by decide : Nat.Prime 11).squarefree
    · have h2047 : 2 ^ 11 - 1 = 23 * 89 := by norm_num
      rw [h2047, Nat.totient_mul (by decide), Nat.totient_prime (by decide : Nat.Prime 23),
        Nat.totient_prime (by decide : Nat.Prime 89)]
  push Not at hB
  obtain ⟨r, p, hr, hBp, hp, hpr, hp_dvd, hp2_ndvd⟩ :=
    (Nat.even_or_odd B).elim (h1 B hB) (h2 B hB)
  obtain ⟨q, hq⟩ := prime_dvd_totient_mersenne hr
  refine ⟨r, p, q, hr.pos, hr.squarefree, hBp, hp, hq, ?_, ?_⟩
  · have hcop : p.Coprime r := (hp.coprime_iff_not_dvd).mpr
      (fun h => hpr ((hr.eq_one_or_self_of_dvd p h).resolve_left hp.ne_one))
    rw [hq] at hp_dvd
    exact hcop.dvd_of_dvd_mul_left hp_dvd
  · intro hp2q
    apply hp2_ndvd
    rw [hq]
    exact dvd_mul_of_dvd_right hp2q r

end OMA.R_mo_496788_R1
