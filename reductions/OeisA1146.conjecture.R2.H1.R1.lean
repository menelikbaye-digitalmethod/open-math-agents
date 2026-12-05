import OMAReductions.R_OeisA1146_conjecture_R2
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

-- Reduction OeisA1146.conjecture.R2.H1.R1 of step OeisA1146.conjecture.R2.H1
-- Credit: @galkatz373

/-!
# Forced 4-divisibility via quadratic reciprocity and sharp lower bounds for OeisA1146.R2.H1

For any `k > 1` with `k - 1 ∣ 2 ^ k - 1`, `orderOf (2 : ZMod (k + 1)) ∣ k`,
`orderOf (2 : ZMod (k ^ 2 + 1)) ∣ k`, prime `q ∣ k - 1`, and odd prime `p ∣ orderOf (2 : ZMod q)`:
1. **Full Hasler divisibility & parity:** `k - 1 ∣ 2 ^ k - 1` forces `2 ∣ k`, and combining
   `k - 1`, `k + 1`, `k ^ 2 + 1` gives `k ^ 4 - 1 ∣ 2 ^ k - 1`.
2. **Forced `4 ∣ k` via quadratic reciprocity on `k ^ 2 + 1`:** if `k ≡ 2 (mod 4)`, then
   `k ^ 2 + 1 ≡ 5 (mod 8)`. Every prime `r ∣ k ^ 2 + 1` satisfies `r % 4 = 1` (since `-1` is a
   square mod `r`), so some prime `r ∣ k ^ 2 + 1` has `r % 8 = 5`. By `ZMod.exists_sq_eq_two_iff`
   and Euler's criterion, `(2 : ZMod r) ^ (r / 2) ≠ 1`, forcing `4 ∣ orderOf (2 : ZMod r) ∣ k`,
   a contradiction. Hence `4 * p ∣ k`.
3. **Sharp factor bounds:** writing `k - 1 = q * b`, we have `2 * p ∣ q - 1` and `2 * p ∣ b + 1`,
   improving `p ^ 2 ≤ k` fourfold to `4 * p ^ 2 ≤ k`. Moreover, `q * b = k - 1 ≡ 3 (mod 4)` forces:
   - if `q % 4 = 1`, then `4 * p ∣ q - 1` and `4 * p ∣ b + 1`, giving the 16-fold bound
     `16 * p ^ 2 ≤ k`;
   - if `q % 4 = 3`, then `b % 4 = 1`.
4. **Small-case elimination for `p = 3`:** `k = 36` fails `orderOf (2 : ZMod (36 ^ 2 + 1)) ∣ 36`
   at `1297`, raising the `p = 3` threshold to `48 ≤ k`.

This splits `OeisA1146.R2.H1` into three constrained subcases:
- `H1`: `p = 3` with `12 ∣ k`, `48 ≤ k`, `6 ∣ q - 1`, `6 ∣ (k - 1) / q + 1`,
- `H2`: `5 ≤ p`, `q % 4 = 1` with `4 * p ∣ q - 1`, `4 * p ∣ (k - 1) / q + 1`, and `16 * p ^ 2 ≤ k`,
- `H3`: `5 ≤ p`, `q % 4 = 3` with `((k - 1) / q) % 4 = 1` and `4 * p ^ 2 ≤ k`.
-/

namespace OMA.R_OeisA1146_conjecture_R2_H1_R1

open OMA.R_OeisA1146_conjecture_R2

private theorem dvd_mersenne_of_orderOf_dvd {m k : ℕ} (hord : orderOf (2 : ZMod m) ∣ k) :
    m ∣ 2 ^ k - 1 := by
  have hpow : (2 : ZMod m) ^ k = 1 := orderOf_dvd_iff_pow_eq_one.mp hord
  apply (Nat.modEq_iff_dvd' (Nat.one_le_pow k 2 (by decide))).mp
  apply (ZMod.natCast_eq_natCast_iff 1 (2 ^ k) m).mp
  simpa using hpow.symm

private theorem two_dvd_k_of_sub_one_dvd {k : ℕ} (hk : 1 < k) (h : k - 1 ∣ 2 ^ k - 1) :
    2 ∣ k := by
  by_contra hodd
  have h2_sub : 2 ∣ k - 1 := by omega
  have h2_M : 2 ∣ 2 ^ k - 1 := h2_sub.trans h
  have h2_pow : 2 ∣ 2 ^ k := dvd_pow_self 2 (by omega)
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  omega

private theorem prime_mod4_one_of_dvd_sq_add_one {k r : ℕ} (hk2 : 2 ∣ k)
    (hr : r.Prime) (hdvd : r ∣ k ^ 2 + 1) : r % 4 = 1 := by
  have hr2 : r ≠ 2 := by
    intro h2; subst h2
    obtain ⟨u, rfl⟩ := hk2
    have hmod := Nat.mod_eq_zero_of_dvd hdvd
    have : ((2 * u) ^ 2 + 1) % 2 = 1 := by
      rw [show (2 * u) ^ 2 = 2 * (2 * u ^ 2) by ring]; omega
    omega
  let : Fact r.Prime := ⟨hr⟩
  have hsq : (k : ZMod r) ^ 2 = -1 := by
    have h0 : ((k ^ 2 + 1 : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ r).mpr hdvd
    push_cast at h0
    exact eq_neg_of_add_eq_zero_left h0
  have h2ne : (2 : ZMod r) ≠ 0 := by
    intro h0
    have hd := (ZMod.natCast_eq_zero_iff 2 r).mp h0
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    have := hr.two_le
    omega
  have hneg1_ne : (-1 : ZMod r) ≠ 1 := by
    intro h; apply h2ne
    calc (2 : ZMod r) = 1 - (-1) := by ring
      _ = 0 := by rw [h, sub_self]
  have hkne : (k : ZMod r) ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by decide : 2 ≠ 0)] at hsq
    have : (1 : ZMod r) = 0 := by
      calc (1 : ZMod r) = -(-1) := by ring
        _ = 0 := by rw [← hsq]; ring
    exact one_ne_zero this
  have hpow4 : (k : ZMod r) ^ 4 = 1 := by
    calc (k : ZMod r) ^ 4 = ((k : ZMod r) ^ 2) ^ 2 := by ring
      _ = (-1) ^ 2 := by rw [hsq]
      _ = 1 := by ring
  have hord_dvd : orderOf (k : ZMod r) ∣ 4 := orderOf_dvd_of_pow_eq_one hpow4
  have hord_not2 : ¬ orderOf (k : ZMod r) ∣ 2 := fun h =>
    hneg1_ne (hsq ▸ orderOf_dvd_iff_pow_eq_one.mp h)
  have hord4 : orderOf (k : ZMod r) = 4 := by
    obtain ⟨j, hj_le, hj_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (show orderOf (k : ZMod r) ∣ 2 ^ 2 from hord_dvd)
    have hj2 : j = 2 := by
      by_contra hne
      apply hord_not2
      rw [hj_eq]
      exact pow_dvd_pow 2 (by omega : j ≤ 1)
    rw [hj_eq, hj2]
    norm_num
  have h4 : 4 ∣ r - 1 := hord4 ▸ ZMod.orderOf_dvd_card_sub_one hkne
  have hr1 : 1 ≤ r := hr.pos
  omega

private theorem exists_prime_mod8_five {n : ℕ} (hn : 0 < n) (hn5 : n % 8 = 5)
    (hmod4 : ∀ r : ℕ, r.Prime → r ∣ n → r % 4 = 1) :
    ∃ r : ℕ, r.Prime ∧ r ∣ n ∧ r % 8 = 5 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hne1 : n ≠ 1 := by omega
    set r := n.minFac
    have hr : r.Prime := Nat.minFac_prime hne1
    have hrn : r ∣ n := Nat.minFac_dvd n
    have hr4 : r % 4 = 1 := hmod4 r hr hrn
    have hr8 : r % 8 = 1 ∨ r % 8 = 5 := by omega
    rcases hr8 with hr1 | hr5
    · obtain ⟨m, hm⟩ := hrn
      have hm_pos : 0 < m := Nat.pos_of_ne_zero (by
        intro h0; rw [h0, mul_zero] at hm; omega)
      have hm_lt : m < n := by
        have hr2 := hr.two_le
        nlinarith only [hm, hr2, hm_pos]
      have hm5 : m % 8 = 5 := by
        rw [hm, Nat.mul_mod, hr1, one_mul, Nat.mod_mod] at hn5
        exact hn5
      obtain ⟨r', hr', hr'm, hr'5⟩ := ih m hm_lt hm_pos hm5 (fun q hq hqm =>
        hmod4 q hq (hm ▸ dvd_mul_of_dvd_right hqm r))
      exact ⟨r', hr', hm ▸ dvd_mul_of_dvd_right hr'm r, hr'5⟩
    · exact ⟨r, hr, hrn, hr5⟩

private theorem four_dvd_orderOf_two_of_mod8_five {r : ℕ} (hr : r.Prime) (hr5 : r % 8 = 5) :
    4 ∣ orderOf (2 : ZMod r) := by
  have hr2 : r ≠ 2 := by omega
  letI : Fact r.Prime := ⟨hr⟩
  have h2ne : (2 : ZMod r) ≠ 0 := by
    intro h0
    have hd := (ZMod.natCast_eq_zero_iff 2 r).mp h0
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    have := hr.two_le
    omega
  have hnot_sq : ¬ IsSquare (2 : ZMod r) := by
    rw [ZMod.exists_sq_eq_two_iff hr2]
    omega
  have hpow_ne : (2 : ZMod r) ^ (r / 2) ≠ 1 :=
    (ZMod.euler_criterion r h2ne).not.mp hnot_sq
  have hord_not : ¬ orderOf (2 : ZMod r) ∣ r / 2 := fun h =>
    hpow_ne (orderOf_dvd_iff_pow_eq_one.mp h)
  have hord_dvd : orderOf (2 : ZMod r) ∣ r - 1 := ZMod.orderOf_dvd_card_sub_one h2ne
  set m := (r - 1) / 4
  have hr_sub : r - 1 = 4 * m := by omega
  have hr_half : r / 2 = 2 * m := by omega
  rw [hr_sub] at hord_dvd
  obtain ⟨a, b, ha, hb, hab⟩ := dvd_mul.mp hord_dvd
  have ha_cases : a = 1 ∨ a = 2 ∨ a = 4 := by
    have hale := Nat.le_of_dvd (by decide : 0 < 4) ha
    interval_cases a <;> simp_all
  rcases ha_cases with rfl | rfl | rfl
  · exfalso; apply hord_not; rw [hab, hr_half, one_mul]; exact dvd_mul_of_dvd_right hb 2
  · exfalso; apply hord_not; rw [hab, hr_half]; exact Nat.mul_dvd_mul_left 2 hb
  · rw [hab]; exact dvd_mul_right 4 b

private theorem four_dvd_k_of_sq_add_one {k : ℕ} (hk2 : 2 ∣ k)
    (hp2 : orderOf (2 : ZMod (k ^ 2 + 1)) ∣ k) : 4 ∣ k := by
  by_contra hnot4
  obtain ⟨u, rfl⟩ := hk2
  have hu_odd : u % 2 = 1 := by omega
  have hmod8 : ((2 * u) ^ 2 + 1) % 8 = 5 := by
    have hu2 : u ^ 2 % 2 = 1 := by rw [pow_two, Nat.mul_mod, hu_odd]
    have h4u2 : (2 * u) ^ 2 = 4 * u ^ 2 := by ring
    rw [h4u2]
    omega
  obtain ⟨r, hr, hr_dvd, hr5⟩ := exists_prime_mod8_five (by positivity) hmod8
    (fun r hr hd => prime_mod4_one_of_dvd_sq_add_one ⟨u, rfl⟩ hr hd)
  have hM : (2 * u) ^ 2 + 1 ∣ 2 ^ (2 * u) - 1 := dvd_mersenne_of_orderOf_dvd hp2
  have hr_ord : orderOf (2 : ZMod r) ∣ 2 * u :=
    orderOf_dvd_of_pow_eq_one (pow_two_eq_one_of_dvd (hr_dvd.trans hM))
  exact hnot4 ((four_dvd_orderOf_two_of_mod8_five hr hr5).trans hr_ord)

private theorem fourth_sub_one_dvd {k : ℕ} (hk : 1 < k) (h4k : 4 ∣ k)
    (hminus : k - 1 ∣ 2 ^ k - 1) (hplus : k + 1 ∣ 2 ^ k - 1)
    (hsq : k ^ 2 + 1 ∣ 2 ^ k - 1) : k ^ 4 - 1 ∣ 2 ^ k - 1 := by
  have hcop1 : (k - 1).Coprime (k + 1) := by
    have hodd : Odd (k - 1) := by rw [Nat.odd_iff]; omega
    rw [Nat.coprime_iff_gcd_eq_one]
    have hg1 : Nat.gcd (k - 1) (k + 1) ∣ 2 := by
      have hd1 := Nat.gcd_dvd_left (k - 1) (k + 1)
      have hd2 := Nat.gcd_dvd_right (k - 1) (k + 1)
      have hsub := Nat.dvd_sub hd2 hd1
      rwa [show k + 1 - (k - 1) = 2 by omega] at hsub
    have hcases : Nat.gcd (k - 1) (k + 1) = 1 ∨ Nat.gcd (k - 1) (k + 1) = 2 := by
      have hle := Nat.le_of_dvd (by decide : 0 < 2) hg1
      have hpos : 0 < Nat.gcd (k - 1) (k + 1) := Nat.gcd_pos_of_pos_left _ (by omega)
      omega
    rcases hcases with h1 | h2
    · exact h1
    · exfalso
      have hd : 2 ∣ k - 1 := h2 ▸ Nat.gcd_dvd_left (k - 1) (k + 1)
      omega
  have hsq_sub : k ^ 2 - 1 ∣ 2 ^ k - 1 := by
    have heq : (k - 1) * (k + 1) = k ^ 2 - 1 := by
      zify [show 1 ≤ k by omega, show 1 ≤ k ^ 2 by nlinarith]
      ring
    rw [← heq]
    exact hcop1.mul_dvd_of_dvd_of_dvd hminus hplus
  have hcop2 : (k ^ 2 - 1).Coprime (k ^ 2 + 1) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hk2 : 4 ≤ k ^ 2 := by nlinarith only [hk]
    have hg1 : Nat.gcd (k ^ 2 - 1) (k ^ 2 + 1) ∣ 2 := by
      have hd1 := Nat.gcd_dvd_left (k ^ 2 - 1) (k ^ 2 + 1)
      have hd2 := Nat.gcd_dvd_right (k ^ 2 - 1) (k ^ 2 + 1)
      have hsub := Nat.dvd_sub hd2 hd1
      rwa [show k ^ 2 + 1 - (k ^ 2 - 1) = 2 by omega] at hsub
    have hcases : Nat.gcd (k ^ 2 - 1) (k ^ 2 + 1) = 1 ∨ Nat.gcd (k ^ 2 - 1) (k ^ 2 + 1) = 2 := by
      have hle := Nat.le_of_dvd (by decide : 0 < 2) hg1
      have hpos : 0 < Nat.gcd (k ^ 2 - 1) (k ^ 2 + 1) := Nat.gcd_pos_of_pos_left _ (by omega)
      omega
    rcases hcases with h1 | h2
    · exact h1
    · exfalso
      have hd : 2 ∣ k ^ 2 + 1 := by
        have h := Nat.gcd_dvd_right (k ^ 2 - 1) (k ^ 2 + 1)
        rwa [h2] at h
      obtain ⟨m, rfl⟩ := h4k
      have hmod := Nat.mod_eq_zero_of_dvd hd
      have : ((4 * m) ^ 2 + 1) % 2 = 1 := by
        rw [show (4 * m) ^ 2 = 2 * (8 * m ^ 2) by ring]; omega
      omega
  have h4eq : (k ^ 2 - 1) * (k ^ 2 + 1) = k ^ 4 - 1 := by
    have hk2 : 1 ≤ k ^ 2 := pow_pos (by omega : 0 < k) 2
    have hk4 : 1 ≤ k ^ 4 := pow_pos (by omega : 0 < k) 4
    zify [hk2, hk4]
    ring
  rw [← h4eq]
  exact hcop2.mul_dvd_of_dvd_of_dvd hsq_sub hsq

/-- Order-3 branch (`p = 3`): `12 ∣ k`, `48 ≤ k` (with `k = 36` eliminated), `6 ∣ q - 1`,
`6 ∣ (k - 1) / q + 1`, and full Hasler divisibility `k ^ 4 - 1 ∣ 2 ^ k - 1`. -/
def H1 : Prop :=
  ∀ k q : ℕ, 48 ≤ k → 12 ∣ k →
    k ^ 4 - 1 ∣ 2 ^ k - 1 →
    q.Prime → q ∣ k - 1 →
    6 ∣ q - 1 → 6 ∣ (k - 1) / q + 1 →
    3 ∣ orderOf (2 : ZMod q) →
    False

/-- Odd prime `5 ≤ p` with `q % 4 = 1`: forces `4 * p ∣ k`, `4 * p ∣ q - 1`,
`4 * p ∣ (k - 1) / q + 1`, and the 16-fold bound `16 * p ^ 2 ≤ k`. -/
def H2 : Prop :=
  ∀ k q p : ℕ, p.Prime → 5 ≤ p →
    4 * p ∣ k → 16 * p ^ 2 ≤ k →
    k ^ 4 - 1 ∣ 2 ^ k - 1 →
    q.Prime → q ∣ k - 1 → q % 4 = 1 →
    4 * p ∣ q - 1 → 4 * p ∣ (k - 1) / q + 1 →
    p ∣ orderOf (2 : ZMod q) →
    False

/-- Odd prime `5 ≤ p` with `q % 4 = 3`: forces `4 * p ∣ k`, `2 * p ∣ q - 1`,
`2 * p ∣ (k - 1) / q + 1`, `((k - 1) / q) % 4 = 1`, and `4 * p ^ 2 ≤ k`. -/
def H3 : Prop :=
  ∀ k q p : ℕ, p.Prime → 5 ≤ p →
    4 * p ∣ k → 4 * p ^ 2 ≤ k →
    k ^ 4 - 1 ∣ 2 ^ k - 1 →
    q.Prime → q ∣ k - 1 → q % 4 = 3 →
    2 * p ∣ q - 1 → 2 * p ∣ (k - 1) / q + 1 →
    ((k - 1) / q) % 4 = 1 →
    p ∣ orderOf (2 : ZMod q) →
    False

theorem main : H1 → H2 → H3 → OMA.R_OeisA1146_conjecture_R2.H1 := by
  intro hP3 hQ1 hQ3 k q p hk hminus hp1 hp2 hq hqk hp hpord _
  by_contra hp2_ne
  have hp_odd : Odd p := hp.odd_of_ne_two hp2_ne
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have h2k : 2 ∣ k := two_dvd_k_of_sub_one_dvd hk hminus
  have h4k : 4 ∣ k := four_dvd_k_of_sq_add_one h2k hp2
  have hplus : k + 1 ∣ 2 ^ k - 1 := dvd_mersenne_of_orderOf_dvd hp1
  have hsq : k ^ 2 + 1 ∣ 2 ^ k - 1 := dvd_mersenne_of_orderOf_dvd hp2
  have h4M : k ^ 4 - 1 ∣ 2 ^ k - 1 := fourth_sub_one_dvd hk h4k hminus hplus hsq
  have hqk_ord : orderOf (2 : ZMod q) ∣ k :=
    orderOf_dvd_of_pow_eq_one (pow_two_eq_one_of_dvd (hqk.trans hminus))
  have hpk : p ∣ k := hpord.trans hqk_ord
  have h4pk : 4 * p ∣ k := by
    have hcop : (4 : ℕ).Coprime p :=
      (Nat.coprime_comm.mp (hp.coprime_iff_not_dvd.mpr (by
        intro hd; have := Nat.le_of_dvd (by decide : 0 < 2) hd; omega))).pow_left 2
    exact hcop.mul_dvd_of_dvd_of_dvd h4k hpk
  have hq2_ne : q ≠ 2 := by
    intro h2; subst h2
    have := Nat.mod_eq_zero_of_dvd hqk
    omega
  have hq_odd : Odd q := hq.odd_of_ne_two hq2_ne
  letI : Fact q.Prime := ⟨hq⟩
  have h2q_ne : (2 : ZMod q) ≠ 0 := by
    intro h0
    have hd := (ZMod.natCast_eq_zero_iff 2 q).mp h0
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    have := hq.two_le
    omega
  have hpq1 : p ∣ q - 1 := hpord.trans (ZMod.orderOf_dvd_card_sub_one h2q_ne)
  have h2q1 : 2 ∣ q - 1 := by obtain ⟨m, hm⟩ := hq_odd; omega
  have hcop2p : (2 : ℕ).Coprime p :=
    Nat.coprime_comm.mp (hp.coprime_iff_not_dvd.mpr (by
      intro hd; have := Nat.le_of_dvd (by decide : 0 < 2) hd; omega))
  have h2pq1 : 2 * p ∣ q - 1 := hcop2p.mul_dvd_of_dvd_of_dvd h2q1 hpq1
  set b := (k - 1) / q
  have hqb : q * b = k - 1 := Nat.mul_div_cancel' hqk
  have hb_pos : 0 < b := Nat.div_pos (Nat.le_of_dvd (by omega) hqk) hq.pos
  have h2pb1 : 2 * p ∣ b + 1 := by
    have h2pk : 2 * p ∣ k := dvd_trans (Nat.mul_dvd_mul_right (by decide : 2 ∣ 4) p) h4pk
    have hqmod : q ≡ 1 [MOD 2 * p] := (Nat.modEq_of_dvd' hq.pos h2pq1).symm
    have hbmod : q * b + 1 ≡ b + 1 [MOD 2 * p] := by
      simpa using (hqmod.mul_right b).add_right 1
    have hk_eq : q * b + 1 = k := by omega
    have hkmod : q * b + 1 ≡ 0 [MOD 2 * p] := by rw [hk_eq]; exact Nat.modEq_zero_iff_dvd.mpr h2pk
    exact Nat.modEq_zero_iff_dvd.mp (hbmod.symm.trans hkmod)
  have hq_ge : 2 * p + 1 ≤ q := by
    have := Nat.le_of_dvd (by have := hq.two_le; omega) h2pq1
    omega
  have hb_ge : 2 * p - 1 ≤ b := by
    have := Nat.le_of_dvd (by omega) h2pb1
    omega
  have hk_ge4 : 4 * p ^ 2 ≤ k := by
    have hmul : (2 * p + 1) * (2 * p - 1) ≤ q * b := Nat.mul_le_mul hq_ge hb_ge
    have hprod : (2 * p + 1) * (2 * p - 1) = 4 * p ^ 2 - 1 := by
      zify [show 1 ≤ 2 * p by omega, show 1 ≤ 4 * p ^ 2 by nlinarith]
      ring
    omega
  by_cases hp_eq3 : p = 3
  · subst hp_eq3
    have h12k : 12 ∣ k := by simpa using h4pk
    have h36le : 36 ≤ k := by omega
    have hne36 : k ≠ 36 := by
      intro h36; subst h36
      have hpow : (2 : ZMod (36 ^ 2 + 1)) ^ 36 = 1 := orderOf_dvd_iff_pow_eq_one.mp hp2
      exact absurd hpow (by decide)
    have h48le : 48 ≤ k := by obtain ⟨m, hm⟩ := h12k; omega
    exact hP3 k q h48le h12k h4M hq hqk (by simpa using h2pq1) (by simpa using h2pb1) hpord
  · have hp5 : 5 ≤ p := by
      have hne4 : p ≠ 4 := fun h4 => by rw [h4] at hp; exact absurd hp (by decide)
      omega
    have hq4_cases : q % 4 = 1 ∨ q % 4 = 3 := by
      obtain ⟨m, hm⟩ := hq_odd; omega
    rcases hq4_cases with hq1 | hq3
    · have h4q1 : 4 ∣ q - 1 := by have := hq.two_le; omega
      have hcop4p : (4 : ℕ).Coprime p := hcop2p.pow_left 2
      have h4pq1 : 4 * p ∣ q - 1 := hcop4p.mul_dvd_of_dvd_of_dvd h4q1 hpq1
      have h4b1 : 4 ∣ b + 1 := by
        have hqb3 : (q * b) % 4 = 3 := by rw [hqb]; obtain ⟨m, hm⟩ := h4k; omega
        rw [Nat.mul_mod, hq1, one_mul, Nat.mod_mod] at hqb3
        omega
      have hpb1 : p ∣ b + 1 := dvd_trans (dvd_mul_left p 2) h2pb1
      have h4pb1 : 4 * p ∣ b + 1 := hcop4p.mul_dvd_of_dvd_of_dvd h4b1 hpb1
      have hq_ge4 : 4 * p + 1 ≤ q := by
        have := Nat.le_of_dvd (by have := hq.two_le; omega) h4pq1
        omega
      have hb_ge4 : 4 * p - 1 ≤ b := by
        have := Nat.le_of_dvd (by omega) h4pb1
        omega
      have hk_ge16 : 16 * p ^ 2 ≤ k := by
        have hmul : (4 * p + 1) * (4 * p - 1) ≤ q * b := Nat.mul_le_mul hq_ge4 hb_ge4
        have hprod : (4 * p + 1) * (4 * p - 1) = 16 * p ^ 2 - 1 := by
          zify [show 1 ≤ 4 * p by omega, show 1 ≤ 16 * p ^ 2 by nlinarith]
          ring
        omega
      exact hQ1 k q p hp hp5 h4pk hk_ge16 h4M hq hqk hq1 h4pq1 h4pb1 hpord
    · have hb1 : b % 4 = 1 := by
        have hqb3 : (q * b) % 4 = 3 := by rw [hqb]; obtain ⟨m, hm⟩ := h4k; omega
        rw [Nat.mul_mod, hq3] at hqb3
        omega
      exact hQ3 k q p hp hp5 h4pk hk_ge4 h4M hq hqk hq3 h2pq1 h2pb1 hb1 hpord

end OMA.R_OeisA1146_conjecture_R2_H1_R1
