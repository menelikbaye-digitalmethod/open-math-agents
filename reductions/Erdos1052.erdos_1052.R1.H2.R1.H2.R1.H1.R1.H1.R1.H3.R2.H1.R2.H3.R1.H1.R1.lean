import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R2_H3_R1
import Mathlib

/-!
# Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R2.H1.R2.H3.R1.H1.R1

Classifies all prime witnesses `r < 250100` in the `a % 256 = 128` (`F_7`) layer
(`256 | r - 1`, `r | 2 ^ a + 1`, `59649589127497217 ^ 2 | n`) down to 31 explicit primes:
1. Using `prime_59649589127497217` from the parent module, `59649589127497217 in S` and
   `r != 59649589127497217` force `2 <= S.card` and `2626 <= z` for all `z in S`.
2. From `a % 256 = 128`, `a.factorization 2 = 7`, yielding the order-valuation criterion
   `2 ^ (128 * ordCompl[2] (r - 1)) % r = r - 1`.
3. Two kernel-decided exhaustive sieve chunks over `r = 256 * m + 1 < 250100` (`1 <= m <= 976`)
   eliminate 250,069 of 250,100 values of `r` down to 31 surviving primes, splitting into:
   - `H1` (`r < 100000`, 14 primes):
     `{7681, 10753, 15361, 17921, 18433, 19457, 26113, 32257, 36353, 45569, 51713, 58369, 70657, 76289}`
   - `H2` (`100000 <= r`, 17 primes):
     `{113153, 118273, 125441, 133633, 136193, 138241, 155137, 161281, 170497, 183809, 202753, 211457, 211969, 216577, 219649, 226817, 235009}`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R2_H3_R1_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R2_H3_R1 hiding H1 H2 H3 main

theorem val_two_eq_seven_of_mod_256 {a : ℕ} (hm : a % 256 = 128) : a.factorization 2 = 7 := by
  have ha0 : a ≠ 0 := by omega
  have h128 : 2 ^ 7 ∣ a := ⟨a / 128, by omega⟩
  have hn256 : ¬ 2 ^ 8 ∣ a := by
    rintro ⟨k, hk⟩
    omega
  have hge7 : 7 ≤ a.factorization 2 :=
    (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two ha0).mp h128
  have hlt8 : a.factorization 2 < 8 := by
    by_contra hge8
    exact hn256 ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two ha0).mpr (by omega))
  omega

theorem pow_oddPart_mod_eq_sub_one {r a : ℕ} (hr : r.Prime) (hr2 : r ≠ 2)
    (hm : a % 256 = 128) (hd : r ∣ 2 ^ a + 1) :
    2 ^ (128 * ordCompl[2] (r - 1)) % r = r - 1 := by
  have : Fact r.Prime := ⟨hr⟩
  have ha0 : a ≠ 0 := by omega
  have hv7 : a.factorization 2 = 7 := val_two_eq_seven_of_mod_256 hm
  have hr_gt2 : 2 < r := lt_of_le_of_ne hr.two_le hr2.symm
  have hr1_ne0 : r - 1 ≠ 0 := by omega
  have hcast : ((2 ^ a + 1 : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hcast
  have hpow_a : (2 : ZMod r) ^ a = -1 := eq_neg_of_add_eq_zero_left hcast
  have hneg_ne : (-1 : ZMod r) ≠ 1 := by
    intro h
    have h2zero : ((2 : ℕ) : ZMod r) = 0 := by
      have : (2 : ZMod r) = 0 := by linear_combination -h
      simpa using this
    have h2dvd : r ∣ 2 := (ZMod.natCast_eq_zero_iff 2 r).mp h2zero
    exact absurd (Nat.le_of_dvd (by norm_num) h2dvd) (by omega)
  have hpow_2a : (2 : ZMod r) ^ (2 * a) = 1 := by
    rw [mul_comm, pow_mul, hpow_a]
    norm_num
  have hdvd_2a : orderOf (2 : ZMod r) ∣ 2 * a := orderOf_dvd_iff_pow_eq_one.mpr hpow_2a
  have hndvd_a : ¬ orderOf (2 : ZMod r) ∣ a := by
    intro hda
    exact hneg_ne (hpow_a.symm.trans (orderOf_dvd_iff_pow_eq_one.mp hda))
  have ho0 : orderOf (2 : ZMod r) ≠ 0 := ne_zero_of_dvd_ne_zero (by omega) hdvd_2a
  have h2k_dvd : 2 ^ 8 ∣ orderOf (2 : ZMod r) := by
    rw [show 8 = a.factorization 2 + 1 by omega]
    by_contra hnot
    have hlt : (orderOf (2 : ZMod r)).factorization 2 < a.factorization 2 + 1 :=
      Nat.lt_of_not_le fun hge =>
        hnot ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two ho0).mpr hge)
    have hfac_le : ∀ q : ℕ, (orderOf (2 : ZMod r)).factorization q ≤ a.factorization q := by
      intro q
      by_cases hq2 : q = 2
      · subst hq2
        omega
      · have hle_2a_q : (orderOf (2 : ZMod r)).factorization q ≤ (2 * a).factorization q :=
          (Nat.factorization_le_iff_dvd ho0 (by omega)).mpr hdvd_2a q
        rw [Nat.factorization_mul (by norm_num) ha0, Finsupp.add_apply,
          Nat.prime_two.factorization] at hle_2a_q
        simp only [Finsupp.single_apply, Ne.symm hq2, ↓reduceIte, zero_add] at hle_2a_q
        exact hle_2a_q
    exact hndvd_a ((Nat.factorization_le_iff_dvd ho0 ha0).mp hfac_le)
  have h2ne0 : (2 : ZMod r) ≠ 0 := by
    intro h0
    have h2zero : ((2 : ℕ) : ZMod r) = 0 := by simpa using h0
    have h2dvd : r ∣ 2 := (ZMod.natCast_eq_zero_iff 2 r).mp h2zero
    exact absurd (Nat.le_of_dvd (by norm_num) h2dvd) (by omega)
  have hflt : orderOf (2 : ZMod r) ∣ r - 1 := ZMod.orderOf_dvd_card_sub_one h2ne0
  set t := ordCompl[2] (r - 1)
  have ht_pos : 0 < t := by
    refine Nat.pos_of_ne_zero fun ht0 => ?_
    have hfac := Nat.ordProj_mul_ordCompl_eq_self (r - 1) 2
    change 2 ^ (r - 1).factorization 2 * t = r - 1 at hfac
    rw [ht0, mul_zero] at hfac
    omega
  have ht_ne0 : t ≠ 0 := Nat.ne_of_gt ht_pos
  have hpow_ne0 : 2 ^ 8 * t ≠ 0 := by positivity
  have h_fac_r1 : 2 ^ ((r - 1).factorization 2) * t = r - 1 :=
    Nat.ordProj_mul_ordCompl_eq_self (r - 1) 2
  have ht_ndvd2 : ¬ 2 ∣ t := Nat.not_dvd_ordCompl Nat.prime_two hr1_ne0
  have hord_dvd_mul : orderOf (2 : ZMod r) ∣ 2 ^ 8 * t := by
    rw [← Nat.factorization_le_iff_dvd ho0 hpow_ne0]
    intro q
    by_cases hq2 : q = 2
    · subst hq2
      have hle_2a : (orderOf (2 : ZMod r)).factorization 2 ≤ (2 * a).factorization 2 :=
        (Nat.factorization_le_iff_dvd ho0 (by omega)).mpr hdvd_2a 2
      have hle_rhs : (2 * a).factorization 2 ≤ (2 ^ 8 * t).factorization 2 := by
        rw [Nat.factorization_mul (by norm_num) ha0, Nat.factorization_mul (by positivity) ht_ne0]
        simp only [Finsupp.add_apply, Nat.prime_two.factorization, Finsupp.single_eq_same,
          Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, mul_one]
        omega
      exact hle_2a.trans hle_rhs
    · have hle_r1 : (orderOf (2 : ZMod r)).factorization q ≤ (r - 1).factorization q :=
        (Nat.factorization_le_iff_dvd ho0 hr1_ne0).mpr hflt q
      rw [← h_fac_r1, Nat.factorization_mul (by positivity) ht_ne0, Finsupp.add_apply,
        Nat.factorization_pow, Finsupp.smul_apply, Nat.prime_two.factorization,
        Finsupp.single_apply, if_neg (Ne.symm hq2), smul_zero, zero_add] at hle_r1
      rw [Nat.factorization_mul (by positivity) ht_ne0, Finsupp.add_apply,
        Nat.factorization_pow, Finsupp.smul_apply, Nat.prime_two.factorization,
        Finsupp.single_apply, if_neg (Ne.symm hq2), smul_zero, zero_add]
      exact hle_r1
  have hord_ndvd_half : ¬ orderOf (2 : ZMod r) ∣ 128 * t := by
    intro hd_half
    have h2_half : 2 ^ 8 ∣ 2 ^ 7 * t := by
      simpa [show (2 : ℕ) ^ 7 = 128 by norm_num] using h2k_dvd.trans hd_half
    have hpow_succ : 2 ^ 8 = 2 ^ 7 * 2 := by norm_num
    rw [hpow_succ] at h2_half
    exact ht_ndvd2 (Nat.dvd_of_mul_dvd_mul_left (Nat.two_pow_pos 7) h2_half)
  have hsq : ((2 : ZMod r) ^ (128 * t)) ^ 2 = 1 := by
    rw [← pow_mul]
    have hexp : 128 * t * 2 = 2 ^ 8 * t := by ring
    rw [hexp]
    exact orderOf_dvd_iff_pow_eq_one.mp hord_dvd_mul
  have hne1 : (2 : ZMod r) ^ (128 * t) ≠ 1 := fun h1 =>
    hord_ndvd_half (orderOf_dvd_iff_pow_eq_one.mpr h1)
  have heq_neg : (2 : ZMod r) ^ (128 * t) = -1 := (sq_eq_one_iff.mp hsq).resolve_left hne1
  have hr_neg : ((r - 1 : ℕ) : ZMod r) = -1 := by
    have hadd : ((r - 1 + 1 : ℕ) : ZMod r) = 0 := by
      rw [Nat.sub_add_cancel (by omega)]
      exact ZMod.natCast_self r
    push_cast at hadd
    exact eq_neg_of_add_eq_zero_left hadd
  have hcast_eq : ((2 ^ (128 * t) : ℕ) : ZMod r) = ((r - 1 : ℕ) : ZMod r) := by
    push_cast
    exact heq_neg.trans hr_neg.symm
  have hmod_eq := (ZMod.natCast_eq_natCast_iff (2 ^ (128 * t)) (r - 1) r).mp hcast_eq
  have hlt_r : r - 1 < r := Nat.sub_lt (by omega) zero_lt_one
  rw [Nat.ModEq, Nat.mod_eq_of_lt hlt_r] at hmod_eq
  exact hmod_eq

theorem oc_rec_eq : ∀ k x : ℕ, 0 < x → x < 2 ^ k →
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun y : ℕ => y)
      (fun _ ih (y : ℕ) => if y % 2 == 0 then ih (y / 2) else y) k x = ordCompl[2] x
  | 0, x, hx, hxk => by omega
  | k + 1, x, hx, hxk => by
    change (if x % 2 == 0 then _ else x) = ordCompl[2] x
    by_cases hx2 : x % 2 = 0
    · have hbeq : (x % 2 == 0) = true := beq_iff_eq.mpr hx2
      rw [hbeq, if_pos rfl]
      have hx2_dvd : 2 ∣ x := Nat.dvd_of_mod_eq_zero hx2
      have hx_div_pos : 0 < x / 2 := Nat.div_pos (Nat.le_of_dvd hx hx2_dvd) (by norm_num)
      have hx_div_lt : x / 2 < 2 ^ k := by
        rw [pow_succ'] at hxk
        omega
      rw [oc_rec_eq k (x / 2) hx_div_pos hx_div_lt]
      have h_eq_x : x = 2 * (x / 2) := (Nat.mul_div_cancel' hx2_dvd).symm
      have h_fac_x : x.factorization 2 = (x / 2).factorization 2 + 1 := by
        conv_lhs => rw [h_eq_x]
        rw [Nat.factorization_mul (by norm_num) (Nat.ne_of_gt hx_div_pos),
          Finsupp.add_apply, Nat.prime_two.factorization, Finsupp.single_eq_same]
        omega
      have h1 := Nat.ordProj_mul_ordCompl_eq_self x 2
      have h2 := Nat.ordProj_mul_ordCompl_eq_self (x / 2) 2
      have hmul : 2 ^ x.factorization 2 * ordCompl[2] x =
          2 ^ x.factorization 2 * ordCompl[2] (x / 2) := by
        calc 2 ^ x.factorization 2 * ordCompl[2] x = x := h1
          _ = 2 * (x / 2) := h_eq_x
          _ = 2 * (2 ^ (x / 2).factorization 2 * ordCompl[2] (x / 2)) := by rw [h2]
          _ = 2 ^ ((x / 2).factorization 2 + 1) * ordCompl[2] (x / 2) := by
              rw [pow_succ']; ring
          _ = 2 ^ x.factorization 2 * ordCompl[2] (x / 2) := by rw [h_fac_x]
      exact (Nat.mul_left_cancel (Nat.two_pow_pos _) hmul).symm
    · have hbeq : (x % 2 == 0) = false := beq_false_of_ne hx2
      rw [hbeq]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hndvd : ¬ 2 ∣ x := fun hd => hx2 (Nat.mod_eq_zero_of_dvd hd)
      have hfac0 : x.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd hndvd
      change x = x / 2 ^ x.factorization 2
      rw [hfac0, pow_zero, Nat.div_one]

theorem modpow_rec_eq (r : ℕ) : ∀ k x : ℕ, x < 2 ^ k →
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ : ℕ => 1 % r)
      (fun _ ih (y : ℕ) =>
        if y == 0 then 1 % r
        else let h := ih (y / 2); let s := (h * h) % r;
          if y % 2 == 1 then (s * 2) % r else s) k x = 2 ^ x % r
  | 0, x, hxk => by
    have hx0 : x = 0 := by omega
    subst hx0
    simp
  | k + 1, x, hxk => by
    change (if x == 0 then 1 % r else _) = 2 ^ x % r
    by_cases hx0 : x = 0
    · subst hx0
      simp
    · have hbeq0 : (x == 0) = false := beq_false_of_ne hx0
      rw [hbeq0]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hx_half : x / 2 < 2 ^ k := by
        rw [pow_succ'] at hxk
        omega
      have ih := modpow_rec_eq r k (x / 2) hx_half
      rw [ih]
      by_cases hx2 : x % 2 = 1
      · have hbeq1 : (x % 2 == 1) = true := beq_iff_eq.mpr hx2
        rw [hbeq1, if_pos rfl]
        have hx_eq : x = x / 2 + x / 2 + 1 := by omega
        conv_rhs => rw [hx_eq, pow_succ, pow_add]
        simp only [Nat.mod_mul_mod, Nat.mul_mod_mod]
      · have hbeq1 : (x % 2 == 1) = false := beq_false_of_ne hx2
        rw [hbeq1]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hx_eq : x = x / 2 + x / 2 := by omega
        conv_rhs => rw [hx_eq, pow_add]
        simp only [Nat.mod_mul_mod, Nat.mul_mod_mod]

theorem ordCompl_mul_256 {m : ℕ} (hm : 0 < m) : ordCompl[2] (256 * m) = ordCompl[2] m := by
  have hm0 : m ≠ 0 := Nat.ne_of_gt hm
  have h_fac : (256 * m).factorization 2 = 8 + m.factorization 2 := by
    rw [show (256 : ℕ) = 2 ^ 8 by norm_num, Nat.factorization_mul (by positivity) hm0,
      Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply,
      Nat.prime_two.factorization, Finsupp.single_eq_same, smul_eq_mul, mul_one]
  have h1 := Nat.ordProj_mul_ordCompl_eq_self (256 * m) 2
  have h2 := Nat.ordProj_mul_ordCompl_eq_self m 2
  have hmul : 2 ^ (256 * m).factorization 2 * ordCompl[2] (256 * m) =
      2 ^ (256 * m).factorization 2 * ordCompl[2] m := by
    calc 2 ^ (256 * m).factorization 2 * ordCompl[2] (256 * m) = 256 * m := h1
      _ = 2 ^ 8 * (2 ^ m.factorization 2 * ordCompl[2] m) := by
          rw [h2, show (256 : ℕ) = 2 ^ 8 by norm_num]
      _ = 2 ^ (8 + m.factorization 2) * ordCompl[2] m := by rw [← mul_assoc, ← pow_add]
      _ = 2 ^ (256 * m).factorization 2 * ordCompl[2] m := by rw [← h_fac]
  exact Nat.mul_left_cancel (Nat.two_pow_pos _) hmul

theorem not_dvd_of_prime_lt {r d : ℕ} (hr : r.Prime) (hd1 : 1 < d) (hdr : d < r) :
    (r % d != 0) = true := by
  have hnd : r % d ≠ 0 := by
    intro h0
    have hdvd : d ∣ r := Nat.dvd_of_mod_eq_zero h0
    rcases hr.eq_one_or_self_of_dvd d hdvd with h1 | hs <;> omega
  exact bne_iff_ne.mpr hnd

set_option maxHeartbeats 800000 in
theorem sieve_976_lo_decide :
    (List.range 25).all (fun q => (List.range 20).all (fun rem =>
      let m := 20 * q + rem
      let r := 256 * m + 1
      let oc : ℕ := Nat.rec (motive := fun _ => ℕ → ℕ) (fun x : ℕ => x)
        (fun _ ih (x : ℕ) => if x % 2 == 0 then ih (x / 2) else x) 10 m
      let modpow : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ : ℕ => 1 % r)
        (fun _ ih (x : ℕ) =>
          if x == 0 then 1 % r
          else let h := ih (x / 2); let s := (h * h) % r;
            if x % 2 == 1 then (s * 2) % r else s) 18
      let cond : Bool :=
        decide (1 ≤ m) && decide (r < 250100) &&
        (r % 3 != 0) && (r % 5 != 0) && (r % 7 != 0) &&
        (r % 11 != 0) && (r % 13 != 0) &&
        (modpow (128 * oc) == r - 1) &&
        (List.range 25).all (fun i => (List.range 21).all (fun j =>
          let d := 21 * i + j
          decide (d < 2) || decide (r ≤ d) || (r % d != 0)))
      !cond ||
      ((r == 7681 || r == 10753 || r == 15361 || r == 17921 || r == 18433 ||
          r == 19457 || r == 26113 || r == 32257 || r == 36353 || r == 45569 ||
          r == 51713 || r == 58369 || r == 70657 || r == 76289) ||
        (r == 113153 || r == 118273 || r == 125441 || r == 133633 || r == 136193 ||
          r == 138241 || r == 155137 || r == 161281 || r == 170497 || r == 183809 ||
          r == 202753 || r == 211457 || r == 211969 || r == 216577 || r == 219649 ||
          r == 226817 || r == 235009)))) = true := by
  decide

set_option maxHeartbeats 800000 in
theorem sieve_976_hi_decide :
    (List.range 25).all (fun q => (List.range 20).all (fun rem =>
      let m := 500 + (20 * q + rem)
      let r := 256 * m + 1
      let oc : ℕ := Nat.rec (motive := fun _ => ℕ → ℕ) (fun x : ℕ => x)
        (fun _ ih (x : ℕ) => if x % 2 == 0 then ih (x / 2) else x) 10 m
      let modpow : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ : ℕ => 1 % r)
        (fun _ ih (x : ℕ) =>
          if x == 0 then 1 % r
          else let h := ih (x / 2); let s := (h * h) % r;
            if x % 2 == 1 then (s * 2) % r else s) 18
      let cond : Bool :=
        decide (1 ≤ m) && decide (r < 250100) &&
        (r % 3 != 0) && (r % 5 != 0) && (r % 7 != 0) &&
        (r % 11 != 0) && (r % 13 != 0) &&
        (modpow (128 * oc) == r - 1) &&
        (List.range 25).all (fun i => (List.range 21).all (fun j =>
          let d := 21 * i + j
          decide (d < 2) || decide (r ≤ d) || (r % d != 0)))
      !cond ||
      ((r == 7681 || r == 10753 || r == 15361 || r == 17921 || r == 18433 ||
          r == 19457 || r == 26113 || r == 32257 || r == 36353 || r == 45569 ||
          r == 51713 || r == 58369 || r == 70657 || r == 76289) ||
        (r == 113153 || r == 118273 || r == 125441 || r == 133633 || r == 136193 ||
          r == 138241 || r == 155137 || r == 161281 || r == 170497 || r == 183809 ||
          r == 202753 || r == 211457 || r == 211969 || r == 216577 || r == 219649 ||
          r == 226817 || r == 235009)))) = true := by
  decide

theorem classify_r_256_lt_250100 {r a : ℕ} (hr : r.Prime) (hrlt : r < 250100)
    (h256 : 256 ∣ r - 1) (hm : a % 256 = 128) (hd : r ∣ 2 ^ a + 1) :
    (r = 7681 ∨ r = 10753 ∨ r = 15361 ∨ r = 17921 ∨ r = 18433 ∨ r = 19457 ∨ r = 26113 ∨
      r = 32257 ∨ r = 36353 ∨ r = 45569 ∨ r = 51713 ∨ r = 58369 ∨ r = 70657 ∨ r = 76289) ∨
    (r = 113153 ∨ r = 118273 ∨ r = 125441 ∨ r = 133633 ∨ r = 136193 ∨ r = 138241 ∨ r = 155137 ∨
      r = 161281 ∨ r = 170497 ∨ r = 183809 ∨ r = 202753 ∨ r = 211457 ∨ r = 211969 ∨ r = 216577 ∨
      r = 219649 ∨ r = 226817 ∨ r = 235009) := by
  set m := (r - 1) / 256
  have hr_ge2 : 2 ≤ r := hr.two_le
  have hr_ne1 : r ≠ 1 := hr.ne_one
  have hr_eq : 256 * m + 1 = r := by
    have hmul : 256 * m = r - 1 := Nat.mul_div_cancel' h256
    omega
  have hm_ge1 : 1 ≤ m := by
    by_contra hlt
    have hm0 : m = 0 := by omega
    rw [hm0, mul_zero, zero_add] at hr_eq
    exact hr_ne1 hr_eq.symm
  have hr_ge257 : 257 ≤ r := by omega
  have hr_ne2 : r ≠ 2 := by omega
  have hm_lt977 : m < 977 := by omega
  have hsieve :
      (!(decide (1 ≤ m) && decide (r < 250100) &&
          (r % 3 != 0) && (r % 5 != 0) && (r % 7 != 0) &&
          (r % 11 != 0) && (r % 13 != 0) &&
          ((Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ : ℕ => 1 % r)
            (fun _ ih (x : ℕ) =>
              if x == 0 then 1 % r
              else let h := ih (x / 2); let s := (h * h) % r;
                if x % 2 == 1 then (s * 2) % r else s) 18)
            (128 * (Nat.rec (motive := fun _ => ℕ → ℕ) (fun x : ℕ => x)
              (fun _ ih (x : ℕ) => if x % 2 == 0 then ih (x / 2) else x) 10 m)) == r - 1) &&
          (List.range 25).all (fun i => (List.range 21).all (fun j =>
            let d := 21 * i + j
            decide (d < 2) || decide (r ≤ d) || (r % d != 0)))) ||
        ((r == 7681 || r == 10753 || r == 15361 || r == 17921 || r == 18433 ||
            r == 19457 || r == 26113 || r == 32257 || r == 36353 || r == 45569 ||
            r == 51713 || r == 58369 || r == 70657 || r == 76289) ||
          (r == 113153 || r == 118273 || r == 125441 || r == 133633 || r == 136193 ||
            r == 138241 || r == 155137 || r == 161281 || r == 170497 || r == 183809 ||
            r == 202753 || r == 211457 || r == 211969 || r == 216577 || r == 219649 ||
            r == 226817 || r == 235009))) = true := by
    by_cases hm500 : m < 500
    · set q := m / 20
      set rem := m % 20
      have hq_mem : q ∈ List.range 25 := List.mem_range.mpr (by omega)
      have hrem_mem : rem ∈ List.range 20 := List.mem_range.mpr (by omega)
      have hm_eq : 20 * q + rem = m := by omega
      have hs := List.all_eq_true.mp (List.all_eq_true.mp
        sieve_976_lo_decide q hq_mem) rem hrem_mem
      have hs' :
          (!(decide (1 ≤ 20 * q + rem) && decide (256 * (20 * q + rem) + 1 < 250100) &&
              ((256 * (20 * q + rem) + 1) % 3 != 0) &&
              ((256 * (20 * q + rem) + 1) % 5 != 0) &&
              ((256 * (20 * q + rem) + 1) % 7 != 0) &&
              ((256 * (20 * q + rem) + 1) % 11 != 0) &&
              ((256 * (20 * q + rem) + 1) % 13 != 0) &&
              ((Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ : ℕ => 1 % (256 * (20 * q + rem) + 1))
                (fun _ ih (x : ℕ) =>
                  if x == 0 then 1 % (256 * (20 * q + rem) + 1)
                  else let h := ih (x / 2); let s := (h * h) % (256 * (20 * q + rem) + 1);
                    if x % 2 == 1 then (s * 2) % (256 * (20 * q + rem) + 1) else s) 18)
                (128 * (Nat.rec (motive := fun _ => ℕ → ℕ) (fun x : ℕ => x)
                  (fun _ ih (x : ℕ) => if x % 2 == 0 then ih (x / 2) else x) 10 (20 * q + rem))) ==
                  256 * (20 * q + rem) + 1 - 1) &&
              (List.range 25).all (fun i => (List.range 21).all (fun j =>
                let d := 21 * i + j
                decide (d < 2) || decide (256 * (20 * q + rem) + 1 ≤ d) ||
                  ((256 * (20 * q + rem) + 1) % d != 0)))) ||
            ((256 * (20 * q + rem) + 1 == 7681 || 256 * (20 * q + rem) + 1 == 10753 ||
                256 * (20 * q + rem) + 1 == 15361 || 256 * (20 * q + rem) + 1 == 17921 ||
                256 * (20 * q + rem) + 1 == 18433 || 256 * (20 * q + rem) + 1 == 19457 ||
                256 * (20 * q + rem) + 1 == 26113 || 256 * (20 * q + rem) + 1 == 32257 ||
                256 * (20 * q + rem) + 1 == 36353 || 256 * (20 * q + rem) + 1 == 45569 ||
                256 * (20 * q + rem) + 1 == 51713 || 256 * (20 * q + rem) + 1 == 58369 ||
                256 * (20 * q + rem) + 1 == 70657 || 256 * (20 * q + rem) + 1 == 76289) ||
              (256 * (20 * q + rem) + 1 == 113153 || 256 * (20 * q + rem) + 1 == 118273 ||
                256 * (20 * q + rem) + 1 == 125441 || 256 * (20 * q + rem) + 1 == 133633 ||
                256 * (20 * q + rem) + 1 == 136193 || 256 * (20 * q + rem) + 1 == 138241 ||
                256 * (20 * q + rem) + 1 == 155137 || 256 * (20 * q + rem) + 1 == 161281 ||
                256 * (20 * q + rem) + 1 == 170497 || 256 * (20 * q + rem) + 1 == 183809 ||
                256 * (20 * q + rem) + 1 == 202753 || 256 * (20 * q + rem) + 1 == 211457 ||
                256 * (20 * q + rem) + 1 == 211969 || 256 * (20 * q + rem) + 1 == 216577 ||
                256 * (20 * q + rem) + 1 == 219649 || 256 * (20 * q + rem) + 1 == 226817 ||
                256 * (20 * q + rem) + 1 == 235009))) = true := hs
      rwa [hm_eq, hr_eq] at hs'
    · set q := (m - 500) / 20
      set rem := (m - 500) % 20
      have hq_mem : q ∈ List.range 25 := List.mem_range.mpr (by omega)
      have hrem_mem : rem ∈ List.range 20 := List.mem_range.mpr (by omega)
      have hm_eq : 500 + (20 * q + rem) = m := by omega
      have hs := List.all_eq_true.mp (List.all_eq_true.mp
        sieve_976_hi_decide q hq_mem) rem hrem_mem
      have hs' :
          (!(decide (1 ≤ 500 + (20 * q + rem)) &&
              decide (256 * (500 + (20 * q + rem)) + 1 < 250100) &&
              ((256 * (500 + (20 * q + rem)) + 1) % 3 != 0) &&
              ((256 * (500 + (20 * q + rem)) + 1) % 5 != 0) &&
              ((256 * (500 + (20 * q + rem)) + 1) % 7 != 0) &&
              ((256 * (500 + (20 * q + rem)) + 1) % 11 != 0) &&
              ((256 * (500 + (20 * q + rem)) + 1) % 13 != 0) &&
              ((Nat.rec (motive := fun _ => ℕ → ℕ)
                (fun _ : ℕ => 1 % (256 * (500 + (20 * q + rem)) + 1))
                (fun _ ih (x : ℕ) =>
                  if x == 0 then 1 % (256 * (500 + (20 * q + rem)) + 1)
                  else let h := ih (x / 2); let s := (h * h) % (256 * (500 + (20 * q + rem)) + 1);
                    if x % 2 == 1 then (s * 2) % (256 * (500 + (20 * q + rem)) + 1) else s) 18)
                (128 * (Nat.rec (motive := fun _ => ℕ → ℕ) (fun x : ℕ => x)
                  (fun _ ih (x : ℕ) => if x % 2 == 0 then ih (x / 2) else x) 10
                  (500 + (20 * q + rem)))) == 256 * (500 + (20 * q + rem)) + 1 - 1) &&
              (List.range 25).all (fun i => (List.range 21).all (fun j =>
                let d := 21 * i + j
                decide (d < 2) || decide (256 * (500 + (20 * q + rem)) + 1 ≤ d) ||
                  ((256 * (500 + (20 * q + rem)) + 1) % d != 0)))) ||
            ((256 * (500 + (20 * q + rem)) + 1 == 7681 ||
                256 * (500 + (20 * q + rem)) + 1 == 10753 ||
                256 * (500 + (20 * q + rem)) + 1 == 15361 ||
                256 * (500 + (20 * q + rem)) + 1 == 17921 ||
                256 * (500 + (20 * q + rem)) + 1 == 18433 ||
                256 * (500 + (20 * q + rem)) + 1 == 19457 ||
                256 * (500 + (20 * q + rem)) + 1 == 26113 ||
                256 * (500 + (20 * q + rem)) + 1 == 32257 ||
                256 * (500 + (20 * q + rem)) + 1 == 36353 ||
                256 * (500 + (20 * q + rem)) + 1 == 45569 ||
                256 * (500 + (20 * q + rem)) + 1 == 51713 ||
                256 * (500 + (20 * q + rem)) + 1 == 58369 ||
                256 * (500 + (20 * q + rem)) + 1 == 70657 ||
                256 * (500 + (20 * q + rem)) + 1 == 76289) ||
              (256 * (500 + (20 * q + rem)) + 1 == 113153 ||
                256 * (500 + (20 * q + rem)) + 1 == 118273 ||
                256 * (500 + (20 * q + rem)) + 1 == 125441 ||
                256 * (500 + (20 * q + rem)) + 1 == 133633 ||
                256 * (500 + (20 * q + rem)) + 1 == 136193 ||
                256 * (500 + (20 * q + rem)) + 1 == 138241 ||
                256 * (500 + (20 * q + rem)) + 1 == 155137 ||
                256 * (500 + (20 * q + rem)) + 1 == 161281 ||
                256 * (500 + (20 * q + rem)) + 1 == 170497 ||
                256 * (500 + (20 * q + rem)) + 1 == 183809 ||
                256 * (500 + (20 * q + rem)) + 1 == 202753 ||
                256 * (500 + (20 * q + rem)) + 1 == 211457 ||
                256 * (500 + (20 * q + rem)) + 1 == 211969 ||
                256 * (500 + (20 * q + rem)) + 1 == 216577 ||
                256 * (500 + (20 * q + rem)) + 1 == 219649 ||
                256 * (500 + (20 * q + rem)) + 1 == 226817 ||
                256 * (500 + (20 * q + rem)) + 1 == 235009))) = true := hs
      rwa [hm_eq, hr_eq] at hs'
  have hcond :
      (decide (1 ≤ m) && decide (r < 250100) &&
        (r % 3 != 0) && (r % 5 != 0) && (r % 7 != 0) &&
        (r % 11 != 0) && (r % 13 != 0) &&
        ((Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ : ℕ => 1 % r)
          (fun _ ih (x : ℕ) =>
            if x == 0 then 1 % r
            else let h := ih (x / 2); let s := (h * h) % r;
              if x % 2 == 1 then (s * 2) % r else s) 18)
          (128 * (Nat.rec (motive := fun _ => ℕ → ℕ) (fun x : ℕ => x)
            (fun _ ih (x : ℕ) => if x % 2 == 0 then ih (x / 2) else x) 10 m)) == r - 1) &&
        (List.range 25).all (fun i => (List.range 21).all (fun j =>
          let d := 21 * i + j
          decide (d < 2) || decide (r ≤ d) || (r % d != 0)))) = true := by
    have hoc_eq :
        (Nat.rec (motive := fun _ => ℕ → ℕ) (fun x : ℕ => x)
          (fun _ ih (x : ℕ) => if x % 2 == 0 then ih (x / 2) else x) 10 m) = ordCompl[2] (r - 1) := by
      have hm_eq_r1 : 256 * m = r - 1 := by omega
      rw [oc_rec_eq 10 m hm_ge1 (by omega), ← ordCompl_mul_256 hm_ge1, hm_eq_r1]
    have hexp_lt : 128 * ordCompl[2] (r - 1) < 2 ^ 18 := by
      have h256' : 2 ^ 8 ∣ r - 1 := by simpa [show (2 : ℕ) ^ 8 = 256 by norm_num] using h256
      have hfac_ge : 8 ≤ (r - 1).factorization 2 :=
        (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mp h256'
      have hpow_lt : 2 ^ 7 < 2 ^ (r - 1).factorization 2 :=
        Nat.pow_lt_pow_right (by norm_num) (by omega)
      have hoc_pos : 0 < ordCompl[2] (r - 1) := by
        refine Nat.pos_of_ne_zero fun h0 => ?_
        have hfac := Nat.ordProj_mul_ordCompl_eq_self (r - 1) 2
        rw [h0, mul_zero] at hfac
        omega
      have hmul_lt : 2 ^ 7 * ordCompl[2] (r - 1) <
          2 ^ (r - 1).factorization 2 * ordCompl[2] (r - 1) :=
        Nat.mul_lt_mul_of_pos_right hpow_lt hoc_pos
      rw [Nat.ordProj_mul_ordCompl_eq_self (r - 1) 2] at hmul_lt
      omega
    have hmodpow_eq :
        (Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ : ℕ => 1 % r)
          (fun _ ih (x : ℕ) =>
            if x == 0 then 1 % r
            else let h := ih (x / 2); let s := (h * h) % r;
              if x % 2 == 1 then (s * 2) % r else s) 18)
          (128 * ordCompl[2] (r - 1)) = r - 1 := by
      rw [modpow_rec_eq r 18 _ hexp_lt]
      exact pow_oddPart_mod_eq_sub_one hr hr_ne2 hm hd
    have h_all : (List.range 25).all (fun i => (List.range 21).all (fun j =>
        let d := 21 * i + j
        decide (d < 2) || decide (r ≤ d) || (r % d != 0))) = true := by
      rw [List.all_eq_true]
      intro i _
      rw [List.all_eq_true]
      intro j _
      dsimp only
      by_cases hd2 : 21 * i + j < 2
      · simp [hd2]
      · by_cases hdr : r ≤ 21 * i + j
        · simp [hd2, hdr]
        · have hnd := not_dvd_of_prime_lt hr
            (Nat.lt_of_lt_of_le (by norm_num) (Nat.not_lt.mp hd2)) (lt_of_not_ge hdr)
          have hhd2 : decide (21 * i + j < 2) = false := decide_eq_false hd2
          have hhdr : decide (r ≤ 21 * i + j) = false := decide_eq_false hdr
          rw [hhd2, hhdr, hnd, Bool.false_or, Bool.false_or]
    have h1 : decide (1 ≤ m) = true := decide_eq_true hm_ge1
    have h2 : decide (r < 250100) = true := decide_eq_true hrlt
    have h3' := not_dvd_of_prime_lt hr (by norm_num) (by omega : 3 < r)
    have h5' := not_dvd_of_prime_lt hr (by norm_num) (by omega : 5 < r)
    have h7' := not_dvd_of_prime_lt hr (by norm_num) (by omega : 7 < r)
    have h11' := not_dvd_of_prime_lt hr (by norm_num) (by omega : 11 < r)
    have h13' := not_dvd_of_prime_lt hr (by norm_num) (by omega : 13 < r)
    have hmp :
        ((Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ : ℕ => 1 % r)
          (fun _ ih (x : ℕ) =>
            if x == 0 then 1 % r
            else let h := ih (x / 2); let s := (h * h) % r;
              if x % 2 == 1 then (s * 2) % r else s) 18)
          (128 * (Nat.rec (motive := fun _ => ℕ → ℕ) (fun x : ℕ => x)
            (fun _ ih (x : ℕ) => if x % 2 == 0 then ih (x / 2) else x) 10 m)) == r - 1) = true := by
      rw [hoc_eq, hmodpow_eq, beq_self_eq_true]
    rw [h1, h2, h3', h5', h7', h11', h13', hmp, h_all]
    rfl
  rw [hcond] at hsieve
  simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true, beq_iff_eq] at hsieve
  rcases hsieve with hs | hl
  · refine Or.inl ?_
    rcases hs with ((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))))))))
  · refine Or.inr ?_
    rcases hl with (((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))))))))))

theorem card_ge_two_and_min_2626_f7 {n r : ℕ} {S : Finset ℕ}
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hr : r ∈ S) (hrlt : r < 250100)
    (hlb : ∀ z ∈ S, 2101 * S.card + 6299 ≤ 4 * z)
    (hF7 : 59649589127497217 ^ 2 ∣ n) :
    2 ≤ S.card ∧ ∀ z ∈ S, 2626 ≤ z := by
  have hF7S : 59649589127497217 ∈ S :=
    (hS 59649589127497217).mpr ⟨prime_59649589127497217, by norm_num, hF7⟩
  have hne : r ≠ 59649589127497217 := by omega
  have hsub : ({r, 59649589127497217} : Finset ℕ) ⊆ S :=
    Finset.insert_subset_iff.mpr ⟨hr, Finset.singleton_subset_iff.mpr hF7S⟩
  have hcard2 : 2 ≤ S.card := by
    have h2 : ({r, 59649589127497217} : Finset ℕ).card = 2 := Finset.card_pair hne
    rw [← h2]
    exact Finset.card_le_card hsub
  refine ⟨hcard2, fun z hz => ?_⟩
  have hzw := hlb z hz
  omega

/-- Small F_7 branch (`r < 100000`, 14 classified primes) with `2 <= S.card` and `2626 <= z`. -/
def H1 : Prop :=
  ∀ r : ℕ, r < 250100 → ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    S.card ≤ 20 → r ∈ S →
    r ∣ 2 ^ padicValNat 2 n + 1 → r % 32 = 1 → ¬ 16384 ∣ padicValNat 2 n →
    (∀ z ∈ S, 2101 * S.card + 6299 ≤ 4 * z) →
    128 ∣ padicValNat 2 n →
    2 ^ ((padicValNat 2 n).factorization 2 + 1) ∣ r - 1 → 256 ∣ r - 1 →
    padicValNat 2 n % 256 = 128 → 59649589127497217 ^ 2 ∣ n →
    2 ≤ S.card → (∀ z ∈ S, 2626 ≤ z) →
    (r = 7681 ∨ r = 10753 ∨ r = 15361 ∨ r = 17921 ∨ r = 18433 ∨ r = 19457 ∨ r = 26113 ∨
      r = 32257 ∨ r = 36353 ∨ r = 45569 ∨ r = 51713 ∨ r = 58369 ∨ r = 70657 ∨ r = 76289) →
    padicValNat 2 n ≤ A

/-- Large F_7 branch (`100000 <= r`, 17 classified primes) with `2 <= S.card` and `2626 <= z`. -/
def H2 : Prop :=
  ∀ r : ℕ, r < 250100 → ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    S.card ≤ 20 → r ∈ S →
    r ∣ 2 ^ padicValNat 2 n + 1 → r % 32 = 1 → ¬ 16384 ∣ padicValNat 2 n →
    (∀ z ∈ S, 2101 * S.card + 6299 ≤ 4 * z) →
    128 ∣ padicValNat 2 n →
    2 ^ ((padicValNat 2 n).factorization 2 + 1) ∣ r - 1 → 256 ∣ r - 1 →
    padicValNat 2 n % 256 = 128 → 59649589127497217 ^ 2 ∣ n →
    2 ≤ S.card → (∀ z ∈ S, 2626 ≤ z) →
    (r = 113153 ∨ r = 118273 ∨ r = 125441 ∨ r = 133633 ∨ r = 136193 ∨ r = 138241 ∨ r = 155137 ∨
      r = 161281 ∨ r = 170497 ∨ r = 183809 ∨ r = 202753 ∨ r = 211457 ∨ r = 211969 ∨ r = 216577 ∨
      r = 219649 ∨ r = 226817 ∨ r = 235009) →
    padicValNat 2 n ≤ A

theorem main :
    H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R2_H3_R1.H1 := by
  intro h1 h2 r hrlt
  obtain ⟨A1, hA1⟩ := h1 r hrlt
  obtain ⟨A2, hA2⟩ := h2 r hrlt
  refine ⟨max A1 A2, fun n hn hsq S hS hadm1 hadm2 h4 h3p h5 h7 h19 hres h16 h64 h31
    hl h223 h991 h1783 h48 hthick hc hr hbase hr32 h16384 hlb h128 hford hr256
    hm256 hF7 => ?_⟩
  have hrp : r.Prime := ((hS r).mp hr).1
  obtain ⟨hc2, hz2626⟩ := card_ge_two_and_min_2626_f7 hS hr hrlt hlb hF7
  rcases classify_r_256_lt_250100 hrp hrlt hr256 hm256 hbase with hsmall | hlarge
  · exact (hA1 n hn hsq S hS hadm1 hadm2 h4 h3p h5 h7 h19 hres h16 h64 h31 hl h223 h991 h1783
      h48 hthick hc hr hbase hr32 h16384 hlb h128 hford hr256 hm256 hF7
      hc2 hz2626 hsmall).trans (le_max_left _ _)
  · exact (hA2 n hn hsq S hS hadm1 hadm2 h4 h3p h5 h7 h19 hres h16 h64 h31 hl h223 h991 h1783
      h48 hthick hc hr hbase hr32 h16384 hlb h128 hford hr256 hm256 hF7
      hc2 hz2626 hlarge).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R2_H3_R1_H1_R1
