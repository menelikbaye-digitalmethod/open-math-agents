import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R2_H3_R1
import Mathlib

/-!
# Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R2.H1.R2.H3.R1.H3.R1

Classifies all prime witnesses `r < 250100` in the `512 | a` high-valuation layer
(`a = padicValNat 2 n`, `¬ 16384 | a`, `1024 | r - 1`, `r | 2 ^ a + 1`) down to just
thirteen explicit primes and forces the corresponding Fermat-layer kernel squares:
1. Order-valuation criterion: `2 ^ (2 ^ v * ordCompl[2] (r - 1)) % r = r - 1` whenever
   `r` is an odd prime dividing `2 ^ a + 1` with `v = a.factorization 2`.
2. Exhaustive finite sieve over `r = 1024 * m + 1 < 250100` (`1 <= m <= 244`) and
   `v in {9, 10, 11, 12, 13}`, reducing the entire range to 13 primes:
   - `v = 9`: `{61441, 79873, 120833, 133121, 249857}`
   - `v = 10`: `{12289, 40961, 86017, 147457, 184321}`
   - `v = 11`: `{188417}`, `v = 12`: `{114689}`, `v = 13`: `{163841}`.
3. Kernel forcing for `F_9 = 2424833` (`107 | 2424833 + 1`), `F_10 = 45592577` (`23 | 45592577 + 1`),
   and `F_11 = 319489` (`43 | 319489 + 1`), splitting into `F_9` (`H1`), `F_10` (`H2`), and
   `F_11..F_13` (`H3`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R2_H3_R1_H3_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R2 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R2_H3_R1 hiding H1 H2 H3 main

theorem pow_oddPart_mod_eq_sub_one {r a : ℕ} (hr : r.Prime) (hr2 : r ≠ 2)
    (ha1 : 1 ≤ a) (hd : r ∣ 2 ^ a + 1) :
    2 ^ (2 ^ a.factorization 2 * ordCompl[2] (r - 1)) % r = r - 1 := by
  have : Fact r.Prime := ⟨hr⟩
  have ha0 : a ≠ 0 := by omega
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
  have h2k_dvd : 2 ^ (a.factorization 2 + 1) ∣ orderOf (2 : ZMod r) := by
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
  set v := a.factorization 2
  set t := ordCompl[2] (r - 1)
  have ht_pos : 0 < t := by
    refine Nat.pos_of_ne_zero fun ht0 => ?_
    have hfac := Nat.ordProj_mul_ordCompl_eq_self (r - 1) 2
    change 2 ^ (r - 1).factorization 2 * t = r - 1 at hfac
    rw [ht0, mul_zero] at hfac
    omega
  have ht_ne0 : t ≠ 0 := Nat.ne_of_gt ht_pos
  have hpow_ne0 : 2 ^ (v + 1) * t ≠ 0 := by positivity
  have h_fac_r1 : 2 ^ ((r - 1).factorization 2) * t = r - 1 :=
    Nat.ordProj_mul_ordCompl_eq_self (r - 1) 2
  have ht_ndvd2 : ¬ 2 ∣ t := Nat.not_dvd_ordCompl Nat.prime_two hr1_ne0
  have hord_dvd_mul : orderOf (2 : ZMod r) ∣ 2 ^ (v + 1) * t := by
    rw [← Nat.factorization_le_iff_dvd ho0 hpow_ne0]
    intro q
    by_cases hq2 : q = 2
    · subst hq2
      have hle_2a : (orderOf (2 : ZMod r)).factorization 2 ≤ (2 * a).factorization 2 :=
        (Nat.factorization_le_iff_dvd ho0 (by omega)).mpr hdvd_2a 2
      have hle_rhs : (2 * a).factorization 2 ≤ (2 ^ (v + 1) * t).factorization 2 := by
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
  have hord_ndvd_half : ¬ orderOf (2 : ZMod r) ∣ 2 ^ v * t := by
    intro hd_half
    have h2_half : 2 ^ (v + 1) ∣ 2 ^ v * t := h2k_dvd.trans hd_half
    have hpow_succ : 2 ^ (v + 1) = 2 ^ v * 2 := by rw [pow_succ]
    rw [hpow_succ] at h2_half
    exact ht_ndvd2 (Nat.dvd_of_mul_dvd_mul_left (Nat.two_pow_pos v) h2_half)
  have hsq : ((2 : ZMod r) ^ (2 ^ v * t)) ^ 2 = 1 := by
    rw [← pow_mul]
    have hexp : 2 ^ v * t * 2 = 2 ^ (v + 1) * t := by
      rw [pow_succ]
      ring
    rw [hexp]
    exact orderOf_dvd_iff_pow_eq_one.mp hord_dvd_mul
  have hne1 : (2 : ZMod r) ^ (2 ^ v * t) ≠ 1 := fun h1 =>
    hord_ndvd_half (orderOf_dvd_iff_pow_eq_one.mpr h1)
  have heq_neg : (2 : ZMod r) ^ (2 ^ v * t) = -1 := (sq_eq_one_iff.mp hsq).resolve_left hne1
  have hr_neg : ((r - 1 : ℕ) : ZMod r) = -1 := by
    have hadd : ((r - 1 + 1 : ℕ) : ZMod r) = 0 := by
      rw [Nat.sub_add_cancel (by omega)]
      exact ZMod.natCast_self r
    push_cast at hadd
    exact eq_neg_of_add_eq_zero_left hadd
  have hcast_eq : ((2 ^ (2 ^ v * t) : ℕ) : ZMod r) = ((r - 1 : ℕ) : ZMod r) := by
    push_cast
    exact heq_neg.trans hr_neg.symm
  have hmod_eq := (ZMod.natCast_eq_natCast_iff (2 ^ (2 ^ v * t)) (r - 1) r).mp hcast_eq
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

theorem ordCompl_mul_1024 {m : ℕ} (hm : 0 < m) : ordCompl[2] (1024 * m) = ordCompl[2] m := by
  have hm0 : m ≠ 0 := Nat.ne_of_gt hm
  have h_fac : (1024 * m).factorization 2 = 10 + m.factorization 2 := by
    rw [show (1024 : ℕ) = 2 ^ 10 by norm_num, Nat.factorization_mul (by positivity) hm0,
      Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply,
      Nat.prime_two.factorization, Finsupp.single_eq_same, smul_eq_mul, mul_one]
  have h1 := Nat.ordProj_mul_ordCompl_eq_self (1024 * m) 2
  have h2 := Nat.ordProj_mul_ordCompl_eq_self m 2
  have hmul : 2 ^ (1024 * m).factorization 2 * ordCompl[2] (1024 * m) =
      2 ^ (1024 * m).factorization 2 * ordCompl[2] m := by
    calc 2 ^ (1024 * m).factorization 2 * ordCompl[2] (1024 * m) = 1024 * m := h1
      _ = 2 ^ 10 * (2 ^ m.factorization 2 * ordCompl[2] m) := by
          rw [h2, show (1024 : ℕ) = 2 ^ 10 by norm_num]
      _ = 2 ^ (10 + m.factorization 2) * ordCompl[2] m := by rw [← mul_assoc, ← pow_add]
      _ = 2 ^ (1024 * m).factorization 2 * ordCompl[2] m := by rw [← h_fac]
  exact Nat.mul_left_cancel (Nat.two_pow_pos _) hmul

theorem not_dvd_of_prime_lt {r d : ℕ} (hr : r.Prime) (hd1 : 1 < d) (hdr : d < r) :
    (r % d != 0) = true := by
  have hnd : r % d ≠ 0 := by
    intro h0
    have hdvd : d ∣ r := Nat.dvd_of_mod_eq_zero h0
    rcases hr.eq_one_or_self_of_dvd d hdvd with h1 | hs <;> omega
  exact bne_iff_ne.mpr hnd

set_option maxHeartbeats 800000 in
theorem sieve_244_decide :
    (List.range 25).all (fun q => (List.range 10).all (fun rem =>
      let m := 10 * q + rem
      let r := 1024 * m + 1
      let oc : ℕ := Nat.rec (motive := fun _ => ℕ → ℕ) (fun x : ℕ => x)
        (fun _ ih (x : ℕ) => if x % 2 == 0 then ih (x / 2) else x) 8 m
      let modpow : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ : ℕ => 1 % r)
        (fun _ ih (x : ℕ) =>
          if x == 0 then 1 % r
          else let h := ih (x / 2); let s := (h * h) % r;
            if x % 2 == 1 then (s * 2) % r else s) 18
      ([9, 10, 11, 12, 13] : List ℕ).all (fun v =>
        let cond : Bool :=
          decide (1 ≤ m) && decide (r < 250100) && ((r - 1) % (2 ^ (v + 1)) == 0) &&
          (r % 3 != 0) && (r % 5 != 0) && (r % 7 != 0) &&
          (r % 11 != 0) && (r % 13 != 0) &&
          (modpow (2 ^ v * oc) == r - 1) &&
          (List.range 25).all (fun i => (List.range 21).all (fun j =>
            let d := 21 * i + j
            decide (d < 2) || decide (r ≤ d) || (r % d != 0)))
        !cond ||
        ((v == 9 && (r == 61441 || r == 79873 || r == 120833 || r == 133121 || r == 249857)) ||
         (v == 10 && (r == 12289 || r == 40961 || r == 86017 || r == 147457 || r == 184321)) ||
         (v == 11 && r == 188417) ||
         (v == 12 && r == 114689) ||
         (v == 13 && r == 163841))))) = true := by
  decide

theorem classify_r_lt_250100 {r a : ℕ} (hr : r.Prime) (hrlt : r < 250100)
    (h1024 : 1024 ∣ r - 1) (ha512_dvd : 512 ∣ a) (ha512 : 512 ≤ a) (ha16384 : ¬ 16384 ∣ a)
    (hford : 2 ^ (a.factorization 2 + 1) ∣ r - 1) (hd : r ∣ 2 ^ a + 1) :
    (a.factorization 2 = 9 ∧
      (r = 61441 ∨ r = 79873 ∨ r = 120833 ∨ r = 133121 ∨ r = 249857)) ∨
    (a.factorization 2 = 10 ∧
      (r = 12289 ∨ r = 40961 ∨ r = 86017 ∨ r = 147457 ∨ r = 184321)) ∨
    (a.factorization 2 = 11 ∧ r = 188417) ∨
    (a.factorization 2 = 12 ∧ r = 114689) ∨
    (a.factorization 2 = 13 ∧ r = 163841) := by
  have ha0 : a ≠ 0 := by omega
  have hv_ge9 : 9 ≤ a.factorization 2 := by
    rw [← Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two ha0]
    simpa [show (2 : ℕ) ^ 9 = 512 by norm_num] using ha512_dvd
  have hv_le13 : a.factorization 2 ≤ 13 := by
    by_contra hgt
    have hv14 : 14 ≤ a.factorization 2 := by omega
    have hpow14 : 2 ^ 14 ∣ a :=
      (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two ha0).mpr hv14
    rw [show (2 : ℕ) ^ 14 = 16384 by norm_num] at hpow14
    exact ha16384 hpow14
  set m := (r - 1) / 1024
  have hr_ge2 : 2 ≤ r := hr.two_le
  have hr_ne1 : r ≠ 1 := hr.ne_one
  have hr_eq : 1024 * m + 1 = r := by
    have hmul : 1024 * m = r - 1 := Nat.mul_div_cancel' h1024
    omega
  have hm_ge1 : 1 ≤ m := by
    by_contra hlt
    have hm0 : m = 0 := by omega
    rw [hm0, mul_zero, zero_add] at hr_eq
    exact hr_ne1 hr_eq.symm
  have hr_ge1025 : 1025 ≤ r := by omega
  have hr_ne2 : r ≠ 2 := by omega
  have hm_lt245 : m < 245 := by omega
  set q := m / 10
  set rem := m % 10
  have hq_mem : q ∈ List.range 25 := List.mem_range.mpr (by omega)
  have hrem_mem : rem ∈ List.range 10 := List.mem_range.mpr (by omega)
  have hm_eq : 10 * q + rem = m := by omega
  set v := a.factorization 2
  have hv_mem : v ∈ ([9, 10, 11, 12, 13] : List ℕ) := by
    simp only [List.mem_cons, List.mem_nil_iff, or_false]
    omega
  have hsieve_raw := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    sieve_244_decide q hq_mem) rem hrem_mem) v hv_mem
  have hsieve :
      (!(decide (1 ≤ 10 * q + rem) && decide (1024 * (10 * q + rem) + 1 < 250100) &&
          ((1024 * (10 * q + rem) + 1 - 1) % (2 ^ (v + 1)) == 0) &&
          ((1024 * (10 * q + rem) + 1) % 3 != 0) &&
          ((1024 * (10 * q + rem) + 1) % 5 != 0) &&
          ((1024 * (10 * q + rem) + 1) % 7 != 0) &&
          ((1024 * (10 * q + rem) + 1) % 11 != 0) &&
          ((1024 * (10 * q + rem) + 1) % 13 != 0) &&
          ((Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ : ℕ => 1 % (1024 * (10 * q + rem) + 1))
            (fun _ ih (x : ℕ) =>
              if x == 0 then 1 % (1024 * (10 * q + rem) + 1)
              else let h := ih (x / 2); let s := (h * h) % (1024 * (10 * q + rem) + 1);
                if x % 2 == 1 then (s * 2) % (1024 * (10 * q + rem) + 1) else s) 18)
            (2 ^ v * (Nat.rec (motive := fun _ => ℕ → ℕ) (fun x : ℕ => x)
              (fun _ ih (x : ℕ) => if x % 2 == 0 then ih (x / 2) else x) 8 (10 * q + rem))) ==
              1024 * (10 * q + rem) + 1 - 1) &&
          (List.range 25).all (fun i => (List.range 21).all (fun j =>
            let d := 21 * i + j
            decide (d < 2) || decide (1024 * (10 * q + rem) + 1 ≤ d) ||
              ((1024 * (10 * q + rem) + 1) % d != 0)))) ||
        ((v == 9 && (1024 * (10 * q + rem) + 1 == 61441 ||
            1024 * (10 * q + rem) + 1 == 79873 || 1024 * (10 * q + rem) + 1 == 120833 ||
            1024 * (10 * q + rem) + 1 == 133121 || 1024 * (10 * q + rem) + 1 == 249857)) ||
         (v == 10 && (1024 * (10 * q + rem) + 1 == 12289 ||
            1024 * (10 * q + rem) + 1 == 40961 || 1024 * (10 * q + rem) + 1 == 86017 ||
            1024 * (10 * q + rem) + 1 == 147457 || 1024 * (10 * q + rem) + 1 == 184321)) ||
         (v == 11 && 1024 * (10 * q + rem) + 1 == 188417) ||
         (v == 12 && 1024 * (10 * q + rem) + 1 == 114689) ||
         (v == 13 && 1024 * (10 * q + rem) + 1 == 163841))) = true := hsieve_raw
  rw [hm_eq, hr_eq] at hsieve
  have hcond :
      (decide (1 ≤ m) && decide (r < 250100) && ((r - 1) % (2 ^ (v + 1)) == 0) &&
        (r % 3 != 0) && (r % 5 != 0) && (r % 7 != 0) &&
        (r % 11 != 0) && (r % 13 != 0) &&
        ((Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ : ℕ => 1 % r)
          (fun _ ih (x : ℕ) =>
            if x == 0 then 1 % r
            else let h := ih (x / 2); let s := (h * h) % r;
              if x % 2 == 1 then (s * 2) % r else s) 18)
          (2 ^ v * (Nat.rec (motive := fun _ => ℕ → ℕ) (fun x : ℕ => x)
            (fun _ ih (x : ℕ) => if x % 2 == 0 then ih (x / 2) else x) 8 m)) == r - 1) &&
        (List.range 25).all (fun i => (List.range 21).all (fun j =>
          let d := 21 * i + j
          decide (d < 2) || decide (r ≤ d) || (r % d != 0)))) = true := by
    have hoc_eq :
        (Nat.rec (motive := fun _ => ℕ → ℕ) (fun x : ℕ => x)
          (fun _ ih (x : ℕ) => if x % 2 == 0 then ih (x / 2) else x) 8 m) = ordCompl[2] (r - 1) := by
      have hm_eq_r1 : 1024 * m = r - 1 := by omega
      rw [oc_rec_eq 8 m hm_ge1 (by omega), ← ordCompl_mul_1024 hm_ge1, hm_eq_r1]
    have hexp_lt : 2 ^ v * ordCompl[2] (r - 1) < 2 ^ 18 := by
      have hfac_ge : v + 1 ≤ (r - 1).factorization 2 :=
        (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mp hford
      have hpow_lt : 2 ^ v < 2 ^ (r - 1).factorization 2 :=
        Nat.pow_lt_pow_right (by norm_num) (by omega)
      have hoc_pos : 0 < ordCompl[2] (r - 1) := by
        refine Nat.pos_of_ne_zero fun h0 => ?_
        have hfac := Nat.ordProj_mul_ordCompl_eq_self (r - 1) 2
        rw [h0, mul_zero] at hfac
        omega
      have hmul_lt : 2 ^ v * ordCompl[2] (r - 1) <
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
          (2 ^ v * ordCompl[2] (r - 1)) = r - 1 := by
      rw [modpow_rec_eq r 18 _ hexp_lt]
      exact pow_oddPart_mod_eq_sub_one hr hr_ne2 (by omega) hd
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
    have h3 : ((r - 1) % (2 ^ (v + 1)) == 0) = true :=
      beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hford)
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
          (2 ^ v * (Nat.rec (motive := fun _ => ℕ → ℕ) (fun x : ℕ => x)
            (fun _ ih (x : ℕ) => if x % 2 == 0 then ih (x / 2) else x) 8 m)) == r - 1) = true := by
      rw [hoc_eq, hmodpow_eq, beq_self_eq_true]
    rw [h1, h2, h3, h3', h5', h7', h11', h13', hmp, h_all]
    rfl
  rw [hcond] at hsieve
  simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hsieve
  rcases hsieve with (((⟨hv, hr⟩ | ⟨hv, hr⟩) | h11) | h12) | h13
  · refine Or.inl ⟨hv, ?_⟩
    rcases hr with (((h | h) | h) | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  · refine Or.inr (Or.inl ⟨hv, ?_⟩)
    rcases hr with (((h | h) | h) | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  · exact Or.inr (Or.inr (Or.inl h11))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h12)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h13)))

theorem dvd_F9 : 2424833 ∣ 2 ^ 512 + 1 := by
  have h16 : 2 ^ 16 ≡ 65536 [MOD 2424833] := by norm_num [Nat.ModEq]
  have h32 : 2 ^ 32 ≡ 588053 [MOD 2424833] :=
    square_residue h16 rfl (by norm_num [Nat.ModEq])
  have h64 : 2 ^ 64 ≡ 896679 [MOD 2424833] :=
    square_residue h32 rfl (by norm_num [Nat.ModEq])
  have h128 : 2 ^ 128 ≡ 2253235 [MOD 2424833] :=
    square_residue h64 rfl (by norm_num [Nat.ModEq])
  have h256 : 2 ^ 256 ≡ 1126485 [MOD 2424833] :=
    square_residue h128 rfl (by norm_num [Nat.ModEq])
  have h512 : 2 ^ 512 ≡ 2424832 [MOD 2424833] :=
    square_residue h256 rfl (by norm_num [Nat.ModEq])
  rw [Nat.ModEq] at h512
  exact Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, h512])

theorem dvd_F10 : 45592577 ∣ 2 ^ 1024 + 1 := by
  have h16 : 2 ^ 16 ≡ 65536 [MOD 45592577] := by norm_num [Nat.ModEq]
  have h32 : 2 ^ 32 ≡ 9265058 [MOD 45592577] :=
    square_residue h16 rfl (by norm_num [Nat.ModEq])
  have h64 : 2 ^ 64 ≡ 6100957 [MOD 45592577] :=
    square_residue h32 rfl (by norm_num [Nat.ModEq])
  have h128 : 2 ^ 128 ≡ 33230780 [MOD 45592577] :=
    square_residue h64 rfl (by norm_num [Nat.ModEq])
  have h256 : 2 ^ 256 ≡ 16960999 [MOD 45592577] :=
    square_residue h128 rfl (by norm_num [Nat.ModEq])
  have h512 : 2 ^ 512 ≡ 3981101 [MOD 45592577] :=
    square_residue h256 rfl (by norm_num [Nat.ModEq])
  have h1024 : 2 ^ 1024 ≡ 45592576 [MOD 45592577] :=
    square_residue h512 rfl (by norm_num [Nat.ModEq])
  rw [Nat.ModEq] at h1024
  exact Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, h1024])

theorem dvd_F11 : 319489 ∣ 2 ^ 2048 + 1 := by
  have h16 : 2 ^ 16 ≡ 65536 [MOD 319489] := by norm_num [Nat.ModEq]
  have h32 : 2 ^ 32 ≡ 76669 [MOD 319489] :=
    square_residue h16 rfl (by norm_num [Nat.ModEq])
  have h64 : 2 ^ 64 ≡ 176939 [MOD 319489] :=
    square_residue h32 rfl (by norm_num [Nat.ModEq])
  have h128 : 2 ^ 128 ≡ 43633 [MOD 319489] :=
    square_residue h64 rfl (by norm_num [Nat.ModEq])
  have h256 : 2 ^ 256 ≡ 3738 [MOD 319489] :=
    square_residue h128 rfl (by norm_num [Nat.ModEq])
  have h512 : 2 ^ 512 ≡ 234617 [MOD 319489] :=
    square_residue h256 rfl (by norm_num [Nat.ModEq])
  have h1024 : 2 ^ 1024 ≡ 57390 [MOD 319489] :=
    square_residue h512 rfl (by norm_num [Nat.ModEq])
  have h2048 : 2 ^ 2048 ≡ 319488 [MOD 319489] :=
    square_residue h1024 rfl (by norm_num [Nat.ModEq])
  rw [Nat.ModEq] at h2048
  exact Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, h2048])

theorem force_kernel_prime {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hadm2 : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (hl : ∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783)
    (h48 : 48 ≤ padicValNat 2 n)
    {p q : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hpd : p ∣ 2 ^ padicValNat 2 n + 1)
    (hq : q.Prime) (hq2 : q ≠ 2) (hqlt : q < 1899)
    (hq_ne : q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 5 ∧ q ≠ 7 ∧ q ≠ 19 ∧ q ≠ 31 ∧ q ≠ 223 ∧ q ≠ 991 ∧ q ≠ 1783)
    (hqd : q ∣ p + 1) : p ^ 2 ∣ n := by
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (le_trans (by norm_num) h48)
  have hNS : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z := fun z hz =>
    ⟨((hS z).mp hz).1, hadm1 z hz⟩
  have hNb := adm_ge_2100 hNS hadm2
  obtain ⟨K, K', P, hP, hK, _, _, E, hmem⟩ := setup7 hn hS h2
  obtain ⟨S1, S5, _, _, _, _, _, _⟩ := facts hP hK E
  have hpS : p ∈ S := by
    by_contra hpN
    have hpP : p ∈ P := S5 p hp hp2 hpN hpd
    have hqP : q ∈ P := S1 q hq hq2 (big_notMem hNb (lt_trans hqlt (by norm_num))) p hpP hqd
    have hqn : q ∣ n := ((hmem q).mp hqP).2.2.1
    rcases hl q hq hqn hqlt with e | e | e | e | e | e | e | e | e
    · exact hq_ne.1 e
    · exact hq_ne.2.1 e
    · exact hq_ne.2.2.1 e
    · exact hq_ne.2.2.2.1 e
    · exact hq_ne.2.2.2.2.1 e
    · exact hq_ne.2.2.2.2.2.1 e
    · exact hq_ne.2.2.2.2.2.2.1 e
    · exact hq_ne.2.2.2.2.2.2.2.1 e
    · exact hq_ne.2.2.2.2.2.2.2.2 e
  exact ((hS p).mp hpS).2.2

theorem f9_f10_f11_kernel {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hadm2 : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (hl : ∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783)
    (h48 : 48 ≤ padicValNat 2 n) :
    (padicValNat 2 n % 1024 = 512 → 2424833 ^ 2 ∣ n) ∧
    (padicValNat 2 n % 2048 = 1024 → 45592577 ^ 2 ∣ n) ∧
    (padicValNat 2 n % 4096 = 2048 → 319489 ^ 2 ∣ n) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hm
    have hd : 2424833 ∣ 2 ^ padicValNat 2 n + 1 := by
      have e : padicValNat 2 n = 512 * (2 * (padicValNat 2 n / 1024) + 1) := by omega
      have hodd := odd_mult (c := 512) (m := 2 * (padicValNat 2 n / 1024) + 1)
        ⟨padicValNat 2 n / 1024, rfl⟩
      rw [← e] at hodd
      exact dvd_F9.trans hodd
    exact force_kernel_prime hn hS hadm1 hadm2 hl h48
      (by norm_num) (by norm_num) hd (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num : 107 ∣ 2424833 + 1)
  · intro hm
    have hd : 45592577 ∣ 2 ^ padicValNat 2 n + 1 := by
      have e : padicValNat 2 n = 1024 * (2 * (padicValNat 2 n / 2048) + 1) := by omega
      have hodd := odd_mult (c := 1024) (m := 2 * (padicValNat 2 n / 2048) + 1)
        ⟨padicValNat 2 n / 2048, rfl⟩
      rw [← e] at hodd
      exact dvd_F10.trans hodd
    exact force_kernel_prime hn hS hadm1 hadm2 hl h48
      (by norm_num) (by norm_num) hd (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num : 23 ∣ 45592577 + 1)
  · intro hm
    have hd : 319489 ∣ 2 ^ padicValNat 2 n + 1 := by
      have e : padicValNat 2 n = 2048 * (2 * (padicValNat 2 n / 4096) + 1) := by omega
      have hodd := odd_mult (c := 2048) (m := 2 * (padicValNat 2 n / 4096) + 1)
        ⟨padicValNat 2 n / 4096, rfl⟩
      rw [← e] at hodd
      exact dvd_F11.trans hodd
    exact force_kernel_prime hn hS hadm1 hadm2 hl h48
      (by norm_num) (by norm_num) hd (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num : 43 ∣ 319489 + 1)

/-- F_9 layer: 5 classified prime candidates and 2424833^2 | n. -/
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
    512 ∣ padicValNat 2 n → 1024 ∣ r - 1 → 512 ≤ padicValNat 2 n →
    padicValNat 2 n % 1024 = 512 →
    (r = 61441 ∨ r = 79873 ∨ r = 120833 ∨ r = 133121 ∨ r = 249857) →
    2424833 ^ 2 ∣ n →
    padicValNat 2 n ≤ A

/-- F_10 layer: 5 classified prime candidates with 2048 | r - 1 and 45592577^2 | n. -/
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
    512 ∣ padicValNat 2 n → 1024 ∣ r - 1 → 512 ≤ padicValNat 2 n →
    padicValNat 2 n % 2048 = 1024 →
    (r = 12289 ∨ r = 40961 ∨ r = 86017 ∨ r = 147457 ∨ r = 184321) →
    2048 ∣ r - 1 →
    45592577 ^ 2 ∣ n →
    padicValNat 2 n ≤ A

/-- F_11..F_13 layer: 3 classified singletons (188417, 114689, 163841) with F_11/F_12 kernel forcing. -/
def H3 : Prop :=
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
    512 ∣ padicValNat 2 n → 1024 ∣ r - 1 → 512 ≤ padicValNat 2 n →
    2048 ∣ padicValNat 2 n →
    ((padicValNat 2 n % 4096 = 2048 ∧ r = 188417 ∧ 319489 ^ 2 ∣ n) ∨
      (padicValNat 2 n % 8192 = 4096 ∧ r = 114689 ∧ 114689 ^ 2 ∣ n) ∨
      (padicValNat 2 n % 16384 = 8192 ∧ r = 163841)) →
    padicValNat 2 n ≤ A

theorem mod_of_val {a v : ℕ} (ha0 : a ≠ 0) (hv : a.factorization 2 = v) :
    2 ^ v ∣ a ∧ ¬ 2 ^ (v + 1) ∣ a := by
  refine ⟨?_, ?_⟩
  · rw [← hv]
    exact Nat.ordProj_dvd a 2
  · rw [Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two ha0, hv]
    omega

theorem val_mod9 {a : ℕ} (ha0 : a ≠ 0) (hv : a.factorization 2 = 9) : a % 1024 = 512 := by
  obtain ⟨hd, hnd⟩ := mod_of_val ha0 hv
  norm_num at hd hnd
  omega

theorem val_mod10 {a : ℕ} (ha0 : a ≠ 0) (hv : a.factorization 2 = 10) : a % 2048 = 1024 := by
  obtain ⟨hd, hnd⟩ := mod_of_val ha0 hv
  norm_num at hd hnd
  omega

theorem val_mod11 {a : ℕ} (ha0 : a ≠ 0) (hv : a.factorization 2 = 11) :
    2048 ∣ a ∧ a % 4096 = 2048 := by
  obtain ⟨hd, hnd⟩ := mod_of_val ha0 hv
  norm_num at hd hnd
  exact ⟨hd, by omega⟩

theorem val_mod12 {a : ℕ} (ha0 : a ≠ 0) (hv : a.factorization 2 = 12) :
    2048 ∣ a ∧ a % 8192 = 4096 := by
  obtain ⟨hd, hnd⟩ := mod_of_val ha0 hv
  norm_num at hd hnd
  exact ⟨dvd_trans (by norm_num : 2048 ∣ 4096) hd, by omega⟩

theorem val_mod13 {a : ℕ} (ha0 : a ≠ 0) (hv : a.factorization 2 = 13) :
    2048 ∣ a ∧ a % 16384 = 8192 := by
  obtain ⟨hd, hnd⟩ := mod_of_val ha0 hv
  norm_num at hd hnd
  exact ⟨dvd_trans (by norm_num : 2048 ∣ 8192) hd, by omega⟩

theorem dvd_2048_of_val10 {r a : ℕ} (hv : a.factorization 2 = 10)
    (hford : 2 ^ (a.factorization 2 + 1) ∣ r - 1) : 2048 ∣ r - 1 := by
  rw [hv] at hford
  simpa [show (2 : ℕ) ^ (10 + 1) = 2048 by norm_num] using hford

theorem main :
    H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R2_H3_R1.H3 := by
  intro h1 h2 h3 r hrlt
  obtain ⟨A1, hA1⟩ := h1 r hrlt
  obtain ⟨A2, hA2⟩ := h2 r hrlt
  obtain ⟨A3, hA3⟩ := h3 r hrlt
  refine ⟨max A1 (max A2 A3), fun n hn hsq S hS hadm1 hadm2 h4 h3p h5 h7 h19 hres h16 h64 h31
    hl h223 h991 h1783 h48 hthick hc hr hbase hr32 h16384 hlb h128 hford hr256
    h512 hr1024 ha512 => ?_⟩
  have hrp : r.Prime := ((hS r).mp hr).1
  have ha0 : padicValNat 2 n ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num) ha512)
  obtain ⟨hF9, hF10, hF11⟩ := f9_f10_f11_kernel hn hS hadm1 hadm2 hl h48
  rcases classify_r_lt_250100 hrp hrlt hr1024 h512 ha512 h16384 hford hbase with
    ⟨hv, hrc⟩ | ⟨hv, hrc⟩ | ⟨hv, rfl⟩ | ⟨hv, rfl⟩ | ⟨hv, rfl⟩
  · have hm1024 := val_mod9 ha0 hv
    exact (hA1 n hn hsq S hS hadm1 hadm2 h4 h3p h5 h7 h19 hres h16 h64 h31 hl h223 h991 h1783
      h48 hthick hc hr hbase hr32 h16384 hlb h128 hford hr256 h512 hr1024 ha512
      hm1024 hrc (hF9 hm1024)).trans (le_max_left _ _)
  · have hm2048 := val_mod10 ha0 hv
    have hr2048 := dvd_2048_of_val10 hv hford
    exact (hA2 n hn hsq S hS hadm1 hadm2 h4 h3p h5 h7 h19 hres h16 h64 h31 hl h223 h991 h1783
      h48 hthick hc hr hbase hr32 h16384 hlb h128 hford hr256 h512 hr1024 ha512
      hm2048 hrc hr2048 (hF10 hm2048)).trans ((le_max_left _ _).trans (le_max_right _ _))
  · obtain ⟨h2048, hm4096⟩ := val_mod11 ha0 hv
    exact (hA3 n hn hsq S hS hadm1 hadm2 h4 h3p h5 h7 h19 hres h16 h64 h31 hl h223 h991 h1783
      h48 hthick hc hr hbase hr32 h16384 hlb h128 hford hr256 h512 hr1024 ha512
      h2048 (Or.inl ⟨hm4096, rfl, hF11 hm4096⟩)).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  · obtain ⟨h2048, hm8192⟩ := val_mod12 ha0 hv
    have h114_sq : 114689 ^ 2 ∣ n := ((hS 114689).mp hr).2.2
    exact (hA3 n hn hsq S hS hadm1 hadm2 h4 h3p h5 h7 h19 hres h16 h64 h31 hl h223 h991 h1783
      h48 hthick hc hr hbase hr32 h16384 hlb h128 hford hr256 h512 hr1024 ha512
      h2048 (Or.inr (Or.inl ⟨hm8192, rfl, h114_sq⟩))).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  · obtain ⟨h2048, hm16384⟩ := val_mod13 ha0 hv
    exact (hA3 n hn hsq S hS hadm1 hadm2 h4 h3p h5 h7 h19 hres h16 h64 h31 hl h223 h991 h1783
      h48 hthick hc hr hbase hr32 h16384 hlb h128 hford hr256 h512 hr1024 ha512
      h2048 (Or.inr (Or.inr ⟨hm16384, rfl⟩))).trans
      ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R2_H3_R1_H3_R1

