import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R4_H1_R1
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic

/-!
The congruence forces an odd multiple of 424 as the exponent of 2.
A prime factor of 2^424 + 1 then forces 1129, followed by 113 and 19.
The distinct primes 1129 and 19 contribute two copies of the factor 5 to the
unitary divisor sum, contradicting that 5 can occur at most once.

The factorisations used for the Lucas primality certificates were obtained
from FactorDB. Lean checks their products and the modular powers independently.
-/

namespace OMA424

def modPower (m a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | fuel + 1, e =>
    let r := modPower m a fuel (e / 2)
    if e % 2 = 0 then (r * r) % m else (r * r * a) % m

theorem modPower_spec (m a fuel e : ℕ) (he : e < 2 ^ fuel) :
    modPower m a fuel e = a ^ e % m := by
  induction fuel generalizing e with
  | zero =>
    have h : e = 0 := by simpa using he
    simp [modPower, h]
  | succ fuel ih =>
    have hh : e / 2 < 2 ^ fuel := by
      rw [pow_succ] at he
      omega
    conv_rhs => rw [show e = e / 2 * 2 + e % 2 by omega, pow_add, pow_mul, pow_two]
    rw [modPower, ih (e/2) hh]
    by_cases h : e % 2 = 0
    · simp only [h, if_true, pow_zero, mul_one, Nat.mod_mul_mod, Nat.mul_mod_mod]
    · have h' : e % 2 = 1 := by omega
      simp only [h', Nat.one_ne_zero, if_false, pow_one]
      let b := a ^ (e / 2)
      change (b % m * (b % m) * a) % m = (b * b * a) % m
      calc
        _ = (((b % m) * (b % m)) % m * (a % m)) % m := Nat.mul_mod ..
        _ = ((b * b) % m * (a % m)) % m := by simp only [Nat.mod_mul_mod, Nat.mul_mod_mod]
        _ = _ := (Nat.mul_mod ..).symm

theorem pow_eq_residue (m a fuel e r : ℕ) (he : e < 2 ^ fuel)
    (h : modPower m a fuel e = r) : ((a : ℕ) : ZMod m) ^ e = (r : ZMod m) := by
  rw [modPower_spec m a fuel e he] at h
  rw [← Nat.cast_pow, ← ZMod.natCast_mod _ m, h]


theorem pow_eq_residue_ne (m a fuel e r : ℕ) (he : e < 2 ^ fuel)
    (h : modPower m a fuel e = r) (hr : ¬ (r ≡ 1 [MOD m])) :
    ((a : ℕ) : ZMod m) ^ e ≠ ((1 : ℕ) : ZMod m) := by
  rw [pow_eq_residue m a fuel e r he h]
  exact fun hh => hr ((ZMod.natCast_eq_natCast_iff _ _ _).mp hh)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem prime_2690041 : Nat.Prime 2690041 := by
  apply lucas_primality 2690041 (a := (11 : ZMod 2690041))
  · change ((11 : ℕ) : ZMod 2690041) ^ 2690040 = ((1 : ℕ) : ZMod 2690041)
    exact pow_eq_residue 2690041 11 22 2690040 1 (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    change q ∣ 2690040 at hd
    change q ∣ 2 ^ 3 * (3 * (5 * (29 * (773)))) at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have hp : Nat.Prime 2 := by norm_num
      have hd := hq.dvd_of_dvd_pow hd
      have hq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      exact pow_eq_residue_ne 2690041 11 21 1345020 2690040 (by decide +kernel) (by decide +kernel) (by decide +kernel)

    · have hp : Nat.Prime 3 := by norm_num
      have hq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      exact pow_eq_residue_ne 2690041 11 20 896680 1739607 (by decide +kernel) (by decide +kernel) (by decide +kernel)

    · have hp : Nat.Prime 5 := by norm_num
      have hq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      exact pow_eq_residue_ne 2690041 11 20 538008 2007852 (by decide +kernel) (by decide +kernel) (by decide +kernel)

    · have hp : Nat.Prime 29 := by norm_num
      have hq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      exact pow_eq_residue_ne 2690041 11 17 92760 2649016 (by decide +kernel) (by decide +kernel) (by decide +kernel)

    · have hp : Nat.Prime 773 := by norm_num
      have hq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      exact pow_eq_residue_ne 2690041 11 12 3480 1374060 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem prime_214457 : Nat.Prime 214457 := by
  apply lucas_primality 214457 (a := (6 : ZMod 214457))
  · change ((6 : ℕ) : ZMod 214457) ^ 214456 = ((1 : ℕ) : ZMod 214457)
    exact pow_eq_residue 214457 6 18 214456 1 (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    change q ∣ 214456 at hd
    change q ∣ 2 ^ 3 * (11 * (2437)) at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd | hd
    · have hp : Nat.Prime 2 := by norm_num
      have hd := hq.dvd_of_dvd_pow hd
      have hq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      exact pow_eq_residue_ne 214457 6 17 107228 214456 (by decide +kernel) (by decide +kernel) (by decide +kernel)

    · have hp : Nat.Prime 11 := by norm_num
      have hq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      exact pow_eq_residue_ne 214457 6 15 19496 26932 (by decide +kernel) (by decide +kernel) (by decide +kernel)

    · have hp : Nat.Prime 2437 := by norm_num
      have hq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      exact pow_eq_residue_ne 214457 6 7 88 213973 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem prime_212312431 : Nat.Prime 212312431 := by
  apply lucas_primality 212312431 (a := (3 : ZMod 212312431))
  · change ((3 : ℕ) : ZMod 212312431) ^ 212312430 = ((1 : ℕ) : ZMod 212312431)
    exact pow_eq_residue 212312431 3 28 212312430 1 (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    change q ∣ 212312430 at hd
    change q ∣ 2 * (3 ^ 2 * (5 * (11 * (214457)))) at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have hp : Nat.Prime 2 := by norm_num
      have hq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      exact pow_eq_residue_ne 212312431 3 27 106156215 212312430 (by decide +kernel) (by decide +kernel) (by decide +kernel)

    · have hp : Nat.Prime 3 := by norm_num
      have hd := hq.dvd_of_dvd_pow hd
      have hq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      exact pow_eq_residue_ne 212312431 3 27 70770810 46745482 (by decide +kernel) (by decide +kernel) (by decide +kernel)

    · have hp : Nat.Prime 5 := by norm_num
      have hq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      exact pow_eq_residue_ne 212312431 3 26 42462486 112203156 (by decide +kernel) (by decide +kernel) (by decide +kernel)

    · have hp : Nat.Prime 11 := by norm_num
      have hq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      exact pow_eq_residue_ne 212312431 3 25 19301130 190459739 (by decide +kernel) (by decide +kernel) (by decide +kernel)

    · have hp : Nat.Prime 214457 := prime_214457
      have hq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      exact pow_eq_residue_ne 212312431 3 10 990 111031079 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem prime_5527 : Nat.Prime 5527 := by
  apply lucas_primality 5527 (a := (5 : ZMod 5527))
  · change ((5 : ℕ) : ZMod 5527) ^ 5526 = ((1 : ℕ) : ZMod 5527)
    exact pow_eq_residue 5527 5 13 5526 1 (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    change q ∣ 5526 at hd
    change q ∣ 2 * (3 ^ 2 * (307)) at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd | hd
    · have hp : Nat.Prime 2 := by norm_num
      have hq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      exact pow_eq_residue_ne 5527 5 12 2763 5526 (by decide +kernel) (by decide +kernel) (by decide +kernel)

    · have hp : Nat.Prime 3 := by norm_num
      have hd := hq.dvd_of_dvd_pow hd
      have hq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      exact pow_eq_residue_ne 5527 5 11 1842 876 (by decide +kernel) (by decide +kernel) (by decide +kernel)

    · have hp : Nat.Prime 307 := by norm_num
      have hq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      exact pow_eq_residue_ne 5527 5 5 18 1925 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem prime_7151 : Nat.Prime 7151 := by
  apply lucas_primality 7151 (a := (7 : ZMod 7151))
  · change ((7 : ℕ) : ZMod 7151) ^ 7150 = ((1 : ℕ) : ZMod 7151)
    exact pow_eq_residue 7151 7 13 7150 1 (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    change q ∣ 7150 at hd
    change q ∣ 2 * (5 ^ 2 * (11 * (13))) at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd | hd | hd
    · have hp : Nat.Prime 2 := by norm_num
      have hq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      exact pow_eq_residue_ne 7151 7 12 3575 7150 (by decide +kernel) (by decide +kernel) (by decide +kernel)

    · have hp : Nat.Prime 5 := by norm_num
      have hd := hq.dvd_of_dvd_pow hd
      have hq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      exact pow_eq_residue_ne 7151 7 11 1430 6521 (by decide +kernel) (by decide +kernel) (by decide +kernel)

    · have hp : Nat.Prime 11 := by norm_num
      have hq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      exact pow_eq_residue_ne 7151 7 10 650 5825 (by decide +kernel) (by decide +kernel) (by decide +kernel)

    · have hp : Nat.Prime 13 := by norm_num
      have hq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      exact pow_eq_residue_ne 7151 7 10 550 1350 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem prime_14303 : Nat.Prime 14303 := by
  apply lucas_primality 14303 (a := (5 : ZMod 14303))
  · change ((5 : ℕ) : ZMod 14303) ^ 14302 = ((1 : ℕ) : ZMod 14303)
    exact pow_eq_residue 14303 5 14 14302 1 (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    change q ∣ 14302 at hd
    change q ∣ 2 * (7151) at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd
    · have hp : Nat.Prime 2 := by norm_num
      have hq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      exact pow_eq_residue_ne 14303 5 13 7151 14302 (by decide +kernel) (by decide +kernel) (by decide +kernel)

    · have hp : Nat.Prime 7151 := prime_7151
      have hq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      exact pow_eq_residue_ne 14303 5 2 2 25 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem prime_85819 : Nat.Prime 85819 := by
  apply lucas_primality 85819 (a := (2 : ZMod 85819))
  · change ((2 : ℕ) : ZMod 85819) ^ 85818 = ((1 : ℕ) : ZMod 85819)
    exact pow_eq_residue 85819 2 17 85818 1 (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    change q ∣ 85818 at hd
    change q ∣ 2 * (3 * (14303)) at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd | hd
    · have hp : Nat.Prime 2 := by norm_num
      have hq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      exact pow_eq_residue_ne 85819 2 16 42909 85818 (by decide +kernel) (by decide +kernel) (by decide +kernel)

    · have hp : Nat.Prime 3 := by norm_num
      have hq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      exact pow_eq_residue_ne 85819 2 15 28606 49996 (by decide +kernel) (by decide +kernel) (by decide +kernel)

    · have hp : Nat.Prime 14303 := prime_14303
      have hq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      exact pow_eq_residue_ne 85819 2 3 6 64 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem prime_28607 : Nat.Prime 28607 := by
  apply lucas_primality 28607 (a := (5 : ZMod 28607))
  · change ((5 : ℕ) : ZMod 28607) ^ 28606 = ((1 : ℕ) : ZMod 28607)
    exact pow_eq_residue 28607 5 15 28606 1 (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    change q ∣ 28606 at hd
    change q ∣ 2 * (14303) at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd
    · have hp : Nat.Prime 2 := by norm_num
      have hq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      exact pow_eq_residue_ne 28607 5 14 14303 28606 (by decide +kernel) (by decide +kernel) (by decide +kernel)

    · have hp : Nat.Prime 14303 := prime_14303
      have hq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      exact pow_eq_residue_ne 28607 5 2 2 25 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem prime_20597041 : Nat.Prime 20597041 := by
  apply lucas_primality 20597041 (a := (7 : ZMod 20597041))
  · change ((7 : ℕ) : ZMod 20597041) ^ 20597040 = ((1 : ℕ) : ZMod 20597041)
    exact pow_eq_residue 20597041 7 25 20597040 1 (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    change q ∣ 20597040 at hd
    change q ∣ 2 ^ 4 * (3 ^ 2 * (5 * (28607))) at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd | hd | hd
    · have hp : Nat.Prime 2 := by norm_num
      have hd := hq.dvd_of_dvd_pow hd
      have hq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      exact pow_eq_residue_ne 20597041 7 24 10298520 20597040 (by decide +kernel) (by decide +kernel) (by decide +kernel)

    · have hp : Nat.Prime 3 := by norm_num
      have hd := hq.dvd_of_dvd_pow hd
      have hq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      exact pow_eq_residue_ne 20597041 7 23 6865680 4532667 (by decide +kernel) (by decide +kernel) (by decide +kernel)

    · have hp : Nat.Prime 5 := by norm_num
      have hq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      exact pow_eq_residue_ne 20597041 7 22 4119408 15176391 (by decide +kernel) (by decide +kernel) (by decide +kernel)

    · have hp : Nat.Prime 28607 := prime_28607
      have hq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      exact pow_eq_residue_ne 20597041 7 10 720 17670784 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem prime_7070469846317 : Nat.Prime 7070469846317 := by
  apply lucas_primality 7070469846317 (a := (2 : ZMod 7070469846317))
  · change ((2 : ℕ) : ZMod 7070469846317) ^ 7070469846316 = ((1 : ℕ) : ZMod 7070469846317)
    exact pow_eq_residue 7070469846317 2 43 7070469846316 1 (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    change q ∣ 7070469846316 at hd
    change q ∣ 2 ^ 2 * (85819 * (20597041)) at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd | hd
    · have hp : Nat.Prime 2 := by norm_num
      have hd := hq.dvd_of_dvd_pow hd
      have hq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      exact pow_eq_residue_ne 7070469846317 2 42 3535234923158 7070469846316 (by decide +kernel) (by decide +kernel) (by decide +kernel)

    · have hp : Nat.Prime 85819 := prime_85819
      have hq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      exact pow_eq_residue_ne 7070469846317 2 27 82388164 2028086298341 (by decide +kernel) (by decide +kernel) (by decide +kernel)

    · have hp : Nat.Prime 20597041 := prime_20597041
      have hq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      exact pow_eq_residue_ne 7070469846317 2 19 343276 1261231781738 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem prime_647617 : Nat.Prime 647617 := by
  apply lucas_primality 647617 (a := (15 : ZMod 647617))
  · change ((15 : ℕ) : ZMod 647617) ^ 647616 = ((1 : ℕ) : ZMod 647617)
    exact pow_eq_residue 647617 15 20 647616 1 (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    change q ∣ 647616 at hd
    change q ∣ 2 ^ 6 * (3 * (3373)) at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd | hd
    · have hp : Nat.Prime 2 := by norm_num
      have hd := hq.dvd_of_dvd_pow hd
      have hq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      exact pow_eq_residue_ne 647617 15 19 323808 647616 (by decide +kernel) (by decide +kernel) (by decide +kernel)

    · have hp : Nat.Prime 3 := by norm_num
      have hq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      exact pow_eq_residue_ne 647617 15 18 215872 56349 (by decide +kernel) (by decide +kernel) (by decide +kernel)

    · have hp : Nat.Prime 3373 := by norm_num
      have hq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      exact pow_eq_residue_ne 647617 15 8 192 330304 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem prime_21397 : Nat.Prime 21397 := by
  apply lucas_primality 21397 (a := (2 : ZMod 21397))
  · change ((2 : ℕ) : ZMod 21397) ^ 21396 = ((1 : ℕ) : ZMod 21397)
    exact pow_eq_residue 21397 2 15 21396 1 (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    change q ∣ 21396 at hd
    change q ∣ 2 ^ 2 * (3 * (1783)) at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd | hd
    · have hp : Nat.Prime 2 := by norm_num
      have hd := hq.dvd_of_dvd_pow hd
      have hq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      exact pow_eq_residue_ne 21397 2 14 10698 21396 (by decide +kernel) (by decide +kernel) (by decide +kernel)

    · have hp : Nat.Prime 3 := by norm_num
      have hq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      exact pow_eq_residue_ne 21397 2 13 7132 913 (by decide +kernel) (by decide +kernel) (by decide +kernel)

    · have hp : Nat.Prime 1783 := by norm_num
      have hq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      exact pow_eq_residue_ne 21397 2 4 12 4096 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem prime_2054113 : Nat.Prime 2054113 := by
  apply lucas_primality 2054113 (a := (5 : ZMod 2054113))
  · change ((5 : ℕ) : ZMod 2054113) ^ 2054112 = ((1 : ℕ) : ZMod 2054113)
    exact pow_eq_residue 2054113 5 21 2054112 1 (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    change q ∣ 2054112 at hd
    change q ∣ 2 ^ 5 * (3 * (21397)) at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd | hd
    · have hp : Nat.Prime 2 := by norm_num
      have hd := hq.dvd_of_dvd_pow hd
      have hq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      exact pow_eq_residue_ne 2054113 5 20 1027056 2054112 (by decide +kernel) (by decide +kernel) (by decide +kernel)

    · have hp : Nat.Prime 3 := by norm_num
      have hq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      exact pow_eq_residue_ne 2054113 5 20 684704 1318707 (by decide +kernel) (by decide +kernel) (by decide +kernel)

    · have hp : Nat.Prime 21397 := prime_21397
      have hq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      exact pow_eq_residue_ne 2054113 5 7 96 75657 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem prime_24649357 : Nat.Prime 24649357 := by
  apply lucas_primality 24649357 (a := (2 : ZMod 24649357))
  · change ((2 : ℕ) : ZMod 24649357) ^ 24649356 = ((1 : ℕ) : ZMod 24649357)
    exact pow_eq_residue 24649357 2 25 24649356 1 (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    change q ∣ 24649356 at hd
    change q ∣ 2 ^ 2 * (3 * (2054113)) at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd | hd
    · have hp : Nat.Prime 2 := by norm_num
      have hd := hq.dvd_of_dvd_pow hd
      have hq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      exact pow_eq_residue_ne 24649357 2 24 12324678 24649356 (by decide +kernel) (by decide +kernel) (by decide +kernel)

    · have hp : Nat.Prime 3 := by norm_num
      have hq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      exact pow_eq_residue_ne 24649357 2 23 8216452 17457575 (by decide +kernel) (by decide +kernel) (by decide +kernel)

    · have hp : Nat.Prime 2054113 := prime_2054113
      have hq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      exact pow_eq_residue_ne 24649357 2 4 12 4096 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem prime_601209015715120237651 : Nat.Prime 601209015715120237651 := by
  apply lucas_primality 601209015715120237651 (a := (3 : ZMod 601209015715120237651))
  · change ((3 : ℕ) : ZMod 601209015715120237651) ^ 601209015715120237650 = ((1 : ℕ) : ZMod 601209015715120237651)
    exact pow_eq_residue 601209015715120237651 3 70 601209015715120237650 1 (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    change q ∣ 601209015715120237650 at hd
    change q ∣ 2 * (3 ^ 2 * (5 ^ 2 * (127 * (659 * (647617 * (24649357)))))) at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd | hd | hd | hd | hd | hd
    · have hp : Nat.Prime 2 := by norm_num
      have hq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      exact pow_eq_residue_ne 601209015715120237651 3 69 300604507857560118825 601209015715120237650 (by decide +kernel) (by decide +kernel) (by decide +kernel)

    · have hp : Nat.Prime 3 := by norm_num
      have hd := hq.dvd_of_dvd_pow hd
      have hq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      exact pow_eq_residue_ne 601209015715120237651 3 68 200403005238373412550 208699362360536816923 (by decide +kernel) (by decide +kernel) (by decide +kernel)

    · have hp : Nat.Prime 5 := by norm_num
      have hd := hq.dvd_of_dvd_pow hd
      have hq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      exact pow_eq_residue_ne 601209015715120237651 3 67 120241803143024047530 183561958410759760693 (by decide +kernel) (by decide +kernel) (by decide +kernel)

    · have hp : Nat.Prime 127 := by norm_num
      have hq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      exact pow_eq_residue_ne 601209015715120237651 3 63 4733929257599371950 162595443773878829286 (by decide +kernel) (by decide +kernel) (by decide +kernel)

    · have hp : Nat.Prime 659 := by norm_num
      have hq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      exact pow_eq_residue_ne 601209015715120237651 3 60 912305031434173350 437114442174256247714 (by decide +kernel) (by decide +kernel) (by decide +kernel)

    · have hp : Nat.Prime 647617 := prime_647617
      have hq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      exact pow_eq_residue_ne 601209015715120237651 3 50 928340385930450 273199277502592778178 (by decide +kernel) (by decide +kernel) (by decide +kernel)

    · have hp : Nat.Prime 24649357 := prime_24649357
      have hq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      exact pow_eq_residue_ne 601209015715120237651 3 45 24390454311450 565437235595257785447 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem prime_4664179543917902803696459 : Nat.Prime 4664179543917902803696459 := by
  apply lucas_primality 4664179543917902803696459 (a := (3 : ZMod 4664179543917902803696459))
  · change ((3 : ℕ) : ZMod 4664179543917902803696459) ^ 4664179543917902803696458 = ((1 : ℕ) : ZMod 4664179543917902803696459)
    exact pow_eq_residue 4664179543917902803696459 3 82 4664179543917902803696458 1 (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    change q ∣ 4664179543917902803696458 at hd
    change q ∣ 2 * (3 ^ 2 * (431 * (601209015715120237651))) at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd | hd | hd
    · have hp : Nat.Prime 2 := by norm_num
      have hq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      exact pow_eq_residue_ne 4664179543917902803696459 3 81 2332089771958951401848229 4664179543917902803696458 (by decide +kernel) (by decide +kernel) (by decide +kernel)

    · have hp : Nat.Prime 3 := by norm_num
      have hd := hq.dvd_of_dvd_pow hd
      have hq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      exact pow_eq_residue_ne 4664179543917902803696459 3 81 1554726514639300934565486 4431804530639861743533523 (by decide +kernel) (by decide +kernel) (by decide +kernel)

    · have hp : Nat.Prime 431 := by norm_num
      have hq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      exact pow_eq_residue_ne 4664179543917902803696459 3 74 10821762282872164277718 479195859839325613602789 (by decide +kernel) (by decide +kernel) (by decide +kernel)

    · have hp : Nat.Prime 601209015715120237651 := prime_601209015715120237651
      have hq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      exact pow_eq_residue_ne 4664179543917902803696459 3 13 7758 2957475412287259385010462 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem prime_59593691 : Nat.Prime 59593691 := by
  apply lucas_primality 59593691 (a := (2 : ZMod 59593691))
  · change ((2 : ℕ) : ZMod 59593691) ^ 59593690 = ((1 : ℕ) : ZMod 59593691)
    exact pow_eq_residue 59593691 2 26 59593690 1 (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    change q ∣ 59593690 at hd
    change q ∣ 2 * (5 * (13 * (19 * (23 * (1049))))) at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd | hd | hd | hd | hd
    · have hp : Nat.Prime 2 := by norm_num
      have hq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      exact pow_eq_residue_ne 59593691 2 25 29796845 59593690 (by decide +kernel) (by decide +kernel) (by decide +kernel)

    · have hp : Nat.Prime 5 := by norm_num
      have hq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      exact pow_eq_residue_ne 59593691 2 24 11918738 49171830 (by decide +kernel) (by decide +kernel) (by decide +kernel)

    · have hp : Nat.Prime 13 := by norm_num
      have hq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      exact pow_eq_residue_ne 59593691 2 23 4584130 25248814 (by decide +kernel) (by decide +kernel) (by decide +kernel)

    · have hp : Nat.Prime 19 := by norm_num
      have hq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      exact pow_eq_residue_ne 59593691 2 22 3136510 28356725 (by decide +kernel) (by decide +kernel) (by decide +kernel)

    · have hp : Nat.Prime 23 := by norm_num
      have hq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      exact pow_eq_residue_ne 59593691 2 22 2591030 48240040 (by decide +kernel) (by decide +kernel) (by decide +kernel)

    · have hp : Nat.Prime 1049 := by norm_num
      have hq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      exact pow_eq_residue_ne 59593691 2 16 56810 39607565 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem prime_4382485688481880477 : Nat.Prime 4382485688481880477 := by
  apply lucas_primality 4382485688481880477 (a := (5 : ZMod 4382485688481880477))
  · change ((5 : ℕ) : ZMod 4382485688481880477) ^ 4382485688481880476 = ((1 : ℕ) : ZMod 4382485688481880477)
    exact pow_eq_residue 4382485688481880477 5 62 4382485688481880476 1 (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    change q ∣ 4382485688481880476 at hd
    change q ∣ 2 ^ 2 * (3 * (7 ^ 3 * (47 * (97 * (3919 * (59593691)))))) at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd | hd | hd | hd | hd | hd
    · have hp : Nat.Prime 2 := by norm_num
      have hd := hq.dvd_of_dvd_pow hd
      have hq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      exact pow_eq_residue_ne 4382485688481880477 5 61 2191242844240940238 4382485688481880476 (by decide +kernel) (by decide +kernel) (by decide +kernel)

    · have hp : Nat.Prime 3 := by norm_num
      have hq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      exact pow_eq_residue_ne 4382485688481880477 5 61 1460828562827293492 3422165662953305734 (by decide +kernel) (by decide +kernel) (by decide +kernel)

    · have hp : Nat.Prime 7 := by norm_num
      have hd := hq.dvd_of_dvd_pow hd
      have hq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      exact pow_eq_residue_ne 4382485688481880477 5 60 626069384068840068 4225191973113635244 (by decide +kernel) (by decide +kernel) (by decide +kernel)

    · have hp : Nat.Prime 47 := by norm_num
      have hq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      exact pow_eq_residue_ne 4382485688481880477 5 57 93244376350678308 4336032744025842514 (by decide +kernel) (by decide +kernel) (by decide +kernel)

    · have hp : Nat.Prime 97 := by norm_num
      have hq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      exact pow_eq_residue_ne 4382485688481880477 5 56 45180264829710108 3438854518538773461 (by decide +kernel) (by decide +kernel) (by decide +kernel)

    · have hp : Nat.Prime 3919 := by norm_num
      have hq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      exact pow_eq_residue_ne 4382485688481880477 5 50 1118266314999204 2150075225684356683 (by decide +kernel) (by decide +kernel) (by decide +kernel)

    · have hp : Nat.Prime 59593691 := prime_59593691
      have hq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      exact pow_eq_residue_ne 4382485688481880477 5 37 73539423636 1771808721605507309 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem prime_6542463879821190980177083 : Nat.Prime 6542463879821190980177083 := by
  apply lucas_primality 6542463879821190980177083 (a := (2 : ZMod 6542463879821190980177083))
  · change ((2 : ℕ) : ZMod 6542463879821190980177083) ^ 6542463879821190980177082 = ((1 : ℕ) : ZMod 6542463879821190980177083)
    exact pow_eq_residue 6542463879821190980177083 2 83 6542463879821190980177082 1 (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    change q ∣ 6542463879821190980177082 at hd
    change q ∣ 2 * (3 ^ 2 * (197 * (421 * (4382485688481880477)))) at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have hp : Nat.Prime 2 := by norm_num
      have hq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      exact pow_eq_residue_ne 6542463879821190980177083 2 82 3271231939910595490088541 6542463879821190980177082 (by decide +kernel) (by decide +kernel) (by decide +kernel)

    · have hp : Nat.Prime 3 := by norm_num
      have hd := hq.dvd_of_dvd_pow hd
      have hq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      exact pow_eq_residue_ne 6542463879821190980177083 2 81 2180821293273730326725694 4880448871256950465659084 (by decide +kernel) (by decide +kernel) (by decide +kernel)

    · have hp : Nat.Prime 197 := by norm_num
      have hq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      exact pow_eq_residue_ne 6542463879821190980177083 2 75 33210476547315690254706 302695685126722405725548 (by decide +kernel) (by decide +kernel) (by decide +kernel)

    · have hp : Nat.Prime 421 := by norm_num
      have hq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      exact pow_eq_residue_ne 6542463879821190980177083 2 74 15540294251356748171442 4937820784476567778409414 (by decide +kernel) (by decide +kernel) (by decide +kernel)

    · have hp : Nat.Prime 4382485688481880477 := prime_4382485688481880477
      have hq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      exact pow_eq_residue_ne 6542463879821190980177083 2 21 1492866 1176302796529980036111856 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem prime_143934205356066201563895827 : Nat.Prime 143934205356066201563895827 := by
  apply lucas_primality 143934205356066201563895827 (a := (2 : ZMod 143934205356066201563895827))
  · change ((2 : ℕ) : ZMod 143934205356066201563895827) ^ 143934205356066201563895826 = ((1 : ℕ) : ZMod 143934205356066201563895827)
    exact pow_eq_residue 143934205356066201563895827 2 87 143934205356066201563895826 1 (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    change q ∣ 143934205356066201563895826 at hd
    change q ∣ 2 * (11 * (6542463879821190980177083)) at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd | hd
    · have hp : Nat.Prime 2 := by norm_num
      have hq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      exact pow_eq_residue_ne 143934205356066201563895827 2 86 71967102678033100781947913 143934205356066201563895826 (by decide +kernel) (by decide +kernel) (by decide +kernel)

    · have hp : Nat.Prime 11 := by norm_num
      have hq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      exact pow_eq_residue_ne 143934205356066201563895827 2 84 13084927759642381960354166 55979481405648323256157028 (by decide +kernel) (by decide +kernel) (by decide +kernel)

    · have hp : Nat.Prime 6542463879821190980177083 := prime_6542463879821190980177083
      have hq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      exact pow_eq_residue_ne 143934205356066201563895827 2 5 22 4194304 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem prime_12437 : Nat.Prime 12437 := by
  apply lucas_primality 12437 (a := (2 : ZMod 12437))
  · change ((2 : ℕ) : ZMod 12437) ^ 12436 = ((1 : ℕ) : ZMod 12437)
    exact pow_eq_residue 12437 2 14 12436 1 (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    change q ∣ 12436 at hd
    change q ∣ 2 ^ 2 * (3109) at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd
    · have hp : Nat.Prime 2 := by norm_num
      have hd := hq.dvd_of_dvd_pow hd
      have hq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      exact pow_eq_residue_ne 12437 2 13 6218 12436 (by decide +kernel) (by decide +kernel) (by decide +kernel)

    · have hp : Nat.Prime 3109 := by norm_num
      have hq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      exact pow_eq_residue_ne 12437 2 3 4 16 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem prime_15809 : Nat.Prime 15809 := by
  apply lucas_primality 15809 (a := (3 : ZMod 15809))
  · change ((3 : ℕ) : ZMod 15809) ^ 15808 = ((1 : ℕ) : ZMod 15809)
    exact pow_eq_residue 15809 3 14 15808 1 (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    change q ∣ 15808 at hd
    change q ∣ 2 ^ 6 * (13 * (19)) at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd | hd
    · have hp : Nat.Prime 2 := by norm_num
      have hd := hq.dvd_of_dvd_pow hd
      have hq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      exact pow_eq_residue_ne 15809 3 13 7904 15808 (by decide +kernel) (by decide +kernel) (by decide +kernel)

    · have hp : Nat.Prime 13 := by norm_num
      have hq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      exact pow_eq_residue_ne 15809 3 11 1216 5877 (by decide +kernel) (by decide +kernel) (by decide +kernel)

    · have hp : Nat.Prime 19 := by norm_num
      have hq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      exact pow_eq_residue_ne 15809 3 10 832 5893 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem prime_2371351 : Nat.Prime 2371351 := by
  apply lucas_primality 2371351 (a := (3 : ZMod 2371351))
  · change ((3 : ℕ) : ZMod 2371351) ^ 2371350 = ((1 : ℕ) : ZMod 2371351)
    exact pow_eq_residue 2371351 3 22 2371350 1 (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    change q ∣ 2371350 at hd
    change q ∣ 2 * (3 * (5 ^ 2 * (15809))) at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd | hd | hd
    · have hp : Nat.Prime 2 := by norm_num
      have hq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      exact pow_eq_residue_ne 2371351 3 21 1185675 2371350 (by decide +kernel) (by decide +kernel) (by decide +kernel)

    · have hp : Nat.Prime 3 := by norm_num
      have hq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      exact pow_eq_residue_ne 2371351 3 20 790450 1795040 (by decide +kernel) (by decide +kernel) (by decide +kernel)

    · have hp : Nat.Prime 5 := by norm_num
      have hd := hq.dvd_of_dvd_pow hd
      have hq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      exact pow_eq_residue_ne 2371351 3 19 474270 2338105 (by decide +kernel) (by decide +kernel) (by decide +kernel)

    · have hp : Nat.Prime 15809 := prime_15809
      have hq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      exact pow_eq_residue_ne 2371351 3 8 150 488128 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem prime_205719441953 : Nat.Prime 205719441953 := by
  apply lucas_primality 205719441953 (a := (3 : ZMod 205719441953))
  · change ((3 : ℕ) : ZMod 205719441953) ^ 205719441952 = ((1 : ℕ) : ZMod 205719441953)
    exact pow_eq_residue 205719441953 3 38 205719441952 1 (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    change q ∣ 205719441952 at hd
    change q ∣ 2 ^ 5 * (2711 * (2371351)) at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd | hd
    · have hp : Nat.Prime 2 := by norm_num
      have hd := hq.dvd_of_dvd_pow hd
      have hq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      exact pow_eq_residue_ne 205719441953 3 37 102859720976 205719441952 (by decide +kernel) (by decide +kernel) (by decide +kernel)

    · have hp : Nat.Prime 2711 := by norm_num
      have hq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      exact pow_eq_residue_ne 205719441953 3 27 75883232 4273560570 (by decide +kernel) (by decide +kernel) (by decide +kernel)

    · have hp : Nat.Prime 2371351 := prime_2371351
      have hq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      exact pow_eq_residue_ne 205719441953 3 17 86752 10834566385 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem prime_19267 : Nat.Prime 19267 := by
  apply lucas_primality 19267 (a := (3 : ZMod 19267))
  · change ((3 : ℕ) : ZMod 19267) ^ 19266 = ((1 : ℕ) : ZMod 19267)
    exact pow_eq_residue 19267 3 15 19266 1 (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    change q ∣ 19266 at hd
    change q ∣ 2 * (3 * (13 ^ 2 * (19))) at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd | hd | hd
    · have hp : Nat.Prime 2 := by norm_num
      have hq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      exact pow_eq_residue_ne 19267 3 14 9633 19266 (by decide +kernel) (by decide +kernel) (by decide +kernel)

    · have hp : Nat.Prime 3 := by norm_num
      have hq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      exact pow_eq_residue_ne 19267 3 13 6422 7149 (by decide +kernel) (by decide +kernel) (by decide +kernel)

    · have hp : Nat.Prime 13 := by norm_num
      have hd := hq.dvd_of_dvd_pow hd
      have hq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      exact pow_eq_residue_ne 19267 3 11 1482 17399 (by decide +kernel) (by decide +kernel) (by decide +kernel)

    · have hp : Nat.Prime 19 := by norm_num
      have hq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      exact pow_eq_residue_ne 19267 3 10 1014 11161 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem prime_77069 : Nat.Prime 77069 := by
  apply lucas_primality 77069 (a := (2 : ZMod 77069))
  · change ((2 : ℕ) : ZMod 77069) ^ 77068 = ((1 : ℕ) : ZMod 77069)
    exact pow_eq_residue 77069 2 17 77068 1 (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    change q ∣ 77068 at hd
    change q ∣ 2 ^ 2 * (19267) at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd
    · have hp : Nat.Prime 2 := by norm_num
      have hd := hq.dvd_of_dvd_pow hd
      have hq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      exact pow_eq_residue_ne 77069 2 16 38534 77068 (by decide +kernel) (by decide +kernel) (by decide +kernel)

    · have hp : Nat.Prime 19267 := prime_19267
      have hq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      exact pow_eq_residue_ne 77069 2 3 4 16 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem prime_30237091 : Nat.Prime 30237091 := by
  apply lucas_primality 30237091 (a := (2 : ZMod 30237091))
  · change ((2 : ℕ) : ZMod 30237091) ^ 30237090 = ((1 : ℕ) : ZMod 30237091)
    exact pow_eq_residue 30237091 2 25 30237090 1 (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    change q ∣ 30237090 at hd
    change q ∣ 2 * (3 * (5 * (13 * (31 * (41 * (61)))))) at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd | hd | hd | hd | hd | hd
    · have hp : Nat.Prime 2 := by norm_num
      have hq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      exact pow_eq_residue_ne 30237091 2 24 15118545 30237090 (by decide +kernel) (by decide +kernel) (by decide +kernel)

    · have hp : Nat.Prime 3 := by norm_num
      have hq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      exact pow_eq_residue_ne 30237091 2 24 10079030 16078610 (by decide +kernel) (by decide +kernel) (by decide +kernel)

    · have hp : Nat.Prime 5 := by norm_num
      have hq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      exact pow_eq_residue_ne 30237091 2 23 6047418 13825399 (by decide +kernel) (by decide +kernel) (by decide +kernel)

    · have hp : Nat.Prime 13 := by norm_num
      have hq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      exact pow_eq_residue_ne 30237091 2 22 2325930 8849624 (by decide +kernel) (by decide +kernel) (by decide +kernel)

    · have hp : Nat.Prime 31 := by norm_num
      have hq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      exact pow_eq_residue_ne 30237091 2 20 975390 14019604 (by decide +kernel) (by decide +kernel) (by decide +kernel)

    · have hp : Nat.Prime 41 := by norm_num
      have hq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      exact pow_eq_residue_ne 30237091 2 20 737490 3003114 (by decide +kernel) (by decide +kernel) (by decide +kernel)

    · have hp : Nat.Prime 61 := by norm_num
      have hq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      exact pow_eq_residue_ne 30237091 2 19 495690 12806637 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem prime_195748758767437 : Nat.Prime 195748758767437 := by
  apply lucas_primality 195748758767437 (a := (5 : ZMod 195748758767437))
  · change ((5 : ℕ) : ZMod 195748758767437) ^ 195748758767436 = ((1 : ℕ) : ZMod 195748758767437)
    exact pow_eq_residue 195748758767437 5 48 195748758767436 1 (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    change q ∣ 195748758767436 at hd
    change q ∣ 2 ^ 2 * (3 * (7 * (77069 * (30237091)))) at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have hp : Nat.Prime 2 := by norm_num
      have hd := hq.dvd_of_dvd_pow hd
      have hq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      exact pow_eq_residue_ne 195748758767437 5 47 97874379383718 195748758767436 (by decide +kernel) (by decide +kernel) (by decide +kernel)

    · have hp : Nat.Prime 3 := by norm_num
      have hq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      exact pow_eq_residue_ne 195748758767437 5 46 65249586255812 120526769730724 (by decide +kernel) (by decide +kernel) (by decide +kernel)

    · have hp : Nat.Prime 7 := by norm_num
      have hq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      exact pow_eq_residue_ne 195748758767437 5 45 27964108395348 2877082152497 (by decide +kernel) (by decide +kernel) (by decide +kernel)

    · have hp : Nat.Prime 77069 := prime_77069
      have hq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      exact pow_eq_residue_ne 195748758767437 5 32 2539915644 115110631963050 (by decide +kernel) (by decide +kernel) (by decide +kernel)

    · have hp : Nat.Prime 30237091 := prime_30237091
      have hq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      exact pow_eq_residue_ne 195748758767437 5 23 6473796 31559865960517 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem prime_248411481702484405280107514962673 : Nat.Prime 248411481702484405280107514962673 := by
  apply lucas_primality 248411481702484405280107514962673 (a := (3 : ZMod 248411481702484405280107514962673))
  · change ((3 : ℕ) : ZMod 248411481702484405280107514962673) ^ 248411481702484405280107514962672 = ((1 : ℕ) : ZMod 248411481702484405280107514962673)
    exact pow_eq_residue 248411481702484405280107514962673 3 108 248411481702484405280107514962672 1 (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    change q ∣ 248411481702484405280107514962672 at hd
    change q ∣ 2 ^ 4 * (31 * (12437 * (205719441953 * (195748758767437)))) at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have hp : Nat.Prime 2 := by norm_num
      have hd := hq.dvd_of_dvd_pow hd
      have hq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      exact pow_eq_residue_ne 248411481702484405280107514962673 3 107 124205740851242202640053757481336 248411481702484405280107514962672 (by decide +kernel) (by decide +kernel) (by decide +kernel)

    · have hp : Nat.Prime 31 := by norm_num
      have hq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      exact pow_eq_residue_ne 248411481702484405280107514962673 3 103 8013273603305948557422823063312 125685004432069299552140209654025 (by decide +kernel) (by decide +kernel) (by decide +kernel)

    · have hp : Nat.Prime 12437 := prime_12437
      have hq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      exact pow_eq_residue_ne 248411481702484405280107514962673 3 95 19973585406648259651049892656 158881411364395858723403588302510 (by decide +kernel) (by decide +kernel) (by decide +kernel)

    · have hp : Nat.Prime 205719441953 := prime_205719441953
      have hq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      exact pow_eq_residue_ne 248411481702484405280107514962673 3 71 1207525547144144528624 162039476355389342845931287456077 (by decide +kernel) (by decide +kernel) (by decide +kernel)

    · have hp : Nat.Prime 195748758767437 := prime_195748758767437
      have hq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      exact pow_eq_residue_ne 248411481702484405280107514962673 3 61 1269032218986452656 82746826219909353526367536393009 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem prime_364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057 : Nat.Prime 364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057 := by
  apply lucas_primality 364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057 (a := (3 : ZMod 364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057))
  · change ((3 : ℕ) : ZMod 364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057) ^ 364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142056 = ((1 : ℕ) : ZMod 364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057)
    exact pow_eq_residue 364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057 3 338 364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142056 1 (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    change q ∣ 364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142056 at hd
    change q ∣ 2 ^ 3 * (7 * (5527 * (7070469846317 * (4664179543917902803696459 * (143934205356066201563895827 * (248411481702484405280107514962673)))))) at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd | hd | hd | hd | hd | hd
    · have hp : Nat.Prime 2 := by norm_num
      have hd := hq.dvd_of_dvd_pow hd
      have hq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      exact pow_eq_residue_ne 364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057 3 337 182476402381175394826028194167853042953433268865302902189100199452671750787062946803594476864311071028 364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142056 (by decide +kernel) (by decide +kernel) (by decide +kernel)

    · have hp : Nat.Prime 7 := by norm_num
      have hq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      exact pow_eq_residue_ne 364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057 3 335 52136114966050112807436626905100869415266648247229400625457199843620500224875127658169850532660306008 140977355635381835397746221731343857484087283135211025585397593427251209458595145795894684322793232872 (by decide +kernel) (by decide +kernel) (by decide +kernel)

    · have hp : Nat.Prime 5527 := prime_5527
      have hq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      exact pow_eq_residue_ne 364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057 3 325 66030903702252721123947238707383044310994488462204777343622290375491858435702170003109997056019928 156217408828383077101151340471870967962812174570108162280623433553004400374279231289146385738690899516 (by decide +kernel) (by decide +kernel) (by decide +kernel)

    · have hp : Nat.Prime 7070469846317 := prime_7070469846317
      have hq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      exact pow_eq_residue_ne 364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057 3 295 51616485565305720947113204730506561587179698398146572052573595766761109204518715090402568 228826689415993472713889302496673236495410271526416976457497352801052241061039660833777909411912755892 (by decide +kernel) (by decide +kernel) (by decide +kernel)

    · have hp : Nat.Prime 4664179543917902803696459 := prime_4664179543917902803696459
      have hq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      exact pow_eq_residue_ne 364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057 3 256 78245873969034875670994189602092672486010103126480843502372536930306091990584 261372447142712292854085874862455917140419317201362705079677556281963646470909336259920953729318641857 (by decide +kernel) (by decide +kernel) (by decide +kernel)

    · have hp : Nat.Prime 143934205356066201563895827 := prime_143934205356066201563895827
      have hq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      exact pow_eq_residue_ne 364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057 3 251 2535552990059076420491866623995338069312226325690807747872610255237022740728 327155927419138317860229558102077395597941553601250340724648146989712515951571429828964071957683402549 (by decide +kernel) (by decide +kernel) (by decide +kernel)

    · have hp : Nat.Prime 248411481702484405280107514962673 := prime_248411481702484405280107514962673
      have hq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      exact pow_eq_residue_ne 364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057 3 230 1469146282052472596606531577127038490077626268778505147100616691415272 347044956744669673303292188724549952206217052067274530112408977000240487567117337354524693731428871039 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem seed_prime : Nat.Prime 99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273 := by
  apply lucas_primality 99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273 (a := (3 : ZMod 99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273))
  · change ((3 : ℕ) : ZMod 99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273) ^ 99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602272 = ((1 : ℕ) : ZMod 99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273)
    exact pow_eq_residue 99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273 3 406 99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602272 1 (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    change q ∣ 99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602272 at hd
    change q ∣ 2 ^ 5 * (53 * (281 * (2690041 * (212312431 * (364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057))))) at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd | hd | hd | hd | hd
    · have hp : Nat.Prime 2 := by norm_num
      have hd := hq.dvd_of_dvd_pow hd
      have hq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      exact pow_eq_residue_ne 99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273 3 405 49667602900331934107698320482283547833547332673070506647160293682721692359901428659868525247549670977820481636479035801136 99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602272 (by decide +kernel) (by decide +kernel) (by decide +kernel)

    · have hp : Nat.Prime 53 := by norm_num
      have hq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      exact pow_eq_residue_ne 99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273 3 400 1874249166050261664441446055935228220133861610304547420647558252178177070184959572070510386699987584068697420244491917024 99335205800663868215396640964567095667094665346141013294320585758505340460812581777774958153936739433437969490165236300897 (by decide +kernel) (by decide +kernel) (by decide +kernel)

    · have hp : Nat.Prime 281 := by norm_num
      have hq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      exact pow_eq_residue_ne 99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273 3 398 353506070464995972296785199162160482801048631125056986812528780659940870888978139927889859413164917991604851505188866912 41024497677428980007346070365059581404608568193818369653702192875299327800524295914584874792549269962158587088232957264000 (by decide +kernel) (by decide +kernel) (by decide +kernel)

    · have hp : Nat.Prime 2690041 := prime_2690041
      have hq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      exact pow_eq_residue_ne 99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273 3 384 36927022971272136080972981811268711394025096772183402890260998760035027243005908578990822257021116762027405259978592 47969218666661893197763208890317879191471533406115370866494363609815182422786279022586902745140805255889661244336624126526 (by decide +kernel) (by decide +kernel) (by decide +kernel)

    · have hp : Nat.Prime 212312431 := prime_212312431
      have hq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      exact pow_eq_residue_ne 99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273 3 378 467872772841378601215284662086352803652343208043908711564423598755003585823021626650476488091737510912118769310112 59568893495052870361560861394391923156745323240376467478463480901176150461956800811044577400637497766380935345066760776405 (by decide +kernel) (by decide +kernel) (by decide +kernel)

    · have hp : Nat.Prime 364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057 := prime_364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057
      have hq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      subst q
      exact pow_eq_residue_ne 99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273 3 68 272186443026102406496 73444681143067240831611707941278644735507798919102971178660511561445693866133963477445307299396776026426189301867371100388 (by decide +kernel) (by decide +kernel) (by decide +kernel)

end OMA424

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R4_H1_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n h hiff he _ _ _ hc _ _
  have hn0 := h.2.ne'
  have hsimple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 →
      n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have hlt : ¬ 2 ≤ n.factorization r := fun he' =>
      hr3 ((hiff r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he'⟩)
    omega
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h h3pf (by norm_num) hsimple
  rw [he, Nat.factorization_def n Nat.prime_two] at E
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow Nat.prime_three
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) :=
    fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, _, _, _, _, _⟩ := facts hP hK E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))
  let q : ℕ := 99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273
  have hq : q ∈ P :=
    S2 q OMA424.seed_prime (by decide +kernel) (hnz (by decide +kernel))
      ((by decide +kernel : q ∣ 2 ^ 424 + 1).trans (two_pow_add_one_dvd_of_odd_mul (d := 424) hc))
  have h1129 : 1129 ∈ P :=
    S1 1129 (by norm_num) (by norm_num) (hnz (by norm_num)) q hq (by decide +kernel)
  have h113 : 113 ∈ P :=
    S1 113 (by norm_num) (by norm_num) (hnz (by norm_num)) 1129 h1129 (by norm_num)
  have h19 : 19 ∈ P :=
    S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 113 h113 (by norm_num)
  exact False.elim ((by norm_num : (1129 : ℕ) ≠ 19)
    (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1129 h1129 19 h19
      (by norm_num) (by norm_num)))
