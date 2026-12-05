import OMAReductions.R_SierpinskiNumber_selfridge_conjecture_R1_H1_R1
import Mathlib

/-!
Proth certificates for the 71 coefficients k of the middle tier: for each k an exponent
n <= 16384 is given (found by a sieved search with PARI/GP; minimality is neither needed nor
proved; all exponents lie in 2070 .. 16249), and k * 2 ^ n + 1 is proved prime by
Proth's theorem: a ^ ((N - 1) / 2) = -1 (mod N) for N = k * 2 ^ n + 1 with k < 2 ^ n.
The certificate lemma follows the merged file
proofs/SierpinskiNumber.prime_sierpinski_problem.R1.H1.R1.H2.R1.H2.lean; the squaring chain
forces each intermediate residue to a numeral (match on its value), so the kernel checks each
chain in one piece without stored intermediate residues.
-/

namespace ProthTier2

/-- `squareChain m t x = x ^ (2 ^ t) % m`, evaluated strictly. -/
def squareChain (m : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | t + 1, x =>
    match x * x % m with
    | 0 => squareChain m t 0
    | y + 1 => squareChain m t (y + 1)

/-- Binary modular exponentiation. -/
def modularPower (m a : ℕ) : ℕ → ℕ :=
  Nat.binaryRec 1 (fun b _ x => (x * x * (if b then a else 1)) % m)

theorem squareChain_succ (m t x : ℕ) :
    squareChain m (t + 1) x = squareChain m t (x * x % m) := by
  show (match x * x % m with
    | 0 => squareChain m t 0
    | y + 1 => squareChain m t (y + 1)) = squareChain m t (x * x % m)
  generalize x * x % m = z
  cases z <;> rfl

theorem cast_mod {d m : ℕ} (hd : d ∣ m) (x : ℕ) :
    ((x % m : ℕ) : ZMod d) = x := by
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_mod_of_dvd _ hd]

theorem cast_modularPower {d m : ℕ} (hd : d ∣ m) (a k : ℕ) :
    ((modularPower m a k : ℕ) : ZMod d) = (a : ZMod d) ^ k := by
  induction k using Nat.binaryRec with
  | zero => simp [modularPower]
  | bit b n ih =>
    by_cases h : n = 0 ∧ b = false
    · obtain ⟨rfl, rfl⟩ := h
      simp [modularPower]
    · rw [modularPower, Nat.binaryRec_eq b n (Or.inr (by
        intro hn
        cases b <;> simp_all)), cast_mod hd]
      push_cast
      unfold modularPower at ih
      rw [ih]
      cases b <;> simp [Nat.bit, two_mul, pow_add, mul_assoc]

theorem cast_squareChain {d m : ℕ} (hd : d ∣ m) (t x : ℕ) :
    ((squareChain m t x : ℕ) : ZMod d) = (x : ZMod d) ^ (2 ^ t) := by
  induction t generalizing x with
  | zero => simp [squareChain]
  | succ t ih =>
    rw [squareChain_succ, ih, cast_mod hd, Nat.cast_mul, ← pow_two, ← pow_mul,
      pow_succ']

/-- Proth's theorem in certificate form. -/
theorem prime_of_certificate (k n a : ℕ) (hk : 0 < k) (hn : 0 < n) (hsize : k < 2 ^ n)
    (hc : squareChain (k * 2 ^ n + 1) (n - 1) (modularPower (k * 2 ^ n + 1) a k) + 1 =
      k * 2 ^ n + 1) :
    (k * 2 ^ n + 1).Prime := by
  obtain ⟨t, rfl⟩ : ∃ t, n = t + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hc
  set m := k * 2 ^ (t + 1) + 1 with hmdef
  have hm : 0 < m := by omega
  have hm' : 1 < m := by
    have hpos : 0 < k * 2 ^ (t + 1) := by positivity
    omega
  by_contra hn'
  let d := m.minFac
  have hd : d.Prime := Nat.minFac_prime hm'.ne'
  have hdm : d ∣ m := Nat.minFac_dvd m
  have hmOdd : m % 2 = 1 := by
    rw [hmdef, pow_succ, ← Nat.mul_assoc]
    omega
  have hd2 : 2 < d := by
    refine lt_of_le_of_ne hd.two_le ?_
    intro h
    have h2m : 2 ∣ m := h ▸ hdm
    omega
  have : Fact d.Prime := ⟨hd⟩
  have : Fact (2 < d) := ⟨hd2⟩
  let x : ZMod d := (a : ZMod d) ^ k
  have hneg : x ^ (2 ^ t) = -1 := by
    have h := congrArg (fun j : ℕ => (j : ZMod d)) hc
    simp only [Nat.cast_add, Nat.cast_one] at h
    rw [cast_squareChain hdm, cast_modularPower hdm,
      (ZMod.natCast_eq_zero_iff _ _).mpr hdm] at h
    exact eq_neg_of_add_eq_zero_left h
  have hx : x ^ (2 ^ (t + 1)) = 1 := by
    rw [pow_succ, pow_mul, hneg]
    norm_num
  have hx0 : x ≠ 0 := by
    rintro h
    simp [h] at hx
  have ho : orderOf x = 2 ^ (t + 1) := by
    apply orderOf_eq_of_pow_and_pow_div_prime (by positivity) hx
    intro p hp hpd
    have hp2 : p = 2 :=
      (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hpd)
    subst p
    rw [pow_succ, Nat.mul_div_cancel _ (by decide : 0 < 2), hneg]
    exact ZMod.neg_one_ne_one
  have hle : 2 ^ (t + 1) ≤ d - 1 :=
    Nat.le_of_dvd (by omega) (ho ▸ ZMod.orderOf_dvd_card_sub_one hx0)
  have hs := Nat.minFac_sq_le_self hm hn'
  change d ^ 2 ≤ m at hs
  have hstrict : m < d ^ 2 := by
    have hb : (2 ^ (t + 1) : ℕ) + 1 ≤ d := by omega
    have hsquare := Nat.mul_le_mul hb hb
    have hkbound : k * 2 ^ (t + 1) ≤ 2 ^ (t + 1) * 2 ^ (t + 1) :=
      Nat.mul_le_mul_right _ hsize.le
    rw [hmdef]
    nlinarith
  omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_383 : (383 * 2 ^ 6393 + 1).Prime :=
  prime_of_certificate 383 6393 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_2897 : (2897 * 2 ^ 9715 + 1).Prime :=
  prime_of_certificate 2897 9715 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_3443 : (3443 * 2 ^ 3137 + 1).Prime :=
  prime_of_certificate 3443 3137 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_4861 : (4861 * 2 ^ 2492 + 1).Prime :=
  prime_of_certificate 4861 2492 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_6319 : (6319 * 2 ^ 4606 + 1).Prime :=
  prime_of_certificate 6319 4606 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_7493 : (7493 * 2 ^ 5249 + 1).Prime :=
  prime_of_certificate 7493 5249 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_7909 : (7909 * 2 ^ 2174 + 1).Prime :=
  prime_of_certificate 7909 2174 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_7957 : (7957 * 2 ^ 5064 + 1).Prime :=
  prime_of_certificate 7957 5064 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_8543 : (8543 * 2 ^ 5793 + 1).Prime :=
  prime_of_certificate 8543 5793 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_9323 : (9323 * 2 ^ 3013 + 1).Prime :=
  prime_of_certificate 9323 3013 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_10583 : (10583 * 2 ^ 2689 + 1).Prime :=
  prime_of_certificate 10583 2689 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_10967 : (10967 * 2 ^ 2719 + 1).Prime :=
  prime_of_certificate 10967 2719 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_12527 : (12527 * 2 ^ 2435 + 1).Prime :=
  prime_of_certificate 12527 2435 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_16519 : (16519 * 2 ^ 3434 + 1).Prime :=
  prime_of_certificate 16519 3434 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_16987 : (16987 * 2 ^ 2748 + 1).Prime :=
  prime_of_certificate 16987 2748 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_17597 : (17597 * 2 ^ 3799 + 1).Prime :=
  prime_of_certificate 17597 3799 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_17701 : (17701 * 2 ^ 2700 + 1).Prime :=
  prime_of_certificate 17701 2700 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_18203 : (18203 * 2 ^ 6141 + 1).Prime :=
  prime_of_certificate 18203 6141 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_19021 : (19021 * 2 ^ 2608 + 1).Prime :=
  prime_of_certificate 19021 2608 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_20851 : (20851 * 2 ^ 10672 + 1).Prime :=
  prime_of_certificate 20851 10672 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_21167 : (21167 * 2 ^ 6095 + 1).Prime :=
  prime_of_certificate 21167 6095 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_23779 : (23779 * 2 ^ 5234 + 1).Prime :=
  prime_of_certificate 23779 5234 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_24151 : (24151 * 2 ^ 2508 + 1).Prime :=
  prime_of_certificate 24151 2508 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_25171 : (25171 * 2 ^ 2456 + 1).Prime :=
  prime_of_certificate 25171 2456 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_25339 : (25339 * 2 ^ 4438 + 1).Prime :=
  prime_of_certificate 25339 4438 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_25861 : (25861 * 2 ^ 4848 + 1).Prime :=
  prime_of_certificate 25861 4848 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_30091 : (30091 * 2 ^ 2184 + 1).Prime :=
  prime_of_certificate 30091 2184 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_31951 : (31951 * 2 ^ 3084 + 1).Prime :=
  prime_of_certificate 31951 3084 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_32393 : (32393 * 2 ^ 4365 + 1).Prime :=
  prime_of_certificate 32393 4365 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_34565 : (34565 * 2 ^ 3361 + 1).Prime :=
  prime_of_certificate 34565 3361 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_34711 : (34711 * 2 ^ 10464 + 1).Prime :=
  prime_of_certificate 34711 10464 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_35987 : (35987 * 2 ^ 2795 + 1).Prime :=
  prime_of_certificate 35987 2795 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_36781 : (36781 * 2 ^ 4824 + 1).Prime :=
  prime_of_certificate 36781 4824 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_38029 : (38029 * 2 ^ 2778 + 1).Prime :=
  prime_of_certificate 38029 2778 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_40547 : (40547 * 2 ^ 12983 + 1).Prime :=
  prime_of_certificate 40547 12983 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_42257 : (42257 * 2 ^ 2667 + 1).Prime :=
  prime_of_certificate 42257 2667 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_43429 : (43429 * 2 ^ 4290 + 1).Prime :=
  prime_of_certificate 43429 4290 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_45737 : (45737 * 2 ^ 2375 + 1).Prime :=
  prime_of_certificate 45737 2375 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_46159 : (46159 * 2 ^ 4790 + 1).Prime :=
  prime_of_certificate 46159 4790 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_46403 : (46403 * 2 ^ 3057 + 1).Prime :=
  prime_of_certificate 46403 3057 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_47179 : (47179 * 2 ^ 2918 + 1).Prime :=
  prime_of_certificate 47179 2918 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_47911 : (47911 * 2 ^ 5568 + 1).Prime :=
  prime_of_certificate 47911 5568 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_49219 : (49219 * 2 ^ 16102 + 1).Prime :=
  prime_of_certificate 49219 16102 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_51617 : (51617 * 2 ^ 2675 + 1).Prime :=
  prime_of_certificate 51617 2675 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_52771 : (52771 * 2 ^ 9900 + 1).Prime :=
  prime_of_certificate 52771 9900 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_52909 : (52909 * 2 ^ 3518 + 1).Prime :=
  prime_of_certificate 52909 3518 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_54739 : (54739 * 2 ^ 14282 + 1).Prime :=
  prime_of_certificate 54739 14282 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_56543 : (56543 * 2 ^ 2501 + 1).Prime :=
  prime_of_certificate 56543 2501 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_57503 : (57503 * 2 ^ 5697 + 1).Prime :=
  prime_of_certificate 57503 5697 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_60829 : (60829 * 2 ^ 6398 + 1).Prime :=
  prime_of_certificate 60829 6398 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_62761 : (62761 * 2 ^ 15064 + 1).Prime :=
  prime_of_certificate 62761 15064 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_63379 : (63379 * 2 ^ 2070 + 1).Prime :=
  prime_of_certificate 63379 2070 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_64039 : (64039 * 2 ^ 2246 + 1).Prime :=
  prime_of_certificate 64039 2246 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_65057 : (65057 * 2 ^ 8899 + 1).Prime :=
  prime_of_certificate 65057 8899 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_65477 : (65477 * 2 ^ 5887 + 1).Prime :=
  prime_of_certificate 65477 5887 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_65791 : (65791 * 2 ^ 2760 + 1).Prime :=
  prime_of_certificate 65791 2760 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_67193 : (67193 * 2 ^ 16249 + 1).Prime :=
  prime_of_certificate 67193 16249 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_67759 : (67759 * 2 ^ 10402 + 1).Prime :=
  prime_of_certificate 67759 10402 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_67913 : (67913 * 2 ^ 5773 + 1).Prime :=
  prime_of_certificate 67913 5773 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_70261 : (70261 * 2 ^ 3048 + 1).Prime :=
  prime_of_certificate 70261 3048 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_71869 : (71869 * 2 ^ 5130 + 1).Prime :=
  prime_of_certificate 71869 5130 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_72197 : (72197 * 2 ^ 2171 + 1).Prime :=
  prime_of_certificate 72197 2171 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_73189 : (73189 * 2 ^ 4278 + 1).Prime :=
  prime_of_certificate 73189 4278 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_73253 : (73253 * 2 ^ 6889 + 1).Prime :=
  prime_of_certificate 73253 6889 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_74221 : (74221 * 2 ^ 4188 + 1).Prime :=
  prime_of_certificate 74221 4188 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_74959 : (74959 * 2 ^ 4274 + 1).Prime :=
  prime_of_certificate 74959 4274 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_76261 : (76261 * 2 ^ 2156 + 1).Prime :=
  prime_of_certificate 76261 2156 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_76969 : (76969 * 2 ^ 3702 + 1).Prime :=
  prime_of_certificate 76969 3702 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_77267 : (77267 * 2 ^ 4159 + 1).Prime :=
  prime_of_certificate 77267 4159 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_77341 : (77341 * 2 ^ 5076 + 1).Prime :=
  prime_of_certificate 77341 5076 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_77521 : (77521 * 2 ^ 3336 + 1).Prime :=
  prime_of_certificate 77521 3336 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

end ProthTier2

open ProthTier2

theorem OMA.solution : OMA.R_SierpinskiNumber_selfridge_conjecture_R1_H1_R1.H2 := by
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨6393, by decide, prime_383⟩
  · exact ⟨9715, by decide, prime_2897⟩
  · exact ⟨3137, by decide, prime_3443⟩
  · exact ⟨2492, by decide, prime_4861⟩
  · exact ⟨4606, by decide, prime_6319⟩
  · exact ⟨5249, by decide, prime_7493⟩
  · exact ⟨2174, by decide, prime_7909⟩
  · exact ⟨5064, by decide, prime_7957⟩
  · exact ⟨5793, by decide, prime_8543⟩
  · exact ⟨3013, by decide, prime_9323⟩
  · exact ⟨2689, by decide, prime_10583⟩
  · exact ⟨2719, by decide, prime_10967⟩
  · exact ⟨2435, by decide, prime_12527⟩
  · exact ⟨3434, by decide, prime_16519⟩
  · exact ⟨2748, by decide, prime_16987⟩
  · exact ⟨3799, by decide, prime_17597⟩
  · exact ⟨2700, by decide, prime_17701⟩
  · exact ⟨6141, by decide, prime_18203⟩
  · exact ⟨2608, by decide, prime_19021⟩
  · exact ⟨10672, by decide, prime_20851⟩
  · exact ⟨6095, by decide, prime_21167⟩
  · exact ⟨5234, by decide, prime_23779⟩
  · exact ⟨2508, by decide, prime_24151⟩
  · exact ⟨2456, by decide, prime_25171⟩
  · exact ⟨4438, by decide, prime_25339⟩
  · exact ⟨4848, by decide, prime_25861⟩
  · exact ⟨2184, by decide, prime_30091⟩
  · exact ⟨3084, by decide, prime_31951⟩
  · exact ⟨4365, by decide, prime_32393⟩
  · exact ⟨3361, by decide, prime_34565⟩
  · exact ⟨10464, by decide, prime_34711⟩
  · exact ⟨2795, by decide, prime_35987⟩
  · exact ⟨4824, by decide, prime_36781⟩
  · exact ⟨2778, by decide, prime_38029⟩
  · exact ⟨12983, by decide, prime_40547⟩
  · exact ⟨2667, by decide, prime_42257⟩
  · exact ⟨4290, by decide, prime_43429⟩
  · exact ⟨2375, by decide, prime_45737⟩
  · exact ⟨4790, by decide, prime_46159⟩
  · exact ⟨3057, by decide, prime_46403⟩
  · exact ⟨2918, by decide, prime_47179⟩
  · exact ⟨5568, by decide, prime_47911⟩
  · exact ⟨16102, by decide, prime_49219⟩
  · exact ⟨2675, by decide, prime_51617⟩
  · exact ⟨9900, by decide, prime_52771⟩
  · exact ⟨3518, by decide, prime_52909⟩
  · exact ⟨14282, by decide, prime_54739⟩
  · exact ⟨2501, by decide, prime_56543⟩
  · exact ⟨5697, by decide, prime_57503⟩
  · exact ⟨6398, by decide, prime_60829⟩
  · exact ⟨15064, by decide, prime_62761⟩
  · exact ⟨2070, by decide, prime_63379⟩
  · exact ⟨2246, by decide, prime_64039⟩
  · exact ⟨8899, by decide, prime_65057⟩
  · exact ⟨5887, by decide, prime_65477⟩
  · exact ⟨2760, by decide, prime_65791⟩
  · exact ⟨16249, by decide, prime_67193⟩
  · exact ⟨10402, by decide, prime_67759⟩
  · exact ⟨5773, by decide, prime_67913⟩
  · exact ⟨3048, by decide, prime_70261⟩
  · exact ⟨5130, by decide, prime_71869⟩
  · exact ⟨2171, by decide, prime_72197⟩
  · exact ⟨4278, by decide, prime_73189⟩
  · exact ⟨6889, by decide, prime_73253⟩
  · exact ⟨4188, by decide, prime_74221⟩
  · exact ⟨4274, by decide, prime_74959⟩
  · exact ⟨2156, by decide, prime_76261⟩
  · exact ⟨3702, by decide, prime_76969⟩
  · exact ⟨4159, by decide, prime_77267⟩
  · exact ⟨5076, by decide, prime_77341⟩
  · exact ⟨3336, by decide, prime_77521⟩
