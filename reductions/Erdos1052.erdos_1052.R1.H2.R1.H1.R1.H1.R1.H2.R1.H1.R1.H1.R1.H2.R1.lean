import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1

/-!
Sieve and prime-vs-composite split for exponent 11 of Erdos problem 1052.
Eliminates 46 additional odd prime divisors across 419..1439 and splits
into prime exponents a >= 409 and composite exponents a >= 409^2.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1 hiding H1 H2 main

-- H1: prime odd exponent a >= 409 with all primes <= 1450 restricted to surviving 46 classes.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 11 →
    Nat.Prime (padicValNat 2 n) →
    409 ≤ padicValNat 2 n →
    (padicValNat 2 n ≤ 1450 → padicValNat 2 n ∈ ([409, 503, 613, 619, 701, 739, 811, 827, 863, 953, 1019, 1031, 1033, 1051, 1061, 1063, 1069, 1087, 1091, 1117, 1123, 1129, 1187, 1201, 1213, 1217, 1231, 1259, 1291, 1297, 1301, 1303, 1321, 1373, 1381, 1409, 1429, 1433, 1447] : List ℕ)) →
    (((padicValNat 2 n).primeFactors.filter (fun p => p % 3 = 2)).card ≤ 7) →
    padicValNat 2 n ≤ A

-- H2: composite odd exponent a >= 409^2 with every prime factor >= 409 and <= 1450 in surviving classes.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 11 →
    padicValNat 2 n % 2 = 1 →
    ¬ Nat.Prime (padicValNat 2 n) →
    409 ^ 2 ≤ padicValNat 2 n →
    (∀ q, q.Prime → q ∣ padicValNat 2 n → 409 ≤ q) →
    (∀ q, q.Prime → q ∣ padicValNat 2 n → q ≤ 1450 → q ∈ ([409, 503, 613, 619, 701, 739, 811, 827, 863, 953, 1019, 1031, 1033, 1051, 1061, 1063, 1069, 1087, 1091, 1117, 1123, 1129, 1187, 1201, 1213, 1217, 1231, 1259, 1291, 1297, 1301, 1303, 1321, 1373, 1381, 1409, 1429, 1433, 1447] : List ℕ)) →
    (((padicValNat 2 n).primeFactors.filter (fun p => p % 3 = 2)).card ≤ 7) →
    padicValNat 2 n ≤ A

theorem binary_power {M : Type*} [Monoid M] (n : ℕ) (a : M) :
    npowBinRec n a = a ^ n := by
  induction n with
  | zero => simp [npowBinRec_zero]
  | succ n ih => rw [npowBinRec_succ, ih, pow_succ]

theorem power_plus_one_dvd (d q : ℕ)
    (cert : npowBinRec d (2 : ZMod q) + 1 = 0) : q ∣ 2 ^ d + 1 := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, binary_power] using cert

theorem odd_mul_of_dvd_odd {m d : ℕ} (hm : m % 2 = 1) (hd1 : d % 2 = 1) (hd : d ∣ m) :
    m % (2 * d) = d := by
  obtain ⟨t, rfl⟩ := hd
  have ht : t % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one t with h0 | h1
    · rw [Nat.mul_mod, h0] at hm; simp at hm
    · exact h1
  obtain ⟨s, rfl⟩ : ∃ s, t = 2 * s + 1 := ⟨t / 2, by omega⟩
  rw [show d * (2 * s + 1) = 2 * d * s + d from by ring, Nat.mul_add_mod]
  exact Nat.mod_eq_of_lt (by omega)

theorem zmod_ne_one_bound {p r : ℕ} (h1 : 1 < r ∧ r < p) : ((r : ℕ) : ZMod p) ≠ 1 := by
  intro h
  rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff] at h
  change r % p = 1 % p at h
  rw [Nat.mod_eq_of_lt h1.2, Nat.mod_eq_of_lt (by omega)] at h
  omega

theorem odd_sieve_1450 : ∀ k : Fin 725,
    (∀ p ∈ ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37] : List ℕ),
      2 * k.val + 1 = p ∨ (2 * k.val + 1) % p ≠ 0) →
    2 * k.val + 1 = 1 ∨
    2 * k.val + 1 ∈ ([3, 5, 7, 11, 13] : List ℕ) ∨
    (2 * k.val + 1 ≤ 400 ∧ 2 * k.val + 1 ∉ ([1, 2, 3, 5, 7, 8, 9, 11, 13, 269, 271, 311, 313, 347, 353, 383] : List ℕ)) ∨
    2 * k.val + 1 ∈ ([269, 271, 311, 313, 347, 353, 383, 401, 431, 439, 443, 457, 461, 463, 467, 479, 487, 491, 499, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 709, 719, 727, 733, 743, 757, 761, 769, 773, 787, 797, 809, 821, 823, 829, 839, 857, 859, 877, 881, 887, 907, 919, 929, 941, 947, 967, 971, 991] : List ℕ) ∨
    2 * k.val + 1 ∈ ([419, 421, 433, 449, 617, 631, 751, 853, 883, 911, 937, 977, 983, 997, 1009, 1013, 1021, 1039, 1049, 1093, 1097, 1103, 1109, 1151, 1153, 1163, 1171, 1181, 1193, 1223, 1229, 1237, 1249, 1277, 1279, 1283, 1289, 1307, 1319, 1327, 1361, 1367, 1399, 1423, 1427, 1439] : List ℕ) ∨
    2 * k.val + 1 ∈ ([409, 503, 613, 619, 701, 739, 811, 827, 863, 953, 1019, 1031, 1033, 1051, 1061, 1063, 1069, 1087, 1091, 1117, 1123, 1129, 1187, 1201, 1213, 1217, 1231, 1259, 1291, 1297, 1301, 1303, 1321, 1373, 1381, 1409, 1429, 1433, 1447] : List ℕ) := by
  decide +kernel

theorem surv_1450_ge_409 : ∀ q ∈ ([409, 503, 613, 619, 701, 739, 811, 827, 863, 953, 1019, 1031, 1033, 1051, 1061, 1063, 1069, 1087, 1091, 1117, 1123, 1129, 1187, 1201, 1213, 1217, 1231, 1259, 1291, 1297, 1301, 1303, 1321, 1373, 1381, 1409, 1429, 1433, 1447] : List ℕ), 409 ≤ q := by
  decide +kernel

theorem cert_11142913 : Nat.Prime 11142913 := by
  refine lucas_primality 11142913 (19 : ZMod 11142913) ?_ (fun q hq hd => ?_)
  · rw [show 11142913 - 1 = 11142912 from by norm_num]
    reduce_mod_char
  · have e : 11142913 - 1 = [2 ^ 8, 3 ^ 1, 11 ^ 1, 1319 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (11142913 - 1) / 2 = 5571456 from by norm_num]
      have h2 : (19 : ZMod 11142913) ^ 5571456 = ((11142912 : ℕ) : ZMod 11142913) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one_bound (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (11142913 - 1) / 3 = 3714304 from by norm_num]
      have h2 : (19 : ZMod 11142913) ^ 3714304 = ((9161343 : ℕ) : ZMod 11142913) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one_bound (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (11142913 - 1) / 11 = 1012992 from by norm_num]
      have h2 : (19 : ZMod 11142913) ^ 1012992 = ((8520365 : ℕ) : ZMod 11142913) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one_bound (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (11142913 - 1) / 1319 = 8448 from by norm_num]
      have h2 : (19 : ZMod 11142913) ^ 8448 = ((1375444 : ℕ) : ZMod 11142913) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one_bound (by norm_num)

theorem cert_13945223 : Nat.Prime 13945223 := by
  refine lucas_primality 13945223 (5 : ZMod 13945223) ?_ (fun q hq hd => ?_)
  · rw [show 13945223 - 1 = 13945222 from by norm_num]
    reduce_mod_char
  · have e : 13945223 - 1 = [2 ^ 1, 23 ^ 1, 303157 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (13945223 - 1) / 2 = 6972611 from by norm_num]
      have h2 : (5 : ZMod 13945223) ^ 6972611 = ((13945222 : ℕ) : ZMod 13945223) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one_bound (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (13945223 - 1) / 23 = 606314 from by norm_num]
      have h2 : (5 : ZMod 13945223) ^ 606314 = ((12188096 : ℕ) : ZMod 13945223) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one_bound (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (13945223 - 1) / 303157 = 46 from by norm_num]
      have h2 : (5 : ZMod 13945223) ^ 46 = ((6919090 : ℕ) : ZMod 13945223) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one_bound (by norm_num)

theorem cert_59301371 : Nat.Prime 59301371 := by
  refine lucas_primality 59301371 (6 : ZMod 59301371) ?_ (fun q hq hd => ?_)
  · rw [show 59301371 - 1 = 59301370 from by norm_num]
    reduce_mod_char
  · have e : 59301371 - 1 = [2 ^ 1, 5 ^ 1, 1163 ^ 1, 5099 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (59301371 - 1) / 2 = 29650685 from by norm_num]
      have h2 : (6 : ZMod 59301371) ^ 29650685 = ((59301370 : ℕ) : ZMod 59301371) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one_bound (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (59301371 - 1) / 5 = 11860274 from by norm_num]
      have h2 : (6 : ZMod 59301371) ^ 11860274 = ((34002442 : ℕ) : ZMod 59301371) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one_bound (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (59301371 - 1) / 1163 = 50990 from by norm_num]
      have h2 : (6 : ZMod 59301371) ^ 50990 = ((37387817 : ℕ) : ZMod 59301371) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one_bound (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (59301371 - 1) / 5099 = 11630 from by norm_num]
      have h2 : (6 : ZMod 59301371) ^ 11630 = ((33967897 : ℕ) : ZMod 59301371) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one_bound (by norm_num)

theorem cert_83671337 : Nat.Prime 83671337 := by
  refine lucas_primality 83671337 (3 : ZMod 83671337) ?_ (fun q hq hd => ?_)
  · rw [show 83671337 - 1 = 83671336 from by norm_num]
    reduce_mod_char
  · have e : 83671337 - 1 = [2 ^ 3, 7 ^ 1, 1093 ^ 1, 1367 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (83671337 - 1) / 2 = 41835668 from by norm_num]
      have h2 : (3 : ZMod 83671337) ^ 41835668 = ((83671336 : ℕ) : ZMod 83671337) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one_bound (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (83671337 - 1) / 7 = 11953048 from by norm_num]
      have h2 : (3 : ZMod 83671337) ^ 11953048 = ((58557293 : ℕ) : ZMod 83671337) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one_bound (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (83671337 - 1) / 1093 = 76552 from by norm_num]
      have h2 : (3 : ZMod 83671337) ^ 76552 = ((32587252 : ℕ) : ZMod 83671337) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one_bound (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (83671337 - 1) / 1367 = 61208 from by norm_num]
      have h2 : (3 : ZMod 83671337) ^ 61208 = ((67189606 : ℕ) : ZMod 83671337) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one_bound (by norm_num)

theorem cert_112804057 : Nat.Prime 112804057 := by
  refine lucas_primality 112804057 (13 : ZMod 112804057) ?_ (fun q hq hd => ?_)
  · rw [show 112804057 - 1 = 112804056 from by norm_num]
    reduce_mod_char
  · have e : 112804057 - 1 = [2 ^ 3, 3 ^ 3, 367 ^ 1, 1423 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (112804057 - 1) / 2 = 56402028 from by norm_num]
      have h2 : (13 : ZMod 112804057) ^ 56402028 = ((112804056 : ℕ) : ZMod 112804057) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one_bound (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (112804057 - 1) / 3 = 37601352 from by norm_num]
      have h2 : (13 : ZMod 112804057) ^ 37601352 = ((6775792 : ℕ) : ZMod 112804057) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one_bound (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (112804057 - 1) / 367 = 307368 from by norm_num]
      have h2 : (13 : ZMod 112804057) ^ 307368 = ((86348004 : ℕ) : ZMod 112804057) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one_bound (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (112804057 - 1) / 1423 = 79272 from by norm_num]
      have h2 : (13 : ZMod 112804057) ^ 79272 = ((36290905 : ℕ) : ZMod 112804057) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one_bound (by norm_num)

theorem cert_149076457 : Nat.Prime 149076457 := by
  refine lucas_primality 149076457 (5 : ZMod 149076457) ?_ (fun q hq hd => ?_)
  · rw [show 149076457 - 1 = 149076456 from by norm_num]
    reduce_mod_char
  · have e : 149076457 - 1 = [2 ^ 3, 3 ^ 1, 1093 ^ 1, 5683 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (149076457 - 1) / 2 = 74538228 from by norm_num]
      have h2 : (5 : ZMod 149076457) ^ 74538228 = ((149076456 : ℕ) : ZMod 149076457) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one_bound (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (149076457 - 1) / 3 = 49692152 from by norm_num]
      have h2 : (5 : ZMod 149076457) ^ 49692152 = ((101089095 : ℕ) : ZMod 149076457) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one_bound (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (149076457 - 1) / 1093 = 136392 from by norm_num]
      have h2 : (5 : ZMod 149076457) ^ 136392 = ((14589311 : ℕ) : ZMod 149076457) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one_bound (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (149076457 - 1) / 5683 = 26232 from by norm_num]
      have h2 : (5 : ZMod 149076457) ^ 26232 = ((55662729 : ℕ) : ZMod 149076457) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one_bound (by norm_num)

theorem cert_314468041 : Nat.Prime 314468041 := by
  refine lucas_primality 314468041 (19 : ZMod 314468041) ?_ (fun q hq hd => ?_)
  · rw [show 314468041 - 1 = 314468040 from by norm_num]
    reduce_mod_char
  · have e : 314468041 - 1 = [2 ^ 3, 3 ^ 1, 5 ^ 1, 17 ^ 1, 139 ^ 1, 1109 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (314468041 - 1) / 2 = 157234020 from by norm_num]
      have h2 : (19 : ZMod 314468041) ^ 157234020 = ((314468040 : ℕ) : ZMod 314468041) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one_bound (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (314468041 - 1) / 3 = 104822680 from by norm_num]
      have h2 : (19 : ZMod 314468041) ^ 104822680 = ((239013809 : ℕ) : ZMod 314468041) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one_bound (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (314468041 - 1) / 5 = 62893608 from by norm_num]
      have h2 : (19 : ZMod 314468041) ^ 62893608 = ((64026222 : ℕ) : ZMod 314468041) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one_bound (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (314468041 - 1) / 17 = 18498120 from by norm_num]
      have h2 : (19 : ZMod 314468041) ^ 18498120 = ((106444750 : ℕ) : ZMod 314468041) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one_bound (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (314468041 - 1) / 139 = 2262360 from by norm_num]
      have h2 : (19 : ZMod 314468041) ^ 2262360 = ((18455525 : ℕ) : ZMod 314468041) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one_bound (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (314468041 - 1) / 1109 = 283560 from by norm_num]
      have h2 : (19 : ZMod 314468041) ^ 283560 = ((150563841 : ℕ) : ZMod 314468041) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one_bound (by norm_num)

theorem cert_880060241 : Nat.Prime 880060241 := by
  refine lucas_primality 880060241 (3 : ZMod 880060241) ?_ (fun q hq hd => ?_)
  · rw [show 880060241 - 1 = 880060240 from by norm_num]
    reduce_mod_char
  · have e : 880060241 - 1 = [2 ^ 4, 5 ^ 1, 19 ^ 2, 31 ^ 1, 983 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (880060241 - 1) / 2 = 440030120 from by norm_num]
      have h2 : (3 : ZMod 880060241) ^ 440030120 = ((880060240 : ℕ) : ZMod 880060241) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one_bound (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (880060241 - 1) / 5 = 176012048 from by norm_num]
      have h2 : (3 : ZMod 880060241) ^ 176012048 = ((780714896 : ℕ) : ZMod 880060241) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one_bound (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (880060241 - 1) / 19 = 46318960 from by norm_num]
      have h2 : (3 : ZMod 880060241) ^ 46318960 = ((792825363 : ℕ) : ZMod 880060241) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one_bound (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (880060241 - 1) / 31 = 28389040 from by norm_num]
      have h2 : (3 : ZMod 880060241) ^ 28389040 = ((231910936 : ℕ) : ZMod 880060241) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one_bound (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (880060241 - 1) / 983 = 895280 from by norm_num]
      have h2 : (3 : ZMod 880060241) ^ 895280 = ((421390786 : ℕ) : ZMod 880060241) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one_bound (by norm_num)

theorem k_d419 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ 419 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g5867 : 5867 ∈ P := S2 5867 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((power_plus_one_dvd 419 5867 (by decide)).trans hd)
  have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
  have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
  have g163 : 163 ∈ P := S1 163 (by norm_num) (by norm_num) (hnz (by norm_num)) 5867 g5867 (by norm_num)
  have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 163 g163 (by norm_num)
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 41 g41 83 g83 (by norm_num) (by norm_num)) (by norm_num)

theorem k_d421 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ 421 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g4211 : 4211 ∈ P := S2 4211 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((power_plus_one_dvd 421 4211 (by decide)).trans hd)
  have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
  have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
  have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 4211 g4211 (by norm_num)
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 83 g83 (by norm_num) (by norm_num)) (by norm_num)

theorem k_d433 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ 433 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g2837017 : 2837017 ∈ P := S2 2837017 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((power_plus_one_dvd 433 2837017 (by decide)).trans hd)
  have g19979 : 19979 ∈ P := S1 19979 (by norm_num) (by norm_num) (hnz (by norm_num)) 2837017 g2837017 (by norm_num)
  have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 19979 g19979 (by norm_num)
  have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 37 g37 (by norm_num)
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 19979 g19979 (by norm_num) (by norm_num)) (by norm_num)

theorem k_d449 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ 449 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g4332851 : 4332851 ∈ P := S2 4332851 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((power_plus_one_dvd 449 4332851 (by decide)).trans hd)
  have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
  have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
  have g311 : 311 ∈ P := S1 311 (by norm_num) (by norm_num) (hnz (by norm_num)) 4332851 g4332851 (by norm_num)
  have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 311 g311 (by norm_num)
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 83 g83 (by norm_num) (by norm_num)) (by norm_num)

theorem k_d617 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ 617 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g4937 : 4937 ∈ P := S2 4937 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((power_plus_one_dvd 617 4937 (by decide)).trans hd)
  have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
  have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
  have g823 : 823 ∈ P := S1 823 (by norm_num) (by norm_num) (hnz (by norm_num)) 4937 g4937 (by norm_num)
  have g103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 823 g823 (by norm_num)
  have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 103 g103 (by norm_num)
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 83 g83 (by norm_num) (by norm_num)) (by norm_num)

theorem k_d631 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ 631 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g8309009 : 8309009 ∈ P := S2 8309009 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((power_plus_one_dvd 631 8309009 (by decide)).trans hd)
  have g2689 : 2689 ∈ P := S1 2689 (by norm_num) (by norm_num) (hnz (by norm_num)) 8309009 g8309009 (by norm_num)
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2689 g2689 8309009 g8309009 (by norm_num) (by norm_num)) (by norm_num)

theorem k_d751 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ 751 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g274867 : 274867 ∈ P := S2 274867 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((power_plus_one_dvd 751 274867 (by decide)).trans hd)
  have g6247 : 6247 ∈ P := S1 6247 (by norm_num) (by norm_num) (hnz (by norm_num)) 274867 g274867 (by norm_num)
  exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 6247 g6247 274867 g274867 (by norm_num) (by norm_num)) (by norm_num)

theorem k_d853 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ 853 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g2465171 : 2465171 ∈ P := S2 2465171 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((power_plus_one_dvd 853 2465171 (by decide)).trans hd)
  have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g68477 : 68477 ∈ P := S1 68477 (by norm_num) (by norm_num) (hnz (by norm_num)) 2465171 g2465171 (by norm_num)
  have g101 : 101 ∈ P := S1 101 (by norm_num) (by norm_num) (hnz (by norm_num)) 68477 g68477 (by norm_num)
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 101 g101 67 g67 (by norm_num) (by norm_num)) (by norm_num)

theorem k_d883 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ 883 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g294923 : 294923 ∈ P := S2 294923 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((power_plus_one_dvd 883 294923 (by decide)).trans hd)
  have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
  have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 83 g83 294923 g294923 (by norm_num) (by norm_num)) (by norm_num)

theorem k_d911 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ 911 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g830833 : 830833 ∈ P := S2 830833 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((power_plus_one_dvd 911 830833 (by decide)).trans hd)
  have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
  have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
  have g3271 : 3271 ∈ P := S1 3271 (by norm_num) (by norm_num) (hnz (by norm_num)) 830833 g830833 (by norm_num)
  have g409 : 409 ∈ P := S1 409 (by norm_num) (by norm_num) (hnz (by norm_num)) 3271 g3271 (by norm_num)
  have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 409 g409 (by norm_num)
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 41 g41 83 g83 (by norm_num) (by norm_num)) (by norm_num)

theorem k_d937 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ 937 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g1431737 : 1431737 ∈ P := S2 1431737 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((power_plus_one_dvd 937 1431737 (by decide)).trans hd)
  have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
  have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 83 g83 1431737 g1431737 (by norm_num) (by norm_num)) (by norm_num)

theorem k_d977 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ 977 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g7817 : 7817 ∈ P := S2 7817 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((power_plus_one_dvd 977 7817 (by decide)).trans hd)
  have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
  have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
  have g1303 : 1303 ∈ P := S1 1303 (by norm_num) (by norm_num) (hnz (by norm_num)) 7817 g7817 (by norm_num)
  have g163 : 163 ∈ P := S1 163 (by norm_num) (by norm_num) (hnz (by norm_num)) 1303 g1303 (by norm_num)
  have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 163 g163 (by norm_num)
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 41 g41 83 g83 (by norm_num) (by norm_num)) (by norm_num)

theorem k_d983 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ 983 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g880060241 : 880060241 ∈ P := S2 880060241 cert_880060241 (by norm_num) (hnz (by norm_num))
    ((power_plus_one_dvd 983 880060241 (by decide)).trans hd)
  have g97 : 97 ∈ P := S1 97 (by norm_num) (by norm_num) (hnz (by norm_num)) 880060241 g880060241 (by norm_num)
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 97 g97 (by norm_num)

theorem k_d997 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ 997 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g614153 : 614153 ∈ P := S2 614153 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((power_plus_one_dvd 997 614153 (by decide)).trans hd)
  have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
  have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
  have g102359 : 102359 ∈ P := S1 102359 (by norm_num) (by norm_num) (hnz (by norm_num)) 614153 g614153 (by norm_num)
  have g853 : 853 ∈ P := S1 853 (by norm_num) (by norm_num) (hnz (by norm_num)) 102359 g102359 (by norm_num)
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 83 g83 853 g853 (by norm_num) (by norm_num)) (by norm_num)

theorem k_d1009 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ 1009 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g962587 : 962587 ∈ P := S2 962587 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((power_plus_one_dvd 1009 962587 (by decide)).trans hd)
  have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 962587 g962587 (by norm_num)
  exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 131 g131 962587 g962587 (by norm_num) (by norm_num)) (by norm_num)

theorem k_d1013 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ 1013 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g2027 : 2027 ∈ P := S2 2027 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((power_plus_one_dvd 1013 2027 (by decide)).trans hd)
  exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 2027 g2027 (by norm_num)

theorem k_d1021 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ 1021 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g18379 : 18379 ∈ P := S2 18379 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((power_plus_one_dvd 1021 18379 (by decide)).trans hd)
  have g919 : 919 ∈ P := S1 919 (by norm_num) (by norm_num) (hnz (by norm_num)) 18379 g18379 (by norm_num)
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 919 g919 18379 g18379 (by norm_num) (by norm_num)) (by norm_num)

theorem k_d1039 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ 1039 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g155851 : 155851 ∈ P := S2 155851 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((power_plus_one_dvd 1039 155851 (by decide)).trans hd)
  have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
  have g829 : 829 ∈ P := S1 829 (by norm_num) (by norm_num) (hnz (by norm_num)) 155851 g155851 (by norm_num)
  exact absurd (S3 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 829 g829 331 g331 (by norm_num) (by norm_num)) (by norm_num)

theorem k_d1049 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ 1049 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g2099 : 2099 ∈ P := S2 2099 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((power_plus_one_dvd 1049 2099 (by decide)).trans hd)
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2099 g2099 (by norm_num)

theorem k_d1093 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ 1093 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g149076457 : 149076457 ∈ P := S2 149076457 cert_149076457 (by norm_num) (hnz (by norm_num))
    ((power_plus_one_dvd 1093 149076457 (by decide)).trans hd)
  have g2404459 : 2404459 ∈ P := S1 2404459 (by norm_num) (by norm_num) (hnz (by norm_num)) 149076457 g149076457 (by norm_num)
  have g120223 : 120223 ∈ P := S1 120223 (by norm_num) (by norm_num) (hnz (by norm_num)) 2404459 g2404459 (by norm_num)
  exact S6 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 120223 g120223 (by norm_num)

theorem k_d1097 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ 1097 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g1237417 : 1237417 ∈ P := S2 1237417 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((power_plus_one_dvd 1097 1237417 (by decide)).trans hd)
  have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
  have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 1237417 g1237417 83 g83 (by norm_num) (by norm_num)) (by norm_num)

theorem k_d1103 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ 1103 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g227219 : 227219 ∈ P := S2 227219 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((power_plus_one_dvd 1103 227219 (by decide)).trans hd)
  have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
  have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 227219 g227219 83 g83 (by norm_num) (by norm_num)) (by norm_num)

theorem k_d1109 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ 1109 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g314468041 : 314468041 ∈ P := S2 314468041 cert_314468041 (by norm_num) (hnz (by norm_num))
    ((power_plus_one_dvd 1109 314468041 (by decide)).trans hd)
  have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
  have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 314468041 g314468041 83 g83 (by norm_num) (by norm_num)) (by norm_num)

theorem k_d1151 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ 1151 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g9209 : 9209 ∈ P := S2 9209 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((power_plus_one_dvd 1151 9209 (by decide)).trans hd)
  have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
  have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
  have g307 : 307 ∈ P := S1 307 (by norm_num) (by norm_num) (hnz (by norm_num)) 9209 g9209 (by norm_num)
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 307 g307 83 g83 (by norm_num) (by norm_num)) (by norm_num)

theorem k_d1153 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ 1153 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g27673 : 27673 ∈ P := S2 27673 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((power_plus_one_dvd 1153 27673 (by decide)).trans hd)
  have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g101 : 101 ∈ P := S1 101 (by norm_num) (by norm_num) (hnz (by norm_num)) 27673 g27673 (by norm_num)
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 101 g101 67 g67 (by norm_num) (by norm_num)) (by norm_num)

theorem k_d1163 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ 1163 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g59301371 : 59301371 ∈ P := S2 59301371 cert_59301371 (by norm_num) (hnz (by norm_num))
    ((power_plus_one_dvd 1163 59301371 (by decide)).trans hd)
  have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 59301371 g59301371 67 g67 (by norm_num) (by norm_num)) (by norm_num)

theorem k_d1171 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ 1171 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g25763 : 25763 ∈ P := S2 25763 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((power_plus_one_dvd 1171 25763 (by decide)).trans hd)
  have g113 : 113 ∈ P := S1 113 (by norm_num) (by norm_num) (hnz (by norm_num)) 25763 g25763 (by norm_num)
  exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 113 g113 25763 g25763 (by norm_num) (by norm_num)) (by norm_num)

theorem k_d1181 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ 1181 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g59051 : 59051 ∈ P := S2 59051 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((power_plus_one_dvd 1181 59051 (by decide)).trans hd)
  have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
  have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 59051 g59051 83 g83 (by norm_num) (by norm_num)) (by norm_num)

theorem k_d1193 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ 1193 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g324497 : 324497 ∈ P := S2 324497 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((power_plus_one_dvd 1193 324497 (by decide)).trans hd)
  have g54083 : 54083 ∈ P := S1 54083 (by norm_num) (by norm_num) (hnz (by norm_num)) 324497 g324497 (by norm_num)
  have g4507 : 4507 ∈ P := S1 4507 (by norm_num) (by norm_num) (hnz (by norm_num)) 54083 g54083 (by norm_num)
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 4507 g4507 (by norm_num)

theorem k_d1223 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ 1223 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g594379 : 594379 ∈ P := S2 594379 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((power_plus_one_dvd 1223 594379 (by decide)).trans hd)
  have g113 : 113 ∈ P := S1 113 (by norm_num) (by norm_num) (hnz (by norm_num)) 594379 g594379 (by norm_num)
  have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 113 g113 (by norm_num)
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 594379 g594379 (by norm_num) (by norm_num)) (by norm_num)

theorem k_d1229 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ 1229 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g2459 : 2459 ∈ P := S2 2459 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((power_plus_one_dvd 1229 2459 (by decide)).trans hd)
  have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
  have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
  have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 2459 g2459 (by norm_num)
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 41 g41 83 g83 (by norm_num) (by norm_num)) (by norm_num)

theorem k_d1237 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ 1237 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g19793 : 19793 ∈ P := S2 19793 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((power_plus_one_dvd 1237 19793 (by decide)).trans hd)
  have g3299 : 3299 ∈ P := S1 3299 (by norm_num) (by norm_num) (hnz (by norm_num)) 19793 g19793 (by norm_num)
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 3299 g3299 (by norm_num)

theorem k_d1249 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ 1249 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g42467 : 42467 ∈ P := S2 42467 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((power_plus_one_dvd 1249 42467 (by decide)).trans hd)
  have g3539 : 3539 ∈ P := S1 3539 (by norm_num) (by norm_num) (hnz (by norm_num)) 42467 g42467 (by norm_num)
  have g59 : 59 ∈ P := S1 59 (by norm_num) (by norm_num) (hnz (by norm_num)) 3539 g3539 (by norm_num)
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 59 g59 3539 g3539 (by norm_num) (by norm_num)) (by norm_num)

theorem k_d1277 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ 1277 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g888793 : 888793 ∈ P := S2 888793 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((power_plus_one_dvd 1277 888793 (by decide)).trans hd)
  have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 67 g67 888793 g888793 (by norm_num) (by norm_num)) (by norm_num)

theorem k_d1279 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ 1279 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g3107971 : 3107971 ∈ P := S2 3107971 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((power_plus_one_dvd 1279 3107971 (by decide)).trans hd)
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 3107971 g3107971 (by norm_num)

theorem k_d1283 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ 1283 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g7699 : 7699 ∈ P := S2 7699 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((power_plus_one_dvd 1283 7699 (by decide)).trans hd)
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 7699 g7699 (by norm_num)

theorem k_d1289 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ 1289 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g30937 : 30937 ∈ P := S2 30937 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((power_plus_one_dvd 1289 30937 (by decide)).trans hd)
  have g499 : 499 ∈ P := S1 499 (by norm_num) (by norm_num) (hnz (by norm_num)) 30937 g30937 (by norm_num)
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 499 g499 (by norm_num)

theorem k_d1307 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ 1307 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g10457 : 10457 ∈ P := S2 10457 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((power_plus_one_dvd 1307 10457 (by decide)).trans hd)
  have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
  have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 83 g83 10457 g10457 (by norm_num) (by norm_num)) (by norm_num)

theorem k_d1319 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ 1319 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g11142913 : 11142913 ∈ P := S2 11142913 cert_11142913 (by norm_num) (hnz (by norm_num))
    ((power_plus_one_dvd 1319 11142913 (by decide)).trans hd)
  have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
  have g5571457 : 5571457 ∈ P := S1 5571457 (by norm_num) (by norm_num) (hnz (by norm_num)) 11142913 g11142913 (by norm_num)
  exact absurd (S3 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 5571457 g5571457 (by norm_num) (by norm_num)) (by norm_num)

theorem k_d1327 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ 1327 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g7963 : 7963 ∈ P := S2 7963 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((power_plus_one_dvd 1327 7963 (by decide)).trans hd)
  have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
  have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
  have g181 : 181 ∈ P := S1 181 (by norm_num) (by norm_num) (hnz (by norm_num)) 7963 g7963 (by norm_num)
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 83 g83 181 g181 (by norm_num) (by norm_num)) (by norm_num)

theorem k_d1361 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ 1361 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g10889 : 10889 ∈ P := S2 10889 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((power_plus_one_dvd 1361 10889 (by decide)).trans hd)
  exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 10889 g10889 (by norm_num)

theorem k_d1367 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ 1367 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g83671337 : 83671337 ∈ P := S2 83671337 cert_83671337 (by norm_num) (hnz (by norm_num))
    ((power_plus_one_dvd 1367 83671337 (by decide)).trans hd)
  have g13945223 : 13945223 ∈ P := S1 13945223 cert_13945223 (by norm_num) (hnz (by norm_num)) 83671337 g83671337 (by norm_num)
  have g241 : 241 ∈ P := S1 241 (by norm_num) (by norm_num) (hnz (by norm_num)) 13945223 g13945223 (by norm_num)
  exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 241 g241 (by norm_num)

theorem k_d1399 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ 1399 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g33577 : 33577 ∈ P := S2 33577 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((power_plus_one_dvd 1399 33577 (by decide)).trans hd)
  have g103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 33577 g33577 (by norm_num)
  have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 103 g103 (by norm_num)
  have g163 : 163 ∈ P := S1 163 (by norm_num) (by norm_num) (hnz (by norm_num)) 33577 g33577 (by norm_num)
  have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 163 g163 (by norm_num)
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 41 g41 (by norm_num) (by norm_num)) (by norm_num)

theorem k_d1423 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ 1423 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g112804057 : 112804057 ∈ P := S2 112804057 cert_112804057 (by norm_num) (hnz (by norm_num))
    ((power_plus_one_dvd 1423 112804057 (by decide)).trans hd)
  have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
  have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
  have g499133 : 499133 ∈ P := S1 499133 (by norm_num) (by norm_num) (hnz (by norm_num)) 112804057 g112804057 (by norm_num)
  have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 499133 g499133 (by norm_num)
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 41 g41 83 g83 (by norm_num) (by norm_num)) (by norm_num)

theorem k_d1427 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ 1427 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g693523 : 693523 ∈ P := S2 693523 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((power_plus_one_dvd 1427 693523 (by decide)).trans hd)
  have g5628089 : 5628089 ∈ P := S2 5628089 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((power_plus_one_dvd 1427 5628089 (by decide)).trans hd)
  exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 693523 g693523 5628089 g5628089 (by norm_num) (by norm_num)) (by norm_num)

theorem k_d1439 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ 1439 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g5640881 : 5640881 ∈ P := S2 5640881 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((power_plus_one_dvd 1439 5640881 (by decide)).trans hd)
  exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 5640881 g5640881 (by norm_num)

theorem extra_odd_sieve {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hm : m % 2 = 1) :
    ∀ d ∈ ([419, 421, 433, 449, 617, 631, 751, 853, 883, 911, 937, 977, 983, 997, 1009, 1013, 1021, 1039, 1049, 1093, 1097, 1103, 1109, 1151, 1153, 1163, 1171, 1181, 1193, 1223, 1229, 1237, 1249, 1277, 1279, 1283, 1289, 1307, 1319, 1327, 1361, 1367, 1399, 1423, 1427, 1439] : List ℕ), ¬ d ∣ m := by
  intro d hd hdvd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact k_d419 hP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hm (by norm_num) hdvd))
  · exact k_d421 hP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hm (by norm_num) hdvd))
  · exact k_d433 hP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hm (by norm_num) hdvd))
  · exact k_d449 hP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hm (by norm_num) hdvd))
  · exact k_d617 hP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hm (by norm_num) hdvd))
  · exact k_d631 hP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hm (by norm_num) hdvd))
  · exact k_d751 hP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hm (by norm_num) hdvd))
  · exact k_d853 hP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hm (by norm_num) hdvd))
  · exact k_d883 hP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hm (by norm_num) hdvd))
  · exact k_d911 hP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hm (by norm_num) hdvd))
  · exact k_d937 hP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hm (by norm_num) hdvd))
  · exact k_d977 hP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hm (by norm_num) hdvd))
  · exact k_d983 hP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hm (by norm_num) hdvd))
  · exact k_d997 hP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hm (by norm_num) hdvd))
  · exact k_d1009 hP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hm (by norm_num) hdvd))
  · exact k_d1013 hP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hm (by norm_num) hdvd))
  · exact k_d1021 hP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hm (by norm_num) hdvd))
  · exact k_d1039 hP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hm (by norm_num) hdvd))
  · exact k_d1049 hP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hm (by norm_num) hdvd))
  · exact k_d1093 hP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hm (by norm_num) hdvd))
  · exact k_d1097 hP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hm (by norm_num) hdvd))
  · exact k_d1103 hP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hm (by norm_num) hdvd))
  · exact k_d1109 hP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hm (by norm_num) hdvd))
  · exact k_d1151 hP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hm (by norm_num) hdvd))
  · exact k_d1153 hP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hm (by norm_num) hdvd))
  · exact k_d1163 hP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hm (by norm_num) hdvd))
  · exact k_d1171 hP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hm (by norm_num) hdvd))
  · exact k_d1181 hP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hm (by norm_num) hdvd))
  · exact k_d1193 hP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hm (by norm_num) hdvd))
  · exact k_d1223 hP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hm (by norm_num) hdvd))
  · exact k_d1229 hP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hm (by norm_num) hdvd))
  · exact k_d1237 hP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hm (by norm_num) hdvd))
  · exact k_d1249 hP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hm (by norm_num) hdvd))
  · exact k_d1277 hP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hm (by norm_num) hdvd))
  · exact k_d1279 hP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hm (by norm_num) hdvd))
  · exact k_d1283 hP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hm (by norm_num) hdvd))
  · exact k_d1289 hP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hm (by norm_num) hdvd))
  · exact k_d1307 hP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hm (by norm_num) hdvd))
  · exact k_d1319 hP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hm (by norm_num) hdvd))
  · exact k_d1327 hP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hm (by norm_num) hdvd))
  · exact k_d1361 hP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hm (by norm_num) hdvd))
  · exact k_d1367 hP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hm (by norm_num) hdvd))
  · exact k_d1399 hP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hm (by norm_num) hdvd))
  · exact k_d1423 hP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hm (by norm_num) hdvd))
  · exact k_d1427 hP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hm (by norm_num) hdvd))
  · exact k_d1439 hP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hm (by norm_num) hdvd))

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩
  refine ⟨max A1 A2, fun n h hiff he hodd h262 hs1 hcnt hs2 n3 n5 n7 n11 n13 => ?_⟩
  have hn0 : n ≠ 0 := h.2.ne'
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he' =>
      hr3 ((hiff r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he'⟩)
    omega
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  have ha : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  obtain ⟨hP, E⟩ := kernel_balance_one h h3pf (by norm_num) hs
  rw [he, ha] at E
  have hextra := extra_odd_sieve hP E hodd
  have hsurv : ∀ q, q.Prime → q ∣ padicValNat 2 n → q ≤ 1450 →
      q ∈ ([409, 503, 613, 619, 701, 739, 811, 827, 863, 953, 1019, 1031, 1033, 1051, 1061, 1063, 1069, 1087, 1091, 1117, 1123, 1129, 1187, 1201, 1213, 1217, 1231, 1259, 1291, 1297, 1301, 1303, 1321, 1373, 1381, 1409, 1429, 1433, 1447] : List ℕ) := by
    intro q hqp hqd hqle
    have hqodd : q % 2 = 1 := by
      have := hqp.eq_two_or_odd
      rcases this with rfl | h'
      · omega
      · exact h'
    have hlt : q / 2 < 725 := by omega
    have hqeq : 2 * (q / 2) + 1 = q := by omega
    have hmem := odd_sieve_1450 ⟨q / 2, hlt⟩ (fun p hp => by
      rw [hqeq]
      by_cases hqp' : q = p
      · exact Or.inl hqp'
      · right; intro hm
        have hpd : p ∣ q := Nat.dvd_of_mod_eq_zero hm
        have hp2 : 2 ≤ p := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          omega
        rcases hqp.eq_one_or_self_of_dvd p hpd with rfl | rfl <;> omega)
    rw [hqeq] at hmem
    rcases hmem with h1' | hsmall | ⟨h400, hnot⟩ | hprev | hnew | hok
    · exact absurd h1' hqp.ne_one
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hsmall
      rcases hsmall with rfl | rfl | rfl | rfl | rfl <;> contradiction
    · exfalso
      apply hs1 q hqp.one_le h400
      · simp only [Finset.mem_insert, Finset.mem_singleton]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hnot
        exact hnot
      · exact odd_mul_of_dvd_odd hodd hqodd hqd
    · exfalso
      apply hs2 q
      · simp only [Finset.mem_insert, Finset.mem_singleton]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hprev
        exact hprev
      · exact odd_mul_of_dvd_odd hodd hqodd hqd
    · exact absurd hqd (hextra q hnew)
    · exact hok
  have hq409 : ∀ q, q.Prime → q ∣ padicValNat 2 n → 409 ≤ q := by
    intro q hqp hqd
    by_cases hle : q ≤ 1450
    · exact surv_1450_ge_409 q (hsurv q hqp hqd hle)
    · omega
  by_cases hp : Nat.Prime (padicValNat 2 n)
  · have h409 : 409 ≤ padicValNat 2 n := hq409 (padicValNat 2 n) hp (dvd_refl _)
    have hsurv' : padicValNat 2 n ≤ 1450 → padicValNat 2 n ∈ ([409, 503, 613, 619, 701, 739, 811, 827, 863, 953, 1019, 1031, 1033, 1051, 1061, 1063, 1069, 1087, 1091, 1117, 1123, 1129, 1187, 1201, 1213, 1217, 1231, 1259, 1291, 1297, 1301, 1303, 1321, 1373, 1381, 1409, 1429, 1433, 1447] : List ℕ) :=
      fun hle => hsurv (padicValNat 2 n) hp (dvd_refl _) hle
    exact (h1 n h hiff he hp h409 hsurv' hcnt).trans (le_max_left _ _)
  · have hcomp_ge : 409 ^ 2 ≤ padicValNat 2 n := by
      set a := padicValNat 2 n
      set p := a.minFac
      have hp_prime : p.Prime := Nat.minFac_prime (by omega)
      have hp_dvd : p ∣ a := Nat.minFac_dvd a
      have hp_ne : p ≠ a := fun heq => hp (heq ▸ hp_prime)
      have hm_gt1 : 1 < a / p := by
        rcases Nat.eq_zero_or_pos (a / p) with h0 | hpos
        · have := Nat.mul_div_cancel' hp_dvd; rw [h0] at this; omega
        · have h1m : a / p ≠ 1 := by
            intro heq1
            have := Nat.mul_div_cancel' hp_dvd
            rw [heq1, mul_one] at this
            exact hp_ne this
          omega
      set m := a / p
      set q := m.minFac
      have hq_prime : q.Prime := Nat.minFac_prime (by omega)
      have hq_dvd_m : q ∣ m := Nat.minFac_dvd m
      have hq_dvd : q ∣ a := hq_dvd_m.trans ⟨p, by rw [mul_comm, Nat.mul_div_cancel' hp_dvd]⟩
      have hp409 : 409 ≤ p := hq409 p hp_prime hp_dvd
      have hq409' : 409 ≤ q := hq409 q hq_prime hq_dvd
      have hqm : q ≤ m := Nat.le_of_dvd (by omega) hq_dvd_m
      calc 409 ^ 2 = 409 * 409 := by ring
        _ ≤ p * m := Nat.mul_le_mul hp409 (hq409'.trans hqm)
        _ = a := Nat.mul_div_cancel' hp_dvd
    exact (h2 n h hiff he hodd hp hcomp_ge hq409 hsurv hcnt).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
