import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R1.H4.R1
-- Unconditional mod-9 LTE dichotomy from 3 in S plus exact 2-adic split of 6 <= t
-- (t = 6 with p >= 1409 via ¬ 641 | (3^64+1)/2; t = 7 forcing 257 | n via 257 | 1+3^128;
--  t >= 8 forcing p % 1536 = 1025 and 11777 <= p).

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1

open Erdos1052H1H2H2R1 (factor_dvd_n)

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card → 3 ∈ S →
    (∀ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ), n.factorization 3 % (2 * d) ≠ d) →
    (5 ∈ S → ∀ dL ∈ ([(6, [13, 601, 7]), (10, [13, 41, 7]), (14, [234750601, 5953, 13]),
      (20, [241, 11]), (26, [13]),
      (28, [59509429687890001, 29754714843945001, 83, 7679233, 769, 7]),
      (34, [13, 1973, 7])] : List (ℕ × List ℕ)),
      n.factorization 5 % (2 * dL.1) = dL.1 → ∃ c ∈ dL.2, c ∈ S) →
    (7 ∈ S → ∀ dL ∈ ([(2, [5]), (19, [351121, 419]), (32, [7699649, 5]), (37, [149, 5])] : List (ℕ × List ℕ)),
      n.factorization 7 % (2 * dL.1) = dL.1 → ∃ c ∈ dL.2, c ∈ S) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    ((padicValNat 2 n % 6 = 3 ∧ 9 ∣ 2 ^ padicValNat 2 n + 1) ∨
      (padicValNat 2 n % 6 ≠ 3 ∧ ¬ 9 ∣ 2 ^ padicValNat 2 n + 1 ∧
        ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ 3 ∧ q % 3 = 2 ∧ n.factorization q % 2 = 1)) →
    (∃ u p : ℕ, Odd u ∧ n.factorization 3 = 64 * u ∧ n.factorization 3 % 128 = 64 ∧
      p.Prime ∧ p ∣ n ∧ p % 3 = 2 ∧ p % 768 = 641 ∧ 1409 ≤ p ∧
      p ∣ (3 ^ 64 + 1) / 2 ∧ orderOf (3 : ZMod p) = 128 ∧
      128 ∣ p - 1 ∧ ¬ 256 ∣ p - 1) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card → 3 ∈ S →
    (∀ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ), n.factorization 3 % (2 * d) ≠ d) →
    (5 ∈ S → ∀ dL ∈ ([(6, [13, 601, 7]), (10, [13, 41, 7]), (14, [234750601, 5953, 13]),
      (20, [241, 11]), (26, [13]),
      (28, [59509429687890001, 29754714843945001, 83, 7679233, 769, 7]),
      (34, [13, 1973, 7])] : List (ℕ × List ℕ)),
      n.factorization 5 % (2 * dL.1) = dL.1 → ∃ c ∈ dL.2, c ∈ S) →
    (7 ∈ S → ∀ dL ∈ ([(2, [5]), (19, [351121, 419]), (32, [7699649, 5]), (37, [149, 5])] : List (ℕ × List ℕ)),
      n.factorization 7 % (2 * dL.1) = dL.1 → ∃ c ∈ dL.2, c ∈ S) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    ((padicValNat 2 n % 6 = 3 ∧ 9 ∣ 2 ^ padicValNat 2 n + 1) ∨
      (padicValNat 2 n % 6 ≠ 3 ∧ ¬ 9 ∣ 2 ^ padicValNat 2 n + 1 ∧
        ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ 3 ∧ q % 3 = 2 ∧ n.factorization q % 2 = 1)) →
    (∃ u p : ℕ, Odd u ∧ n.factorization 3 = 128 * u ∧ n.factorization 3 % 256 = 128 ∧
      p.Prime ∧ p ∣ n ∧ p % 3 = 2 ∧ p % 1536 = 257 ∧ 257 ≤ p ∧ 257 ∣ n ∧
      p ∣ (3 ^ 128 + 1) / 2 ∧ orderOf (3 : ZMod p) = 256 ∧
      256 ∣ p - 1 ∧ ¬ 512 ∣ p - 1) →
    padicValNat 2 n ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card → 3 ∈ S →
    (∀ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ), n.factorization 3 % (2 * d) ≠ d) →
    (5 ∈ S → ∀ dL ∈ ([(6, [13, 601, 7]), (10, [13, 41, 7]), (14, [234750601, 5953, 13]),
      (20, [241, 11]), (26, [13]),
      (28, [59509429687890001, 29754714843945001, 83, 7679233, 769, 7]),
      (34, [13, 1973, 7])] : List (ℕ × List ℕ)),
      n.factorization 5 % (2 * dL.1) = dL.1 → ∃ c ∈ dL.2, c ∈ S) →
    (7 ∈ S → ∀ dL ∈ ([(2, [5]), (19, [351121, 419]), (32, [7699649, 5]), (37, [149, 5])] : List (ℕ × List ℕ)),
      n.factorization 7 % (2 * dL.1) = dL.1 → ∃ c ∈ dL.2, c ∈ S) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    ((padicValNat 2 n % 6 = 3 ∧ 9 ∣ 2 ^ padicValNat 2 n + 1) ∨
      (padicValNat 2 n % 6 ≠ 3 ∧ ¬ 9 ∣ 2 ^ padicValNat 2 n + 1 ∧
        ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ 3 ∧ q % 3 = 2 ∧ n.factorization q % 2 = 1)) →
    (∃ t u p : ℕ, 8 ≤ t ∧ Odd u ∧ n.factorization 3 = 2 ^ t * u ∧ 256 ∣ n.factorization 3 ∧
      p.Prime ∧ p ∣ n ∧ p % 3 = 2 ∧ p % 1536 = 1025 ∧ 11777 ≤ p ∧
      p ∣ (3 ^ (2 ^ t) + 1) / 2 ∧ orderOf (3 : ZMod p) = 2 ^ (t + 1) ∧
      2 ^ (t + 1) ∣ p - 1 ∧ ¬ 2 ^ (t + 2) ∣ p - 1) →
    padicValNat 2 n ≤ A

theorem pow2_zmod9_mod (a : ℕ) :
    ((2 : ZMod 9) ^ a) = (2 : ZMod 9) ^ (a % 6) := by
  have h6 : (2 : ZMod 9) ^ 6 = 1 := by decide
  conv_lhs => rw [← Nat.div_add_mod a 6, pow_add, pow_mul, h6, one_pow, one_mul]

theorem dvd9_iff_mod6 (a : ℕ) : 9 ∣ 2 ^ a + 1 ↔ a % 6 = 3 := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [pow2_zmod9_mod a]
  have hc : a % 6 = 0 ∨ a % 6 = 1 ∨ a % 6 = 2 ∨ a % 6 = 3 ∨ a % 6 = 4 ∨ a % 6 = 5 := by omega
  rcases hc with h | h | h | h | h | h <;> rw [h] <;> decide

theorem three_dvd_one_add_pow_imp {q e : ℕ} (hq : q.Prime) (hq3 : q ≠ 3) (h : 3 ∣ 1 + q ^ e) :
    q % 3 = 2 ∧ e % 2 = 1 := by
  have hq0 : ¬ 3 ∣ q := fun h3q => hq3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp h3q).symm
  have hz : 1 + (q : ZMod 3) ^ e = 0 := by
    have h0 := (ZMod.natCast_eq_zero_iff _ 3).mpr h
    push_cast at h0
    exact h0
  have hm : q % 3 = 1 ∨ q % 3 = 2 := by omega
  rcases hm with h1 | h2
  · have hqz : (q : ZMod 3) = 1 := by
      have : ((q : ℕ) : ZMod 3) = ((1 : ℕ) : ZMod 3) := (ZMod.natCast_eq_natCast_iff' q 1 3).mpr (by omega)
      simpa using this
    rw [hqz, one_pow] at hz
    exfalso
    exact (by decide : (1 + 1 : ZMod 3) ≠ 0) hz
  · refine ⟨h2, ?_⟩
    by_contra he
    have he2 : e % 2 = 0 := by omega
    obtain ⟨m, hm⟩ : ∃ m, e = 2 * m := ⟨e / 2, by omega⟩
    have hqz : (q : ZMod 3) = 2 := by
      have : ((q : ℕ) : ZMod 3) = ((2 : ℕ) : ZMod 3) := (ZMod.natCast_eq_natCast_iff' q 2 3).mpr (by omega)
      simpa using this
    rw [hqz, hm, pow_mul] at hz
    have h4 : (2 : ZMod 3) ^ 2 = 1 := by decide
    rw [h4, one_pow] at hz
    exact (by decide : (1 + 1 : ZMod 3) ≠ 0) hz

theorem zmod_sq {p : ℕ} {a b c : ZMod p} {k k2 : ℕ} (hk : 2 * k = k2) (h1 : a ^ k = b) (h2 : b * b = c) :
    a ^ k2 = c := by
  rw [← hk, mul_comm, pow_mul, h1, sq, h2]

theorem not_dvd_641_three64 : ¬ 641 ∣ (3 ^ 64 + 1) / 2 := by
  have h1 : (3 : ZMod 641) ^ 1 = 3 := by reduce_mod_char
  have h2 : (3 : ZMod 641) ^ 2 = 9 := zmod_sq rfl h1 (by reduce_mod_char)
  have h4 : (3 : ZMod 641) ^ 4 = 81 := zmod_sq rfl h2 (by reduce_mod_char)
  have h8 : (3 : ZMod 641) ^ 8 = 151 := zmod_sq rfl h4 (by reduce_mod_char)
  have h16 : (3 : ZMod 641) ^ 16 = 366 := zmod_sq rfl h8 (by reduce_mod_char)
  have h32 : (3 : ZMod 641) ^ 32 = 628 := zmod_sq rfl h16 (by reduce_mod_char)
  have h64 : (3 : ZMod 641) ^ 64 = 169 := zmod_sq rfl h32 (by reduce_mod_char)
  have hnot : ¬ 641 ∣ 3 ^ 64 + 1 := by
    intro hd
    have hz := (ZMod.natCast_eq_zero_iff (3 ^ 64 + 1) 641).mpr hd
    rw [Nat.cast_add, Nat.cast_pow, Nat.cast_one, show ((3 : ℕ) : ZMod 641) = 3 by rfl, h64] at hz
    exact (by decide : (169 + 1 : ZMod 641) ≠ 0) hz
  have h3odd : Odd (3 ^ 64) := (by decide : Odd 3).pow
  obtain ⟨m, hm⟩ := h3odd
  have h2dvd : 2 ∣ 3 ^ 64 + 1 := ⟨m + 1, by omega⟩
  exact fun h => hnot (h.trans (Nat.div_dvd_of_dvd h2dvd))

theorem dvd_257_three128 : 257 ∣ 1 + 3 ^ 128 := by
  have h1 : (3 : ZMod 257) ^ 1 = 3 := by reduce_mod_char
  have h2 : (3 : ZMod 257) ^ 2 = 9 := zmod_sq rfl h1 (by reduce_mod_char)
  have h4 : (3 : ZMod 257) ^ 4 = 81 := zmod_sq rfl h2 (by reduce_mod_char)
  have h8 : (3 : ZMod 257) ^ 8 = 136 := zmod_sq rfl h4 (by reduce_mod_char)
  have h16 : (3 : ZMod 257) ^ 16 = 249 := zmod_sq rfl h8 (by reduce_mod_char)
  have h32 : (3 : ZMod 257) ^ 32 = 64 := zmod_sq rfl h16 (by reduce_mod_char)
  have h64 : (3 : ZMod 257) ^ 64 = 241 := zmod_sq rfl h32 (by reduce_mod_char)
  have h128 : (3 : ZMod 257) ^ 128 = 256 := zmod_sq rfl h64 (by reduce_mod_char)
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one, Nat.cast_pow,
    show ((3 : ℕ) : ZMod 257) = 3 by rfl, h128]
  reduce_mod_char

theorem ge_11777_of_mod_1536 {p : ℕ} (hp : p.Prime) (hmod : p % 1536 = 1025) : 11777 ≤ p := by
  by_contra hlt
  have hq : p / 1536 < 7 := by omega
  have hpeq : p = 1536 * (p / 1536) + 1025 := by omega
  set j := p / 1536
  interval_cases j <;> rw [hpeq] at hp
  · have := (hp.eq_one_or_self_of_dvd 5 ⟨205, by norm_num⟩); omega
  · have := (hp.eq_one_or_self_of_dvd 13 ⟨197, by norm_num⟩); omega
  · have := (hp.eq_one_or_self_of_dvd 17 ⟨241, by norm_num⟩); omega
  · have := (hp.eq_one_or_self_of_dvd 43 ⟨131, by norm_num⟩); omega
  · have := (hp.eq_one_or_self_of_dvd 67 ⟨107, by norm_num⟩); omega
  · have := (hp.eq_one_or_self_of_dvd 5 ⟨1741, by norm_num⟩); omega
  · have := (hp.eq_one_or_self_of_dvd 7 ⟨1463, by norm_num⟩); omega

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H4 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩ ⟨A3, hA3⟩
  refine ⟨max A1 (max A2 A3), fun n hn S hS hcard h3S hforb h5S h7S hwit hsrc => ?_⟩
  have h3n : 3 ∣ n := (dvd_pow_self 3 (by decide : 2 ≠ 0)).trans ((hS 3).mp h3S).2.2
  have h3src : (padicValNat 2 n % 6 = 3 ∧ 9 ∣ 2 ^ padicValNat 2 n + 1) ∨
      (padicValNat 2 n % 6 ≠ 3 ∧ ¬ 9 ∣ 2 ^ padicValNat 2 n + 1 ∧
        ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ 3 ∧ q % 3 = 2 ∧ n.factorization q % 2 = 1) := by
    by_cases h9 : 9 ∣ 2 ^ padicValNat 2 n + 1
    · exact Or.inl ⟨(dvd9_iff_mod6 _).mp h9, h9⟩
    · refine Or.inr ⟨fun h6 => h9 ((dvd9_iff_mod6 _).mpr h6), h9, ?_⟩
      rcases hsrc 3 h3S with hsq | ⟨q, hqpf, hq2, hq3, h3q⟩
      · exact absurd (by rwa [show (3 : ℕ) ^ 2 = 9 by norm_num] at hsq) h9
      · obtain ⟨hqm, hqm2⟩ := three_dvd_one_add_pow_imp (Nat.prime_of_mem_primeFactors hqpf) hq3 h3q
        exact ⟨q, hqpf, hq2, hq3, hqm, hqm2⟩
  rcases hwit with ⟨t, u, p, ht, hu, hfac3, h64, hp, hpn, hp3, hp384, hp257, hpdvd, hord, hd1, hnd2⟩
  by_cases ht6 : t = 6
  · subst ht6
    obtain ⟨j, rfl⟩ := hu
    have hfac64 : n.factorization 3 = 64 * (2 * j + 1) := by simpa using hfac3
    have hmod128 : n.factorization 3 % 128 = 64 := by
      rw [hfac64, show 64 * (2 * j + 1) = 128 * j + 64 by ring, Nat.mul_add_mod]
    have hp256 : p % 256 = 129 := by
      have hd128 : 128 ∣ p - 1 := by simpa using hd1
      have hnd256 : ¬ 256 ∣ p - 1 := by simpa using hnd2
      have h1 := hp.one_lt
      omega
    have hp768 : p % 768 = 641 := by omega
    have hpdvd64 : p ∣ (3 ^ 64 + 1) / 2 := by simpa using hpdvd
    have hpne641 : p ≠ 641 := fun h => by subst h; exact not_dvd_641_three64 hpdvd64
    have hp1409 : 1409 ≤ p := by omega
    exact (hA1 n hn S hS hcard h3S hforb h5S h7S hsrc h3src
      ⟨2 * j + 1, p, ⟨j, rfl⟩, hfac64, hmod128, hp, hpn, hp3, hp768, hp1409, hpdvd64,
        by simpa using hord, by simpa using hd1, by simpa using hnd2⟩).trans (le_max_left _ _)
  · by_cases ht7 : t = 7
    · subst ht7
      obtain ⟨j, rfl⟩ := hu
      have hfac128 : n.factorization 3 = 128 * (2 * j + 1) := by simpa using hfac3
      have hmod256 : n.factorization 3 % 256 = 128 := by
        rw [hfac128, show 128 * (2 * j + 1) = 256 * j + 128 by ring, Nat.mul_add_mod]
      have hp512 : p % 512 = 257 := by
        have hd256 : 256 ∣ p - 1 := by simpa using hd1
        have hnd512 : ¬ 512 ∣ p - 1 := by simpa using hnd2
        have h1 := hp.one_lt
        omega
      have hp1536 : p % 1536 = 257 := by omega
      have h257n : 257 ∣ n := factor_dvd_n hn (by norm_num) h3n (by norm_num) (by norm_num) hmod256 dvd_257_three128
      exact (hA2 n hn S hS hcard h3S hforb h5S h7S hsrc h3src
        ⟨2 * j + 1, p, ⟨j, rfl⟩, hfac128, hmod256, hp, hpn, hp3, hp1536, hp257, h257n,
          by simpa using hpdvd, by simpa using hord, by simpa using hd1, by simpa using hnd2⟩).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    · have ht8 : 8 ≤ t := by omega
      have h256_dvd_2t : 256 ∣ 2 ^ t := (show (256 : ℕ) = 2 ^ 8 by norm_num) ▸ pow_dvd_pow 2 ht8
      have h256_fac3 : 256 ∣ n.factorization 3 := by
        rw [hfac3]; exact h256_dvd_2t.trans (dvd_mul_right _ _)
      have h512_dvd_2t1 : 512 ∣ 2 ^ (t + 1) := (show (512 : ℕ) = 2 ^ 9 by norm_num) ▸ pow_dvd_pow 2 (by omega)
      have h512 : 512 ∣ p - 1 := h512_dvd_2t1.trans hd1
      have hp1 := hp.one_lt
      have hp512 : p % 512 = 1 := by omega
      have hp1536 : p % 1536 = 1025 := by omega
      have hp11777 : 11777 ≤ p := ge_11777_of_mod_1536 hp hp1536
      exact (hA3 n hn S hS hcard h3S hforb h5S h7S hsrc h3src
        ⟨t, u, p, ht8, hu, hfac3, h256_fac3, hp, hpn, hp3, hp1536, hp11777,
          hpdvd, hord, hd1, hnd2⟩).trans ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1
