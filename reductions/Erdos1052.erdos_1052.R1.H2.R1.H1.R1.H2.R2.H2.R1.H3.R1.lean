import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2_H2_R1

/-!
# Reduction of H3 of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R2.H2.R1

Splits H3 (`5 | n`, `(a % 8 = 4 ∧ z = 17) ∨ (a % 16 = 8 ∧ z = 257)`, `64 | e`, `(3, 5, 7) | n`)
into two strengthened hypotheses H1 (`z = 17`) and H2 (`z = 257`), proving unconditionally in `main`:
1. Universal `2 mod 3` exclusion: since `5 ∈ P` supplies `3 ∣ 5 + 1`, no other simple prime
   `p ∈ P \ {5}` satisfies `p % 3 = 2`.
2. Unitary abundance exclusion under `13 ∣ n`: since `3, 5, 7, 13 ∈ P` already give
   `(4/3)(6/5)(8/7)(14/13) = 128/65`, any additional simple prime `p ∈ P` must satisfy `64 < p`.
3. For `z = 17, a % 8 = 4` (H1):
   - Lifts `64 | e` to `256 | e` via `769 ∣ 1 + 17^64` (`11 ∣ 770`) and `3329 ∣ 1 + 17^128`.
   - Eliminates odd prime divisors `r ∈ {3, 5, 7, 11, 13, 17, 19, 29, 41}` of `a / 4` via
     verified successor chains and `2 mod 3` / square collisions, forcing `92 ≤ a` (for `a > 4`).
4. For `z = 257, a % 16 = 8` (H2):
   - Lifts `64 | e` to `1024 | e` via `769 ∣ 1 + 257^64`, `7681 ∣ 1 + 257^128`,
     `25601 ∣ 1 + 257^256`, and `40961 ∣ 1 + 257^512`.
   - Eliminates odd prime divisors `r ∈ {3, 5, 7, 11, 19, 29, 31, 37, 43}` of `a / 8` via
     verified successor chains and `2 mod 3` / square collisions, forcing `104 ≤ a` (for `a > 8`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2_H2_R1_H3_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one
  prime_dvd_prime_pow one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2_H2_R1 (tpd pow_mod_lsb_eq pratt_chunk_all_prime)
open scoped BigOperators

-- H1: z = 17, a % 8 = 4, 256 | e, 92 <= a, (3, 5, 7) | n, odd prime exclusions on a/4,
--     universal 2-mod-3 exclusion on simple primes != 5, and 13 | n small-prime exclusion.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    padicValNat 2 n % 8 = 4 →
    92 ≤ padicValNat 2 n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    n.factorization 17 % 256 = 0 →
    3 ∣ n → 5 ∣ n → 7 ∣ n →
    (∀ r ∈ ({3, 5, 7, 11, 13, 17, 19, 29, 41} : Finset ℕ),
      padicValNat 2 n % (8 * r) ≠ 4 * r) →
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 5 → p ≠ 17 → p ∣ n → p % 3 ≠ 2) →
    (13 ∣ n → ∀ p : ℕ, p.Prime → p ∣ n → p < 64 → p ∈ ({2, 3, 5, 7, 13, 17} : Finset ℕ)) →
    (∀ d w : ℕ, 0 < d → Odd w → n.factorization 17 = d * w →
      Nat.Coprime w (1 + 17 ^ d) ∧ ∀ b : ℕ, b ∣ 2 ^ (n.factorization 2) + 1 → ∀ F : Finset ℕ,
      (∀ p ∈ F, (∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ 17 ∧ r ∣ (b * (1 + 17 ^ d)) ∧
        Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ y ≠ 2 ∧ y ≠ 17 ∧ y ∣ x + 1) r p)) →
      ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 17 → ¬ q * q ∣ b * (1 + 17 ^ d) * ∏ p ∈ F, (p + 1)) →
    padicValNat 2 n ≤ A

-- H2: z = 257, a % 16 = 8, 1024 | e, 104 <= a, (3, 5, 7) | n, odd prime exclusions on a/8,
--     universal 2-mod-3 exclusion on simple primes != 5, and 13 | n small-prime exclusion.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    padicValNat 2 n % 16 = 8 →
    104 ≤ padicValNat 2 n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) →
    n.factorization 257 % 1024 = 0 →
    3 ∣ n → 5 ∣ n → 7 ∣ n →
    (∀ r ∈ ({3, 5, 7, 11, 19, 29, 31, 37, 43} : Finset ℕ),
      padicValNat 2 n % (16 * r) ≠ 8 * r) →
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 5 → p ≠ 257 → p ∣ n → p % 3 ≠ 2) →
    (13 ∣ n → ∀ p : ℕ, p.Prime → p ∣ n → p < 64 → p ∈ ({2, 3, 5, 7, 13} : Finset ℕ)) →
    (∀ d w : ℕ, 0 < d → Odd w → n.factorization 257 = d * w →
      Nat.Coprime w (1 + 257 ^ d) ∧ ∀ b : ℕ, b ∣ 2 ^ (n.factorization 2) + 1 → ∀ F : Finset ℕ,
      (∀ p ∈ F, (∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ 257 ∧ r ∣ (b * (1 + 257 ^ d)) ∧
        Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ y ≠ 2 ∧ y ≠ 257 ∧ y ∣ x + 1) r p)) →
      ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → ¬ q * q ∣ b * (1 + 257 ^ d) * ∏ p ∈ F, (p + 1)) →
    padicValNat 2 n ≤ A

set_option maxRecDepth 16384 in
theorem certPrimes_all_prime :
    ∀ p ∈ ([3329, 4129, 5153, 6841, 7681, 8929, 13121, 13681, 25601, 27361, 30841,
            40961, 59393, 61681, 65537, 80513, 114577, 229153, 354689, 858001,
            15790321, 2139127681, 4278255361] : List ℕ), p.Prime := by
  let xs : List (ℕ × ℕ × List (ℕ × ℕ)) :=
    [ (3329, 3, [(2, 8), (13, 1)]),
      (4129, 13, [(2, 5), (3, 1), (43, 1)]),
      (5153, 5, [(2, 5), (7, 1), (23, 1)]),
      (6841, 22, [(2, 3), (3, 2), (5, 1), (19, 1)]),
      (7681, 17, [(2, 9), (3, 1), (5, 1)]),
      (8929, 11, [(2, 5), (3, 2), (31, 1)]),
      (13121, 7, [(2, 6), (5, 1), (41, 1)]),
      (13681, 22, [(2, 4), (3, 2), (5, 1), (19, 1)]),
      (25601, 3, [(2, 10), (5, 2)]),
      (27361, 7, [(2, 5), (3, 2), (5, 1), (19, 1)]),
      (30841, 7, [(2, 3), (3, 1), (5, 1), (257, 1)]),
      (40961, 3, [(2, 13), (5, 1)]),
      (59393, 5, [(2, 11), (29, 1)]),
      (61681, 29, [(2, 4), (3, 1), (5, 1), (257, 1)]),
      (65537, 3, [(2, 16)]),
      (80513, 3, [(2, 7), (17, 1), (37, 1)]),
      (114577, 15, [(2, 4), (3, 1), (7, 1), (11, 1), (31, 1)]),
      (229153, 15, [(2, 5), (3, 1), (7, 1), (11, 1), (31, 1)]),
      (354689, 3, [(2, 7), (17, 1), (163, 1)]),
      (858001, 17, [(2, 4), (3, 1), (5, 3), (11, 1), (13, 1)]),
      (15790321, 19, [(2, 4), (3, 2), (5, 1), (7, 1), (13, 1), (241, 1)]),
      (2139127681, 14, [(2, 7), (3, 1), (5, 1), (17, 1), (65537, 1)]),
      (4278255361, 23, [(2, 8), (3, 1), (5, 1), (17, 1), (65537, 1)]) ]
  have h := pratt_chunk_all_prime xs [] (by simp) (by decide)
  simpa [xs] using h

theorem prime_of_mem_cert {p : ℕ}
    (hp : p ∈ ([3329, 4129, 5153, 6841, 7681, 8929, 13121, 13681, 25601, 27361, 30841,
                40961, 59393, 61681, 65537, 80513, 114577, 229153, 354689, 858001,
                15790321, 2139127681, 4278255361] : List ℕ)) : p.Prime :=
  certPrimes_all_prime p hp

theorem dvd_one_add_pow_of_lsb {p a e : ℕ} (hp : 1 < p)
    (hdone : ((List.replicate 16 ()).foldl
      (fun (s : ℕ × ℕ × ℕ) _ =>
        if s.2.2 == 0 then s else
          ((if s.2.2 % 2 == 1 then s.1 * s.2.1 % p else s.1),
           s.2.1 * s.2.1 % p, s.2.2 / 2))
      (1, a % p, e)).2.2 = 0)
    (hres : ((List.replicate 16 ()).foldl
      (fun (s : ℕ × ℕ × ℕ) _ =>
        if s.2.2 == 0 then s else
          ((if s.2.2 % 2 == 1 then s.1 * s.2.1 % p else s.1),
           s.2.1 * s.2.1 % p, s.2.2 / 2))
      (1, a % p, e)).1 = p - 1) :
    p ∣ 1 + a ^ e := by
  have hmod : a ^ e % p = p - 1 := (pow_mod_lsb_eq hp hdone).symm.trans hres
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, hmod, Nat.mod_eq_of_lt hp]
  have h1 : 1 + (p - 1) = p := by omega
  rw [h1, Nat.mod_self]

theorem dvd_pow_add_one_of_lsb {p a e : ℕ} (hp : 1 < p)
    (hdone : ((List.replicate 16 ()).foldl
      (fun (s : ℕ × ℕ × ℕ) _ =>
        if s.2.2 == 0 then s else
          ((if s.2.2 % 2 == 1 then s.1 * s.2.1 % p else s.1),
           s.2.1 * s.2.1 % p, s.2.2 / 2))
      (1, a % p, e)).2.2 = 0)
    (hres : ((List.replicate 16 ()).foldl
      (fun (s : ℕ × ℕ × ℕ) _ =>
        if s.2.2 == 0 then s else
          ((if s.2.2 % 2 == 1 then s.1 * s.2.1 % p else s.1),
           s.2.1 * s.2.1 % p, s.2.2 / 2))
      (1, a % p, e)).1 = p - 1) :
    p ∣ a ^ e + 1 := by
  rw [add_comm]
  exact dvd_one_add_pow_of_lsb hp hdone hres

theorem abundance_13_gt64 {a z e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hz0 : 0 < z)
    (E : (2 ^ a + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (a + 1) * z ^ e * ∏ p ∈ P, p)
    (h3P : 3 ∈ P) (h5P : 5 ∈ P) (h7P : 7 ∈ P) (h13P : 13 ∈ P)
    {p : ℕ} (hpP : p ∈ P) (hp3 : p ≠ 3) (hp5 : p ≠ 5) (hp7 : p ≠ 7) (hp13 : p ≠ 13) :
    64 < p := by
  let S : Finset ℕ := {3, 5, 7, 13, p}
  have hS : S ⊆ P := by
    intro q hq
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> assumption
  have hprod_add : (∏ q ∈ P \ S, (q + 1)) * (∏ q ∈ S, (q + 1)) = ∏ q ∈ P, (q + 1) :=
    Finset.prod_sdiff hS
  have hprod_id : (∏ q ∈ P \ S, q) * (∏ q ∈ S, q) = ∏ q ∈ P, q :=
    Finset.prod_sdiff hS
  have hle_rem : ∏ q ∈ P \ S, q ≤ ∏ q ∈ P \ S, (q + 1) :=
    Finset.prod_le_prod' fun q _ => Nat.le_succ q
  have hpos_rem : 0 < ∏ q ∈ P \ S, q :=
    Finset.prod_pos fun q hq => (hP q (Finset.mem_sdiff.mp hq).1).1.pos
  have hpos_2z : 0 < 2 ^ a * z ^ e := by positivity
  have hlt1 : 2 ^ a * z ^ e < (2 ^ a + 1) * (1 + z ^ e) := by
    have h1 : 2 ^ a < 2 ^ a + 1 := Nat.lt_succ_self _
    have h2 : z ^ e < 1 + z ^ e := by omega
    exact Nat.mul_lt_mul'' h1 h2
  have hlt_lhs : 2 ^ a * z ^ e * (∏ q ∈ P \ S, q) * (∏ q ∈ S, (q + 1)) <
      (2 ^ a + 1) * (1 + z ^ e) * ∏ q ∈ P, (q + 1) := by
    rw [← hprod_add, ← mul_assoc]
    have h1 : 2 ^ a * z ^ e * (∏ q ∈ P \ S, q) < (2 ^ a + 1) * (1 + z ^ e) * (∏ q ∈ P \ S, (q + 1)) :=
      Nat.mul_lt_mul_of_lt_of_le' hlt1 hle_rem hpos_rem
    have hpos_S : 0 < ∏ q ∈ S, (q + 1) := Finset.prod_pos fun q _ => Nat.succ_pos q
    exact Nat.mul_lt_mul_of_pos_right h1 hpos_S
  rw [E, ← hprod_id] at hlt_lhs
  have hfactor : 2 ^ (a + 1) * z ^ e * ((∏ q ∈ P \ S, q) * ∏ q ∈ S, q) =
      (2 ^ a * z ^ e * ∏ q ∈ P \ S, q) * (2 * ∏ q ∈ S, q) := by
    rw [pow_succ]; ring
  rw [hfactor] at hlt_lhs
  have hpos_pref : 0 < 2 ^ a * z ^ e * ∏ q ∈ P \ S, q := Nat.mul_pos hpos_2z hpos_rem
  have hS_lt : ∏ q ∈ S, (q + 1) < 2 * ∏ q ∈ S, q := by
    have hlt' : (2 ^ a * z ^ e * ∏ q ∈ P \ S, q) * (∏ q ∈ S, (q + 1)) <
        (2 ^ a * z ^ e * ∏ q ∈ P \ S, q) * (2 * ∏ q ∈ S, q) := by
      simpa [mul_assoc] using hlt_lhs
    exact Nat.lt_of_mul_lt_mul_left hlt'
  have hS_add : ∏ q ∈ S, (q + 1) = 4 * 6 * 8 * 14 * (p + 1) := by
    simp only [S]
    rw [Finset.prod_insert (by simp [hp3.symm]), Finset.prod_insert (by simp [hp5.symm]),
        Finset.prod_insert (by simp [hp7.symm]), Finset.prod_insert (by simp [hp13.symm]),
        Finset.prod_singleton]
    ring
  have hS_id : ∏ q ∈ S, q = 3 * 5 * 7 * 13 * p := by
    simp only [S]
    rw [Finset.prod_insert (by simp [hp3.symm]), Finset.prod_insert (by simp [hp5.symm]),
        Finset.prod_insert (by simp [hp7.symm]), Finset.prod_insert (by simp [hp13.symm]),
        Finset.prod_singleton]
    ring
  rw [hS_add, hS_id] at hS_lt
  omega

theorem odd_min_prime_ge {m B : ℕ} (hm1 : 1 < m) (hodd : m % 2 = 1)
    (hno : ∀ p, p.Prime → p < B → p ≠ 2 → ¬ p ∣ m) : B ≤ m := by
  set p := m.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpdvd : p ∣ m := Nat.minFac_dvd m
  have hp2 : p ≠ 2 := by
    rintro h2
    rw [h2] at hpdvd
    omega
  have hpB : B ≤ p := by
    by_contra hlt
    exact hno p hp (by omega) hp2 hpdvd
  exact hpB.trans (Nat.le_of_dvd (by omega) hpdvd)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2_H2_R1.H3 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩
  refine ⟨max 104 (max A1 A2), ?_⟩
  intro n hn z hz hpair hs he64 h3n h5n h7n hclean
  set a := padicValNat 2 n
  have hzn : z ∣ n := (dvd_pow_self z (by decide : 2 ≠ 0)).trans ((hs z).mpr rfl).2.2
  have hzpf : z ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz, hzn, hn.2.ne'⟩
  have hsimple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ z → n.factorization r = 1 := by
    intro r hr hr2 hrz
    have rp := Nat.prime_of_mem_primeFactors hr
    have hpos := rp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hr)
    have hx : ¬ 2 ≤ n.factorization r := fun k =>
      hrz ((hs r).mp ⟨rp, hr2, (rp.pow_dvd_iff_le_factorization hn.2.ne').mpr k⟩)
    omega
  have ha_pos : 0 < a := by
    rcases hpair with ⟨ha, _⟩ | ⟨ha, _⟩ <;> omega
  obtain ⟨hP, E⟩ := kernel_balance_one hn hzpf (by omega) hsimple
  rw [Nat.factorization_def n Nat.prime_two] at E
  set P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ))
  have hmem_P : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ z → (q ∈ P ↔ q ∣ n) := by
    intro q hq hq2 hqz
    simp only [P, Finset.mem_filter, Finset.mem_erase, Nat.mem_primeFactors, Finset.mem_singleton]
    exact ⟨fun h => h.1.2.2.1, fun hd => ⟨⟨hq2, hq, hd, hn.2.ne'⟩, hqz⟩⟩
  obtain ⟨F1, F2, F3, -, -, F6, F7, -⟩ := facts hP (prime_dvd_prime_pow hz) E
  -- Universal 2-mod-3 exclusion for all simple primes != 5:
  have h5z : 5 ≠ z := by rcases hpair with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
  have h3z : 3 ≠ z := by rcases hpair with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
  have h7z : 7 ≠ z := by rcases hpair with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
  have h5P : 5 ∈ P := (hmem_P 5 Nat.prime_five (by norm_num) h5z).mpr h5n
  have h3P : 3 ∈ P := (hmem_P 3 Nat.prime_three (by norm_num) h3z).mpr h3n
  have h7P : 7 ∈ P := (hmem_P 7 (by norm_num) (by norm_num) h7z).mpr h7n
  have hno_2mod3_P : ∀ p ∈ P, p ≠ 5 → p % 3 ≠ 2 := by
    intro p hp hp5 hmod
    have h3d : 3 ∣ p + 1 := by omega
    have := F3 3 Nat.prime_three (by norm_num) (by simp [h3z]) p hp 5 h5P h3d (by decide)
    exact hp5 this
  have hno_2mod3 : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 5 → p ≠ z → p ∣ n → p % 3 ≠ 2 := by
    intro p hp hp2 hp5 hpz hpn
    exact hno_2mod3_P p ((hmem_P p hp hp2 hpz).mpr hpn) hp5
  -- Split into z = 17 (H1) and z = 257 (H2):
  rcases hpair with ⟨ha8, rfl⟩ | ⟨ha16, rfl⟩
  · -- Case 1: z = 17, a % 8 = 4
    have h13_excl : 13 ∣ n → ∀ p : ℕ, p.Prime → p ∣ n → p < 64 → p ∈ ({2, 3, 5, 7, 13, 17} : Finset ℕ) := by
      intro h13n p hp hpn hlt
      by_contra hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      obtain ⟨hp2, hp3, hp5, hp7, hp13, hp17⟩ := hnot
      have h13P : 13 ∈ P := (hmem_P 13 (by norm_num) (by norm_num) (by norm_num)).mpr h13n
      have hpP : p ∈ P := (hmem_P p hp hp2 hp17).mpr hpn
      have := abundance_13_gt64 hP (by decide) E h3P h5P h7P h13P hpP hp3 hp5 hp7 hp13
      omega
    -- Lift 64 | e to 256 | e:
    have he128 : n.factorization 17 % 128 = 0 := by
      by_contra hne
      have hmod : n.factorization 17 % (2 * 64) = 64 := by omega
      have h769 : 769 ∣ 1 + 17 ^ n.factorization 17 :=
        (dvd_one_add_pow_of_lsb (p := 769) (a := 17) (e := 64) (by decide) (by decide) (by decide)).trans
          (one_add_pow_dvd_of_odd_mul (z := 17) hmod)
      have h769P : 769 ∈ P := F7 769 (by norm_num) (by norm_num) (by decide) h769
      have h11P : 11 ∈ P := F1 11 (by norm_num) (by norm_num) (by decide) 769 h769P (by decide)
      exact hno_2mod3_P 11 h11P (by decide) (by decide)
    have he256 : n.factorization 17 % 256 = 0 := by
      by_contra hne
      have hmod : n.factorization 17 % (2 * 128) = 128 := by omega
      have h3329p : Nat.Prime 3329 := prime_of_mem_cert (by decide)
      have h3329 : 3329 ∣ 1 + 17 ^ n.factorization 17 :=
        (dvd_one_add_pow_of_lsb (p := 3329) (a := 17) (e := 128) (by decide) (by decide) (by decide)).trans
          (one_add_pow_dvd_of_odd_mul (z := 17) hmod)
      have h3329P : 3329 ∈ P := F7 3329 h3329p (by norm_num) (by decide) h3329
      exact hno_2mod3_P 3329 h3329P (by decide) (by decide)
    -- Exclude odd prime divisors {3, 5, 7, 11, 13, 17, 19, 29, 41} of a / 4:
    have ha_excl : ∀ r ∈ ({3, 5, 7, 11, 13, 17, 19, 29, 41} : Finset ℕ), a % (8 * r) ≠ 4 * r := by
      intro r hr hmod
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · -- r = 3: 241 | 2^12 + 1 -> 11 | 242
        have h241 : 241 ∣ 2 ^ a + 1 :=
          (dvd_pow_add_one_of_lsb (p := 241) (a := 2) (e := 12) (by decide) (by decide) (by decide)).trans
            (tpd (d := 12) (by omega))
        have h241P : 241 ∈ P := F2 241 (by norm_num) (by norm_num) (by decide) h241
        have h11P : 11 ∈ P := F1 11 (by norm_num) (by norm_num) (by decide) 241 h241P (by decide)
        exact hno_2mod3_P 11 h11P (by decide) (by decide)
      · -- r = 5: 61681 | 2^20 + 1 -> 30841 -> 2203 -> 29
        have h61681p : Nat.Prime 61681 := prime_of_mem_cert (by decide)
        have h30841p : Nat.Prime 30841 := prime_of_mem_cert (by decide)
        have h61681 : 61681 ∣ 2 ^ a + 1 :=
          (dvd_pow_add_one_of_lsb (p := 61681) (a := 2) (e := 20) (by decide) (by decide) (by decide)).trans
            (tpd (d := 20) (by omega))
        have h61681P : 61681 ∈ P := F2 61681 h61681p (by norm_num) (by decide) h61681
        have h30841P : 30841 ∈ P := F1 30841 h30841p (by norm_num) (by decide) 61681 h61681P (by decide)
        have h2203P : 2203 ∈ P := F1 2203 (by norm_num) (by norm_num) (by decide) 30841 h30841P (by decide)
        have h29P : 29 ∈ P := F1 29 (by norm_num) (by norm_num) (by decide) 2203 h2203P (by decide)
        exact hno_2mod3_P 29 h29P (by decide) (by decide)
      · -- r = 7: 15790321 | 2^28 + 1 -> 1361
        have h15790321p : Nat.Prime 15790321 := prime_of_mem_cert (by decide)
        have h15790321 : 15790321 ∣ 2 ^ a + 1 :=
          (dvd_pow_add_one_of_lsb (p := 15790321) (a := 2) (e := 28) (by decide) (by decide) (by decide)).trans
            (tpd (d := 28) (by omega))
        have h15790321P : 15790321 ∈ P := F2 15790321 h15790321p (by norm_num) (by decide) h15790321
        have h1361P : 1361 ∈ P := F1 1361 (by norm_num) (by norm_num) (by decide) 15790321 h15790321P (by decide)
        exact hno_2mod3_P 1361 h1361P (by decide) (by decide)
      · -- r = 11: 353 | 2^44 + 1
        have h353 : 353 ∣ 2 ^ a + 1 :=
          (dvd_pow_add_one_of_lsb (p := 353) (a := 2) (e := 44) (by decide) (by decide) (by decide)).trans
            (tpd (d := 44) (by omega))
        have h353P : 353 ∈ P := F2 353 (by norm_num) (by norm_num) (by decide) h353
        exact hno_2mod3_P 353 h353P (by decide) (by decide)
      · -- r = 13: 858001 | 2^52 + 1 -> 337 -> 13^2 | 338
        have h858001p : Nat.Prime 858001 := prime_of_mem_cert (by decide)
        have h858001 : 858001 ∣ 2 ^ a + 1 :=
          (dvd_pow_add_one_of_lsb (p := 858001) (a := 2) (e := 52) (by decide) (by decide) (by decide)).trans
            (tpd (d := 52) (by omega))
        have h858001P : 858001 ∈ P := F2 858001 h858001p (by norm_num) (by decide) h858001
        have h337P : 337 ∈ P := F1 337 (by norm_num) (by norm_num) (by decide) 858001 h858001P (by decide)
        exact F6 13 (by norm_num) (by norm_num) (by decide) 337 h337P (by decide)
      · -- r = 17: 354689 | 2^68 + 1
        have h354689p : Nat.Prime 354689 := prime_of_mem_cert (by decide)
        have h354689 : 354689 ∣ 2 ^ a + 1 :=
          (dvd_pow_add_one_of_lsb (p := 354689) (a := 2) (e := 68) (by decide) (by decide) (by decide)).trans
            (tpd (d := 68) (by omega))
        have h354689P : 354689 ∈ P := F2 354689 h354689p (by norm_num) (by decide) h354689
        exact hno_2mod3_P 354689 h354689P (by decide) (by decide)
      · -- r = 19: 1217 | 2^76 + 1
        have h1217 : 1217 ∣ 2 ^ a + 1 :=
          (dvd_pow_add_one_of_lsb (p := 1217) (a := 2) (e := 76) (by decide) (by decide) (by decide)).trans
            (tpd (d := 76) (by omega))
        have h1217P : 1217 ∈ P := F2 1217 (by norm_num) (by norm_num) (by decide) h1217
        exact hno_2mod3_P 1217 h1217P (by decide) (by decide)
      · -- r = 29: 59393 | 2^116 + 1
        have h59393p : Nat.Prime 59393 := prime_of_mem_cert (by decide)
        have h59393 : 59393 ∣ 2 ^ a + 1 :=
          (dvd_pow_add_one_of_lsb (p := 59393) (a := 2) (e := 116) (by decide) (by decide) (by decide)).trans
            (tpd (d := 116) (by omega))
        have h59393P : 59393 ∈ P := F2 59393 h59393p (by norm_num) (by decide) h59393
        exact hno_2mod3_P 59393 h59393P (by decide) (by decide)
      · -- r = 41: 13121 | 2^164 + 1
        have h13121p : Nat.Prime 13121 := prime_of_mem_cert (by decide)
        have h13121 : 13121 ∣ 2 ^ a + 1 :=
          (dvd_pow_add_one_of_lsb (p := 13121) (a := 2) (e := 164) (by decide) (by decide) (by decide)).trans
            (tpd (d := 164) (by omega))
        have h13121P : 13121 ∈ P := F2 13121 h13121p (by norm_num) (by decide) h13121
        exact hno_2mod3_P 13121 h13121P (by decide) (by decide)
    by_cases ha4 : a = 4
    · exact (by omega : a ≤ 104).trans (le_max_left _ _)
    · have ha92 : 92 ≤ a := by
        set m := a / 4
        have ham : a = 4 * m := by omega
        have hm_odd : m % 2 = 1 := by omega
        have hm1 : 1 < m := by omega
        have hm23 : 23 ≤ m := odd_min_prime_ge hm1 hm_odd fun p hp hlt hp2 hpm => by
          have hmem : p ∈ ({3, 5, 7, 11, 13, 17, 19, 29, 41} : Finset ℕ) := by
            interval_cases p <;> first | (norm_num at hp; done) | omega | decide
          obtain ⟨k, hk⟩ := hpm
          have hk_odd : k % 2 = 1 := by
            have hpk : (p * k) % 2 = 1 := by rw [← hk]; exact hm_odd
            rw [Nat.mul_mod] at hpk
            rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
            · simp [h0] at hpk
            · exact h1
          have hmod : a % (8 * p) = 4 * p := by
            have hk_eq : k = 1 + 2 * (k / 2) := by omega
            have heq : a = 4 * p + (8 * p) * (k / 2) := by
              have ha4 : a = 4 * m := by omega
              calc a = 4 * m := ha4
                   _ = 4 * (p * k) := by rw [hk]
                   _ = 4 * (p * (1 + 2 * (k / 2))) := by conv_lhs => rw [hk_eq]
                   _ = 4 * p + (8 * p) * (k / 2) := by ring
            have hltp : 4 * p < 8 * p := by have := hp.pos; omega
            rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hltp]
          exact ha_excl p hmem hmod
        omega
      exact (h1 n hn ha8 ha92 hs he256 h3n h5n h7n ha_excl hno_2mod3 h13_excl hclean).trans
        ((le_max_left _ _).trans (le_max_right _ _))
  · -- Case 2: z = 257, a % 16 = 8
    have h13_excl : 13 ∣ n → ∀ p : ℕ, p.Prime → p ∣ n → p < 64 → p ∈ ({2, 3, 5, 7, 13} : Finset ℕ) := by
      intro h13n p hp hpn hlt
      by_contra hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      obtain ⟨hp2, hp3, hp5, hp7, hp13⟩ := hnot
      have hp257 : p ≠ 257 := by omega
      have h13P : 13 ∈ P := (hmem_P 13 (by norm_num) (by norm_num) (by norm_num)).mpr h13n
      have hpP : p ∈ P := (hmem_P p hp hp2 hp257).mpr hpn
      have := abundance_13_gt64 hP (by decide) E h3P h5P h7P h13P hpP hp3 hp5 hp7 hp13
      omega
    -- Lift 64 | e to 1024 | e:
    have he128 : n.factorization 257 % 128 = 0 := by
      by_contra hne
      have hmod : n.factorization 257 % (2 * 64) = 64 := by omega
      have h769 : 769 ∣ 1 + 257 ^ n.factorization 257 :=
        (dvd_one_add_pow_of_lsb (p := 769) (a := 257) (e := 64) (by decide) (by decide) (by decide)).trans
          (one_add_pow_dvd_of_odd_mul (z := 257) hmod)
      have h769P : 769 ∈ P := F7 769 (by norm_num) (by norm_num) (by decide) h769
      have h11P : 11 ∈ P := F1 11 (by norm_num) (by norm_num) (by decide) 769 h769P (by decide)
      exact hno_2mod3_P 11 h11P (by decide) (by decide)
    have he256 : n.factorization 257 % 256 = 0 := by
      by_contra hne
      have hmod : n.factorization 257 % (2 * 128) = 128 := by omega
      have h7681p : Nat.Prime 7681 := prime_of_mem_cert (by decide)
      have h7681 : 7681 ∣ 1 + 257 ^ n.factorization 257 :=
        (dvd_one_add_pow_of_lsb (p := 7681) (a := 257) (e := 128) (by decide) (by decide) (by decide)).trans
          (one_add_pow_dvd_of_odd_mul (z := 257) hmod)
      have h7681P : 7681 ∈ P := F7 7681 h7681p (by norm_num) (by decide) h7681
      have h23P : 23 ∈ P := F1 23 (by norm_num) (by norm_num) (by decide) 7681 h7681P (by decide)
      exact hno_2mod3_P 23 h23P (by decide) (by decide)
    have he512 : n.factorization 257 % 512 = 0 := by
      by_contra hne
      have hmod : n.factorization 257 % (2 * 256) = 256 := by omega
      have h25601p : Nat.Prime 25601 := prime_of_mem_cert (by decide)
      have h25601 : 25601 ∣ 1 + 257 ^ n.factorization 257 :=
        (dvd_one_add_pow_of_lsb (p := 25601) (a := 257) (e := 256) (by decide) (by decide) (by decide)).trans
          (one_add_pow_dvd_of_odd_mul (z := 257) hmod)
      have h25601P : 25601 ∈ P := F7 25601 h25601p (by norm_num) (by decide) h25601
      exact hno_2mod3_P 25601 h25601P (by decide) (by decide)
    have he1024 : n.factorization 257 % 1024 = 0 := by
      by_contra hne
      have hmod : n.factorization 257 % (2 * 512) = 512 := by omega
      have h40961p : Nat.Prime 40961 := prime_of_mem_cert (by decide)
      have h40961 : 40961 ∣ 1 + 257 ^ n.factorization 257 :=
        (dvd_one_add_pow_of_lsb (p := 40961) (a := 257) (e := 512) (by decide) (by decide) (by decide)).trans
          (one_add_pow_dvd_of_odd_mul (z := 257) hmod)
      have h40961P : 40961 ∈ P := F7 40961 h40961p (by norm_num) (by decide) h40961
      exact hno_2mod3_P 40961 h40961P (by decide) (by decide)
    -- Exclude odd prime divisors {3, 5, 7, 11, 19, 29, 31, 37, 43} of a / 8:
    have ha_excl : ∀ r ∈ ({3, 5, 7, 11, 19, 29, 31, 37, 43} : Finset ℕ), a % (16 * r) ≠ 8 * r := by
      intro r hr hmod
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · -- r = 3: 97 | 2^24 + 1 -> 7^2 | 98
        have h97 : 97 ∣ 2 ^ a + 1 :=
          (dvd_pow_add_one_of_lsb (p := 97) (a := 2) (e := 24) (by decide) (by decide) (by decide)).trans
            (tpd (d := 24) (by omega))
        have h97P : 97 ∈ P := F2 97 (by norm_num) (by norm_num) (by decide) h97
        exact F6 7 (by norm_num) (by norm_num) (by decide) 97 h97P (by decide)
      · -- r = 5: 4278255361 | 2^40 + 1 -> 2139127681 -> 101
        have h427p : Nat.Prime 4278255361 := prime_of_mem_cert (by decide)
        have h213p : Nat.Prime 2139127681 := prime_of_mem_cert (by decide)
        have h427 : 4278255361 ∣ 2 ^ a + 1 :=
          (dvd_pow_add_one_of_lsb (p := 4278255361) (a := 2) (e := 40) (by decide) (by decide) (by decide)).trans
            (tpd (d := 40) (by omega))
        have h427P : 4278255361 ∈ P := F2 4278255361 h427p (by norm_num) (by decide) h427
        have h213P : 2139127681 ∈ P := F1 2139127681 h213p (by norm_num) (by decide) 4278255361 h427P (by decide)
        have h101P : 101 ∈ P := F1 101 (by norm_num) (by norm_num) (by decide) 2139127681 h213P (by decide)
        exact hno_2mod3_P 101 h101P (by decide) (by decide)
      · -- r = 7: 5153 | 2^56 + 1
        have h5153p : Nat.Prime 5153 := prime_of_mem_cert (by decide)
        have h5153 : 5153 ∣ 2 ^ a + 1 :=
          (dvd_pow_add_one_of_lsb (p := 5153) (a := 2) (e := 56) (by decide) (by decide) (by decide)).trans
            (tpd (d := 56) (by omega))
        have h5153P : 5153 ∈ P := F2 5153 h5153p (by norm_num) (by decide) h5153
        exact hno_2mod3_P 5153 h5153P (by decide) (by decide)
      · -- r = 11: 229153 | 2^88 + 1 -> 114577 -> 59
        have h229p : Nat.Prime 229153 := prime_of_mem_cert (by decide)
        have h114p : Nat.Prime 114577 := prime_of_mem_cert (by decide)
        have h229 : 229153 ∣ 2 ^ a + 1 :=
          (dvd_pow_add_one_of_lsb (p := 229153) (a := 2) (e := 88) (by decide) (by decide) (by decide)).trans
            (tpd (d := 88) (by omega))
        have h229P : 229153 ∈ P := F2 229153 h229p (by norm_num) (by decide) h229
        have h114P : 114577 ∈ P := F1 114577 h114p (by norm_num) (by decide) 229153 h229P (by decide)
        have h59P : 59 ∈ P := F1 59 (by norm_num) (by norm_num) (by decide) 114577 h114P (by decide)
        exact hno_2mod3_P 59 h59P (by decide) (by decide)
      · -- r = 19: 27361 | 2^152 + 1 -> 13681 -> 6841 -> 11
        have h27p : Nat.Prime 27361 := prime_of_mem_cert (by decide)
        have h13p : Nat.Prime 13681 := prime_of_mem_cert (by decide)
        have h68p : Nat.Prime 6841 := prime_of_mem_cert (by decide)
        have h27 : 27361 ∣ 2 ^ a + 1 :=
          (dvd_pow_add_one_of_lsb (p := 27361) (a := 2) (e := 152) (by decide) (by decide) (by decide)).trans
            (tpd (d := 152) (by omega))
        have h27P : 27361 ∈ P := F2 27361 h27p (by norm_num) (by decide) h27
        have h13P : 13681 ∈ P := F1 13681 h13p (by norm_num) (by decide) 27361 h27P (by decide)
        have h68P : 6841 ∈ P := F1 6841 h68p (by norm_num) (by decide) 13681 h13P (by decide)
        have h11P : 11 ∈ P := F1 11 (by norm_num) (by norm_num) (by decide) 6841 h68P (by decide)
        exact hno_2mod3_P 11 h11P (by decide) (by decide)
      · -- r = 29: 929 | 2^232 + 1
        have h929 : 929 ∣ 2 ^ a + 1 :=
          (dvd_pow_add_one_of_lsb (p := 929) (a := 2) (e := 232) (by decide) (by decide) (by decide)).trans
            (tpd (d := 232) (by omega))
        have h929P : 929 ∈ P := F2 929 (by norm_num) (by norm_num) (by decide) h929
        exact hno_2mod3_P 929 h929P (by decide) (by decide)
      · -- r = 31: 8929 | 2^248 + 1 -> 47
        have h8929p : Nat.Prime 8929 := prime_of_mem_cert (by decide)
        have h8929 : 8929 ∣ 2 ^ a + 1 :=
          (dvd_pow_add_one_of_lsb (p := 8929) (a := 2) (e := 248) (by decide) (by decide) (by decide)).trans
            (tpd (d := 248) (by omega))
        have h8929P : 8929 ∈ P := F2 8929 h8929p (by norm_num) (by decide) h8929
        have h47P : 47 ∈ P := F1 47 (by norm_num) (by norm_num) (by decide) 8929 h8929P (by decide)
        exact hno_2mod3_P 47 h47P (by decide) (by decide)
      · -- r = 37: 80513 | 2^296 + 1
        have h80513p : Nat.Prime 80513 := prime_of_mem_cert (by decide)
        have h80513 : 80513 ∣ 2 ^ a + 1 :=
          (dvd_pow_add_one_of_lsb (p := 80513) (a := 2) (e := 296) (by decide) (by decide) (by decide)).trans
            (tpd (d := 296) (by omega))
        have h80513P : 80513 ∈ P := F2 80513 h80513p (by norm_num) (by decide) h80513
        exact hno_2mod3_P 80513 h80513P (by decide) (by decide)
      · -- r = 43: 4129 | 2^344 + 1 -> 59
        have h4129p : Nat.Prime 4129 := prime_of_mem_cert (by decide)
        have h4129 : 4129 ∣ 2 ^ a + 1 :=
          (dvd_pow_add_one_of_lsb (p := 4129) (a := 2) (e := 344) (by decide) (by decide) (by decide)).trans
            (tpd (d := 344) (by omega))
        have h4129P : 4129 ∈ P := F2 4129 h4129p (by norm_num) (by decide) h4129
        have h59P : 59 ∈ P := F1 59 (by norm_num) (by norm_num) (by decide) 4129 h4129P (by decide)
        exact hno_2mod3_P 59 h59P (by decide) (by decide)
    by_cases ha8' : a = 8
    · exact (by omega : a ≤ 104).trans (le_max_left _ _)
    · have ha104 : 104 ≤ a := by
        set m := a / 8
        have ham : a = 8 * m := by omega
        have hm_odd : m % 2 = 1 := by omega
        have hm1 : 1 < m := by omega
        have hm13 : 13 ≤ m := odd_min_prime_ge hm1 hm_odd fun p hp hlt hp2 hpm => by
          have hmem : p ∈ ({3, 5, 7, 11, 19, 29, 31, 37, 43} : Finset ℕ) := by
            interval_cases p <;> first | (norm_num at hp; done) | omega | decide
          obtain ⟨k, hk⟩ := hpm
          have hk_odd : k % 2 = 1 := by
            have hpk : (p * k) % 2 = 1 := by rw [← hk]; exact hm_odd
            rw [Nat.mul_mod] at hpk
            rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
            · simp [h0] at hpk
            · exact h1
          have hmod : a % (16 * p) = 8 * p := by
            have hk_eq : k = 1 + 2 * (k / 2) := by omega
            have heq : a = 8 * p + (16 * p) * (k / 2) := by
              have ha8' : a = 8 * m := by omega
              calc a = 8 * m := ha8'
                   _ = 8 * (p * k) := by rw [hk]
                   _ = 8 * (p * (1 + 2 * (k / 2))) := by conv_lhs => rw [hk_eq]
                   _ = 8 * p + (16 * p) * (k / 2) := by ring
            have hltp : 8 * p < 16 * p := by have := hp.pos; omega
            rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hltp]
          exact ha_excl p hmem hmod
        omega
      exact (h2 n hn ha16 ha104 hs he1024 h3n h5n h7n ha_excl hno_2mod3 h13_excl hclean).trans
        ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2_H2_R1_H3_R1
