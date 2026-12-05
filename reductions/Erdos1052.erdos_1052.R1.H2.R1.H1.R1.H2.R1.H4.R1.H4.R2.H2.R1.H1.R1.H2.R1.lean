import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H2_R1_H1_R1

/-!
# Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R2.H2.R1.H1.R1.H2.R1

Credit: @Kay0k1. The step is the branch where 11 is the only repeated odd prime of `n`, `e = n.factorization 11`
with `128 ∣ e`, the 2-adic valuations 14 and 15 of `e` excluded, and `a = padicValNat 2 n` with `a % 4 = 2`.

Proved here: the 2-adic valuation `t` of `e` is not 7, 8, 9, 10, 11, 12, 16 or 19. If `e % (2 * 2 ^ t) = 2 ^ t` then
`1 + 11 ^ (2 ^ t)` divides `1 + 11 ^ e`. For each of these `t` a divisor `D` of `1 + 11 ^ (2 ^ t)` with
`D % 3 = 2` is known (prime factors from FactorDB; the divisibility and the residues are checked by the kernel), so
`D` has a prime factor `q` with `q % 3 = 2`, which is neither 2, 5 nor 11. By the lemma `layer` of the parent
reduction, `q + 1` would be a second source of 3 besides `5 + 1`: impossible. The divisors:
`t = 7`: `D = 111489577217`,
`t = 8`: `D = 15190529`,
`t = 9`: `D = 1578535964835518545627495431146947018052208210150401`,
`t = 10`: `D = 42237203863381694192672035203997697`,
`t = 11`: `D = 3351550775297`,
`t = 16`: `D = 149300051969`,
`t = 19`: `D = 70254593`.

For `t = 12` no small divisor `2 mod 3` is known; instead the prime `p = 72019615177179018262963851313153`
(FactorDB) divides `1 + 11 ^ 4096`, and `167 ∣ p + 1`. So `p`, then `167`, are simple primes of `n` (lemma `chain`),
and `167 + 1` is a second source of 3. The primality of `p` is proved by Lucas' test (`lucas_primality` of Mathlib)
with a chain of certificates down to `592476821`; the residues are evaluated by `reduce_mod_char`.

The hypotheses are the remaining valuations: `H1` is `t = 13`, `H2` is `t ∈ {17, 18}`, `H3` is `t ≥ 20` (other
conditions unchanged).
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H2_R1_H1_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H2_R1_H1_R1 (layer)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow kernel_balance_one
  one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

/-- The case where the 2-adic valuation of `e` is 13. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11) →
    n.factorization 11 % 16384 = 8192 →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → ¬ 13 ∣ n →
    (∀ r : ℕ, r.Prime → Odd r → r ∣ padicValNat 2 n → 131 ≤ r) → padicValNat 2 n ≤ A

/-- The case where the 2-adic valuation of `e` is 17 or 18. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11) →
    131072 ∣ n.factorization 11 → ¬ 524288 ∣ n.factorization 11 →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → ¬ 13 ∣ n →
    (∀ r : ℕ, r.Prime → Odd r → r ∣ padicValNat 2 n → 131 ≤ r) → padicValNat 2 n ≤ A

/-- The case where the 2-adic valuation of `e` is at least 20. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11) →
    1048576 ∣ n.factorization 11 →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → ¬ 13 ∣ n →
    (∀ r : ℕ, r.Prime → Odd r → r ∣ padicValNat 2 n → 131 ≤ r) → padicValNat 2 n ≤ A

/-- A number that is `2 mod 3` has a prime factor that is `2 mod 3`. -/
theorem exists_prime_two_mod_three : ∀ m : ℕ, m % 3 = 2 → ∃ q, q.Prime ∧ q ∣ m ∧ q % 3 = 2 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    have hm1 : m ≠ 1 := by omega
    have hq := Nat.minFac_prime hm1
    have hdvd := Nat.minFac_dvd m
    by_cases h2 : m.minFac % 3 = 2
    · exact ⟨_, hq, hdvd, h2⟩
    · have h0 : m.minFac % 3 ≠ 0 := by
        intro h0
        have h3 : 3 ∣ m := (Nat.dvd_of_mod_eq_zero h0).trans hdvd
        omega
      have h1 : m.minFac % 3 = 1 := by omega
      set p := m.minFac with hp
      obtain ⟨k, hk⟩ := hdvd
      have hk3 : k % 3 = 2 := by
        have h' : (p * k) % 3 = 2 := by rw [← hk]; exact hm
        rw [Nat.mul_mod, h1, one_mul, Nat.mod_mod] at h'
        exact h'
      have hpos : 0 < k := by
        rcases Nat.eq_zero_or_pos k with h | h
        · rw [h] at hk3; simp at hk3
        · exact h
      have hk_lt : k < m := by
        have := hq.two_le
        rw [hk]
        nlinarith
      obtain ⟨q, hq', hqk, hq3⟩ := ih k hk_lt hk3
      exact ⟨q, hq', hk ▸ Dvd.dvd.mul_left hqk _, hq3⟩

/-- One more factor 2 in `e`: if `m ∣ e` and `e % (2 * m) ≠ m` then `2 * m ∣ e`. -/
theorem step {e m : ℕ} (hm : 0 < m) (h : m ∣ e) (h' : e % (2 * m) ≠ m) : 2 * m ∣ e := by
  obtain ⟨t, rfl⟩ := h
  rcases Nat.even_or_odd t with ⟨u, rfl⟩ | ⟨u, rfl⟩
  · exact ⟨u, by ring⟩
  · exfalso
    apply h'
    rw [show m * (2 * u + 1) = m + 2 * m * u by ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

/-- A divisor `D = 2 mod 3` of `1 + 11 ^ d` rules out the level `e % (2 * d) = d`. -/
theorem kill {n d D : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11) (h5n : 5 ∣ n) (hl : n.factorization 11 % (2 * d) = d)
    (hD : D ∣ 1 + 11 ^ d) (h3 : D % 3 = 2) (h2 : D % 2 = 1) (h5 : D % 5 ≠ 0) (h11 : D % 11 ≠ 0) : False := by
  obtain ⟨q, hq, hqD, hq3⟩ := exists_prime_two_mod_three D h3
  have hq2 : q ≠ 2 := by
    rintro rfl
    have := Nat.mod_eq_zero_of_dvd hqD
    omega
  have hq5 : q ≠ 5 := by
    rintro rfl
    have := Nat.mod_eq_zero_of_dvd hqD
    omega
  have hq11 : q ≠ 11 := by
    rintro rfl
    have := Nat.mod_eq_zero_of_dvd hqD
    omega
  exact layer hn hs h5n hl q hq hq2 hq11 hq5 (hqD.trans hD) (by omega)

theorem ex7 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (h5n : 5 ∣ n) : n.factorization 11 % 256 ≠ 128 := fun hl =>
  kill (d := 128) (D := 111489577217) hn hs h5n (by omega) (Nat.dvd_of_mod_eq_zero (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem ex8 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (h5n : 5 ∣ n) : n.factorization 11 % 512 ≠ 256 := fun hl =>
  kill (d := 256) (D := 15190529) hn hs h5n (by omega) (Nat.dvd_of_mod_eq_zero (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem ex9 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (h5n : 5 ∣ n) : n.factorization 11 % 1024 ≠ 512 := fun hl =>
  kill (d := 512) (D := 1578535964835518545627495431146947018052208210150401) hn hs h5n (by omega) (Nat.dvd_of_mod_eq_zero (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem ex10 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (h5n : 5 ∣ n) : n.factorization 11 % 2048 ≠ 1024 := fun hl =>
  kill (d := 1024) (D := 42237203863381694192672035203997697) hn hs h5n (by omega) (Nat.dvd_of_mod_eq_zero (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem ex11 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (h5n : 5 ∣ n) : n.factorization 11 % 4096 ≠ 2048 := fun hl =>
  kill (d := 2048) (D := 3351550775297) hn hs h5n (by omega) (Nat.dvd_of_mod_eq_zero (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem ex16 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (h5n : 5 ∣ n) : n.factorization 11 % 131072 ≠ 65536 := fun hl =>
  kill (d := 65536) (D := 149300051969) hn hs h5n (by omega) (Nat.dvd_of_mod_eq_zero (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem ex19 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (h5n : 5 ∣ n) : n.factorization 11 % 1048576 ≠ 524288 := fun hl =>
  kill (d := 524288) (D := 70254593) hn hs h5n (by omega) (Nat.dvd_of_mod_eq_zero (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)


/-- A prime `p` of `1 + 11 ^ d` whose `p + 1` has a prime factor `r = 2 mod 3` rules out the level
`e % (2 * d) = d`: `p` and then `r` are simple primes of `n`, and `r + 1` is a second source of 3. -/
theorem chain {n d p r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11) (h5n : 5 ∣ n) (hl : n.factorization 11 % (2 * d) = d)
    (hp : p.Prime) (hp2 : p ≠ 2) (hp11 : p ≠ 11) (hpd : p ∣ 1 + 11 ^ d)
    (hr : r.Prime) (hr2 : r ≠ 2) (hr11 : r ≠ 11) (hr5 : r ≠ 5) (hrp : r ∣ p + 1) (hr3 : 3 ∣ r + 1) : False := by
  have hz : Nat.Prime 11 := by norm_num
  obtain ⟨hzn, hsimple⟩ := simple_of_unique_repeated hn.2.ne' hs
  obtain ⟨hP, E⟩ := kernel_balance_one hn (Nat.mem_primeFactors.mpr ⟨hz, hzn, hn.2.ne'⟩) (by norm_num) hsimple
  rw [Nat.factorization_def n Nat.prime_two] at E
  set P := (n.primeFactors.erase 2).filter (fun q => q ∉ ({11} : Finset ℕ))
  obtain ⟨down, _, uniq, _, _, _, kroot, _⟩ := facts hP (prime_dvd_prime_pow hz) E
  have h5P : 5 ∈ P := by
    simp only [P, Finset.mem_filter, Finset.mem_erase, Nat.mem_primeFactors, Finset.mem_singleton]
    exact ⟨⟨by decide, by decide, h5n, hn.2.ne'⟩, by decide⟩
  have hpP : p ∈ P := kroot p hp hp2 (by simpa using hp11) (hpd.trans (one_add_pow_dvd_of_odd_mul hl))
  have hrP : r ∈ P := down r hr hr2 (by simpa using hr11) p hpP hrp
  exact hr5 (uniq 3 (by decide) (by decide) (by simp) r hrP 5 h5P hr3 (by decide))

/-- If a prime divides the product of a list of primes, it is one of them. -/
theorem prime_dvd_prod_of_forall {q : ℕ} (hq : q.Prime) :
    ∀ l : List ℕ, l.Forall Nat.Prime → q ∣ l.prod → q ∈ l
  | [], _, h => absurd (Nat.le_of_dvd one_pos h) (by have := hq.two_le; omega)
  | x :: t, hl, h => by
    rw [List.forall_cons] at hl
    rw [List.prod_cons] at h
    rcases (Nat.Prime.dvd_mul hq).mp h with h | h
    · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hl.1).mp h))
    · exact List.mem_cons_of_mem _ (prime_dvd_prod_of_forall hq t hl.2 h)

/-- Lucas' test, with the prime factors of `p - 1` given as a list (with repetitions). -/
theorem lucas_list {p : ℕ} (a : ZMod p) (l : List ℕ) (hl : l.Forall Nat.Prime) (hprod : l.prod = p - 1)
    (ha : a ^ (p - 1) = 1) (hd : l.Forall (fun q => a ^ ((p - 1) / q) ≠ 1)) : p.Prime :=
  lucas_primality p a ha (fun q hq hqd =>
    List.forall_iff_forall_mem.mp hd q (prime_dvd_prod_of_forall hq l hl (hprod ▸ hqd)))

theorem prime_592476821 : (592476821 : ℕ).Prime :=
  lucas_list (p := 592476821) 7 [2, 2, 5, 13, 13, 59, 2971]
    (by simp only [List.Forall]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by norm_num) (by norm_num; reduce_mod_char)
    (by simp only [List.Forall]; exact ⟨by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide⟩)

theorem prime_1184953643 : (1184953643 : ℕ).Prime :=
  lucas_list (p := 1184953643) 2 [2, 592476821]
    (by simp only [List.Forall]; exact ⟨by norm_num, prime_592476821⟩)
    (by norm_num) (by norm_num; reduce_mod_char)
    (by simp only [List.Forall]; exact ⟨by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide⟩)

theorem prime_181688942081191 : (181688942081191 : ℕ).Prime :=
  lucas_list (p := 181688942081191) 3 [2, 3, 5, 19, 269, 1184953643]
    (by simp only [List.Forall]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_1184953643⟩)
    (by norm_num) (by norm_num; reduce_mod_char)
    (by simp only [List.Forall]; exact ⟨by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide⟩)

theorem prime_668960152470852980519 : (668960152470852980519 : ℕ).Prime :=
  lucas_list (p := 668960152470852980519) 11 [2, 11, 29, 29, 199, 181688942081191]
    (by simp only [List.Forall]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_181688942081191⟩)
    (by norm_num) (by norm_num; reduce_mod_char)
    (by simp only [List.Forall]; exact ⟨by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide⟩)

theorem prime_72019615177179018262963851313153 : (72019615177179018262963851313153 : ℕ).Prime :=
  lucas_list (p := 72019615177179018262963851313153) 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 2190329, 668960152470852980519]
    (by simp only [List.Forall]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_668960152470852980519⟩)
    (by norm_num) (by norm_num; reduce_mod_char)
    (by simp only [List.Forall]; exact ⟨by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide⟩)

theorem ex12 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (h5n : 5 ∣ n) : n.factorization 11 % 8192 ≠ 4096 := fun hl =>
  chain (d := 4096) (p := 72019615177179018262963851313153) (r := 167) hn hs h5n (by omega)
    prime_72019615177179018262963851313153 (by decide) (by decide) (Nat.dvd_of_mod_eq_zero (by decide +kernel))
    (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H2_R1_H1_R1.H2 := by
  rintro ⟨A2, h2⟩ ⟨A3, h3⟩ ⟨A4, h4⟩
  refine ⟨max A2 (max A3 A4), fun n hn hs h128 h14 h15 ha h20 h28 h3n h5n h7n h13 hr => ?_⟩
  have e8 : 256 ∣ n.factorization 11 := step (m := 128) (by norm_num) h128 (by simpa using ex7 hn hs h5n)
  have e9 : 512 ∣ n.factorization 11 := step (m := 256) (by norm_num) e8 (by simpa using ex8 hn hs h5n)
  have e10 : 1024 ∣ n.factorization 11 := step (m := 512) (by norm_num) e9 (by simpa using ex9 hn hs h5n)
  have e11 : 2048 ∣ n.factorization 11 := step (m := 1024) (by norm_num) e10 (by simpa using ex10 hn hs h5n)
  have e12 : 4096 ∣ n.factorization 11 := step (m := 2048) (by norm_num) e11 (by simpa using ex11 hn hs h5n)
  have e13 : 8192 ∣ n.factorization 11 := step (m := 4096) (by norm_num) e12 (by simpa using ex12 hn hs h5n)
  by_cases c13 : n.factorization 11 % 16384 = 8192
  · exact le_trans (h2 n hn hs c13 ha h20 h28 h3n h5n h7n h13 hr) (by omega)
  have e14 : 16384 ∣ n.factorization 11 := step (m := 8192) (by norm_num) e13 (by simpa using c13)
  have e15 : 32768 ∣ n.factorization 11 := step (m := 16384) (by norm_num) e14 (by simpa using h14)
  have e16 : 65536 ∣ n.factorization 11 := step (m := 32768) (by norm_num) e15 (by simpa using h15)
  have e17 : 131072 ∣ n.factorization 11 :=
    step (m := 65536) (by norm_num) e16 (by simpa using ex16 hn hs h5n)
  by_cases c19 : 524288 ∣ n.factorization 11
  · have e20 : 1048576 ∣ n.factorization 11 :=
      step (m := 524288) (by norm_num) c19 (by simpa using ex19 hn hs h5n)
    exact le_trans (h4 n hn hs e20 ha h20 h28 h3n h5n h7n h13 hr) (by omega)
  · exact le_trans (h3 n hn hs e17 c19 ha h20 h28 h3n h5n h7n h13 hr) (by omega)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H2_R1_H1_R1_H2_R1
