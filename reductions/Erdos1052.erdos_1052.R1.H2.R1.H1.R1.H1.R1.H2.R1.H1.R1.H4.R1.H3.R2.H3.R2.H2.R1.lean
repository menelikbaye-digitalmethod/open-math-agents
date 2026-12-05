import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R2_H3_R2

/-!
# Fermat factors when the repeated odd prime power is `3 ^ 11`

Write the exponent of two as `a = 2 ^ t * u` with `44 ≤ t` and `u` odd.
The factors of `1 + 3 ^ 11` and their successors already account for six
odd primes. None can divide `p + 1` for a prime divisor `p` of `2 ^ a + 1`.
If the Fermat number itself is prime, the periods modulo 331, 67 and
361 exclude all indices divisible by 4, 10 or 18, respectively.

The least prime factor bounds the number of indices. At a fixed index,
lifting prime valuations gives a coprimality test on every divisor of
the odd multiplier.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R2_H3_R2_H2_R1

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

private lemma pow_at_residue {b q L : ℕ} (h : b ^ L ≡ 1 [MOD q]) (e : ℕ) :
    b ^ e ≡ b ^ (e % L) [MOD q] := by
  calc
    b ^ e = b ^ (e % L + L * (e / L)) := by rw [Nat.mod_add_div]
    _ = b ^ (e % L) * (b ^ L) ^ (e / L) := by rw [pow_add, pow_mul]
    _ ≡ b ^ (e % L) * 1 ^ (e / L) [MOD q] := (h.pow _).mul_left _
    _ = b ^ (e % L) := by simp

private lemma idempotent_pow {x L : ℕ} (h : x * x ≡ x [MOD L]) (k : ℕ) :
    x ^ (k + 1) ≡ x [MOD L] := by
  induction k with
  | zero => simpa only [Nat.zero_add, pow_one] using (Nat.ModEq.refl x : x ≡ x [MOD L])
  | succ k ih =>
    rw [pow_succ]
    exact (ih.mul_right x).trans h

private lemma fermat_successor_divisor {d t L q : ℕ} (ht : 0 < t) (hd : d ∣ t)
    (hi : 2 ^ d * 2 ^ d ≡ 2 ^ d [MOD L]) (hperiod : 2 ^ L ≡ 1 [MOD q])
    (hbase : 2 ^ (2 ^ d % L) + 2 ≡ 0 [MOD q]) : q ∣ Nat.fermatNumber t + 1 := by
  obtain ⟨k, rfl⟩ := hd
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by rintro rfl; simp at ht : k ≠ 0)
  have hinner : 2 ^ (d * (k + 1)) % L = 2 ^ d % L := by
    rw [pow_mul]
    exact idempotent_pow hi k
  have hp := pow_at_residue hperiod (2 ^ (d * (k + 1)))
  rw [hinner] at hp
  exact Nat.modEq_zero_iff_dvd.mp ((hp.add_right 2).trans hbase)

private lemma le_of_factor_form {p b k : ℕ} (hp : 1 < p) (he : p = k * b + 1) : b ≤ p := by
  cases k with
  | zero => simp only [zero_mul, zero_add] at he; omega
  | succ k => rw [he, Nat.succ_mul]; omega

private lemma forced_successors {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    {p : ℕ} (hpP : p ∈ P) (hp : 661 < p) :
    ∀ q ∈ ({7, 17, 67, 83, 331, 661} : Finset ℕ), ¬ q ∣ p + 1 := by
  obtain ⟨successor, _, uniqueSupplier, _, _, _, fixed, fixedOnly⟩ :=
    facts hP (prime_dvd_prime_pow (e := 11) Nat.prime_three) E
  have h67 := fixed 67 (by norm_num) (by decide) (by decide) (by decide)
  have h661 := fixed 661 (by norm_num) (by decide) (by decide) (by decide)
  have h331 := successor 331 (by norm_num) (by decide) (by decide) 661 h661 (by decide)
  have h83 := successor 83 (by norm_num) (by decide) (by decide) 331 h331 (by decide)
  have exclude (q r : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (hq3 : q ∉ ({3} : Finset ℕ))
      (hr : r ∈ P) (hqr : q ∣ r + 1) (hrp : r < p) : ¬ q ∣ p + 1 :=
    fun hd => hrp.ne' (uniqueSupplier q hq hq2 hq3 p hpP r hr hd hqr)
  intro q hq
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact exclude 7 83 (by decide) (by decide) (by decide) h83 (by decide) (by omega)
  · exact exclude 17 67 (by decide) (by decide) (by decide) h67 (by decide) (by omega)
  · exact fixedOnly 67 (by decide) (by decide) (by decide) (by decide) p hpP
  · exact exclude 83 331 (by decide) (by decide) (by decide) h331 (by decide) (by omega)
  · exact exclude 331 661 (by norm_num) (by decide) (by decide) h661 (by decide) hp
  · exact fixedOnly 661 (by norm_num) (by decide) (by decide) (by decide) p hpP

private lemma seed_restrictions {t u : ℕ} {P : Finset ℕ}
    (ht : 44 ≤ t) (hu : Odd u) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ (2 ^ t * u) + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) =
      2 ^ (2 ^ t * u + 1) * 3 ^ 11 * ∏ p ∈ P, p) :
    Squarefree (2 ^ (2 ^ t * u) + 1) ∧
    (∀ p ∈ (2 ^ (2 ^ t * u) + 1).primeFactors, ∀ q ∈ ({7, 17, 67, 83, 331, 661} : Finset ℕ), ¬ q ∣ p + 1) ∧
    ((4 ∣ t ∨ 10 ∣ t ∨ 18 ∣ t) → ¬ (Nat.fermatNumber t).Prime) := by
  have hk : ∀ p : ℕ, p.Prime → p ∣ 3 ^ 11 → p ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow Nat.prime_three
  obtain ⟨_, seed, _, _, seedSquare, successorSquare, _, _⟩ :=
    facts hP hk E
  have oddSeed : Odd (2 ^ (2 ^ t * u) + 1) :=
    (even_two.pow_of_ne_zero (by have := hu.pos; positivity)).add_one
  have evenExp : Even (2 ^ t * u) :=
    (even_two.pow_of_ne_zero (by omega : t ≠ 0)).mul_right u
  obtain ⟨k, hk⟩ := evenExp
  have pow3 : 2 ^ (2 ^ t * u) ≡ 1 [MOD 3] := by
    rw [hk, ← two_mul, pow_mul]
    simpa using (show 2 ^ 2 ≡ 1 [MOD 3] by decide).pow k
  have nodiv3 : ¬ 3 ∣ 2 ^ (2 ^ t * u) + 1 := by
    have hmod : (2 ^ (2 ^ t * u) + 1) % 3 = 2 := pow3.add_right 1
    omega
  have avoid : ∀ p ∈ (2 ^ (2 ^ t * u) + 1).primeFactors,
      ∀ q ∈ ({7, 17, 67, 83, 331, 661} : Finset ℕ), ¬ q ∣ p + 1 := by
    intro p hpf
    obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp hpf
    have h2 : p ≠ 2 := fun he => oddSeed.not_two_dvd_nat (he ▸ hd)
    have h3 : p ≠ 3 := fun he => nodiv3 (he ▸ hd)
    have hdp : p ∣ (2 ^ u) ^ (2 ^ t) + 1 := by rwa [← pow_mul, Nat.mul_comm u]
    obtain ⟨k, hk⟩ := Nat.pow_pow_add_primeFactors_one_lt hp h2 hdp
    have lower := le_of_factor_form hp.one_lt hk
    have ht10 : 2 ^ 10 ≤ 2 ^ (t + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    exact forced_successors hP E (seed p hp h2 (by simpa using h3) hd) (by omega)
  refine ⟨?_, avoid, ?_⟩
  · apply Nat.squarefree_iff_prime_squarefree.mpr
    intro p hp hd
    have hit : p ∣ 2 ^ (2 ^ t * u) + 1 := (dvd_mul_right p p).trans hd
    have h2 : p ≠ 2 := fun h => oddSeed.not_two_dvd_nat (h ▸ hit)
    have h3 : p ≠ 3 := fun h => nodiv3 (h ▸ hit)
    exact seedSquare p hp h2 (by simpa using h3) hd
  · intro cases hp
    have hbig : 661 < Nat.fermatNumber t :=
      (by decide : 661 < Nat.fermatNumber 4).trans_le (Nat.fermatNumber_mono (by omega))
    have hd : Nat.fermatNumber t ∣ 2 ^ (2 ^ t * u) + 1 := by
      simpa only [Nat.fermatNumber, pow_mul, one_pow] using hu.nat_add_dvd_pow_add_pow (2 ^ 2 ^ t) 1
    have hmem := seed (Nat.fermatNumber t) hp (by omega) (by simp; omega) hd
    have hfactors := avoid (Nat.fermatNumber t) (Nat.mem_primeFactors.mpr ⟨hp, hd, by positivity⟩)
    rcases cases with h4 | h10 | h18
    · have h331 : 331 ∣ Nat.fermatNumber t + 1 :=
        fermat_successor_divisor (L := 30) (by omega) h4 (by decide) (by decide) (by decide)
      exact hfactors 331 (by decide) h331
    · have h67 : 67 ∣ Nat.fermatNumber t + 1 :=
        fermat_successor_divisor (L := 66) (by omega) h10 (by decide) (by decide) (by decide)
      exact hfactors 67 (by decide) h67
    · have period : 2 ^ 342 ≡ 1 [MOD 361] := calc
        2 ^ 342 = (2 ^ 171) ^ 2 := pow_mul 2 171 2
        _ ≡ 360 ^ 2 [MOD 361] := (show 2 ^ 171 ≡ 360 [MOD 361] by decide).pow 2
        _ ≡ 1 [MOD 361] := by decide
      have h361 : 19 * 19 ∣ Nat.fermatNumber t + 1 :=
        fermat_successor_divisor (L := 342) (by omega) h18 (by decide) period (by decide)
      exact successorSquare 19 (by norm_num) (by decide) (by decide) _ hmem h361

private lemma disjoint_multiplier {x v : ℕ} (hv : Odd v) (hx : Even x)
    (hsq : Squarefree (x ^ v + 1)) : (x + 1).Coprime v := by
  apply Nat.coprime_of_dvd
  intro p hp hbase hmult
  have hp2 : p ≠ 2 := fun h => hx.add_one.not_two_dvd_nat (h ▸ hbase)
  have : Fact p.Prime := ⟨hp⟩
  have hx' : ¬ p ∣ x := fun hd => hp.not_dvd_one ((Nat.dvd_add_right hd).mp hbase)
  have lift := padicValNat.pow_add_pow (x := x) (y := 1) (hp.odd_of_ne_two hp2) hbase hx' hv
  rw [one_pow] at lift
  have h1 := one_le_padicValNat_of_dvd (by omega : x + 1 ≠ 0) hbase
  have h2 := one_le_padicValNat_of_dvd hv.pos.ne' hmult
  have hs : p ^ 2 ∣ x ^ v + 1 :=
    (padicValNat_dvd_iff_le (by positivity)).mpr (by omega)
  exact Nat.squarefree_iff_prime_squarefree.mp hsq p hp (by simpa [pow_two] using hs)

/-- Bound the least prime factor at the Fermat indices that a unitary perfect number can realize.
At indices divisible by 4, 10 or 18, the Fermat number must be composite. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n t u : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) → n.factorization 3 = 11 →
    44 ≤ t → Odd u → padicValNat 2 n = 2 ^ t * u →
    Squarefree (Nat.fermatNumber t) →
    (∀ p ∈ (Nat.fermatNumber t).primeFactors, ∀ q ∈ ({7, 17, 67, 83, 331, 661} : Finset ℕ), ¬ q ∣ p + 1) →
    ((4 ∣ t ∨ 10 ∣ t ∨ 18 ∣ t) → ¬ (Nat.fermatNumber t).Prime) →
    (Nat.fermatNumber t).minFac ≤ B

/-- At each fixed index, bound the odd multiplier. For every factorization of this
multiplier, the smaller seed and the complementary factor must be coprime. -/
def H2 : Prop :=
  ∀ t : ℕ, 44 ≤ t → ∃ U : ℕ, ∀ n u : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) → n.factorization 3 = 11 →
    Odd u → padicValNat 2 n = 2 ^ t * u →
    (∀ p ∈ (2 ^ (2 ^ t * u) + 1).primeFactors, ∀ q ∈ ({7, 17, 67, 83, 331, 661} : Finset ℕ), ¬ q ∣ p + 1) →
    (∀ d v : ℕ, u = d * v → (2 ^ (2 ^ t * d) + 1).Coprime v) → u ≤ U

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R2_H3_R2.H2 := by
  classical
  rintro ⟨B, boundPrime⟩ fixedLevel
  let f (t : ℕ) := if ht : 44 ≤ t then (fixedLevel t ht).choose else 0
  refine ⟨B * (Finset.range (B + 1)).sup f, ?_⟩
  intro n hn hiff he ha
  by_cases ha0 : padicValNat 2 n = 0
  · simp [ha0]
  obtain ⟨t, u, hu, hdecomp⟩ := Nat.exists_eq_two_pow_mul_odd ha0
  have ht : 44 ≤ t := by
    have hv := (Nat.prime_two.pow_dvd_iff_le_factorization ha0).mp ha
    have hz := Nat.factorization_eq_zero_of_not_dvd hu.not_two_dvd_nat
    rw [hdecomp, Nat.factorization_mul (by positivity) hu.pos.ne', Finsupp.add_apply,
      Nat.factorization_pow_self Nat.prime_two, hz, add_zero] at hv
    exact hv
  have hn0 : n ≠ 0 := hn.2.ne'
  have h3pf : 3 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_three, Nat.dvd_of_factorization_pos (by omega), hn0⟩
  have hone : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hp := Nat.prime_of_mem_primeFactors hr
    have hpos := hp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have hlt : ¬ 2 ≤ n.factorization r := fun h =>
      hr3 ((hiff r).mp ⟨hp, hr2, (hp.pow_dvd_iff_le_factorization hn0).mpr h⟩)
    omega
  obtain ⟨hP, E⟩ := kernel_balance_one hn h3pf (by decide) hone
  rw [he, Nat.factorization_def n Nat.prime_two, hdecomp] at E
  obtain ⟨hsq, havoid, hcomp⟩ := seed_restrictions ht hu hP E
  have hFd : Nat.fermatNumber t ∣ 2 ^ (2 ^ t * u) + 1 := by
    simpa only [Nat.fermatNumber, pow_mul, one_pow] using hu.nat_add_dvd_pow_add_pow (2 ^ 2 ^ t) 1
  have hsmall := boundPrime n t u hn hiff he ht hu hdecomp (hsq.squarefree_of_dvd hFd)
    (fun p hp => havoid p (Nat.primeFactors_mono hFd (by positivity) hp)) hcomp
  have hmin := Nat.minFac_prime (Nat.fermatNumber_ne_one t)
  obtain ⟨c, hc⟩ := Nat.fermat_primeFactors_one_lt t _ (by omega) hmin (Nat.minFac_dvd _)
  have hpow : 2 ^ t ≤ B :=
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_right t 2)).trans
      ((le_of_factor_form hmin.one_lt hc).trans hsmall)
  have htB := (Nat.lt_two_pow_self : t < 2 ^ t).le.trans hpow
  have hsieve : ∀ d v : ℕ, u = d * v → (2 ^ (2 ^ t * d) + 1).Coprime v := by
    intro d v hdv
    have hdodd : Odd d ∧ Odd v := Nat.odd_mul.mp (hdv ▸ hu)
    have heven : Even (2 ^ (2 ^ t * d)) :=
      even_two.pow_of_ne_zero (by have := hdodd.1.pos; positivity)
    apply disjoint_multiplier hdodd.2 heven
    rwa [← pow_mul, Nat.mul_assoc, ← hdv]
  have huBound : u ≤ f t := by
    simpa only [f, dif_pos ht] using (fixedLevel t ht).choose_spec n u hn hiff he hu hdecomp havoid hsieve
  have huMax := Finset.le_sup (f := f) (Finset.mem_range.mpr (show t < B + 1 by omega))
  rw [hdecomp]
  exact Nat.mul_le_mul hpow (huBound.trans huMax)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R2_H3_R2_H2_R1
