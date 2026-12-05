import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.ReduceModChar

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1
-- Credit: @ApolloLaboratory

/-!
# 32x Fermat-6 Partner Upgrade, Cunningham Chain Sieve, and 16-Prime Dyadic Exclusion

In the three-prime kernel branch `S = {274177, 67280421310721, w}` (`3188 ≤ w ≤ 27508`) with
`padicValNat 2 n % 128 = 64`, no prime `q > 27508` outside `{274177, 67280421310721}` can lie in `S`.
We prove unconditionally in `main`:
1. A 32x dyadic upgrade on `Q = 67280421310721`, from `8 ∣ n.factorization Q` to
   `256 ∣ n.factorization Q` (plus `% 1024 ≠ 512` and `% 4096 ≠ 2048`):
   - `d = 8` is eliminated by the 3-step simple Cunningham chain `476401 -> 238201 -> 119101`
     (`476401 ∣ Q^8 + 1`, and `17 ∣ 119101 + 1` forces `119101 ∈ S`);
   - `d = 16, 64` are eliminated by unlisted primes `449, 257 < 2100`;
   - `d = 32, 128, 512, 2048` are eliminated via `310081`, Lucas-certified `28225793`,
     Lucas-certified `109815809`, and `925697`.
2. On `P = 274177`, `d = 256, 512, 1024` are eliminated via `170497`, Lucas-certified `15846401`,
   and `1318913`, leaving `n.factorization P % 16 = 8` (with `d ∈ {56, 120, 168, 200}` excluded)
   versus `n.factorization P % 256 = 128 ∨ 2048 ∣ n.factorization P`.
3. Eleven further odd primes `{7, 17, 37, 43, 59, 61, 67, 73, 83, 103, 113}` are excluded from
   dividing `padicValNat 2 n` via seed factors `> 27508` forced into `S`, giving 16 excluded
   odd primes `{3, 5, 7, 13, 17, 23, 31, 37, 43, 59, 61, 67, 73, 83, 103, 113}`.
4. Crossing the surviving dyadic valuation layers of `274177` and `67280421310721` yields the
   four disjoint subgoals `H1..H4`.
-/

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
  (zmod_ne_one prime_67280421310721 companion_facts seed_factor not_eq_of_triple)

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1

theorem prime_15846401 : Nat.Prime 15846401 := by
  refine lucas_primality 15846401 (3 : ZMod 15846401) ?_ (fun q hq hd => ?_)
  · rw [show 15846401 - 1 = 15846400 from by norm_num]; reduce_mod_char
  · have e : 15846401 - 1 = [2 ^ 10, 5 ^ 2, 619 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (15846401 - 1) / 2 = 7923200 from by norm_num]
      have h2 : (3 : ZMod 15846401) ^ 7923200 = ((15846400 : ℕ) : ZMod 15846401) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (15846401 - 1) / 5 = 3169280 from by norm_num]
      have h2 : (3 : ZMod 15846401) ^ 3169280 = ((10166079 : ℕ) : ZMod 15846401) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (15846401 - 1) / 619 = 25600 from by norm_num]
      have h2 : (3 : ZMod 15846401) ^ 25600 = ((5579849 : ℕ) : ZMod 15846401) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)

theorem prime_28225793 : Nat.Prime 28225793 := by
  refine lucas_primality 28225793 (5 : ZMod 28225793) ?_ (fun q hq hd => ?_)
  · rw [show 28225793 - 1 = 28225792 from by norm_num]; reduce_mod_char
  · have e : 28225793 - 1 = [2 ^ 8, 7 ^ 1, 19 ^ 1, 829 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (28225793 - 1) / 2 = 14112896 from by norm_num]
      have h2 : (5 : ZMod 28225793) ^ 14112896 = ((28225792 : ℕ) : ZMod 28225793) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (28225793 - 1) / 7 = 4032256 from by norm_num]
      have h2 : (5 : ZMod 28225793) ^ 4032256 = ((3647043 : ℕ) : ZMod 28225793) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (28225793 - 1) / 19 = 1485568 from by norm_num]
      have h2 : (5 : ZMod 28225793) ^ 1485568 = ((16616155 : ℕ) : ZMod 28225793) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (28225793 - 1) / 829 = 34048 from by norm_num]
      have h2 : (5 : ZMod 28225793) ^ 34048 = ((16186 : ℕ) : ZMod 28225793) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)

theorem prime_82131713 : Nat.Prime 82131713 := by
  refine lucas_primality 82131713 (5 : ZMod 82131713) ?_ (fun q hq hd => ?_)
  · rw [show 82131713 - 1 = 82131712 from by norm_num]; reduce_mod_char
  · have e : 82131713 - 1 = [2 ^ 8, 13 ^ 1, 23 ^ 1, 29 ^ 1, 37 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (82131713 - 1) / 2 = 41065856 from by norm_num]
      have h2 : (5 : ZMod 82131713) ^ 41065856 = ((82131712 : ℕ) : ZMod 82131713) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (82131713 - 1) / 13 = 6317824 from by norm_num]
      have h2 : (5 : ZMod 82131713) ^ 6317824 = ((73219853 : ℕ) : ZMod 82131713) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (82131713 - 1) / 23 = 3570944 from by norm_num]
      have h2 : (5 : ZMod 82131713) ^ 3570944 = ((13105168 : ℕ) : ZMod 82131713) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (82131713 - 1) / 29 = 2832128 from by norm_num]
      have h2 : (5 : ZMod 82131713) ^ 2832128 = ((48813360 : ℕ) : ZMod 82131713) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (82131713 - 1) / 37 = 2219776 from by norm_num]
      have h2 : (5 : ZMod 82131713) ^ 2219776 = ((36564134 : ℕ) : ZMod 82131713) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)

theorem prime_109815809 : Nat.Prime 109815809 := by
  refine lucas_primality 109815809 (3 : ZMod 109815809) ?_ (fun q hq hd => ?_)
  · rw [show 109815809 - 1 = 109815808 from by norm_num]; reduce_mod_char
  · have e : 109815809 - 1 = [2 ^ 11, 29 ^ 1, 43 ^ 2].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (109815809 - 1) / 2 = 54907904 from by norm_num]
      have h2 : (3 : ZMod 109815809) ^ 54907904 = ((109815808 : ℕ) : ZMod 109815809) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (109815809 - 1) / 29 = 3786752 from by norm_num]
      have h2 : (3 : ZMod 109815809) ^ 3786752 = ((47875099 : ℕ) : ZMod 109815809) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (109815809 - 1) / 43 = 2553856 from by norm_num]
      have h2 : (3 : ZMod 109815809) ^ 2553856 = ((19908492 : ℕ) : ZMod 109815809) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)

theorem dvd_pow_add_one {r z d : ℕ} (h : ((z : ℕ) : ZMod r) ^ d + 1 = 0) :
    r ∣ z ^ d + 1 := by
  rw [← ZMod.natCast_eq_zero_iff]
  simpa using h

theorem ufac {n z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hz : z.Prime) (hzn : z ∣ n) :
    z ^ n.factorization z + 1 ∣ 2 * n := by
  have hmem : z ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz, hzn, hn.2.ne'⟩
  have hd := Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hmem
  rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn, add_comm] at hd
  exact hd

theorem layer {z e d : ℕ} (hl : e % (2 * d) = d) : z ^ d + 1 ∣ z ^ e + 1 := by
  have hdm := Nat.div_add_mod e (2 * d)
  rw [hl] at hdm
  have e2 : e = d * (2 * (e / (2 * d)) + 1) := by
    calc e = 2 * d * (e / (2 * d)) + d := hdm.symm
      _ = d * (2 * (e / (2 * d)) + 1) := by ring
  rw [e2, pow_mul]
  simpa using (show Odd (2 * (e / (2 * d)) + 1) from ⟨_, rfl⟩).nat_add_dvd_pow_add_pow (z ^ d) 1

theorem odd_dvd_of_two_mul {n r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hd : r ∣ 2 * n) : r ∣ n :=
  ((Nat.coprime_primes hr Nat.prime_two).mpr hr2).dvd_of_dvd_mul_left hd

theorem eq_one_of_pos_not_two {e : ℕ} (h1 : 0 < e) (h2 : ¬ 2 ≤ e) : e = 1 := by omega

theorem not_dvd_unlisted {n r : ℕ}
    (hSmall : ∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607)
    (hr : r.Prime) (hlt : r < 2100)
    (hne : r ≠ 2 ∧ r ≠ 3 ∧ r ≠ 5 ∧ r ≠ 7 ∧ r ≠ 19 ∧ r ≠ 31 ∧ r ≠ 223 ∧ r ≠ 607) :
    ¬ r ∣ n := by
  intro hd
  rcases hSmall r hr hd hlt with h | h | h | h | h | h | h | h <;> omega

theorem sieve_unlisted {n z d r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hSmall : ∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607)
    (hz : z.Prime) (hzn : z ∣ n) (hr : r.Prime) (hlt : r < 2100)
    (hne : r ≠ 2 ∧ r ≠ 3 ∧ r ≠ 5 ∧ r ≠ 7 ∧ r ≠ 19 ∧ r ≠ 31 ∧ r ≠ 223 ∧ r ≠ 607)
    (hrd : r ∣ z ^ d + 1) : n.factorization z % (2 * d) ≠ d := by
  intro hl
  exact not_dvd_unlisted hSmall hr hlt hne
    (odd_dvd_of_two_mul hr hne.1 ((hrd.trans (layer hl)).trans (ufac hn hz hzn)))

theorem not_mem_triple {q w : ℕ} {S : Finset ℕ} (hw_hi : w ≤ 27508)
    (hS_eq : S = {274177, 67280421310721, w}) (hgt : 27508 < q)
    (hne1 : q ≠ 274177) (hne2 : q ≠ 67280421310721) : q ∉ S := by
  intro hqS
  rw [hS_eq] at hqS
  simp only [mem_insert, mem_singleton] at hqS
  exact not_eq_of_triple hw_hi hgt hne1 hne2 hqS

theorem force_in_S_unlisted {n p r : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (hSmall : ∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607)
    (hp : p.Prime) (hp2 : p ≠ 2) (hpn : p ∣ n)
    (hr : r.Prime) (hlt : r < 2100)
    (hne : r ≠ 2 ∧ r ≠ 3 ∧ r ≠ 5 ∧ r ≠ 7 ∧ r ≠ 19 ∧ r ≠ 31 ∧ r ≠ 223 ∧ r ≠ 607)
    (hrs : r ∣ p + 1) : p ∈ S := by
  by_contra hout
  have hpos : 0 < n.factorization p := hp.factorization_pos_of_dvd hn.2.ne' hpn
  have hno2 : ¬ 2 ≤ n.factorization p := fun h2 =>
    hout ((hS p).mpr ⟨hp, hp2, (hp.pow_dvd_iff_le_factorization hn.2.ne').mpr h2⟩)
  have he1 : n.factorization p = 1 := eq_one_of_pos_not_two hpos hno2
  have hu : p + 1 ∣ 2 * n := by simpa [he1] using ufac hn hp hpn
  exact not_dvd_unlisted hSmall hr hlt hne (odd_dvd_of_two_mul hr hne.1 (hrs.trans hu))

theorem next_in_chain {n q q' w : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hw_hi : w ≤ 27508) (hS_eq : S = {274177, 67280421310721, w})
    (hq : q.Prime) (hq2 : q ≠ 2) (hqn : q ∣ n)
    (hgt : 27508 < q) (hne1 : q ≠ 274177) (hne2 : q ≠ 67280421310721)
    (hq' : q'.Prime) (hq'2 : q' ≠ 2) (hdvd : q' ∣ q + 1) : q' ∣ n := by
  have hout : q ∉ S := not_mem_triple hw_hi hS_eq hgt hne1 hne2
  have hpos : 0 < n.factorization q := hq.factorization_pos_of_dvd hn.2.ne' hqn
  have hno2 : ¬ 2 ≤ n.factorization q := fun h2 =>
    hout ((hS q).mpr ⟨hq, hq2, (hq.pow_dvd_iff_le_factorization hn.2.ne').mpr h2⟩)
  have he1 : n.factorization q = 1 := eq_one_of_pos_not_two hpos hno2
  have hu : q + 1 ∣ 2 * n := by simpa [he1] using ufac hn hq hqn
  exact odd_dvd_of_two_mul hq' hq'2 (hdvd.trans hu)

theorem sieve_triple_unlisted {n z d q r w : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hSmall : ∀ p : ℕ, p.Prime → p ∣ n → p < 2100 →
      p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 19 ∨ p = 31 ∨ p = 223 ∨ p = 607)
    (hw_hi : w ≤ 27508) (hS_eq : S = {274177, 67280421310721, w})
    (hz : z.Prime) (hzn : z ∣ n)
    (hq : q.Prime) (hq2 : q ≠ 2) (hgt : 27508 < q) (hne1 : q ≠ 274177) (hne2 : q ≠ 67280421310721)
    (hqd : q ∣ z ^ d + 1)
    (hr : r.Prime) (hlt : r < 2100)
    (hne : r ≠ 2 ∧ r ≠ 3 ∧ r ≠ 5 ∧ r ≠ 7 ∧ r ≠ 19 ∧ r ≠ 31 ∧ r ≠ 223 ∧ r ≠ 607)
    (hrs : r ∣ q + 1) : n.factorization z % (2 * d) ≠ d := by
  intro hl
  have hqn : q ∣ n := odd_dvd_of_two_mul hq hq2 ((hqd.trans (layer hl)).trans (ufac hn hz hzn))
  exact not_mem_triple hw_hi hS_eq hgt hne1 hne2
    (force_in_S_unlisted hn hS hSmall hq hq2 hqn hr hlt hne hrs)

theorem sieve_triple_c3 {n z d q w : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hc3 : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 5 → p ∣ n → 3 ∣ p + 1 → p ∈ S)
    (hw_hi : w ≤ 27508) (hS_eq : S = {274177, 67280421310721, w})
    (hz : z.Prime) (hzn : z ∣ n)
    (hq : q.Prime) (hq2 : q ≠ 2) (hq5 : q ≠ 5)
    (hgt : 27508 < q) (hne1 : q ≠ 274177) (hne2 : q ≠ 67280421310721)
    (hqd : q ∣ z ^ d + 1) (h3q : 3 ∣ q + 1) : n.factorization z % (2 * d) ≠ d := by
  intro hl
  have hqn : q ∣ n := odd_dvd_of_two_mul hq hq2 ((hqd.trans (layer hl)).trans (ufac hn hz hzn))
  exact not_mem_triple hw_hi hS_eq hgt hne1 hne2 (hc3 q hq hq2 hq5 hqn h3q)

theorem kill_a_c3 {n p q w : ℕ} {S : Finset ℕ}
    (ha : padicValNat 2 n % 128 = 64)
    (hseed : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ 2 ^ padicValNat 2 n + 1 → q ∣ n)
    (hc3 : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 5 → q ∣ n → 3 ∣ q + 1 → q ∈ S)
    (hw_hi : w ≤ 27508) (hS_eq : S = {274177, 67280421310721, w})
    (hp_odd : Odd p) (hq : q.Prime) (hq2 : q ≠ 2) (hq5 : q ≠ 5)
    (hgt : 27508 < q) (hne1 : q ≠ 274177) (hne2 : q ≠ 67280421310721)
    (hqd : q ∣ 2 ^ (64 * p) + 1) (h3q : 3 ∣ q + 1) : ¬ p ∣ padicValNat 2 n := by
  intro hpa
  have hs : 2 ^ (64 * p) + 1 ∣ 2 ^ padicValNat 2 n + 1 := by
    rw [pow_mul]
    exact seed_factor ha hp_odd hpa
  have hqn : q ∣ n := hseed q hq hq2 (hqd.trans hs)
  exact not_mem_triple hw_hi hS_eq hgt hne1 hne2 (hc3 q hq hq2 hq5 hqn h3q)

theorem kill_a_c5 {n p q w : ℕ} {S : Finset ℕ}
    (ha : padicValNat 2 n % 128 = 64)
    (hseed : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ 2 ^ padicValNat 2 n + 1 → q ∣ n)
    (hc5 : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 19 → q ∣ n → 5 ∣ q + 1 → q ∈ S)
    (hw_hi : w ≤ 27508) (hS_eq : S = {274177, 67280421310721, w})
    (hp_odd : Odd p) (hq : q.Prime) (hq2 : q ≠ 2) (hq19 : q ≠ 19)
    (hgt : 27508 < q) (hne1 : q ≠ 274177) (hne2 : q ≠ 67280421310721)
    (hqd : q ∣ 2 ^ (64 * p) + 1) (h5q : 5 ∣ q + 1) : ¬ p ∣ padicValNat 2 n := by
  intro hpa
  have hs : 2 ^ (64 * p) + 1 ∣ 2 ^ padicValNat 2 n + 1 := by
    rw [pow_mul]
    exact seed_factor ha hp_odd hpa
  have hqn : q ∣ n := hseed q hq hq2 (hqd.trans hs)
  exact not_mem_triple hw_hi hS_eq hgt hne1 hne2 (hc5 q hq hq2 hq19 hqn h5q)

theorem kill_a_unlisted {n p q r w : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (hSmall : ∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607)
    (ha : padicValNat 2 n % 128 = 64)
    (hseed : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ 2 ^ padicValNat 2 n + 1 → q ∣ n)
    (hw_hi : w ≤ 27508) (hS_eq : S = {274177, 67280421310721, w})
    (hp_odd : Odd p) (hq : q.Prime) (hq2 : q ≠ 2)
    (hgt : 27508 < q) (hne1 : q ≠ 274177) (hne2 : q ≠ 67280421310721)
    (hqd : q ∣ 2 ^ (64 * p) + 1)
    (hr : r.Prime) (hlt : r < 2100)
    (hne : r ≠ 2 ∧ r ≠ 3 ∧ r ≠ 5 ∧ r ≠ 7 ∧ r ≠ 19 ∧ r ≠ 31 ∧ r ≠ 223 ∧ r ≠ 607)
    (hrs : r ∣ q + 1) : ¬ p ∣ padicValNat 2 n := by
  intro hpa
  have hs : 2 ^ (64 * p) + 1 ∣ 2 ^ padicValNat 2 n + 1 := by
    rw [pow_mul]
    exact seed_factor ha hp_odd hpa
  have hqn : q ∣ n := hseed q hq hq2 (hqd.trans hs)
  exact not_mem_triple hw_hi hS_eq hgt hne1 hne2
    (force_in_S_unlisted hn hS hSmall hq hq2 hqn hr hlt hne hrs)

theorem not_dvd_of_coprime_139035 {a p : ℕ} (hc : a.Coprime 139035)
    (hp : p ≠ 1) (hdiv : p ∣ 139035) : ¬ p ∣ a := by
  intro hpa
  have hg : p ∣ Nat.gcd a 139035 := Nat.dvd_gcd hpa hdiv
  rw [hc.gcd_eq_one] at hg
  exact hp (Nat.dvd_one.mp hg)

theorem even_two_of_48 {n : ℕ} (ha48 : 48 ≤ padicValNat 2 n) : 2 ∣ n := by
  have hex : 0 < n.factorization 2 := by
    rw [Nat.factorization_def n Nat.prime_two]; exact lt_of_lt_of_le (by decide : 0 < 48) ha48
  exact Nat.dvd_of_factorization_pos hex.ne'

theorem dbl_dvd {e d : ℕ} (hd : 0 < d) (h1 : d ∣ e) (h2 : e % (2 * d) ≠ d) : (2 * d) ∣ e := by
  obtain ⟨m, rfl⟩ := h1
  rcases Nat.mod_two_eq_zero_or_one m with hm | hm
  · refine ⟨m / 2, ?_⟩
    have hm' : 2 * (m / 2) = m := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hm)
    calc d * m = d * (2 * (m / 2)) := by rw [hm']
      _ = 2 * d * (m / 2) := by ring
  · exfalso
    apply h2
    obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k + 1 := ⟨m / 2, by have := Nat.div_add_mod m 2; omega⟩
    have heq : d * (2 * k + 1) = d + 2 * d * k := by ring
    rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

theorem mod_or_dbl_dvd {e d : ℕ} (hd : 0 < d) (h1 : d ∣ e) :
    e % (2 * d) = d ∨ (2 * d) ∣ e := by
  by_cases h2 : e % (2 * d) = d
  · exact Or.inl h2
  · exact Or.inr (dbl_dvd hd h1 h2)

theorem split_P6 {e : ℕ} (h8 : 8 ∣ e) (h16 : e % (2 * 16) ≠ 16) (h32 : e % (2 * 32) ≠ 32)
    (h64 : e % (2 * 64) ≠ 64) (h256 : e % (2 * 256) ≠ 256) (h512 : e % (2 * 512) ≠ 512)
    (h1024 : e % (2 * 1024) ≠ 1024) :
    e % 16 = 8 ∨ (e % 256 = 128 ∨ 2048 ∣ e) := by
  rcases mod_or_dbl_dvd (by decide) h8 with h | d16
  · exact Or.inl h
  · have d32 := dbl_dvd (by decide) d16 h16
    have d64 := dbl_dvd (by decide) d32 h32
    have d128 := dbl_dvd (by decide) d64 h64
    rcases mod_or_dbl_dvd (by decide) d128 with h' | d256
    · exact Or.inr (Or.inl h')
    · have d512 := dbl_dvd (by decide) d256 h256
      have d1024 := dbl_dvd (by decide) d512 h512
      exact Or.inr (Or.inr (dbl_dvd (by decide) d1024 h1024))

theorem split_Q6 {e : ℕ} (h8 : 8 ∣ e) (k8 : e % (2 * 8) ≠ 8) (k16 : e % (2 * 16) ≠ 16)
    (k32 : e % (2 * 32) ≠ 32) (k64 : e % (2 * 64) ≠ 64) (k128 : e % (2 * 128) ≠ 128)
    (k512 : e % (2 * 512) ≠ 512) :
    e % 512 = 256 ∨ 1024 ∣ e := by
  have d16 := dbl_dvd (by decide) h8 k8
  have d32 := dbl_dvd (by decide) d16 k16
  have d64 := dbl_dvd (by decide) d32 k32
  have d128 := dbl_dvd (by decide) d64 k64
  have d256 := dbl_dvd (by decide) d128 k128
  rcases mod_or_dbl_dvd (by decide) d256 with h | d512
  · exact Or.inl h
  · exact Or.inr (dbl_dvd (by decide) d512 k512)

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    48 ≤ padicValNat 2 n → padicValNat 2 n % 128 = 64 →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    274177 ^ 2 ∣ n →
    (∃ w : ℕ, w.Prime ∧ 3188 ≤ w ∧ w ≤ 27508 ∧ S = {274177, 67280421310721, w}) →
    (∀ p ∈ ({3, 5, 7, 13, 17, 23, 31, 37, 43, 59, 61, 67, 73, 83, 103, 113} : Finset ℕ),
      ¬ p ∣ padicValNat 2 n) →
    (∀ d ∈ ({56, 120, 168, 200} : Finset ℕ), n.factorization 274177 % (2 * d) ≠ d) →
    n.factorization 274177 % 16 = 8 →
    n.factorization 67280421310721 % 512 = 256 →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    48 ≤ padicValNat 2 n → padicValNat 2 n % 128 = 64 →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    274177 ^ 2 ∣ n →
    (∃ w : ℕ, w.Prime ∧ 3188 ≤ w ∧ w ≤ 27508 ∧ S = {274177, 67280421310721, w}) →
    (∀ p ∈ ({3, 5, 7, 13, 17, 23, 31, 37, 43, 59, 61, 67, 73, 83, 103, 113} : Finset ℕ),
      ¬ p ∣ padicValNat 2 n) →
    (∀ d ∈ ({56, 120, 168, 200} : Finset ℕ), n.factorization 274177 % (2 * d) ≠ d) →
    n.factorization 274177 % 16 = 8 →
    1024 ∣ n.factorization 67280421310721 →
    n.factorization 67280421310721 % 4096 ≠ 2048 →
    padicValNat 2 n ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    48 ≤ padicValNat 2 n → padicValNat 2 n % 128 = 64 →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    274177 ^ 2 ∣ n →
    (∃ w : ℕ, w.Prime ∧ 3188 ≤ w ∧ w ≤ 27508 ∧ S = {274177, 67280421310721, w}) →
    (∀ p ∈ ({3, 5, 7, 13, 17, 23, 31, 37, 43, 59, 61, 67, 73, 83, 103, 113} : Finset ℕ),
      ¬ p ∣ padicValNat 2 n) →
    (n.factorization 274177 % 256 = 128 ∨ 2048 ∣ n.factorization 274177) →
    n.factorization 67280421310721 % 512 = 256 →
    padicValNat 2 n ≤ A

def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    48 ≤ padicValNat 2 n → padicValNat 2 n % 128 = 64 →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    274177 ^ 2 ∣ n →
    (∃ w : ℕ, w.Prime ∧ 3188 ≤ w ∧ w ≤ 27508 ∧ S = {274177, 67280421310721, w}) →
    (∀ p ∈ ({3, 5, 7, 13, 17, 23, 31, 37, 43, 59, 61, 67, 73, 83, 103, 113} : Finset ℕ),
      ¬ p ∣ padicValNat 2 n) →
    (n.factorization 274177 % 256 = 128 ∨ 2048 ∣ n.factorization 274177) →
    1024 ∣ n.factorization 67280421310721 →
    n.factorization 67280421310721 % 4096 ≠ 2048 →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩ ⟨A3, hA3⟩ ⟨A4, hA4⟩
  refine ⟨max (max A1 A2) (max A3 A4), ?_⟩
  intro n hn hnsf S hS hadm1 hadm2 _h4 h3 h5 h7 h19 hN _h16 _h64 h31 hSmall h223 h607 ha48
    hThick ha hm hP32 hP64 hP128 hwEx hPdiv8 hQdiv8 hcop139
  obtain ⟨w, hwp, hw_lo, hw_hi, hS_eq⟩ := hwEx
  have hev2 : 2 ∣ n := even_two_of_48 ha48
  obtain ⟨hseed, _, hc3, hc5⟩ :=
    companion_facts hn hS (fun z hz => (hadm1 z hz).1) hev2 h5 h19
  have hpP : Nat.Prime 274177 := by norm_num
  have hdP : 274177 ∣ n := (dvd_pow_self 274177 (by decide : 2 ≠ 0)).trans hm
  have hQmem : 67280421310721 ∈ S := by rw [hS_eq]; simp
  have hdQ : 67280421310721 ∣ n :=
    (dvd_pow_self 67280421310721 (by decide : 2 ≠ 0)).trans ((hS 67280421310721).mp hQmem).2.2
  have kP256 : n.factorization 274177 % (2 * 256) ≠ 256 :=
    sieve_triple_unlisted (d := 256) hn hS hSmall hw_hi hS_eq hpP hdP
      (q := 170497) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (dvd_pow_add_one (by push_cast; reduce_mod_char))
      (r := 163) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have kP512 : n.factorization 274177 % (2 * 512) ≠ 512 :=
    sieve_triple_c3 (d := 512) hn hc3 hw_hi hS_eq hpP hdP
      prime_15846401 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (dvd_pow_add_one (by push_cast; reduce_mod_char)) (by norm_num)
  have kP1024 : n.factorization 274177 % (2 * 1024) ≠ 1024 :=
    sieve_triple_c3 (d := 1024) hn hc3 hw_hi hS_eq hpP hdP
      (q := 1318913) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (dvd_pow_add_one (by push_cast; reduce_mod_char)) (by norm_num)
  have kQ8 : n.factorization 67280421310721 % (2 * 8) ≠ 8 := by
    intro hl
    have h476 : 476401 ∣ n := odd_dvd_of_two_mul (by norm_num) (by norm_num)
      (((dvd_pow_add_one (by push_cast; reduce_mod_char)).trans (layer hl)).trans
        (ufac hn prime_67280421310721 hdQ))
    have h238 : 238201 ∣ n := next_in_chain hn hS hw_hi hS_eq
      (by norm_num) (by norm_num) h476 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
    have h119 : 119101 ∣ n := next_in_chain hn hS hw_hi hS_eq
      (by norm_num) (by norm_num) h238 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
    exact not_mem_triple hw_hi hS_eq (q := 119101) (by norm_num) (by norm_num) (by norm_num)
      (force_in_S_unlisted hn hS hSmall (by norm_num) (by norm_num) h119
        (r := 17) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have kQ16 : n.factorization 67280421310721 % (2 * 16) ≠ 16 :=
    sieve_unlisted hn hSmall prime_67280421310721 hdQ (d := 16) (r := 449)
      (by norm_num) (by norm_num) (by norm_num) (dvd_pow_add_one (by push_cast; reduce_mod_char))
  have kQ32 : n.factorization 67280421310721 % (2 * 32) ≠ 32 :=
    sieve_triple_unlisted hn hS hSmall hw_hi hS_eq prime_67280421310721 hdQ
      (q := 310081) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (dvd_pow_add_one (by push_cast; reduce_mod_char))
      (r := 227) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have kQ64 : n.factorization 67280421310721 % (2 * 64) ≠ 64 :=
    sieve_unlisted hn hSmall prime_67280421310721 hdQ (d := 64) (r := 257)
      (by norm_num) (by norm_num) (by norm_num) (dvd_pow_add_one (by push_cast; reduce_mod_char))
  have kQ128 : n.factorization 67280421310721 % (2 * 128) ≠ 128 :=
    sieve_triple_c3 hn hc3 hw_hi hS_eq prime_67280421310721 hdQ
      prime_28225793 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (dvd_pow_add_one (by push_cast; reduce_mod_char)) (by norm_num)
  have kQ512 : n.factorization 67280421310721 % (2 * 512) ≠ 512 :=
    sieve_triple_c3 hn hc3 hw_hi hS_eq prime_67280421310721 hdQ
      prime_109815809 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (dvd_pow_add_one (by push_cast; reduce_mod_char)) (by norm_num)
  have kQ2048 : n.factorization 67280421310721 % 4096 ≠ 2048 :=
    sieve_triple_c3 (d := 2048) hn hc3 hw_hi hS_eq prime_67280421310721 hdQ
      (q := 925697) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (dvd_pow_add_one (by push_cast; reduce_mod_char)) (by norm_num)
  have hNoP : ∀ p ∈ ({3, 5, 7, 13, 17, 23, 31, 37, 43, 59, 61, 67, 73, 83, 103, 113} : Finset ℕ),
      ¬ p ∣ padicValNat 2 n := by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl
    · exact not_dvd_of_coprime_139035 hcop139 (by decide) (by decide)
    · exact not_dvd_of_coprime_139035 hcop139 (by decide) (by decide)
    · exact kill_a_unlisted hn hS hSmall ha hseed hw_hi hS_eq ⟨3, rfl⟩
        (q := 1489153) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (dvd_pow_add_one (by push_cast; reduce_mod_char))
        (r := 71) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact not_dvd_of_coprime_139035 hcop139 (by decide) (by decide)
    · exact kill_a_c3 ha hseed hc3 hw_hi hS_eq ⟨8, rfl⟩
        (q := 544001) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (dvd_pow_add_one (by push_cast; reduce_mod_char)) (by norm_num)
    · exact not_dvd_of_coprime_139035 hcop139 (by decide) (by decide)
    · exact not_dvd_of_coprime_139035 hcop139 (by decide) (by decide)
    · exact kill_a_c3 ha hseed hc3 hw_hi hS_eq ⟨18, rfl⟩
        prime_82131713 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (dvd_pow_add_one (by push_cast; reduce_mod_char)) (by norm_num)
    · exact kill_a_c3 ha hseed hc3 hw_hi hS_eq ⟨21, rfl⟩
        (q := 176129) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (dvd_pow_add_one (by push_cast; reduce_mod_char)) (by norm_num)
    · exact kill_a_c3 ha hseed hc3 hw_hi hS_eq ⟨29, rfl⟩
        (q := 75521) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (dvd_pow_add_one (by push_cast; reduce_mod_char)) (by norm_num)
    · exact kill_a_c5 ha hseed hc5 hw_hi hS_eq ⟨30, rfl⟩
        (q := 4028929) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (dvd_pow_add_one (by push_cast; reduce_mod_char)) (by norm_num)
    · exact kill_a_c3 ha hseed hc3 hw_hi hS_eq ⟨33, rfl⟩
        (q := 583169) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (dvd_pow_add_one (by push_cast; reduce_mod_char)) (by norm_num)
    · exact kill_a_c5 ha hseed hc5 hw_hi hS_eq ⟨36, rfl⟩
        (q := 112129) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (dvd_pow_add_one (by push_cast; reduce_mod_char)) (by norm_num)
    · exact kill_a_c3 ha hseed hc3 hw_hi hS_eq ⟨41, rfl⟩
        (q := 2464769) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (dvd_pow_add_one (by push_cast; reduce_mod_char)) (by norm_num)
    · exact kill_a_c5 ha hseed hc5 hw_hi hS_eq ⟨51, rfl⟩
        (q := 158209) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (dvd_pow_add_one (by push_cast; reduce_mod_char)) (by norm_num)
    · exact kill_a_c3 ha hseed hc3 hw_hi hS_eq ⟨56, rfl⟩
        (q := 5698817) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (dvd_pow_add_one (by push_cast; reduce_mod_char)) (by norm_num)
  have hwEx' : ∃ w : ℕ, w.Prime ∧ 3188 ≤ w ∧ w ≤ 27508 ∧ S = {274177, 67280421310721, w} :=
    ⟨w, hwp, hw_lo, hw_hi, hS_eq⟩
  have hQsplit := split_Q6 hQdiv8 kQ8 kQ16 kQ32 kQ64 kQ128 kQ512
  rcases split_P6 hPdiv8 hP32 hP64 hP128 kP256 kP512 kP1024 with hP8 | hPhigh
  · have hExP : ∀ d ∈ ({56, 120, 168, 200} : Finset ℕ),
        n.factorization 274177 % (2 * d) ≠ d := by
      intro d hd
      simp only [mem_insert, mem_singleton] at hd
      rcases hd with rfl | rfl | rfl | rfl
      · exact sieve_unlisted hn hSmall hpP hdP (d := 56) (r := 113)
          (by norm_num) (by norm_num) (by norm_num)
          (dvd_pow_add_one (by push_cast; reduce_mod_char))
      · exact sieve_unlisted hn hSmall hpP hdP (d := 120) (r := 1201)
          (by norm_num) (by norm_num) (by norm_num)
          (dvd_pow_add_one (by push_cast; reduce_mod_char))
      · exact sieve_unlisted hn hSmall hpP hdP (d := 168) (r := 113)
          (by norm_num) (by norm_num) (by norm_num)
          (dvd_pow_add_one (by push_cast; reduce_mod_char))
      · exact sieve_unlisted hn hSmall hpP hdP (d := 200) (r := 401)
          (by norm_num) (by norm_num) (by norm_num)
          (dvd_pow_add_one (by push_cast; reduce_mod_char))
    rcases hQsplit with hQ256 | hQ1024
    · exact (hA1 n hn hnsf S hS hadm1 hadm2 h3 h5 h7 h19 h31 h223 h607 hN hSmall ha48 ha hThick
        hm hwEx' hNoP hExP hP8 hQ256).trans ((le_max_left A1 A2).trans (le_max_left _ _))
    · exact (hA2 n hn hnsf S hS hadm1 hadm2 h3 h5 h7 h19 h31 h223 h607 hN hSmall ha48 ha hThick
        hm hwEx' hNoP hExP hP8 hQ1024 kQ2048).trans ((le_max_right A1 A2).trans (le_max_left _ _))
  · rcases hQsplit with hQ256 | hQ1024
    · exact (hA3 n hn hnsf S hS hadm1 hadm2 h3 h5 h7 h19 h31 h223 h607 hN hSmall ha48 ha hThick
        hm hwEx' hNoP hPhigh hQ256).trans ((le_max_left A3 A4).trans (le_max_right _ _))
    · exact (hA4 n hn hnsf S hS hadm1 hadm2 h3 h5 h7 h19 h31 h223 h607 hN hSmall ha48 ha hThick
        hm hwEx' hNoP hPhigh hQ1024 kQ2048).trans ((le_max_right A3 A4).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
